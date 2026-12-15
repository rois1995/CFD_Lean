"""Independent exact and outward references for uniform periodic Burgers."""

from dataclasses import dataclass
from fractions import Fraction as Q
import math
import struct

SCALE = 1 << 160
MUSCL = "burgers-muscl-vanleer-ssprk3"
WENO = "burgers-weno-js5-ssprk3"


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def float_word(word):
    return struct.unpack(">d", int(word).to_bytes(8, "big"))[0]


def word_float(value):
    return str(int.from_bytes(struct.pack(">d", value), "big"))


def decoded(word):
    return Q(float_word(word))


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q

    @classmethod
    def enclose(cls, low, high):
        return cls(Q(math.floor(low * SCALE), SCALE), Q(math.ceil(high * SCALE), SCALE))

    @classmethod
    def point(cls, value):
        return cls.enclose(Q(value), Q(value))

    @classmethod
    def coerce(cls, value):
        return value if isinstance(value, cls) else cls.point(value)

    def __add__(self, value):
        other = self.coerce(value)
        return self.enclose(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, value):
        return self + -self.coerce(value)

    def __rsub__(self, value):
        return self.coerce(value) - self

    def __mul__(self, value):
        other = self.coerce(value)
        endpoints = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return self.enclose(min(endpoints), max(endpoints))

    __rmul__ = __mul__

    def __truediv__(self, value):
        other = self.coerce(value)
        require(other.lo > 0 or other.hi < 0, f"oracle divisor contains zero: {other}")
        return self * self.enclose(1 / other.hi, 1 / other.lo)

    def __rtruediv__(self, value):
        return self.coerce(value) / self

    def __abs__(self):
        low = 0 if self.lo <= 0 <= self.hi else min(abs(self.lo), abs(self.hi))
        return Box(low, max(abs(self.lo), abs(self.hi)))


def positive(value):
    if isinstance(value, Box):
        require(value.lo > 0 or value.hi <= 0, "oracle cannot determine limiter sign")
        return value.lo > 0
    return value > 0


def maximum(left, right):
    if isinstance(left, Box):
        return Box(max(left.lo, right.lo), max(left.hi, right.hi))
    return max(left, right)


def weno_uniform(stencil, epsilon):
    """Independent uniform finite-volume Jiang–Shu formulas."""
    a, b, c, d, e = stencil
    candidates = ((2*a - 7*b + 11*c)/6, (-b + 5*c + 2*d)/6, (2*c + 5*d - e)/6)
    terms = ((a - 2*b + c, a - 4*b + 3*c), (b - 2*c + d, b - d), (c - 2*d + e, 3*c - 4*d + e))
    betas = [Q(13, 12) * x * x + Q(1, 4) * y * y for x, y in terms]
    weights = [d / ((epsilon + beta) * (epsilon + beta)) for d, beta in zip((1, 6, 3), betas, strict=True)]
    return sum(a * b for a, b in zip(weights, candidates, strict=True)) / sum(weights)


def weno_float(stencil, epsilon):
    """Independent binary64 replay of the actual graded unit-width operation order."""
    def fit(left, middle, right, offset, u, v, w):
        back = 2*(v-u)/(left+middle)
        forward = 2*(w-v)/(middle+right)
        a = 3*(forward-back)/(2*(left+middle+right))
        b = back + a*(2*left+middle)/3
        y = offset + 1/2
        gradient = b + 2*a*offset
        return v + b*y + a*(y*y - middle*middle/12), gradient*gradient + 13/3*a*a

    a, b, c, d, e = stencil
    fits = (fit(1., 1., 1., 1., a, b, c), fit(1., 1., 1., 0., b, c, d), fit(1., 1., 1., -1., c, d, e))
    weights = [ideal / ((epsilon + beta) * (epsilon + beta))
               for ideal, (_, beta) in zip((1., 6., 3.), fits, strict=True)]
    x, y, z = (weight * fit[0] for weight, fit in zip(weights, fits, strict=True))
    p, q, r = weights
    return (x + y + z) / (p + q + r)


def euler(states, step, width, method, epsilon, machine=False):
    n = len(states)
    if method == MUSCL:
        traces = []
        for i, center in enumerate(states):
            back = center - states[(i - 1) % n]
            forward = states[(i + 1) % n] - center
            product = back * forward
            slope = 2 * product / (back + forward) if positive(product) else center * 0
            traces.append((center - slope / 2, center + slope / 2))
    else:
        edge = weno_float if machine else weno_uniform
        stencils = [tuple(states[(i+k) % n] for k in (-2, -1, 0, 1, 2)) for i in range(n)]
        traces = [(edge(stencil[::-1], epsilon), edge(stencil, epsilon)) for stencil in stencils]

    def transfer(left, right):
        center = (left * left / 2 + right * right / 2) / 2
        speed = maximum(abs(left), abs(right))
        return center - speed / 2 * (right - left)

    faces = [transfer(traces[i][1], traces[(i + 1) % n][0]) for i in range(n)]
    differences = [faces[i] - faces[(i - 1) % n] for i in range(n)]
    if method == MUSCL:
        return [state + step * (-amount / width) for state, amount in zip(states, differences, strict=True)]
    return [state - (step / width) * amount for state, amount in zip(states, differences, strict=True)]


def stages(initial, dt, dx, method, epsilon, machine=False):
    blend = lambda a, b, right: [a * u + b * v for u, v in zip(initial, right, strict=True)]
    first = euler(initial, dt, dx, method, epsilon, machine)
    second = euler(first, dt, dx, method, epsilon, machine)
    middle = blend(Q(3, 4), Q(1, 4), second)
    third = euler(middle, dt, dx, method, epsilon, machine)
    final = blend(1/3, 2/3, third) if machine else blend(Q(1, 3), Q(2, 3), third)
    return first, second, middle, third, final


def bounds(reference, observed, width):
    lower, upper = Q(0), Q(0)
    for box, value in zip(reference, observed, strict=True):
        first, second = abs(value - box.lo), abs(value - box.hi)
        lower += 0 if box.lo <= value <= box.hi else min(first, second)
        upper += max(first, second)
    return width * lower, width * upper


def _check_replay(record):
    method = record["method"]
    dx = decoded(record["width_word"])
    eps = decoded(record["regularization_word"])
    words = record["initial_words"]
    initial = [Box.point(decoded(word)) for word in words]
    prefixes = record["prefixes"]
    require(prefixes[0] == {"prefix": 0, "maximum_width": "0", "weighted_l1_upper_bound": "0"}, "prefix zero")
    require(len(prefixes) == 1 + len(record["trace"]), "complete prefixes")
    for k, row in enumerate(record["trace"], 1):
        require(row["prefix"] == k and row["input_words"] == words, f"prefix {k}: broken input chain")
        dt = decoded(row["dt_word"])
        require(dt > 0, "nonpositive timestep")
        exact = stages(initial, dt, dx, method, eps)
        machine = stages([float_word(word) for word in words], float(dt), float(dx), method, float(eps), machine=True)
        for j, (details, reference, machine_frame) in enumerate(zip(row["stages"], exact, machine, strict=True), 1):
            label = f"prefix {k}, slot {j}"
            require(details["slot"] == j and details["source"] == "reconstructed", label + ": order")
            require(details["words"] == [word_float(word) for word in machine_frame], label + ": word-binding")
            observed = [decoded(word) for word in details["words"]]
            lower, upper = bounds(reference, observed, dx)
            bound = Q(details["weighted_l1_upper_bound"])
            require(lower <= bound, label + ": arithmetic soundness failure")
            require(upper <= bound, label + ": independent comparison inconclusive")
            published = [tuple(map(Q, enclosure)) for enclosure in details["enclosures"]]
            require(len(published) == len(reference), label + ": enclosure shape")
            require(all(high - low <= Q(details["maximum_width"]) for low, high in published), label + ": width bound")
            require(bound <= Q(record["weighted_l1_budget"]) and
                    Q(details["maximum_width"]) <= Q(record["width_budget"]), label + ": numeric budgets")
        require(len(row["stages"]) == 5, f"prefix {k}: wrong stage count")
        final = row["stages"][-1]
        require(row["output_words"] == final["words"], f"prefix {k}: actual successor word-binding")
        require(prefixes[k] == {"prefix": k, "maximum_width": final["maximum_width"],
                               "weighted_l1_upper_bound": final["weighted_l1_upper_bound"]}, "prefix projection")
        words = row["output_words"]
        initial = exact[-1]


def check_replay(record):
    global SCALE
    outcomes = []
    baseline = SCALE
    try:
        for precision in (160, 320):
            SCALE = 1 << precision
            try:
                _check_replay(record)
            except AssertionError as error:
                if precision == 320 or not str(error).endswith(": independent comparison inconclusive"):
                    raise
                outcomes.append({"precision": precision, "status": "inconclusive", "reason": str(error)})
            else:
                return outcomes + [{"precision": precision, "status": "passed"}]
    finally:
        SCALE = baseline


def check_rational_fixture(record):
    width = Q(1, 8)
    step = Q(1, 1024)
    inputs = list(map(Q, (1, "9/8", "5/4", "11/8", "3/2", "19/16", "17/16", "7/8")))
    method = record["method"]
    require([decoded(word) for word in record["initial_words"]] == inputs, "rational fixture words")
    require(len(record["trace"]) == 1 and decoded(record["trace"][0]["dt_word"]) == step, "rational fixture dt")
    if method == MUSCL:
        exact = stages(inputs, step, width, method, Q(0))
        issued = record["trace"][0]["stages"]
    else:
        exact = (euler(inputs, step, width, method, Q(1, 32768)),)
        issued = record["trace"][0]["stages"][:1]
    for reference, slot in zip(exact, issued, strict=True):
        for real, (low, high) in zip(reference, slot["enclosures"], strict=True):
            require(Q(low) <= real <= Q(high), "exact rational stage escapes its published enclosure")
