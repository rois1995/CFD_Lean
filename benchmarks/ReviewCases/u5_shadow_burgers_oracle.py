"""Rational and binary64 reference observations for the frozen U5 shadow fixture."""

from fractions import Fraction as Q
from math import floor

from e1i_burgers_oracle import Dyadic, hull_step
from e1s_ssprk3_oracle import words
from e1w_b_burgers_oracle import exact_step, trace

GRID = 2**32
DX, DT, BUDGET = Q(1, 4), Q(1, 32), Q(1, 2**18)
INITIAL = (-1, 0, 1, Q(1, 2))
METHODS = ("fe", "ssprk3")
STEPS = 4


class Grid(Q):
    """Fixed points with one signed floor per scalar operation."""

    @classmethod
    def rounded(cls, value):
        return cls(floor(value * GRID), GRID)

    def __add__(self, value):
        return self.rounded(super().__add__(value))

    def __sub__(self, value):
        return self.rounded(super().__sub__(value))

    def __mul__(self, value):
        return self.rounded(super().__mul__(value))

    def __truediv__(self, value):
        return self.rounded(super().__truediv__(value))

    def __neg__(self):
        return self.rounded(super().__neg__())

    def __abs__(self):
        return self.rounded(super().__abs__())


def centers(method, external):
    old = list(map(Q, INITIAL))
    for _ in range(STEPS):
        if external:
            indices = [round(x * GRID) for x in exact_step(method, DX, DT, old)]
        else:
            dx, dt = Grid(DX), Grid(DT)
            state = list(map(Grid, old))
            if method == "fe":
                indices = [int(Q(x) * GRID) for x in exact_step(method, dx, dt, state)]
            else:
                from e1s_ssprk3_oracle import ssprk_stages
                coefficients = tuple(Grid.rounded(x) for x in (Q(3, 4), Q(1, 4), Q(1, 3), Q(2, 3)))
                indices = [int(Q(x) * GRID) for x in ssprk_stages(dx, dt, state, coefficients)[-1]]
        yield indices
        old = [Q(x, GRID) for x in indices]


def observations(method, external):
    frames = list(centers(method, external))
    old = list(map(Q, INITIAL))
    radius = Q(0)
    prefixes = [["0"] * 4]
    stage_words = []

    def singleton(value):
        return Dyadic(value, value, GRID)

    records = trace(method, DX, INITIAL, [DT] * STEPS)
    for indices, (_, stages) in zip(frames, records, strict=True):
        successor = [Q(index, GRID) for index in indices]
        assert all(abs(q) <= 1 for q in successor)
        box = hull_step(singleton(DX), singleton(DT), list(map(singleton, old)), method == "ssprk3")
        defect = DX * sum(max(abs(q - x.lo), abs(q - x.hi)) for q, x in zip(successor, box, strict=True))
        radius += defect
        native = DX * sum(abs(Q(x) - y) for x, y in zip(stages[-1], successor, strict=True))
        total = radius + native
        assert total <= BUDGET
        prefixes.append(list(map(str, (defect, radius, native, total))))
        stage_words.append([[int(word, 16) for word in words(stage)] for stage in stages])
        old = successor
    return {"centers": frames, "prefixes": prefixes, "words": stage_words, "negative_controls": True}
