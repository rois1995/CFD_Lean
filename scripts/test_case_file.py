#!/usr/bin/env python3
"""Tests for the case-file library through the `caseCheck` executable (standard library only).

Build first: `lake build caseCheck`. The executable path can be overridden with the environment variable CASECHECK.

Agreement with the independent evaluator: the Python evaluator below has its own lexer and parser and evaluates with
`math`, whose functions call the platform C library, like Lean's `Float` functions. Arithmetic (`+ - * /`, comparisons,
`floor`, `abs`, `sqrt`, `min`, `max`) is IEEE 754 binary64 with round to nearest in both, so it must agree bit for bit.
The transcendental functions (`sin cos tan exp log tanh` and `^`) are not correctly rounded in general and the two
programs could in principle use different library builds, so the comparison allows ULP_BOUND units in the last place.
On a glibc system both call the same functions and the test also reports the largest difference seen.
"""

import hashlib
import json
import math
import os
import struct
import subprocess
import sys
import tempfile
import unittest
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CASECHECK = os.environ.get("CASECHECK", str(ROOT / ".lake/build/bin/caseCheck"))
ULP_BOUND = 4
MAX_ULP_SEEN = [0]


def f64(word):
    return struct.unpack("<d", struct.pack("<Q", int(word)))[0]


def word(x):
    return str(struct.unpack("<Q", struct.pack("<d", x))[0])


def ulps(a, b):
    if math.isnan(a) and math.isnan(b):
        return 0
    ia, ib = (struct.unpack("<q", struct.pack("<d", v))[0] for v in (a, b))
    ia = ia if ia >= 0 else -(ia & 0x7FFFFFFFFFFFFFFF)
    ib = ib if ib >= 0 else -(ib & 0x7FFFFFFFFFFFFFFF)
    return abs(ia - ib)


def run(case, *args):
    """Run caseCheck on a case (dict or raw text). Returns (exit code, parsed JSON or stderr text)."""
    text = case if isinstance(case, str) else json.dumps(case)
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as handle:
        handle.write(text)
        name = handle.name
    try:
        result = subprocess.run([CASECHECK, name, *args], capture_output=True, text=True, timeout=120)
    finally:
        os.unlink(name)
    if result.returncode == 0:
        return 0, json.loads(result.stdout)
    return result.returncode, result.stderr.strip()


def burgers(u="x", cells=4, sampling=None, grading=None, constants=None, **extra):
    case = {
        "schema_version": 1,
        "model": {"name": "burgers"},
        "mesh": {"cells": cells, "grading": grading or {"kind": "uniform"}},
        "initial_condition": {"sampling": sampling or {"kind": "center"}, "u": u},
        "scheme": {"reconstruction": "first-order"},
        "time": {"integrator": "fe", "cfl": 0.4, "final_time": 0.1},
    }
    if constants is not None:
        case["constants"] = constants
    case.update(extra)
    return case


def euler(density="1", velocity="0", pressure="1", cells=4, sampling=None, gamma=1.4, **extra):
    return {
        "schema_version": 1,
        "model": {"name": "euler", "gamma": gamma},
        "mesh": {"cells": cells, "grading": {"kind": "uniform"}},
        "initial_condition": {"sampling": sampling or {"kind": "center"},
                              "density": density, "velocity": velocity, "pressure": pressure},
        "scheme": {"reconstruction": "first-order"},
        "time": {"integrator": "fe", "cfl": 0.4, "final_time": 0.1},
        **extra,
    }


def state(out, key="initial_condition"):
    return [[f64(w) for w in cell] for cell in out[key]["state"]]


# ---------------------------------------------------------------------------------------------------------------------
# Independent evaluator of the expression grammar (own lexer and recursive-descent parser).

PI = 3.141592653589793


def c_pow(a, b):
    """C `pow` semantics for the cases math.pow refuses."""
    try:
        return math.pow(a, b)
    except ValueError:
        if a == 0 and b < 0:
            odd = b == math.floor(b) and math.fmod(b, 2) != 0
            return math.copysign(math.inf, a) if odd else math.inf
        return math.nan
    except OverflowError:
        odd = b == math.floor(b) and math.fmod(b, 2) != 0
        return -math.inf if a < 0 and odd else math.inf


def guard(fn):
    def wrapped(v):
        try:
            return fn(v)
        except (ValueError, OverflowError):
            return math.nan
    return wrapped


def floor(v):
    return v if math.isinf(v) or math.isnan(v) else float(math.floor(v))


def exp(v):
    try:
        return math.exp(v)
    except OverflowError:
        return math.inf


def log(v):
    if v == 0:
        return -math.inf
    return math.log(v) if v > 0 or math.isnan(v) else math.nan


FUNCS = {"sin": guard(math.sin), "cos": guard(math.cos), "tan": guard(math.tan), "exp": exp, "log": log,
         "sqrt": lambda v: math.sqrt(v) if v >= 0 or math.isnan(v) else math.nan, "abs": abs,
         "tanh": math.tanh, "floor": floor,
         "min": lambda a, b: a if a <= b else b, "max": lambda a, b: b if a <= b else a}


def py_tokens(s):
    out, i = [], 0
    while i < len(s):
        c = s[i]
        if c.isspace():
            i += 1
        elif c.isdigit() or (c == "." and i + 1 < len(s) and s[i + 1].isdigit()):
            j = i
            while j < len(s) and (s[j].isdigit() or s[j] == "."):
                j += 1
            if j < len(s) and s[j] in "eE":
                j += 1
                if j < len(s) and s[j] in "+-":
                    j += 1
                while j < len(s) and s[j].isdigit():
                    j += 1
            out.append(("num", float(s[i:j])))
            i = j
        elif c.isalpha() or c == "_":
            j = i
            while j < len(s) and (s[j].isalnum() or s[j] == "_"):
                j += 1
            out.append(("id", s[i:j]))
            i = j
        elif s[i:i + 2] in ("<=", ">=", "==", "!="):
            out.append(("op", s[i:i + 2]))
            i += 2
        else:
            out.append(("op", c))
            i += 1
    out.append(("end", None))
    return out


class IndexedCases(unittest.TestCase):
    def fixture(self, name):
        return json.loads((ROOT / "cases" / f"fixed-{name}.json").read_text())

    def test_reject_reference_time(self):
        code, err = run(self.fixture("euler-triangles"), "--time", "0")
        self.assertEqual(code, 1)
        self.assertIn("--time is only available for cases with an exact solution", err)

    def test_decoded_records_and_words(self):
        for model in ("scalar", "euler"):
            for name in ("triangles", "patch"):
                with self.subTest(model=model, name=name):
                    case = self.fixture(f"{model}-{name}")
                    case["mesh"]["boundaries"][0]["name"] = "inlet"
                    code, out = run(case)
                    self.assertEqual(code, 0, out)
                    mesh = case["mesh"]
                    self.assertEqual(out["mesh"], {"kind": "indexed-2d", "cells": len(mesh["cells"]), "name": name})
                    self.assertEqual(out["volumes"], [word(c["volume"]) for c in mesh["cells"]])
                    for field in ("faces", "boundaries"):
                        self.assertEqual(out[field], [
                            {k: v for k, v in face.items() if k != "area"} | {"area_words": list(map(word, face["area"]))}
                            | ({"name": face.get("name")} if field == "boundaries" else {})
                            for face in mesh[field]
                        ])
                    if model == "scalar":
                        initial = [[x] for x in case["initial_condition"]["values"]]
                        exterior = [[x] for x in case["boundary_condition"]["values"]]
                    else:
                        initial = [[2, 2, -2, 7]] * len(mesh["cells"])
                        if name == "triangles":
                            initial[1] = [4, 4, -4, 14]
                        exterior = [initial[b["owner"]] for b in mesh["boundaries"]]
                    self.assertEqual(out["initial_condition"]["state"], [list(map(word, row)) for row in initial])
                    self.assertEqual(out["boundary_condition"]["state"], [list(map(word, row)) for row in exterior])
                    self.assertEqual(out["time"]["dt_word"], word(.125))

                    for field, values in [
                        ("volumes", out["volumes"]), ("faces", out["faces"]), ("boundaries", out["boundaries"]),
                        ("initial_state", [word(x) for row in initial for x in row]),
                        ("exterior_state", [word(x) for row in exterior for x in row]),
                    ]:
                        digest = hashlib.sha256(json.dumps(values, separators=(",", ":")).encode()).hexdigest()
                        self.assertEqual(out[f"{field}_words_sha256"], digest)

    def test_schema_errors(self):
        variants = [
            ("scalar", ("mesh", "faces", 0, "owner"), 2),
            ("scalar", ("mesh", "faces", 0, "neighbour"), 0),
            ("scalar", ("mesh", "boundaries", 0, "owner"), 2),
            ("scalar", ("mesh", "cells", 0, "volume"), 0),
            ("scalar", ("mesh", "cells", 0, "vertices"), [[0, 0], [1, 0]]),
            ("scalar", ("mesh", "faces", 0, "area", 1), "inf"),
            ("scalar", ("initial_condition", "values"), [3]),
            ("scalar", ("boundary_condition", "values"), []),
            ("scalar", ("boundary_condition", "kind"), "copy-owner"),
            ("euler", ("boundary_condition", "kind"), "prescribed"),
            ("euler", ("model", "gamma"), 1),
            ("euler", ("initial_condition", "values", 0, "density"), -1),
            ("euler", ("initial_condition", "values", 0, "pressure"), 0),
            ("euler", ("initial_condition", "values", 0, "velocity"), [1e200, 0]),
            ("scalar", ("scheme", "reconstruction"), "muscl"),
            ("scalar", ("time", "policy"), "adaptive"),
            ("scalar", ("time", "integrator"), "ssprk2"),
            ("scalar", ("time", "dt"), 0),
            ("scalar", ("time", "steps"), -1),
            ("scalar", ("time", "cfl"), .2),
        ]
        for model, keys, value in variants:
            path = "$" + "".join(f"[{k}]" if isinstance(k, int) else f".{k}" for k in keys)
            if value == [1e200, 0]:
                path = "$.initial_condition.values[0]"
            with self.subTest(path=path, value=value):
                case = self.fixture(f"{model}-triangles")
                field = case
                for key in keys[:-1]:
                    field = field[key]
                field[keys[-1]] = value
                code, err = run(case)
                self.assertEqual(code, 1)
                self.assertIn(path + ":", err)
        periodic = json.loads((ROOT / "cases/advection2d-sine-cosine.json").read_text())
        periodic["time"]["dt"] = .125
        code, err = run(periodic)
        self.assertEqual(code, 1)
        self.assertIn("$.time.dt:", err)


class PyParser:
    """expr -> if | or; or -> and {or and}; ... ; power -> atom [^ unary]. Values: floats or bools."""

    def __init__(self, s, env):
        self.t, self.i, self.env = py_tokens(s), 0, env

    def peek(self):
        return self.t[self.i]

    def take(self):
        self.i += 1
        return self.t[self.i - 1]

    def is_(self, kind, value):
        return self.peek() == (kind, value)

    def expr(self):
        if self.is_("id", "if"):
            self.take()
            c = self.expr()
            assert self.take() == ("id", "then")
            a = self.expr()
            assert self.take() == ("id", "else")
            b = self.expr()
            return a if c else b
        return self.or_()

    def or_(self):
        a = self.and_()
        while self.is_("id", "or"):
            self.take()
            b = self.and_()
            a = a or b
        return a

    def and_(self):
        a = self.not_()
        while self.is_("id", "and"):
            self.take()
            b = self.not_()
            a = a and b
        return a

    def not_(self):
        if self.is_("id", "not"):
            self.take()
            return not self.not_()
        return self.cmp()

    def cmp(self):
        a = self.sum()
        ops = {"<": lambda p, q: p < q, "<=": lambda p, q: p <= q, ">": lambda p, q: p > q,
               ">=": lambda p, q: p >= q, "==": lambda p, q: p == q, "!=": lambda p, q: p != q}
        kind, value = self.peek()
        if kind == "op" and value in ops:
            self.take()
            return ops[value](a, self.sum())
        return a

    def sum(self):
        a = self.term()
        while self.peek() in (("op", "+"), ("op", "-")):
            op = self.take()[1]
            b = self.term()
            a = a + b if op == "+" else a - b
        return a

    def term(self):
        a = self.unary()
        while self.peek() in (("op", "*"), ("op", "/")):
            op = self.take()[1]
            b = self.unary()
            if op == "*":
                a = a * b
            elif b == 0:
                a = math.nan if a == 0 or math.isnan(a) else math.copysign(math.inf, a) * math.copysign(1, b)
            else:
                a = a / b
        return a

    def unary(self):
        if self.peek() in (("op", "-"), ("op", "+")):
            op = self.take()[1]
            v = self.unary()
            return -v if op == "-" else v
        return self.power()

    def power(self):
        a = self.atom()
        if self.is_("op", "^"):
            self.take()
            return c_pow(a, self.unary())
        return a

    def atom(self):
        kind, value = self.take()
        if kind == "num":
            return value
        if kind == "op" and value == "(":
            v = self.expr()
            assert self.take() == ("op", ")")
            return v
        assert kind == "id"
        if value in FUNCS:
            assert self.take() == ("op", "(")
            args = [self.expr()]
            while self.is_("op", ","):
                self.take()
                args.append(self.expr())
            assert self.take() == ("op", ")")
            return FUNCS[value](*args)
        if value == "pi":
            return PI
        return self.env[value]


def py_eval(s, **env):
    parser = PyParser(s, env)
    v = parser.expr()
    assert parser.peek() == ("end", None)
    return v


# ---------------------------------------------------------------------------------------------------------------------

class ParserTests(unittest.TestCase):
    def constant(self, expr, constants=()):
        code, out = run(burgers(constants=[*constants, {"name": "k", "value": expr}]))
        self.assertEqual(code, 0, out)
        return f64(out["constants"][-1]["value_word"])

    def rejects(self, u, fragment, **kwargs):
        code, err = run(burgers(u=u, **kwargs))
        self.assertEqual(code, 1, err)
        self.assertIn(fragment, err)
        return err

    def test_precedence_and_associativity(self):
        cases = {"1 + 2 * 3": 7, "(1 + 2) * 3": 9, "2^3^2": 512, "-2^2": -4, "(-2)^2": 4, "2^-1": 0.5,
                 "8 / 4 / 2": 1, "1 - 2 - 3": -4, "- - 3": 3, "+3": 3, "-2^2^0": -2, "2 * -3": -6,
                 "if 1 < 2 then 3 else 4": 3, "if not 1 < 2 then 3 else 4": 4,
                 "if 1 < 2 and 2 < 1 or 3 == 3 then 5 else 6": 5, "if 1 < 2 or 2 < 1 and 1 > 2 then 5 else 6": 5,
                 "if not (1 < 2 and 2 < 1) then 7 else 8": 7, "if 1 != 1 then 1 else 0": 0,
                 "if 1 <= 1 then if 2 >= 3 then 1 else 2 else 3": 2}
        for expr, expected in cases.items():
            with self.subTest(expr=expr):
                self.assertEqual(self.constant(expr), expected)

    def test_every_function_and_pi(self):
        for name in ["sin", "cos", "tan", "exp", "log", "sqrt", "abs", "tanh", "floor"]:
            with self.subTest(name=name):
                expr = f"{name}(0.7)"
                self.assertLessEqual(ulps(self.constant(expr), py_eval(expr)), ULP_BOUND)
        self.assertEqual(self.constant("min(2, 3)"), 2)
        self.assertEqual(self.constant("max(2, 3)"), 3)
        self.assertEqual(self.constant("floor(-1.5)"), -2)
        self.assertEqual(self.constant("abs(-1.5)"), 1.5)
        self.assertEqual(self.constant("pi"), PI)
        self.assertEqual(word(self.constant("pi")), "4614256656552045848")

    def test_constants_order(self):
        constants = [{"name": "a", "value": "2"}, {"name": "b_2", "value": "a * 3"}]
        self.assertEqual(self.constant("a + b_2", constants), 8)
        self.rejects("x", "$.constants[0].value: offset 0: unknown name 'b'",
                     constants=[{"name": "a", "value": "b"}, {"name": "b", "value": "1"}])
        self.rejects("x", "$.constants[1].name: duplicate constant 'a'",
                     constants=[{"name": "a", "value": "1"}, {"name": "a", "value": "2"}])
        self.rejects("x", "$.constants[0].value: offset 0: x is not available in constants",
                     constants=[{"name": "a", "value": "x"}])
        self.rejects("x", "$.constants[0].value: value is not finite", constants=[{"name": "a", "value": "1/0"}])
        for name in ["pi", "sin", "x", "xi", "t", "y", "if", "not"]:
            self.rejects("x", "is a reserved word", constants=[{"name": name, "value": "1"}])
        self.rejects("x", "is not an identifier", constants=[{"name": "2a", "value": "1"}])

    def test_type_errors(self):
        self.rejects("1 < 2", "offset 0: the expression must be a number, found a boolean")
        self.rejects("1 + (1 < 2)", "offset 2: '+' needs a number, found a boolean")
        self.rejects("if 1 then 2 else 3", "offset 0: the condition of 'if' needs a boolean, found a number")
        self.rejects("if 1 < 2 then 1 < 2 else 3", "offset 9: the 'then' branch needs a number, found a boolean")
        self.rejects("not 1", "offset 0: 'not' needs a boolean, found a number")
        self.rejects("if 1 and 2 < 3 then 1 else 2", "offset 5: 'and' needs a boolean, found a number")
        self.rejects("sin(1 < 2)", "offset 4: argument of 'sin' needs a number, found a boolean")
        self.rejects("if 1 < 2 < 3 then 1 else 2", "offset 9: comparisons are non-associative")

    def test_names_and_arity(self):
        self.rejects("x + foo", "offset 4: unknown name 'foo'")
        self.rejects("x + y", "offset 4: y is reserved for 2D cases and is not available in 1D")
        self.rejects("x + t", "offset 4: t is only available in exact_solution expressions")
        self.rejects("xi", "offset 0: xi is only available in a grading map expression")
        self.rejects("sin(1, 2)", "offset 0: function 'sin' takes 1 argument, found 2")
        self.rejects("min(1)", "offset 0: function 'min' takes 2 arguments, found 1")
        self.rejects("sin + 1", "offset 4: expected '(' after function 'sin'")
        self.rejects("x(1)", "offset 0: 'x' is not a function")
        self.rejects("then", "offset 0: expected an expression, found keyword 'then'")
        self.rejects("(x + 1", "offset 6: expected ')', found end of expression")
        self.rejects("x x", "offset 2: expected an operator or end of expression, found 'x'")
        self.rejects("x = 1", "offset 2: expected '=='")
        self.rejects("x ! 1", "offset 3: expected '=' after '!'")
        self.rejects("x # 1", "offset 2: unexpected character '#'")
        self.rejects("", "offset 0: expected an expression, found end of expression")

    def test_malformed_numbers(self):
        self.rejects("1.", "offset 2: malformed number: expected a digit after '.'")
        self.rejects("1e", "offset 2: malformed number: expected exponent digits")
        self.rejects("1e+", "offset 3: malformed number: expected exponent digits")
        self.rejects("1.2.3", "offset 3: malformed number: unexpected '.' after the number")
        self.rejects("2pi", "offset 1: malformed number: unexpected 'p' after the number")
        self.rejects("1e5x", "offset 3: malformed number")

    def test_literal_rounding(self):
        literals = ["1", "0.5", ".5", "2e-3", "1.5E+2", "0.1", "0.3", "1e23", "8.98846567431158e307",
                    "9007199254740993", "9007199254740995", "2.2250738585072011e-308", "2.2250738585072014e-308",
                    "4.9e-324", "2.4703282292062328e-324", "2.4703282292062327e-324", "1e-400",
                    "1.7976931348623157e308", "0.000000000000000000000000000000000000000001234567890123456789",
                    "123456789012345678901234567890", "7.038531e-26", "1.00000000000000011102230246251565404",
                    "1.00000000000000011102230246251565405", "5e-324", "3e-324"]
        for lit in literals:
            with self.subTest(literal=lit):
                self.assertEqual(word(self.constant(lit)), word(float(lit)))
        self.rejects("x", "value is not finite", constants=[{"name": "a", "value": "1.7976931348623159e308"}])

    def test_independent_evaluator(self):
        exprs = ["x", "-x^2 + 3*x - 1", "sin(2*pi*x) + 0.5", "cos(3*x) * exp(-x) / (1 + x^2)",
                 "tanh(10*(x - 0.5))", "log(1 + x) - sqrt(x)", "abs(x - 0.5)^1.5", "floor(4*x) / 4",
                 "x - 2*0.3 - floor(x - 2*0.3)", "min(x, 1 - x) * max(x, 0.25)", "tan(x) ^ 2 ^ 0.5",
                 "if x < 0.3 then 1 else if x <= 0.6 then 2 else 3", "if not (x > 0.5) or x == 0.5 then x else -x",
                 "2^x + x^3 - x^-1", "exp(sin(x)) / 3 - 1e-3 * x"]
        cells = 37
        dx = 1 / cells
        for expr in exprs:
            with self.subTest(expr=expr):
                code, out = run(burgers(u=expr, cells=cells))
                self.assertEqual(code, 0, out)
                for i, (v,) in enumerate(state(out)):
                    expected = py_eval(expr, x=(i + 0.5) * dx)
                    d = ulps(v, expected)
                    MAX_ULP_SEEN[0] = max(MAX_ULP_SEEN[0], d)
                    self.assertLessEqual(d, ULP_BOUND, (i, v, expected))

    def test_nonfinite_values_rejected(self):
        err = self.rejects("1 / (x - 0.375)", "$.initial_condition.u: non-finite value at cell 1, the cell center")
        self.assertIn("x = 0.375", err)
        self.rejects("(x - 1)^0.5", "non-finite value at cell 0")
        self.rejects("log(x - 0.5)", "non-finite value at cell 0")


class SchemaTests(unittest.TestCase):
    def rejects(self, case, fragment):
        code, err = run(case)
        self.assertEqual(code, 1, err)
        self.assertIn(fragment, err)

    def mutated(self, base, path, value, delete=False):
        case = json.loads(json.dumps(base))
        node = case
        for key in path[:-1]:
            node = node[key]
        if delete:
            del node[path[-1]]
        else:
            node[path[-1]] = value
        return case

    def test_examples_resolve(self):
        for path in sorted((ROOT / "cases").glob("*.json")):
            with self.subTest(case=path.name):
                text = path.read_text()
                indexed = json.loads(text)["mesh"].get("kind") == "indexed-2d"
                args = () if indexed else ("--cells", "16", "--time", "0.01")
                code, out = run(text, *args)
                self.assertEqual(code, 0, out)
        code, out = run((ROOT / "cases/burgers-square-wave.json").read_text())
        self.assertEqual(out["scheme"]["limiter"], "none")
        code, out = run((ROOT / "cases/euler-density-wave.json").read_text(), "--time", "0.125")
        self.assertEqual(code, 0, out)
        self.assertEqual(len(out["exact_solution"]["state"]), out["mesh"]["cells"])
        code, err = run((ROOT / "cases/euler-density-wave.json").read_text())
        self.assertEqual((code, "$.exact_solution: the case has an exact solution, so a time is required" in err),
                         (1, True))

    def test_sha256_of_raw_bytes(self):
        text = json.dumps(burgers(), indent=3) + "\n\n"
        import hashlib
        code, out = run(text)
        self.assertEqual(out["sha256"], hashlib.sha256(text.encode()).hexdigest())

    def test_sha256_vectors(self):
        import hashlib
        messages = [b"", b"abc", b"a" * 55, b"a" * 56, b"a" * 63, b"a" * 64, b"a" * 65, b"a" * 119, b"a" * 120,
                    b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", bytes(range(256)) * 9]
        known = {b"": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
                 b"abc": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"}
        for message in messages:
            with self.subTest(size=len(message)):
                with tempfile.NamedTemporaryFile("wb", delete=False) as handle:
                    handle.write(message)
                try:
                    result = subprocess.run([CASECHECK, "--sha256", handle.name], capture_output=True, text=True)
                finally:
                    os.unlink(handle.name)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), hashlib.sha256(message).hexdigest())
                if message in known:
                    self.assertEqual(result.stdout.strip(), known[message])

    def test_resource_limits(self):
        self.assertIn("$.mesh.cells: must be at most 10000000", run(burgers(cells=10 ** 9))[1])
        self.assertIn("$.mesh.cells: must be an integer >= 1", run(json.dumps(burgers()).replace(
            '"cells": 4', '"cells": 1e-99999'))[1])
        self.assertIn("--cells must be at most 10000000", run(burgers(), "--cells", "1000000000")[1])
        self.assertIn("$.initial_condition.sampling: cells × points per cell = 160000000 exceeds 100000000", run(burgers(
            cells=10 ** 7, sampling={"kind": "composite", "subcells": 2, "points": 8}))[1])
        self.assertIn("$.initial_condition.sampling.subcells: must be at most 100000000", run(burgers(
            sampling={"kind": "composite", "subcells": 10 ** 9, "points": 1}))[1])

    def test_unknown_keys_at_every_level(self):
        base = euler(exact_solution={"sampling": {"kind": "center"}, "density": "1", "velocity": "0",
                                     "pressure": "1"},
                     output={"snapshot_every": 2}, constants=[{"name": "a", "value": "1"}])
        self.assertEqual(run(base, "--time", "0")[0], 0)
        for path in [[], ["model"], ["mesh"], ["mesh", "grading"], ["initial_condition"],
                     ["initial_condition", "sampling"], ["exact_solution"], ["exact_solution", "sampling"],
                     ["scheme"], ["time"], ["output"], ["constants", 0]]:
            with self.subTest(path=path):
                case = self.mutated(base, [*path, "bogus"], 1)
                where = "$" + "".join(f"[{k}]" if isinstance(k, int) else f".{k}" for k in path)
                self.rejects(case, f"{where}.bogus: unknown key")
        self.rejects({**base, "domain": [0, 1]}, "$.domain: unknown key")

    def test_missing_keys_and_types(self):
        base = burgers()
        for path in [["schema_version"], ["model"], ["model", "name"], ["mesh"], ["mesh", "cells"],
                     ["mesh", "grading"], ["mesh", "grading", "kind"], ["initial_condition"],
                     ["initial_condition", "sampling"], ["initial_condition", "u"], ["scheme"],
                     ["scheme", "reconstruction"], ["time"], ["time", "integrator"], ["time", "cfl"]]:
            with self.subTest(path=path):
                self.rejects(self.mutated(base, path, None, delete=True),
                             "$." + ".".join(path) + ": missing required key")
        self.rejects(self.mutated(base, ["mesh", "cells"], "200"), "$.mesh.cells: expected an integer, found a string")
        self.rejects(self.mutated(base, ["mesh", "cells"], 2.5), "$.mesh.cells: must be an integer >= 1")
        self.rejects(self.mutated(base, ["mesh", "cells"], 0), "$.mesh.cells: must be an integer >= 1")
        self.rejects(self.mutated(base, ["initial_condition", "u"], 1), "$.initial_condition.u: expected a string")
        self.rejects(self.mutated(base, ["time", "cfl"], "0.4"), "$.time.cfl: expected a number, found a string")
        self.rejects(self.mutated(base, ["time", "cfl"], 0), "$.time.cfl: must be greater than zero")
        self.rejects(json.dumps(self.mutated(base, ["time", "cfl"], 12345)).replace("12345", "1e999"),
                     "$.time.cfl: number is out of the binary64 range")
        self.rejects(self.mutated(base, ["schema_version"], 3), "$.schema_version: unsupported schema version 3")
        self.rejects(self.mutated(base, ["mesh"], []), "$.mesh: expected an object, found an array")
        self.rejects(self.mutated(base, ["description"], 3), "$.description: expected a string")
        self.rejects(self.mutated(base, ["constants"], {}), "$.constants: expected an array")
        self.rejects("{not json", "$: invalid JSON")

    def test_model_and_fields(self):
        self.rejects(euler(gamma=1), "$.model.gamma: must be greater than one")
        self.rejects({**euler(), "model": {"name": "euler"}}, "$.model.gamma: missing required key")
        self.rejects({**burgers(), "model": {"name": "burgers", "gamma": 1.4}}, "$.model.gamma: gamma is only used")
        self.rejects({**burgers(), "model": {"name": "navier"}}, "$.model.name: must be one of burgers, euler")
        case = burgers()
        case["initial_condition"]["density"] = "1"
        self.rejects(case, "$.initial_condition.density: not a field of the burgers model")
        case = euler()
        case["initial_condition"]["u"] = "1"
        self.rejects(case, "$.initial_condition.u: not a field of the euler model")

    def test_scheme_and_time(self):
        base = burgers()
        code, out = run(self.mutated(base, ["scheme"], {"reconstruction": "muscl"}))
        self.assertEqual((code, out["scheme"]["limiter"]), (0, "none"))
        self.rejects(self.mutated(base, ["scheme"], {"reconstruction": "muscl", "limiter": "vanLeer"}),
                     "$.scheme.limiter: must be one of none, minmod, mc, superbee, vanleer, vanalbada, barth-jespersen")
        self.rejects(self.mutated(base, ["scheme"], {"reconstruction": "first-order", "limiter": "minmod"}),
                     "$.scheme.limiter: limiter is only used with muscl")
        self.rejects(self.mutated(base, ["scheme"], {"reconstruction": "muscl", "limiter": "mc",
                                                     "weno_epsilon": 1e-6}), "$.scheme.weno_epsilon: weno_epsilon")
        self.rejects(self.mutated(base, ["scheme"], {"reconstruction": "weno-js5", "weno_epsilon": -1}),
                     "$.scheme.weno_epsilon: must be greater than zero")
        for limiter in ["none", "minmod", "mc", "superbee", "vanleer", "vanalbada", "barth-jespersen"]:
            code, out = run(self.mutated(base, ["scheme"], {"reconstruction": "muscl", "limiter": limiter}))
            self.assertEqual(out["scheme"]["limiter"], limiter)
        code, out = run(self.mutated(base, ["scheme"], {"reconstruction": "weno-js5"}))
        self.assertEqual(out["scheme"]["weno_epsilon_word"], word(1e-6))
        self.assertEqual(out["time"]["policy"], "fixed")
        self.assertEqual(out["time"]["cfl_word"], word(0.4))
        self.assertEqual(out["time"]["cfl_max_word"], word(1.0))
        code, out = run(self.mutated(base, ["time", "cfl_max"], .4000000000000001))
        self.assertEqual((code, out["time"]["cfl_max_word"]), (0, word(.4000000000000001)))
        for value in (0, -1):
            self.rejects(self.mutated(base, ["time", "cfl_max"], value), "$.time.cfl_max: must be greater than zero")
        self.rejects(self.mutated(base, ["time", "cfl_max"], .2),
                     "$.time.cfl_max: must be greater than or equal to $.time.cfl")
        self.rejects(json.dumps(self.mutated(base, ["time", "cfl_max"], 12345)).replace("12345", "1e999"),
                     "$.time.cfl_max: number is out of the binary64 range")
        for integrator in ["fe", "ssprk2", "ssprk3"]:
            self.assertEqual(run(self.mutated(base, ["time", "integrator"], integrator))[0], 0)
        self.rejects(self.mutated(base, ["time", "integrator"], "rk4"), "$.time.integrator: must be one of")
        self.rejects(self.mutated(base, ["time", "policy"], "cfl"), "$.time.policy: must be one of fixed, adaptive")
        time = {"integrator": "fe", "cfl": 0.4}
        self.rejects(self.mutated(base, ["time"], {**time, "policy": "adaptive", "steps": 10}),
                     "$.time.steps: steps is only allowed with the fixed policy")
        self.rejects(self.mutated(base, ["time"], {**time, "steps": 10, "final_time": 1}),
                     "$.time: give exactly one of final_time and steps, not both")
        self.rejects(self.mutated(base, ["time"], time), "$.time: give exactly one of final_time and steps")
        code, out = run(self.mutated(base, ["time"], {**time, "steps": 0}))
        self.assertEqual((code, out["time"]["steps"]), (0, 0))
        self.rejects(self.mutated(base, ["time"], {**time, "policy": "adaptive", "steps": 0}),
                     "$.time.steps: steps is only allowed with the fixed policy")
        for value in (-1, 1.5):
            self.rejects(self.mutated(base, ["time"], {**time, "steps": value}), "$.time.steps: must be an integer >= 0")
        code, out = run(self.mutated(base, ["time"], {**time, "steps": 10}))
        self.assertEqual(out["time"]["steps"], 10)
        self.rejects(self.mutated(base, ["output"], {"snapshot_every": 0}),
                     "$.output.snapshot_every: must be an integer >= 1")

    def test_sampling_required(self):
        base = burgers()
        self.rejects(self.mutated(base, ["initial_condition", "sampling"], None, delete=True),
                     "$.initial_condition.sampling: missing required key")
        self.rejects(self.mutated(base, ["initial_condition", "sampling"], {"kind": "gauss"}),
                     "$.initial_condition.sampling.points: missing required key")
        self.rejects(self.mutated(base, ["initial_condition", "sampling"], {"kind": "gauss", "points": 9}),
                     "$.initial_condition.sampling.points: must be an integer from 1 to 8")
        self.rejects(self.mutated(base, ["initial_condition", "sampling"],
                                  {"kind": "composite", "subcells": 0, "points": 2}),
                     "$.initial_condition.sampling.subcells: must be an integer >= 1")
        case = burgers(exact_solution={"u": "x - t"})
        self.rejects(case, "$.exact_solution.sampling: missing required key")

    def test_command_line(self):
        code, out = run(burgers(cells=4), "--cells", "6")
        self.assertEqual((code, out["mesh"]["cells"], len(out["widths"])), (0, 6, 6))
        self.assertEqual(run(burgers(), "--cells", "0")[0], 1)
        self.assertEqual(run(burgers(), "--time", "-1")[0], 1)
        result = subprocess.run([CASECHECK], capture_output=True, text=True)
        self.assertEqual(result.returncode, 1)
        result = subprocess.run([CASECHECK, "/nonexistent/case.json"], capture_output=True, text=True)
        self.assertEqual(result.returncode, 1)


class PlanarSchemaTests(unittest.TestCase):
    def setUp(self):
        self.case = json.loads((ROOT / "cases/advection2d-sine-cosine-sheared.json").read_text())
        self.case["mesh"]["cells"] = 3

    def test_planar_burgers_model(self):
        case = json.loads((ROOT / "cases/burgers2d-sine-sheared-bj.json").read_text())
        code, result = run(case, "--cells", "3")
        self.assertEqual(code, 0)
        self.assertEqual(result["model"], {"name": "burgers"})
        self.assertEqual(result["initial_condition"]["components"], ["u"])
        self.assertEqual(len(result["initial_condition"]["state"]), 9)
        self.assertIsNone(result["exact_solution"])

    def test_planar_euler_model(self):
        case = json.loads((ROOT / "cases/euler2d-density-wave.json").read_text())
        code, result = run(case, "--cells", "3", "--time", "0.12")
        self.assertEqual(code, 0, result)
        self.assertEqual(result["model"], {"name": "euler", "gamma_word": word(1.4)})
        components = ["density", "x_momentum_density", "y_momentum_density", "total_energy_density"]
        for condition, expected_hash in (
            (result["initial_condition"], result["initial_state_words_sha256"]),
            (result["exact_solution"], result["exact_solution"]["state_words_sha256"]),
        ):
            self.assertEqual(condition["components"], components)
            rows = condition["state"]
            self.assertEqual(len(rows), 9)
            self.assertTrue(all(len(row) == len(components) for row in rows))
            words = [row[k] for k in range(len(components)) for row in rows]
            self.assertEqual(hashlib.sha256(json.dumps(words, separators=(",", ":")).encode()).hexdigest(),
                             expected_hash)
        self.assertNotEqual(result["initial_condition"]["state"], result["exact_solution"]["state"])

    def test_planar_euler_composite_averaging(self):
        case = json.loads((ROOT / "cases/euler2d-density-wave.json").read_text())
        del case["exact_solution"]
        case["initial_condition"] = {
            "sampling": {"kind": "composite", "subcells": 32, "points": 4},
            "density": "1", "velocity": ["0.4", "0.2"], "pressure": "1",
        }
        code, result = run(case, "--cells", "2")
        self.assertEqual(code, 0, result)
        self.assertEqual(len(result["initial_condition"]["state"]), 4)
        for row in result["initial_condition"]["state"]:
            for value, expected in zip(map(f64, row), (1, .4, .2, 2.6), strict=True):
                self.assertAlmostEqual(value, expected, delta=5e-12)

    def test_planar_rejections(self):
        variants = [
            ("mesh", "grading", {"kind": "uniform"}, "$.mesh.grading"),
            ("mesh", "cells", 1, "$.mesh.cells"),
            ("mesh", "cells", 4000, "squared cell count"),
            ("mesh", "shear", "nan", "$.mesh.shear"),
            ("mesh", "shear", 1e200, "invalid periodic geometry"),
            ("model", "velocity", None, "$.model.velocity"),
            ("model", "velocity", [1], "$.model.velocity"),
            ("model", "name", "navier", "advection, burgers, euler"),
            ("model", "name", "euler", "$.model.velocity"),
            ("model", "name", "burgers", "$.model.velocity"),
            ("scheme", "reconstruction", "weno-js5", "WENO is available for Burgers and Euler"),
            ("scheme", "limiter", "barth-jespersen", "limiter is only used with muscl"),
            ("initial_condition", "u", "xi", "physical x and y"),
            ("initial_condition", "u", "t", "only available in exact_solution"),
            ("exact_solution", "u", "eta", "unknown name 'eta'"),
            ("initial_condition", "sampling", {"kind": "composite", "subcells": 10000, "points": 8},
             "cells × points per cell"),
        ]
        for section, key, value, message in variants:
            with self.subTest(section=section, key=key, value=value):
                case = self.case | {section: self.case[section] | {key: value}}
                if key == "velocity" and value is None:
                    del case[section][key]
                code, err = run(case, "--time", "0")
                self.assertEqual(code, 1)
                self.assertIn(message, err)
        for limiter in ("minmod", "mc", "superbee", "vanleer", "vanalbada"):
            case = self.case | {"scheme": {"reconstruction": "muscl", "limiter": limiter}}
            code, err = run(case, "--time", "0")
            self.assertEqual(code, 1)
            self.assertIn("$.scheme.limiter: directional limiters are available for Burgers and Euler", err)
        case = self.case | {"scheme": {"reconstruction": "muscl", "limiter": "bj"}}
        code, err = run(case, "--time", "0")
        self.assertEqual(code, 1)
        self.assertIn("$.scheme.limiter: must be one of", err)
        case = burgers(grading={"kind": "widths", "values": [.2, .2, .2, .4]}) | {
            "scheme": {"reconstruction": "muscl", "limiter": "barth-jespersen"}}
        code, err = run(case)
        self.assertEqual(code, 1)
        self.assertIn("$.scheme.limiter: Barth–Jespersen requires uniform 1D grading", err)
        case = burgers() | {"model": {"name": "advection", "velocity": 1},
                            "scheme": {"reconstruction": "muscl", "limiter": "barth-jespersen"}}
        code, err = run(case)
        self.assertEqual(code, 1)
        self.assertIn("$.scheme.limiter: Barth–Jespersen is available for Burgers and Euler", err)
        case = json.loads((ROOT / "cases/burgers2d-sine-sheared-bj.json").read_text())
        case["scheme"]["limiter"] = "minmod"
        code, err = run(case)
        self.assertEqual(code, 1)
        self.assertIn("$.mesh.shear: directional limiters require a Cartesian mesh", err)
        case["scheme"] = {"reconstruction": "weno-js5", "weno_epsilon": 1e-5}
        code, err = run(case)
        self.assertEqual(code, 1)
        self.assertIn("$.mesh.shear: WENO requires a Cartesian mesh", err)
        case["mesh"]["shear"] = 0
        code, result = run(case)
        self.assertEqual(code, 0, result)
        self.assertEqual(result["scheme"], {"reconstruction": "weno-js5", "weno_epsilon_word": word(1e-5)})
        code, err = run(burgers() | {"mesh": self.case["mesh"]})
        self.assertEqual(code, 1)
        self.assertIn("$.mesh.kind", err)

    def test_geometry_and_tensor_sampling(self):
        q = 1 / 3
        shear = self.case["mesh"]["shear"]
        def point(i, j):
            return i * q + shear * (j * q), j * q

        for sampling in ({"kind": "center"}, {"kind": "gauss", "points": 3},
                         {"kind": "composite", "subcells": 3, "points": 2}):
            with self.subTest(sampling=sampling):
                field = "y^2 + (x-0.5*y)^2"
                case = self.case | {"initial_condition": {"sampling": sampling, "u": field},
                                    "exact_solution": {"sampling": sampling, "u": field + " + t"}}
                code, out = run(case, "--time", "1/8")
                self.assertEqual(code, 0, out)
                self.assertEqual((out["mesh"]["cells"], out["mesh"]["total_cells"]), (3, 9))
                for i, center in enumerate(out["centers"]):
                    row, col = divmod(i, 3)
                    self.assertEqual(center, list(map(word, point(col + 0.5, row + 0.5))))
                    self.assertEqual(out["vertices"][i], [list(map(word, point(x, y))) for x, y in (
                        (col, row), (col + 1, row), (col + 1, row + 1), (col, row + 1))])
                    mean = ((col + .5)*q)**2 + ((row + .5)*q)**2
                    if sampling["kind"] != "center":
                        mean += q*q/6
                    self.assertAlmostEqual(f64(out["initial_condition"]["state"][i][0]), mean, delta=2e-15)
                    self.assertAlmostEqual(f64(out["exact_solution"]["state"][i][0]), mean + .125, delta=2e-15)


class MeshTests(unittest.TestCase):
    def mesh(self, grading, cells):
        code, out = run(burgers(cells=cells, grading=grading))
        self.assertEqual(code, 0, out)
        return [f64(w) for w in out["widths"]], [f64(c) for c in out["centers"]], f64(out["mesh"]["seam_ratio_word"])

    def test_uniform_matches_legacy_bitwise(self):
        for n in [1, 3, 7, 10, 64, 200, 1000, 4097]:
            with self.subTest(n=n):
                code, out = run(burgers(cells=n))
                dx = 1 / n
                self.assertEqual(out["widths"], [word(dx)] * n)
                self.assertEqual(out["centers"], [word((i + 0.5) * dx) for i in range(n)])

    def test_legacy_burgers_initial_state_distance(self):
        """Measure the distance between the case expression `0.5 + sin(2*pi*x)`, `x = (i + 0.5) * dx`, and the legacy
        fv1d state `0.5 + sin(tau * (i + 0.5) * dx)`, `tau = 4 * acos(0)`. The two round the sine argument in a
        different order. At N = 200 the measured maximum is 224 ulp (8.33e-16 absolute) in 48 of 200 cells; the large
        ulp counts are in cells where the state is small. PR-B's regression tolerance relies on these bounds."""
        n = 200
        dx = 1 / n
        code, out = run(burgers(u="0.5 + sin(2*pi*x)", cells=n))
        self.assertEqual(code, 0, out)
        case = [v for (v,) in state(out)]
        self.assertEqual(case, [0.5 + math.sin(2 * PI * ((i + 0.5) * dx)) for i in range(n)])
        legacy = [0.5 + math.sin(4 * math.acos(0) * (i + 0.5) * dx) for i in range(n)]
        distance = [ulps(a, b) for a, b in zip(case, legacy)]
        absolute = max(abs(a - b) for a, b in zip(case, legacy))
        print(f"\nlegacy Burgers state at N = {n}: max {max(distance)} ulp, max {absolute:.3e} absolute, "
              f"{sum(d > 0 for d in distance)} cells differ")
        self.assertLessEqual(max(distance), 256)
        self.assertLessEqual(absolute, 1e-15)

    def test_geometric(self):
        for n, r in [(8, 1.05), (50, 0.97), (200, 1.01), (3, 4.0)]:
            with self.subTest(n=n, r=r):
                widths, centers, seam = self.mesh({"kind": "geometric", "ratio": r}, n)
                self.assertLessEqual(abs(sum(widths) - 1), 1e-12)
                self.assertTrue(all(w > 0 for w in widths))
                self.assertTrue(all(a < b for a, b in zip(centers, centers[1:])))
                for i in range(1, n - 1):
                    self.assertAlmostEqual(widths[i] / widths[i - 1], r, delta=1e-9 * r)
                self.assertEqual(seam, widths[-1] / widths[0])
                sums, p = [0.0], 1.0
                for _ in range(n):
                    sums.append(sums[-1] + p)
                    p *= r
                nodes = [s / sums[-1] for s in sums]
                nodes[-1] = 1.0
                self.assertEqual(widths, [b - a for a, b in zip(nodes, nodes[1:])])
        widths, _, _ = self.mesh({"kind": "geometric", "ratio": 1}, 9)
        self.assertEqual(widths, [1 / 9] * 9)
        code, err = run(burgers(cells=2000, grading={"kind": "geometric", "ratio": 2}))
        self.assertEqual(code, 1)
        self.assertIn("$.mesh.grading.ratio: the geometric series overflows", err)

    def test_map(self):
        n = 40
        widths, centers, _ = self.mesh({"kind": "map", "expression": "xi + 0.1*sin(2*pi*xi)/(2*pi)"}, n)
        self.assertLessEqual(abs(sum(widths) - 1), 1e-12)
        self.assertTrue(all(w > 0 for w in widths))
        self.assertTrue(all(a < b for a, b in zip(centers, centers[1:])))
        code, out = run(burgers(cells=n, grading={"kind": "map", "expression": "xi^2"},
                                constants=[{"name": "s", "value": "2"}]))
        self.assertEqual(code, 0, out)
        self.assertEqual(out["widths"][0], word((1 / n) ** 2 - 0.0))
        bad = [("xi^2 - 0.25*sin(4*pi*xi)", "nodes must be strictly increasing"),
               ("xi + 1e-9", "g(0) must be 0 within 1e-12"), ("0.5*xi", "g(1) must be 1 within 1e-12"),
               ("x", "x is not available in a grading map; use xi"), ("xi / (xi - 0.5)", "non-finite value")]
        for expr, fragment in bad:
            with self.subTest(expr=expr):
                code, err = run(burgers(cells=n, grading={"kind": "map", "expression": expr}))
                self.assertEqual(code, 1)
                self.assertIn("$.mesh.grading.expression: ", err)
                self.assertIn(fragment, err)

    def test_widths_matches_legacy(self):
        cases = [[0.25, 0.25, 0.5], [0.1] * 10, [0.5, 0.5, 0.0], [0.5, 0.6, -0.1], [0.3, 0.3, 0.3],
                 [0.2, 0.3, 0.5, 0.0000000000001], [0.2, 0.3]]
        for ws in cases:
            with self.subTest(widths=ws):
                code, out = run(burgers(cells=3 if len(ws) != 10 else 10,
                                        grading={"kind": "widths", "values": ws}))
                legacy_ok = (len(ws) == (10 if len(ws) == 10 else 3) and all(math.isfinite(w) and w > 0 for w in ws)
                             and abs(math.fsum(ws) - 1) <= 1e-12)
                self.assertEqual(code == 0, legacy_ok, out)
                if code == 0:
                    left, expected = 0.0, []
                    for w in ws:
                        expected.append(word(left + w / 2))
                        left += w
                    self.assertEqual(out["centers"], expected)
                    self.assertEqual(out["widths"], [word(w) for w in ws])


def gauss_decimal(n):
    """Gauss-Legendre nodes and weights on [-1, 1] by Newton iteration in 60-digit decimal arithmetic."""
    getcontext().prec = 60

    def legendre(x):
        p0, p1 = Decimal(1), x
        for k in range(2, n + 1):
            p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
        return p1, n * (x * p1 - p0) / (x * x - 1)

    if n == 1:
        return [(Decimal(0), Decimal(2))]
    out = []
    for i in range(1, n + 1):
        x = Decimal(math.cos(math.pi * (i - 0.25) / (n + 0.5)))
        for _ in range(100):
            p, dp = legendre(x)
            x -= p / dp
            if abs(p / dp) < Decimal(10) ** -55:
                break
        p, dp = legendre(x)
        out.append((x, 2 / ((1 - x * x) * dp * dp)))
    return sorted(out)


class SamplingTests(unittest.TestCase):
    def test_gauss_table(self):
        import re
        source = (ROOT / "CaseFile/Sample.lean").read_text()
        rows = re.findall(r"#\[(⟨.*?⟩)\]", source.split("def gaussTable")[1].split("private def dec")[0])
        self.assertEqual(len(rows), 8)
        for n, row in enumerate(rows, start=1):
            pairs = re.findall(r"⟨\((-?\d+), (-?\d+)\), \((-?\d+), (-?\d+)\)⟩", row)
            computed = gauss_decimal(n)
            self.assertEqual(len(pairs), n)
            for (xm, xe, wm, we), (x, w) in zip(pairs, computed):
                for (m, e), exact in [((xm, xe), x), ((wm, we), w)]:
                    value = Decimal(int(m)).scaleb(int(e))
                    self.assertLessEqual(abs(value - exact), Decimal(10) ** -17 * max(1, abs(exact)) / 2 + Decimal(10) ** -30,
                                         (n, m, e, exact))
                    if value != exact:
                        self.assertEqual(len(m.lstrip("-")), 17)
            self.assertEqual(sum(Decimal(int(wm)).scaleb(int(we)) for _, _, wm, we in pairs).quantize(Decimal("1e-15")),
                             Decimal(2))

    def test_polynomial_exactness(self):
        n_cells = 5
        for points in range(1, 9):
            for degree in range(0, 2 * points):
                with self.subTest(points=points, degree=degree):
                    code, out = run(burgers(u=f"(3*x - 1)^{degree}" if degree else "1", cells=n_cells,
                                            sampling={"kind": "gauss", "points": points}))
                    self.assertEqual(code, 0, out)
                    self.assertEqual(out["initial_condition"]["sampling"]["values"], "quadrature-averages")
                    for i, (v,) in enumerate(state(out)):
                        a, b = Fraction(i, n_cells), Fraction(i + 1, n_cells)
                        exact = (((3 * b - 1) ** (degree + 1) - (3 * a - 1) ** (degree + 1)) /
                                 (3 * (degree + 1) * (b - a)))
                        self.assertLessEqual(abs(v - float(exact)), 1e-13 * max(1, abs(float(exact))), (i, v))

    def test_composite_step_converges(self):
        errors = []
        for m in [1, 3, 9, 27, 81]:
            code, out = run(burgers(u="if x < 0.3 then 1 else 0", cells=4,
                                    sampling={"kind": "composite", "subcells": m, "points": 2}))
            self.assertEqual(code, 0, out)
            values = [v for (v,) in state(out)]
            self.assertEqual(values[0], 1)
            self.assertEqual(values[2:], [0, 0])
            errors.append(abs(values[1] - 0.2))
        self.assertTrue(all(b < a for a, b in zip(errors, errors[1:])) or errors[-1] < 1e-12, errors)
        self.assertLess(errors[-1], 0.25 / 81 + 1e-15)
        code, out = run(burgers(u="(x - 0.2)^3", cells=3, sampling={"kind": "composite", "subcells": 4, "points": 2}))
        for i, (v,) in enumerate(state(out)):
            a, b = Fraction(i, 3), Fraction(i + 1, 3)
            exact = ((b - Fraction(1, 5)) ** 4 - (a - Fraction(1, 5)) ** 4) / (4 * (b - a))
            self.assertAlmostEqual(v, float(exact), delta=1e-15)

    def test_center_and_one_point_gauss(self):
        code, a = run(burgers(u="sin(2*pi*x)", cells=9))
        code, b = run(burgers(u="sin(2*pi*x)", cells=9, sampling={"kind": "gauss", "points": 1}))
        self.assertEqual(a["initial_condition"]["state"], b["initial_condition"]["state"])
        self.assertEqual(a["initial_condition"]["sampling"]["values"], "point-samples")

    def test_euler_admissibility(self):
        code, err = run(euler(density="1 - 2*x"))
        self.assertEqual(code, 1)
        self.assertIn("$.initial_condition.density: density must be positive at cell 2, the cell center", err)
        code, err = run(euler(pressure="if x > 0.6 then -1 else 1", sampling={"kind": "gauss", "points": 3}))
        self.assertIn("$.initial_condition.pressure: pressure must be positive at cell 2, Gauss point 1", err)
        code, err = run(euler(pressure="if x > 0.6 then -1 else 1",
                              sampling={"kind": "composite", "subcells": 2, "points": 2}))
        self.assertIn("cell 2, subcell 1, Gauss point 0", err)
        code, err = run(euler(velocity="sqrt(x - 0.5)"))
        self.assertIn("$.initial_condition.velocity: non-finite value at cell 0", err)
        code, err = run(euler(velocity="1e200"))
        self.assertIn("$.initial_condition: non-finite averaged state in cell 0", err)

    def test_density_wave(self):
        n, gamma = 16, 2.0
        case = euler(density="1 + sin(2*pi*x)/8", velocity="2", pressure="1", cells=n, gamma=gamma,
                     sampling={"kind": "gauss", "points": 5})
        case["exact_solution"] = {**case["initial_condition"], "density": "1 + sin(2*pi*(x - 2*t))/8"}
        for t in [0.0, 0.125]:
            code, out = run(case, "--time", str(t))
            self.assertEqual(code, 0, out)
            dx = 1 / n
            sampled = state(out, "exact_solution")
            for i in range(n):
                x = (i + 0.5) * dx
                rho = 1 + math.sin(2 * PI * (x - 2 * t)) * (math.sin(PI * dx) / dx) / 8 / PI
                legacy = [rho, 2 * rho, 1 + 2 * rho]
                for got, want in zip(sampled[i], legacy):
                    self.assertAlmostEqual(got, want, delta=1e-14)


def main():
    if not Path(CASECHECK).exists():
        sys.exit(f"missing {CASECHECK}; run `lake build caseCheck` first")
    program = unittest.main(exit=False)
    print(f"largest difference from the independent evaluator: {MAX_ULP_SEEN[0]} ulp (bound {ULP_BOUND})")
    sys.exit(not program.result.wasSuccessful())


if __name__ == "__main__":
    main()
