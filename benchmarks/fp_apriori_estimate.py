#!/usr/bin/env python3
"""EMPIRICAL estimate for the a priori binary64 feasibility study (references/FP-a-priori-feasibility.md).

Nothing here is a proof. The script does three things for periodic first-order Rusanov Burgers:

1. Evaluates an a priori per-cell local bound `delta(B, lam)` for one binary64 Forward Euler step of
   `CFDLean/Exec/Kernel.lean` (`eulerStepArray`) by running-error analysis over the exact kernel operation order,
   under the standard model `|fl(z) - z| <= u|z| + eta`, `u = 2^-53`, `eta = 2^-1075`. Inputs are exact
   binary64 values in `[-B, B]`, so this bounds `|Float step - exact step at the same input|`.
2. Grows the machine box `B_{k+1} = B_k + delta(B_k)` and reports the a priori weighted-L1 prefix bound
   `dx * sum|U_n - V_n| <= n * N * dx * delta(B_n)` that E1P-3 (`propagation_bound`) would give with a constant budget.
3. Runs representative cases with Python floats (IEEE binary64, round to nearest even, same operation order) and
   compares (a) measured error against an exact-rational reference trajectory, rounded to a 2^-256 grid after each
   step to keep it tractable, (b) the tightest E1P a posteriori budget (exact one-step replay from the machine input)
   and (c) the a priori bound. It does the same for SSPRK3 with the E1S local budget formula.

Python float arithmetic is binary64 with round to nearest even on the platforms CI uses. The
reference rounding to 2^-256 adds at most n * 2^-256 per cell, far below every reported number.
"""

from fractions import Fraction as Q
import math

UNIT = 2.0**-53
ETA = 2.0**-1075
GRID = 2**256


# ---------------------------------------------------------------- running-error analysis (a priori, item 1)
class R:
    """Bound pair: M >= |exact value|, E >= |computed - exact|."""

    def __init__(self, M, E=0.0):
        self.M, self.E = M, E


def rnd(m_comp, err, mul_like):
    # computed magnitude bound m_comp; add rounding u*|result| (+ eta for mul/div underflow)
    return err + UNIT * m_comp + (ETA if mul_like else 0.0)


def add(a, b):
    return R(a.M + b.M, rnd(a.M + b.M + a.E + b.E, a.E + b.E, False))


def mul(a, b):
    e = a.M * b.E + b.M * a.E + a.E * b.E
    return R(a.M * b.M, rnd(a.M * b.M + e, e, True))


def div_exact(a, d):  # division by an exact positive machine number d
    e = a.E / d
    return R(a.M / d, rnd((a.M + a.E) / d, e, True))


def mx(a, b):  # max and abs are exact on finite values and 1-Lipschitz
    return R(max(a.M, b.M), max(a.E, b.E))


def delta_fe(B, lam, dx=1.0):
    """Local per-cell bound for `u + dt * (-(F(u,uR) - F(uL,u)) / dx)`, `|inputs| <= B`, `dt = lam*dx`."""
    x = R(B)
    bf = div_exact(mul(x, x), 2.0)                      # u*u/two
    avg = div_exact(add(bf, bf), 2.0)                   # (bf uL + bf uR)/two
    speed = div_exact(mx(x, x), 2.0)                    # max (abs uL) (abs uR) / two
    jump = add(x, x)                                    # uR - uL
    face = add(avg, mul(speed, jump))                   # avg - speed*jump
    diff = add(face, face)                              # F_R - F_L
    q = div_exact(diff, dx)                             # -(...)/dx
    t = mul(R(lam * dx), q)                             # dt * (...)
    return add(x, t).E


def delta_axpby(B, a, b):
    """Rounding of fl(fl(a*x) + fl(b*y)) against a*x+b*y at decoded operands and decoded coefficients."""
    p = mul(R(a), R(B))
    s = mul(R(b), R(B))
    return add(p, s).E


def apriori_fe(B0, lam_abs, n):
    """Box growth and constant-budget weighted bound for n Forward Euler steps. lam_abs = dt/dx."""
    B = B0
    for _ in range(n):
        B += delta_fe(B, lam_abs)
    d = delta_fe(B, lam_abs)
    return B, d, 4 * B * lam_abs <= 1


def ssprk3_budget(B, lam_abs):
    e = delta_fe(B, lam_abs)
    r2 = delta_axpby(B, 0.75, 0.25)
    r3 = delta_axpby(B, 1 / 3, 2 / 3)
    return (2 / 3) * ((e + e) / 4 + r2 + e) + r3 + B * 2.0**-54, e, r2, r3


def apriori_ssp(B0, lam_abs, n):
    B = B0
    for _ in range(n):
        b, e, r2, _ = ssprk3_budget(B + 3 * delta_fe(B, lam_abs) + delta_axpby(B, 0.75, 0.25), lam_abs)
        B += 3 * e + r2 + b  # conservative stage-and-output enlargement per step
    stageB = B + 3 * delta_fe(B, lam_abs) + delta_axpby(B, 0.75, 0.25)
    return B, ssprk3_budget(stageB, lam_abs)[0], 4 * stageB * lam_abs <= 1


# ---------------------------------------------------------------- kernel replicas (item 3)
def rusanov(l, r, two, mx_):
    return (l * l / two + r * r / two) / two - mx_(abs(l), abs(r)) / two * (r - l)


def fmax(a, b):
    return b if a <= b else a


def euler_step(u, dx, dt, two=2.0, mx_=fmax):
    n = len(u)
    return [u[i] + dt * (-(rusanov(u[i], u[(i + 1) % n], two, mx_) - rusanov(u[i - 1], u[i], two, mx_)) / dx)
            for i in range(n)]


def axpby(a, x, b, y):
    return [a * p + b * q for p, q in zip(x, y)]


def ssprk3_float(u, dx, dt):
    y2 = euler_step(euler_step(u, dx, dt), dx, dt)
    z = axpby(0.75, u, 0.25, y2)
    return axpby(1 / 3, u, 2 / 3, euler_step(z, dx, dt))


def exact_step(u, dx, dt):
    return euler_step(u, dx, dt, Q(2), max)


def ssprk3_exact(u, dx, dt):
    y2 = exact_step(exact_step(u, dx, dt), dx, dt)
    z = axpby(Q(3, 4), u, Q(1, 4), y2)
    return axpby(Q(1, 3), u, Q(2, 3), exact_step(z, dx, dt))


def chop(v):
    return [Q(math.floor(x * GRID), GRID) for x in v]


def run_case(name, N, cfl, steps, scheme):
    dx = 1.0 / N
    u0 = [0.5 + math.sin(2 * math.pi * (i + 0.5) * dx) for i in range(N)]
    A = max(abs(x) for x in u0)
    dt = cfl * dx / A  # cfl = A*dt/dx
    lam = dt / dx
    qdx, qdt = Q(dx), Q(dt)
    U = list(u0)
    V = [Q(x) for x in u0]
    local_sum = 0.0
    for _ in range(steps):
        if scheme == "fe":
            nxt = euler_step(U, dx, dt)
            ex1 = exact_step([Q(x) for x in U], qdx, qdt)
            local_sum += float(max(abs(Q(a) - b) for a, b in zip(nxt, ex1)))
            V = chop(exact_step(V, qdx, qdt))
        else:
            # E1S budget from measured per-operation local errors at the actual stage inputs
            X = [Q(x) for x in U]
            y1 = euler_step(U, dx, dt); e1 = max(abs(Q(a) - b) for a, b in zip(y1, exact_step(X, qdx, qdt)))
            y2 = euler_step(y1, dx, dt)
            e2 = max(abs(Q(a) - b) for a, b in zip(y2, exact_step([Q(x) for x in y1], qdx, qdt)))
            z = axpby(0.75, U, 0.25, y2)
            r2 = max(abs(Q(a) - (Q(3, 4) * Q(p) + Q(1, 4) * Q(q))) for a, p, q in zip(z, U, y2))
            y3 = euler_step(z, dx, dt)
            e3 = max(abs(Q(a) - b) for a, b in zip(y3, exact_step([Q(x) for x in z], qdx, qdt)))
            c1, c2 = Q(1 / 3), Q(2 / 3)
            nxt = axpby(1 / 3, U, 2 / 3, y3)
            r3 = max(abs(Q(a) - (c1 * Q(p) + c2 * Q(q))) for a, p, q in zip(nxt, U, y3))
            local_sum += float(Q(2, 3) * ((e1 + e2) / 4 + r2 + e3) + r3) + A * 2.0**-54
            V = chop(ssprk3_exact(V, qdx, qdt))
        U = nxt
    err = [abs(Q(a) - b) for a, b in zip(U, V)]
    mean_err = float(sum(err)) / N
    max_err = float(max(err))
    if scheme == "fe":
        Bn, d, ok = apriori_fe(A, lam, steps)
    else:
        Bn, d, ok = apriori_ssp(A, lam, steps)
    print(f"{name:28s} N={N:4d} A*dt/dx={cfl:.2f} n={steps:4d} | measured mean {mean_err:.2e} max {max_err:.2e} | "
          f"a posteriori mean<= {local_sum:.2e} cell<= {N*local_sum:.2e} | "
          f"a priori mean<= {steps*d:.2e} cell<= {N*steps*d:.2e} (delta={d/UNIT:.1f}u*, CFL on B_n ok={ok})")


def main():
    print("EMPIRICAL. u* means multiples of u = 2^-53. A priori uses running-error analysis, not a proof.\n")
    print("A priori local bound delta_FE(B=1, A*dt/dx) in units of u:")
    for lam in (0.05, 0.1, 0.2, 0.25):
        print(f"  A*dt/dx={lam:.2f}: delta_FE = {delta_fe(1.0, lam)/UNIT:6.2f} u ; "
              f"SSPRK3 b = {ssprk3_budget(1.0, lam)[0]/UNIT:6.2f} u")
    print("\nBox growth B_n/B_0 - 1 at A*dt/dx=0.2 (relative, independent of B_0):")
    for n in (10**3, 10**6, 10**9):
        # closed form of B_{k+1} = B_k (1 + c u): growth ~ c u n
        c = delta_fe(1.0, 0.2 / 1.0) / 1.0
        print(f"  n=1e{int(math.log10(n))}: about {(math.exp(c * n) - 1):.2e}")
    print("\nRepresentative runs (0.5 + sin(2 pi x), A = max|u0|):")
    for N, cfl, steps in ((16, 0.2, 50), (64, 0.2, 100), (64, 0.25, 100)):
        run_case("ForwardEuler", N, cfl, steps, "fe")
    for N, cfl, steps in ((16, 0.2, 20), (64, 0.2, 30)):
        run_case("SSPRK3", N, cfl, steps, "ssp")
    print("\nMUSCL/limiter a priori L-infinity horizon: growth factor rho = 1 + 16*A*dt/dx (estimate)")
    for lam in (0.05, 0.1, 1 / 6):
        rho = 1 + 16 * lam
        n = math.log(1e-6 / (10 * UNIT)) / math.log(rho)
        print(f"  A*dt/dx={lam:.3f}: rho={rho:.2f}; steps until bound reaches 1e-6 ~ {n:.0f}")


if __name__ == "__main__":
    main()
