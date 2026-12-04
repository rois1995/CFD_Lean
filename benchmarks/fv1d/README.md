# Periodic Euler density wave

The [reference case](euler-density-wave.json) describes a smooth ideal-gas Euler solution on the unit periodic
interval. Constant pressure and velocity reduce the mass equation to advection at speed 2. Momentum density
is twice the density, and total energy density is one plus twice the density. Each snapshot therefore follows
from the translation of a single profile.

For a uniform cell with edges `l`, `r` and width `dx`, integrating the sine gives the exact mean density

```text
rho_avg(t) = 1 + (cos(2*pi*(l - 2*t)) - cos(2*pi*(r - 2*t))) / (16*dx).
```

At time 1/8 the wave has moved one cell to the right on the four-cell mesh. Reading the initial last row as the
new first row exercises the periodic wrap. The chosen amplitude gives exact dyadic values for both snapshots.

For a future FV1D run, initialize with cell averages and compare at time 1/8. The first-order Rusanov method
diffuses a smooth wave. Measure that error for each conserved component using
`dx * sum_i abs(numerical_avg[i] - exact_avg[i])`. Compare the domain integrals separately, since a reversed
translation would also conserve all three totals.

## Uniform Burgers transcripts

The [historical transcript](burgers-uniform.txt) records stdout from the standalone driver at
`f537bea481ffe58337f1627ac6ab8d0a4c2d2af0`, with command headings rewritten for amendment 1. The
[unified transcript](burgers-uniform-unified.txt) combines command headings and stdout with mesh spacing and
timestep from the saved run data and initial and final diagnostics recomputed from the saved binary64 states
using the historical formulas. [Driver amendment 2](../../specifications/FV1D-driver-amendment-2.md)


The [case transcript](burgers-uniform-case.txt) uses the same layout with JSON case invocations. It records
one unlimited MUSCL run for the two historical spellings. For the generated limiter cases, copy
[the minmod fixture](../../cases/burgers-sine-minmod.json) and change `scheme.limiter` to the limiter in the
command heading. The [transcript regression](../../scripts/test_fv1d.py) checks numerical continuity
against the unified transcript. [Driver amendment 3 and measured bounds](../../specifications/FV1D-driver-amendment-3.md)
