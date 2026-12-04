# MD-MUSCL-X-D periodic advection case study

The six schema version 2 cases and their settings are listed in the
[driver amendment](../../specifications/MD-muscl-exec-driver-amendment-1.md). Each series uses SSPRK3,
adaptive stepping, `T = 1/2`, `C = 1/4`, and `N = 16, 32, 64, 128`. The exact solution is sampled by the
case reader at the final time. L¹ is area weighted, and L∞ is the maximum absolute cell error.
Orders use the edge scale `sqrt(1 + s²) / N` within each series.

For a replay, run the tool once per committed study case.

```sh
python3 tools/periodic_convergence.py runs/sheared-bj \
  --case cases/advection2d-sine-cosine-sheared-bj.json --resolutions 16,32,64,128
```

The report includes the case hash and content, solver hash, actual argv and timestep and mesh digests.
