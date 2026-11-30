# Tammes problem

## Local search against the current records

An independent numerical search did not improve the verified lower-bound
configurations for `T(n)`, for `n = 16` through `30`. For each `n`, SLSQP
minimized the maximum pairwise dot product subject to unit-norm constraints,
using ten starts: five Gaussian perturbations of the certificate coordinates
(scales 0.03, 0.08, 0.2, 0.5 and 1.0) and five uniform Gaussian starts. The
certificate coordinates and value were read from `certificates/tammes/`.
The run used system Python 3.12.3, NumPy 1.26.4 and SciPy 1.11.4, with RNG
seed 20261130, 650 iterations per start and SLSQP tolerance 3e-10.

For `n = 18`, a second run used 80 independent Gaussian starts on the sphere
(seed 314159265); none exceeded the certified value. A separate 19-start
perturbation run and seven-start epigraph-SLSQP polishing run also returned to
the existing configuration or a worse local optimum. Apparent changes below
1e-9 degrees were floating-point noise and were not treated as improvements.
These searches provide no evidence that the records are globally optimal.
