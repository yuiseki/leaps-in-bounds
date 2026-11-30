# Tammes problem

## Three-point upper bound

The literature bound `T(3) ≤ 120°` now has a Lean certificate in
`TammesThreeUpper.lean`. The proof assumes all three pairwise angles exceed
120°, uses `cos(120°) = -1/2` to bound each pairwise inner product, and expands
the nonnegative squared norm of the sum of the three unit vectors to obtain a
contradiction. The certificate covers the upper bound; the matching lower
bound is already verified by the equilateral configuration.
