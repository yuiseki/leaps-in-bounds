# Heilbronn triangle problem in a triangle

## Status

- Every lower bound for n = 3 to 36 is certified from the configurations in Stead's tables (`stead-heilbronn-triangle`), in the triangle (0, 0), (1, 0), (0, 1), with areas doubled to make them fractions of the triangle's area. For n = 4, 7 and 9 the 30-digit decimals there approximate simple fractions (the n = 9 configuration is on a 1/56 grid), and the certificates use the fractions, so they reach 1/3, 7/72 and 43/784 exactly.
- See `notes/heilbronn-square.md` for the checker and rounding.
- Upper bounds in Lean (2026-11-29): Δ(3) <= 1 (`Proofs/HeilbronnStrips.lean`, an explicit trilinear certificate in barycentric coordinates) and, for n = 9 to 36, where no upper bound was listed, strip bounds from 0.16053 (n = 9, 10) to 0.031797 (n = 35, 36) (`Proofs/HeilbronnTriangleStrips.lean`: m horizontal strips, three points of a strip lie in a rectangle of width 1 - a_k). They are weak: they tend to 1/(n - 1) from above, while Δ(n) <= 1/(n - 2) follows from triangulating the convex hull (not formalized).
- Δ(4) <= 1/3 (not yet in Lean): when one point is inside the triangle of the others, the three small triangles add up to the big one. For four points in convex position, a numerical maximization (Nelder-Mead, 3000 starts) found the smallest of the four triangles is at most 1/4 of the region's area, attained by (1, 0), (1/2, 0), (0, 1/2), (t, 1 - t), so that case has room; no proof yet.
- Searches (2026-11-29, as in `notes/heilbronn-square.md`): random starts reached the record only for n = 8; the record perturbed by 0.02 returns to itself for n <= 16 but not for n >= 17; basin hopping from the record for 15 minutes per n (n = 14 to 36) always ended at the record. No improvement.
- Additional search (2026-11-30): for n = 9, 100 random starts on the three-orbit C3-symmetric subspace, followed by 628 general starts using the existing trust-region SLP plus soft-min basin hopping for 60.1 seconds, did not improve `43/784`. The best snapped rational candidate was slightly below the exact record; 108 general starts came within `1e-6`. This is a local-search result, not evidence of global optimality.

## Ideas

- n = 8 has the upper bound 35555/2^19 < 0.067816 (Chen, Zeng and Zhou 2013, by a subdivision search like De Comité and Delahaye's). It is conjectured to be twice the real root of a septic (Chen, Zeng and Zhou), certified numerically by Sudermann-Merx (arXiv:2607.15021) and by Ethan Hendren's AI-assisted branch and bound (November 2026). An independent check of Hendren's proof could support an attested upper bound.
