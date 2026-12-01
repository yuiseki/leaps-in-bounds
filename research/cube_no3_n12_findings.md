# Candidate new lower bound for the 3D no-three-in-line problem

**Status: 175-point witness independently verified; novelty is supported by the located record, but cannot be certified against unpublished or unindexed work.**

## Claim

Let `a(n)` be the maximum size of a subset of `{0, ..., n-1}^3` containing no three collinear points in ordinary `R^3`. The attached configuration proves

\[
a(12) \ge 175.
\]

It is a lower bound only; it does not determine `a(12)`. An earlier 167-point witness remains as `cube_no3_n12_best_167.txt`; the 175-point witness supersedes it.

## Construction and exact check

The initial improvement took the public 164-point `n=11` witness included with Kudriashov's 2026 paper, translated every point by `(0,1,0)`, and added three points. That yielded 167. A destroy-and-recreate search then produced the 175-point configuration in `cube_no3_n12_best_175.txt`.

The independent checker `verify_witness_lines_public.py` enumerates every unordered triple using integer cross products. It reports 175 distinct points, checks `binom(175,3) = 877975` triples, and finds zero collinear triples. It uses exact integer arithmetic, not floating point. The 164-point source witness is included as `cube_no3_n11_164_public.txt`.

For a genuinely separate check, `verify_cube_no3_by_line_keys.py` groups each point pair by its canonical primitive direction and integer line moment `p × d`. Points on the same Euclidean line have the same key; no key may contain more than two distinct points. This independently coded exact-arithmetic method reports 15,225 pair-defined lines and a maximum occupancy of 2. Its self-test inserts an intermediate lattice point on a segment between an existing pair; the corrupted 176-point set is rejected with a line occupancy of 3.

Reproduce the exact check from the repository root:

```sh
python3 research/verify_witness_lines_public.py --file research/cube_no3_n12_best_175.txt 12 175
python3 research/verify_cube_no3_by_line_keys.py --file research/cube_no3_n12_best_175.txt 12 175 --selftest
```

The source witness is available in the [arXiv ancillary files](https://arxiv.org/src/2609.25133v1/anc/README.txt); the corresponding paper is [arXiv:2609.25133](https://arxiv.org/abs/2609.25133). Its abstract reports lower bounds through `a(11) >= 164`, but no `n=12` construction. The best `n=12` bound implied by that record is 164 by embedding the `n=11` witness. OEIS [A399138](https://oeis.org/A399138) likewise gives no `n=12` lower-bound update in the entry inspected.

## Search and reproducibility record

`cube_no3_n12_ruin_recreate.cpp` starts from the 167-point witness. Each iteration removes 2–30 randomly selected points from the current valid set, greedily refills legal points in randomized order, and accepts lower-scoring states with probability `exp((new_size-current_size)/1.25)`. The PRNG seed is fixed at `2026120201`. The recorded run used one million iterations, took 4m25.12s, and first reached 175 at iteration 299. It wrote each new best only after an exact all-triples check. The command output is in `cube_no3_n12_ruin_recreate_1000000.log`.

Rebuild and replay that run from the repository root:

```sh
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  bash -lc 'g++ -O3 -std=c++17 -Wall -Wextra -pedantic research/cube_no3_n12_ruin_recreate.cpp -o research/cube_no3_n12_ruin_recreate && research/cube_no3_n12_ruin_recreate 1000000 2026120201'
```

Two additional one-million-iteration runs found no improvement: seed `2026120202` from the 167-point starting set reached 171; seed `2026120203` from the 175-point starting set stayed at 175. Logs are `cube_no3_n12_ruin_recreate_seed_2026120202.log` and `cube_no3_n12_ruin_recreate_seed_2026120203.log`.

After the novelty audit, I ran three more searches starting from the 175-point witness: ten million iterations with the original 2–30 point ruin range (seed `2026120301`), one million with a 10–80 ruin range (`cube_no3_n12_ruin_recreate_wide.cpp`, seed `2026120302`), and one million with a 10–100 range and acceptance temperature 3.5 (`cube_no3_n12_ruin_recreate_hot.cpp`, seed `2026120303`). All completed with best size 175. The two variant sources are retained so their settings can be reproduced. Their exact invocations are:

```sh
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  research/cube_no3_n12_ruin_recreate 10000000 2026120301 research/cube_no3_n12_best_175.txt
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  bash -lc 'g++ -O3 -std=c++17 -Wall -Wextra -pedantic research/cube_no3_n12_ruin_recreate_wide.cpp -o research/cube_no3_n12_ruin_recreate_wide && research/cube_no3_n12_ruin_recreate_wide 1000000 2026120302 research/cube_no3_n12_best_175.txt'
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  bash -lc 'g++ -O3 -std=c++17 -Wall -Wextra -pedantic research/cube_no3_n12_ruin_recreate_hot.cpp -o research/cube_no3_n12_ruin_recreate_hot && research/cube_no3_n12_ruin_recreate_hot 1000000 2026120303 research/cube_no3_n12_best_175.txt'
```

The main 10-million-iteration command reported `SUMMARY iterations=10000000 best=175`; each variant likewise reported `best=175`. These follow-up searches add no mathematical bound and do not support an upper bound or optimality claim. The independent line-key checker was rerun afterward and still reports 15,225 pair-defined lines, maximum occupancy 2; its deliberately corrupted 176-point self-test is rejected with occupancy 3.

The search's greedy insertion tracks forbidden lattice points on each line, with a separate exact all-triples audit before saving a new best. The published verifier independently enumerates triples and tests cross products. The separately written line-key checker uses a third formulation. The published verifier output is:

```text
n=12: points 175, checked triples 877975, collinear 0 — witness clean
```

The line-key checker log is `cube_no3_n12_linekey_verify.log`; the published verifier log is `cube_no3_n12_published_verify.log`.

Search is heuristic and does not show that 175 is optimal or that larger configurations do not exist.

SHA-256:

```text
167-point predecessor: 847fb7621f17f02a42533e77ce572aaad9e151e9dcd86512d6632394daa7de1a
175-point candidate:   62918b814aa7e47d21649ad88445a18086efcbe8152ed1ff7d5169e6660cdc40
164-point source:      f3b702d97c5f942891c8ae0c0dad0220d8da63104b0831333ff65814007f4d55
published verifier:    264af9f4da88747fd8f72f0ca460af1f3dea0dfbb3fe566f79d80550fa32052b
line-key verifier:     2402232a25920c768fbd7ce138a48a2f189f4aa876e7c62ec3f0e45ab9e083f4
published check log:   ad16537d7e7758f724c583963143e5f3dffeb559b13bf1aab372d3a3599cd04d
line-key check log:    cfda0080b332f52bf00ecec616f3be16090096f55a4e74edec141ea26f8da274
search source:         fd8a1197170fe16739379095140371fd1109eb209b9bb3f517bfea3af7d7cdb5
search log:            2f5ff3bdf9a0a4419138c20268cf3b14d1d37fa0f907250ae0c3f092f9770dc9
seed 2026120202 log:   cf90e4d0725669984961b9774064a62396a20febb9d3c337d012f4d6cda19a66
seed 2026120203 log:   4b8c873f27093fd8e88b877b92297b5777923ef934c983b0153e84258f8fb957
wide search source:    cf5c4386aa108b9f420758499921b43fab4966e26803d19cab5257e0ed7a1ed3
hot search source:     c489540faf24a47ee1d48495443df34e0a32382e92def2b28962ac5a35fdb0ff
```

## Novelty assessment and limits

The strongest located primary source is the September 2026 Kudriashov paper, which reports `a(11) >= 164` and no `n=12` construction. By monotonicity, 164 embeds into the 12-cube, so that is a conservative located lower bound. The latest OEIS A399138 entry inspected also gives no `n=12` bound. Searches for `a(12) >= 175`, `a(12)` with 175, 175-point cube witnesses, and the exact problem description did not surface a competing construction. This candidate improves the located lower bound by 11 points.

### Follow-up against the newest located record (2026-11-04)

The first novelty check missed a later Zenodo record: Kudriashov, *Certified exact values for the no-three-in-line problem in the three-dimensional grid*, DOI [10.5281/zenodo.23938075](https://doi.org/10.5281/zenodo.23938075), version 1.7 dated 2026-11-04. I inspected its record metadata and the attached `no3_3d_note.tex` directly. It gives exact values through `n=6` and certified lower bounds through `n=11` (including `a(11) >= 164`); it contains no `n=12` witness or bound. Its linked source remains the repository checked above. Thus this newer record does not supersede the located baseline for `n=12`. This is a concrete check of the most recent located primary source, not proof that no other source exists.

The Zenodo metadata description and attached TeX do not fully agree on the `n=8` lower bound (the metadata says 93 while the TeX says 94); this inconsistency does not affect its reported `n=11` result or the `n=12` novelty comparison, but should be resolved by the record authors. The TeX records lower bounds only for `n=7,...,11` and explicitly makes no claim about their optimality.

I also inspected the paper's linked working repository, [`iwasborninbali/saturation`](https://github.com/iwasborninbali/saturation), directly. Its current `main` and `HEAD` both resolve to `9ea027e32fd635cfbe94ed3c87f27c7cdf0e0e75` (2026-09-10). The repository records the 164-point `n=11` witness in `logs/2026-09-02_ночь/vm/n11_strata/n11_c26_ord12_164.txt`; its 164 coordinates exactly match the ancillary source file used here. The paper's current source reports cube lower bounds through `n=11`. I initially checked with the repository's [verifier at that commit](https://github.com/iwasborninbali/saturation/blob/9ea027e32fd635cfbe94ed3c87f27c7cdf0e0e75/certs/no3_3d/verify_witness_lines.py), then found that its source SHA-256 exactly matches the paper ancillary copy; these are one implementation, not two. The separately written line-key checker above supplies the distinct verification and rejects a deliberately corrupted set.

This is a literature search, not a proof that no unpublished, unindexed, or later-posted 175-point witness already exists. The novelty claim should remain provisional until the witness is publicly timestamped and discussion threads outside the repository are checked directly. If confirmed, the mathematical contribution is a new explicit lower-bound witness, independent of formalization; it is not a proof of the exact maximum.

This repository's current Lean development concerns planar no-three-in-line certificates. A 3D cube witness is a different problem and has not been added to the Lean certificate registry. These files are research artifacts and do not assert that the planar project formalizes this 3D result.

### Independent re-audit (2026-12-01)

I re-ran both exact checkers from this worktree under the workspace resource
scope. The all-triples cross-product checker returned exit code 0 and checked
all 877,975 unordered triples, finding zero collinear triples. The independently
written pair-line-key checker also returned exit code 0: 15,225 pair-defined
lines, maximum occupancy 2. Its corruption test appended a point lying between
an existing pair and correctly rejected the resulting 176-point set with a
line occupancy of 3. The candidate SHA-256 remains
`62918b814aa7e47d21649ad88445a18086efcbe8152ed1ff7d5169e6660cdc40`. Commands,
timings, results, and hash are saved in
`cube_no3_n12_independent_reaudit_20261201.log`.

For the novelty comparison, I fetched Zenodo's current record API for DOI
[10.5281/zenodo.23938075](https://zenodo.org/records/23938075), published
2026-11-04 as version 1.7. Its metadata says that all values and bounds are
unchanged from version 1.5; the stated cube results reach `a(11) >= 164` and
the prime construction `a(p) >= p^2`, with no `a(12)` result. The archived
`no3_3d_note.tex` in this worktree has the exact MD5 recorded by that Zenodo
version (`5f7210bd63a65e03a6598631ffdadb02`), so this comparison uses the
published v1.7 manuscript text, not only its metadata. The arXiv version
submitted 2026-09-20 likewise states the cube lower bounds through n=11
[arXiv:2609.25133](https://arxiv.org/abs/2609.25133). MathWorld's page, updated
2026-11-29, describes the 3D record and examples but lists no n=12 bound
[MathWorld](https://mathworld.wolfram.com/No-Three-in-a-LineProblem.html).

Thus the located human-published lower bound for `a(12)` remains 164, by
embedding the published 164-point n=11 witness. The exact 175-point set here
would improve that by 11. This is strong evidence of a new construction, not a
proof that no unpublished, unindexed, or very recent independent 175-point
witness exists. The repository's current `no-three-in-line` certificate family
models the planar n-by-n problem, so this 3D certificate must not be filed
under that 2D constant or represented as an existing Lean formalization.
