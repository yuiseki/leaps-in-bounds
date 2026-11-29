module

public import LeapsInBounds.Statements.Heilbronn
public import LeapsInBounds.Proofs.HeilbronnStrips
import Mathlib.Tactic
import Mathlib.Combinatorics.Pigeonhole

/-!
# Upper bounds for the Heilbronn problem in a triangle, from strips

Cut the triangle `(0, 0), (1, 0), (0, 1)` by horizontal lines `y = a₁ < ⋯ <
a_{m-1}` into `m` strips. A point of the strip `aₖ ≤ y ≤ aₖ₊₁` has
`0 ≤ x ≤ 1 - aₖ`, so it lies in a rectangle of width `1 - aₖ` and height
`aₖ₊₁ - aₖ`, and three points of one strip form a triangle of area at most
`(1 - aₖ)(aₖ₊₁ - aₖ) / 2`, a fraction `(1 - aₖ)(aₖ₊₁ - aₖ)` of the triangle's
area. Among more than `2m` points some strip holds three, so `Δ(n) ≤ c`
whenever `2m < n` and every strip has `(1 - aₖ)(aₖ₊₁ - aₖ) ≤ c`
(`triangle_upper_strips`).

The breakpoints below were chosen numerically (each strip given the same
bound, then rounded to a grid of `10⁻⁶`, and `c` rounded up to five
significant digits). `triangle_upper_strips_nat` takes them as integers over a
common denominator, so the conditions are checked exactly by `decide` in
integer arithmetic.
As `n` grows these bounds approach `1/(n - 1)` from above. They are weaker
than `Δ(n) ≤ 1/(n - 2)`, which follows from triangulating the convex hull,
but that needs a formalized triangulation.
-/

public section

namespace LeapsInBounds.Proofs.HeilbronnTriangleStrips

open LeapsInBounds Heilbronn HeilbronnStrips Classical

/-- `Δ(n) ≤ c` from `m` strips with breakpoints `a 0 = 0 ≤ a 1 ≤ ⋯ ≤ a m = 1`
and `(1 - aₖ)(aₖ₊₁ - aₖ) ≤ c` for each strip, when `2m < n`. -/
theorem triangle_upper_strips (n m : ℕ) (hm : 0 < m) (hn : 2 * m < n) (a : ℕ → ℚ) (c : ℚ)
    (h0 : a 0 = 0) (hm1 : a m = 1)
    (hstep : ∀ k < m, a k ≤ a (k + 1) ∧ (1 - a k) * (a (k + 1) - a k) ≤ c) :
    UpperBound unitTriangle n ((c : ℝ) / 2) := by
  intro b x ⟨hK, hb⟩
  -- the strip of a point: the last breakpoint below it
  let s : Fin n → ℕ := fun i =>
    Nat.findGreatest (fun k => ((a k : ℚ) : ℝ) ≤ x i 1) (m - 1)
  have hs_lt : ∀ i, s i < m := fun i =>
    lt_of_le_of_lt (Nat.findGreatest_le (m - 1)) (by omega)
  have hs : ∀ i, ((a (s i) : ℚ) : ℝ) ≤ x i 1 ∧ x i 1 ≤ ((a (s i + 1) : ℚ) : ℝ) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hK i
    refine ⟨Nat.findGreatest_spec (P := fun k => ((a k : ℚ) : ℝ) ≤ x i 1) (Nat.zero_le _)
      (by simp [h0, h2]), ?_⟩
    by_cases hlast : s i + 1 ≤ m - 1
    · have := Nat.findGreatest_is_greatest (P := fun k => ((a k : ℚ) : ℝ) ≤ x i 1)
        (Nat.lt_succ_self (s i)) hlast
      exact (not_le.mp this).le
    · have : s i + 1 = m := by have := hs_lt i; omega
      rw [this, hm1]; push_cast; linarith
  let f : Fin n → Fin m := fun i => ⟨s i, hs_lt i⟩
  obtain ⟨k, hk⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (n := 2) (by simp; omega)
  obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := Finset.two_lt_card.mp hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hl
  obtain ⟨hmono, hc⟩ := hstep k k.2
  have box : ∀ t, f t = k →
      (((0 : ℝ) ≤ x t 0 ∧ x t 0 ≤ 0 + (1 - ((a k : ℚ) : ℝ))) ∧
        (((a k : ℚ) : ℝ) ≤ x t 1 ∧
          x t 1 ≤ ((a k : ℚ) : ℝ) + (((a (k + 1) : ℚ) : ℝ) - ((a k : ℚ) : ℝ)))) := by
    intro t ht
    have hst : s t = k := congrArg Fin.val ht
    obtain ⟨t1, t2, t3⟩ := hK t
    have := hs t
    rw [hst] at this
    refine ⟨⟨t1, by linarith [this.1]⟩, this.1, by linarith [this.2]⟩
  have hh : (0 : ℝ) ≤ ((a (k + 1) : ℚ) : ℝ) - ((a k : ℚ) : ℝ) := by
    have : ((a k : ℚ) : ℝ) ≤ ((a (k + 1) : ℚ) : ℝ) := by exact_mod_cast hmono
    linarith
  have := area_le_of_box hh (box i hi) (box j hj) (box l hl)
  have hc' :
      (1 - ((a k : ℚ) : ℝ)) * (((a (k + 1) : ℚ) : ℝ) - ((a k : ℚ) : ℝ)) ≤ (c : ℝ) := by
    exact_mod_cast hc
  calc b ≤ area (x i) (x j) (x l) := hb i j l hij hjl hil
    _ ≤ _ := this
    _ ≤ (c : ℝ) / 2 := by linarith

/-- The same with breakpoints `A k / D` and bound `num / den`, all natural
numbers, so that the conditions are decidable in integer arithmetic. -/
theorem triangle_upper_strips_nat (n m : ℕ) (hm : 0 < m) (hn : 2 * m < n) (A : ℕ → ℕ)
    (D num den : ℕ) (hD : 0 < D) (hden : 0 < den) (h0 : A 0 = 0) (hm1 : A m = D)
    (hstep : ∀ k < m, A k ≤ A (k + 1) ∧ A (k + 1) ≤ D ∧
      (D - A k) * (A (k + 1) - A k) * den ≤ num * D ^ 2) :
    UpperBound unitTriangle n (((num : ℚ) / den : ℚ) / 2) := by
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hden' : (0 : ℚ) < den := by exact_mod_cast hden
  have := triangle_upper_strips n m hm hn (fun k => (A k : ℚ) / D) ((num : ℚ) / den)
    (by simp [h0]) (by simp [hm1, hD'.ne']) (fun k hk => ?_)
  · simpa using this
  obtain ⟨h1, h2, h3⟩ := hstep k hk
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast h1) hD'.le, ?_⟩
  have hk1 : (A k : ℚ) ≤ D := by exact_mod_cast h1.trans h2
  have e : (1 - (A k : ℚ) / D) * ((A (k + 1) : ℚ) / D - (A k : ℚ) / D) =
      ((D - A k : ℕ) : ℚ) * ((A (k + 1) - A k : ℕ) : ℚ) / D ^ 2 := by
    rw [Nat.cast_sub (h1.trans h2), Nat.cast_sub h1]; field_simp
  rw [e, div_le_div_iff₀ (by positivity) hden']
  exact_mod_cast h3


/-- `Δ(9) ≤ 0.16053`, from 4 strips. -/
theorem triangle_upper_9 : TriangleRadicalUpperBound 9 [(16053, 1)] 100000 := by
  have h := triangle_upper_strips_nat 9 4 (by norm_num) (by norm_num)
    (fun k => [0, 160530, 351757, 599395, 1000000].getD k 1000000)
    1000000 16053 100000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(10) ≤ 0.16053`, from 4 strips. -/
theorem triangle_upper_10 : TriangleRadicalUpperBound 10 [(16053, 1)] 100000 := by
  have h := triangle_upper_strips_nat 10 4 (by norm_num) (by norm_num)
    (fun k => [0, 160530, 351757, 599395, 1000000].getD k 1000000)
    1000000 16053 100000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(11) ≤ 0.12336`, from 5 strips. -/
theorem triangle_upper_11 : TriangleRadicalUpperBound 11 [(771, 1)] 6250 := by
  have h := triangle_upper_strips_nat 11 5 (by norm_num) (by norm_num)
    (fun k => [0, 123360, 264079, 431705, 648775, 1000000].getD k 1000000)
    1000000 771 6250
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(12) ≤ 0.12336`, from 5 strips. -/
theorem triangle_upper_12 : TriangleRadicalUpperBound 12 [(771, 1)] 6250 := by
  have h := triangle_upper_strips_nat 12 5 (by norm_num) (by norm_num)
    (fun k => [0, 123360, 264079, 431705, 648775, 1000000].getD k 1000000)
    1000000 771 6250
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(13) ≤ 0.099936`, from 6 strips. -/
theorem triangle_upper_13 : TriangleRadicalUpperBound 13 [(3123, 1)] 31250 := by
  have h := triangle_upper_strips_nat 13 6 (by norm_num) (by norm_num)
    (fun k => [0, 99936, 210968, 337624, 488499, 683876, 1000000].getD k 1000000)
    1000000 3123 31250
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(14) ≤ 0.099936`, from 6 strips. -/
theorem triangle_upper_14 : TriangleRadicalUpperBound 14 [(3123, 1)] 31250 := by
  have h := triangle_upper_strips_nat 14 6 (by norm_num) (by norm_num)
    (fun k => [0, 99936, 210968, 337624, 488499, 683876, 1000000].getD k 1000000)
    1000000 3123 31250
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(15) ≤ 0.083875`, from 7 strips. -/
theorem triangle_upper_15 : TriangleRadicalUpperBound 15 [(671, 1)] 8000 := by
  have h := triangle_upper_strips_nat 15 7 (by norm_num) (by norm_num)
    (fun k => [0, 83875, 175429, 277148, 393181, 531401, 710391, 1000000].getD k 1000000)
    1000000 671 8000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(16) ≤ 0.083875`, from 7 strips. -/
theorem triangle_upper_16 : TriangleRadicalUpperBound 16 [(671, 1)] 8000 := by
  have h := triangle_upper_strips_nat 16 7 (by norm_num) (by norm_num)
    (fun k => [0, 83875, 175429, 277148, 393181, 531401, 710391, 1000000].getD k 1000000)
    1000000 671 8000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(17) ≤ 0.072201`, from 8 strips. -/
theorem triangle_upper_17 : TriangleRadicalUpperBound 17 [(72201, 1)] 1000000 := by
  have h := triangle_upper_strips_nat 17 8 (by norm_num) (by norm_num)
    (fun k => [0, 72201, 150020, 234964, 329339, 436995, 565237, 731306, 1000000].getD k 1000000)
    1000000 72201 1000000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(18) ≤ 0.072201`, from 8 strips. -/
theorem triangle_upper_18 : TriangleRadicalUpperBound 18 [(72201, 1)] 1000000 := by
  have h := triangle_upper_strips_nat 18 8 (by norm_num) (by norm_num)
    (fun k => [0, 72201, 150020, 234964, 329339, 436995, 565237, 731306, 1000000].getD k 1000000)
    1000000 72201 1000000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(19) ≤ 0.063344`, from 9 strips. -/
theorem triangle_upper_19 : TriangleRadicalUpperBound 19 [(3959, 1)] 62500 := by
  have h := triangle_upper_strips_nat 19 9 (by norm_num) (by norm_num)
    (fun k => [0, 63344, 130971, 203861, 283424, 371822, 472659, 592778, 748329, 1000000].getD k 1000000)
    1000000 3959 62500
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(20) ≤ 0.063344`, from 9 strips. -/
theorem triangle_upper_20 : TriangleRadicalUpperBound 20 [(3959, 1)] 62500 := by
  have h := triangle_upper_strips_nat 20 9 (by norm_num) (by norm_num)
    (fun k => [0, 63344, 130971, 203861, 283424, 371822, 472659, 592778, 748329, 1000000].getD k 1000000)
    1000000 3959 62500
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(21) ≤ 0.0564`, from 10 strips. -/
theorem triangle_upper_21 : TriangleRadicalUpperBound 21 [(141, 1)] 2500 := by
  have h := triangle_upper_strips_nat 21 10 (by norm_num) (by norm_num)
    (fun k => [0, 56400, 116171, 179984, 248763, 323839, 407251, 502400, 615744, 762521, 1000000].getD k 1000000)
    1000000 141 2500
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(22) ≤ 0.0564`, from 10 strips. -/
theorem triangle_upper_22 : TriangleRadicalUpperBound 22 [(141, 1)] 2500 := by
  have h := triangle_upper_strips_nat 22 10 (by norm_num) (by norm_num)
    (fun k => [0, 56400, 116171, 179984, 248763, 323839, 407251, 502400, 615744, 762521, 1000000].getD k 1000000)
    1000000 141 2500
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(23) ≤ 0.050814`, from 11 strips. -/
theorem triangle_upper_23 : TriangleRadicalUpperBound 23 [(25407, 1)] 500000 := by
  have h := triangle_upper_strips_nat 23 11 (by norm_num) (by norm_num)
    (fun k => [0, 50814, 104348, 161082, 221652, 286936, 358197, 437370, 527685, 635269, 774588, 1000000].getD k 1000000)
    1000000 25407 500000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(24) ≤ 0.050814`, from 11 strips. -/
theorem triangle_upper_24 : TriangleRadicalUpperBound 24 [(25407, 1)] 500000 := by
  have h := triangle_upper_strips_nat 24 11 (by norm_num) (by norm_num)
    (fun k => [0, 50814, 104348, 161082, 221652, 286936, 358197, 437370, 527685, 635269, 774588, 1000000].getD k 1000000)
    1000000 25407 500000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(25) ≤ 0.046225`, from 12 strips. -/
theorem triangle_upper_25 : TriangleRadicalUpperBound 25 [(1849, 1)] 40000 := by
  have h := triangle_upper_strips_nat 25 12 (by norm_num) (by norm_num)
    (fun k => [0, 46225, 94690, 145749, 199860, 257631, 319897, 387864, 463378, 549518, 652130, 785010, 1000000].getD k 1000000)
    1000000 1849 40000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(26) ≤ 0.046225`, from 12 strips. -/
theorem triangle_upper_26 : TriangleRadicalUpperBound 26 [(1849, 1)] 40000 := by
  have h := triangle_upper_strips_nat 26 12 (by norm_num) (by norm_num)
    (fun k => [0, 46225, 94690, 145749, 199860, 257631, 319897, 387864, 463378, 549518, 652130, 785010, 1000000].getD k 1000000)
    1000000 1849 40000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(27) ≤ 0.04239`, from 13 strips. -/
theorem triangle_upper_27 : TriangleRadicalUpperBound 27 [(4239, 1)] 100000 := by
  have h := triangle_upper_strips_nat 27 13 (by norm_num) (by norm_num)
    (fun k => [0, 42390, 86656, 133067, 181963, 233782, 289105, 348734, 413822, 486137, 568629, 666897, 794154, 1000000].getD k 1000000)
    1000000 4239 100000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(28) ≤ 0.04239`, from 13 strips. -/
theorem triangle_upper_28 : TriangleRadicalUpperBound 28 [(4239, 1)] 100000 := by
  have h := triangle_upper_strips_nat 28 13 (by norm_num) (by norm_num)
    (fun k => [0, 42390, 86656, 133067, 181963, 233782, 289105, 348734, 413822, 486137, 568629, 666897, 794154, 1000000].getD k 1000000)
    1000000 4239 100000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(29) ≤ 0.039137`, from 14 strips. -/
theorem triangle_upper_29 : TriangleRadicalUpperBound 29 [(39137, 1)] 1000000 := by
  have h := triangle_upper_strips_nat 29 14 (by norm_num) (by norm_num)
    (fun k => [0, 39137, 79868, 122402, 166997, 213980, 263771, 316929, 374224, 436765, 506251, 585515, 679938, 802217, 1000000].getD k 1000000)
    1000000 39137 1000000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(30) ≤ 0.039137`, from 14 strips. -/
theorem triangle_upper_30 : TriangleRadicalUpperBound 30 [(39137, 1)] 1000000 := by
  have h := triangle_upper_strips_nat 30 14 (by norm_num) (by norm_num)
    (fun k => [0, 39137, 79868, 122402, 166997, 213980, 263771, 316929, 374224, 436765, 506251, 585515, 679938, 802217, 1000000].getD k 1000000)
    1000000 39137 1000000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(31) ≤ 0.036344`, from 15 strips. -/
theorem triangle_upper_31 : TriangleRadicalUpperBound 31 [(4543, 1)] 125000 := by
  have h := triangle_upper_strips_nat 31 15 (by norm_num) (by norm_num)
    (fun k => [0, 36344, 74058, 113308, 154296, 197270, 242545, 290526, 341752, 396965, 457233, 524193, 600576, 691567, 809401, 1000000].getD k 1000000)
    1000000 4543 125000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(32) ≤ 0.036344`, from 15 strips. -/
theorem triangle_upper_32 : TriangleRadicalUpperBound 32 [(4543, 1)] 125000 := by
  have h := triangle_upper_strips_nat 32 15 (by norm_num) (by norm_num)
    (fun k => [0, 36344, 74058, 113308, 154296, 197270, 242545, 290526, 341752, 396965, 457233, 524193, 600576, 691567, 809401, 1000000].getD k 1000000)
    1000000 4543 125000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(33) ≤ 0.03392`, from 16 strips. -/
theorem triangle_upper_33 : TriangleRadicalUpperBound 33 [(106, 1)] 3125 := by
  have h := triangle_upper_strips_nat 33 16 (by norm_num) (by norm_num)
    (fun k => [0, 33920, 69030, 105465, 143384, 182981, 224497, 268236, 314589, 364077, 417416, 475639, 540327, 614118, 702020, 815853, 1000000].getD k 1000000)
    1000000 106 3125
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(34) ≤ 0.03392`, from 16 strips. -/
theorem triangle_upper_34 : TriangleRadicalUpperBound 34 [(106, 1)] 3125 := by
  have h := triangle_upper_strips_nat 34 16 (by norm_num) (by norm_num)
    (fun k => [0, 33920, 69030, 105465, 143384, 182981, 224497, 268236, 314589, 364077, 417416, 475639, 540327, 614118, 702020, 815853, 1000000].getD k 1000000)
    1000000 106 3125
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(35) ≤ 0.031797`, from 17 strips. -/
theorem triangle_upper_35 : TriangleRadicalUpperBound 35 [(31797, 1)] 1000000 := by
  have h := triangle_upper_strips_nat 35 17 (by norm_num) (by norm_num)
    (fun k => [0, 31797, 64638, 98632, 133908, 170621, 208959, 249155, 291503, 336382, 384296, 435939, 492310, 554940, 626384, 711490, 821701, 1000000].getD k 1000000)
    1000000 31797 1000000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

/-- `Δ(36) ≤ 0.031797`, from 17 strips. -/
theorem triangle_upper_36 : TriangleRadicalUpperBound 36 [(31797, 1)] 1000000 := by
  have h := triangle_upper_strips_nat 36 17 (by norm_num) (by norm_num)
    (fun k => [0, 31797, 64638, 98632, 133908, 170621, 208959, 249155, 291503, 336382, 384296, 435939, 492310, 554940, 626384, 711490, 821701, 1000000].getD k 1000000)
    1000000 31797 1000000
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  simpa [TriangleRadicalUpperBound, radical] using h

end LeapsInBounds.Proofs.HeilbronnTriangleStrips
