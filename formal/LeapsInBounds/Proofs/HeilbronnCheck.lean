module

public import LeapsInBounds.Statements.Heilbronn
import Mathlib.Tactic

/-!
# A verified checker for lower bounds on the Heilbronn numbers

`checkSquare D pts num den` and `checkTriangle D pts num den` are executable
boolean checks on points with integer coordinates `pts` over a common
denominator `D` (the point `(x, y)` stands for `(x / D, y / D)`), and a bound
`num / den`. They check, in integer arithmetic only, that every point lies in
the region and that every three points, listed in order, have
`den * |det| ≥ 2 * num * D²` in the square (area at least `num / den`) or
`den * |det| ≥ num * D²` in the triangle (area at least `num / den` of its
area `1/2`), where `det` is twice the signed area of the integer triangle.

`checkSquare_sound` and `checkTriangle_sound` prove that an accepted list of
`n` points gives `H(n) ≥ num / den`, or `Δ(n) ≥ num / den`, as stated in
`LeapsInBounds.Statements.Heilbronn`. Only triples in list order are checked;
the area of a triangle doesn't depend on the order of its vertices, which
covers the others. Coincident points are allowed by the statement and are
not checked separately: two equal points make every triangle through them
degenerate, so a positive bound rejects them anyway.

The checks run by `decide` in the kernel, so a certificate is a theorem whose
proof is `checkSquare_sound _ _ _ _ (by decide)`-style, with no floating point
anywhere.
-/

public section

namespace LeapsInBounds.Proofs.HeilbronnCheck

open LeapsInBounds Heilbronn

/-- Twice the signed area of the integer triangle `a b c`. -/
@[expose] def idet (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

/-- `g b c` for every two entries in list order. -/
@[expose] def allPairs {α : Type} (g : α → α → Bool) : List α → Bool
  | [] => true
  | b :: l => l.all (g b) && allPairs g l

/-- `f a b c` for every three entries in list order. -/
@[expose] def allTriples {α : Type} (f : α → α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => allPairs (f a) l && allTriples f l

/-- The executable check for the unit square. -/
@[expose] def checkSquare (D : ℕ) (pts : List (ℤ × ℤ)) (num den : ℕ) : Bool :=
  0 < D && pts.all (fun p => 0 ≤ p.1 && p.1 ≤ D && 0 ≤ p.2 && p.2 ≤ D) &&
    allTriples (fun a b c => 2 * (num : ℤ) * D ^ 2 ≤ den * |idet a b c|) pts

/-- The executable check for the triangle `(0, 0), (1, 0), (0, 1)`. -/
@[expose] def checkTriangle (D : ℕ) (pts : List (ℤ × ℤ)) (num den : ℕ) : Bool :=
  0 < D && pts.all (fun p => 0 ≤ p.1 && 0 ≤ p.2 && p.1 + p.2 ≤ D) &&
    allTriples (fun a b c => (num : ℤ) * D ^ 2 ≤ den * |idet a b c|) pts

lemma allPairs_spec {α : Type} (g : α → α → Bool) :
    ∀ l : List α, allPairs g l = true →
      ∀ i j (hij : i < j) (hj : j < l.length), g l[i] l[j] = true
  | [], _ => by intro i j _ hj; simp at hj
  | b :: l, h => by
    simp only [allPairs, Bool.and_eq_true, List.all_eq_true] at h
    intro i j hij hj
    match i, j with
    | 0, j + 1 => exact h.1 _ (List.getElem_mem _)
    | i + 1, j + 1 =>
      exact allPairs_spec g l h.2 i j (by omega) (by simpa using hj)

lemma allTriples_spec {α : Type} (f : α → α → α → Bool) :
    ∀ l : List α, allTriples f l = true →
      ∀ i j k (hij : i < j) (hjk : j < k) (hk : k < l.length),
        f l[i] l[j] l[k] = true
  | [], _ => by intro i j k _ _ hk; simp at hk
  | a :: l, h => by
    simp only [allTriples, Bool.and_eq_true] at h
    intro i j k hij hjk hk
    match i, j, k with
    | 0, j + 1, k + 1 =>
      exact allPairs_spec (f a) l h.1 j k (by omega) (by simpa using hk)
    | i + 1, j + 1, k + 1 =>
      exact allTriples_spec f l h.2 i j k (by omega) (by omega) (by simpa using hk)

/-- The point of the plane that `(x, y)` over `D` stands for. -/
noncomputable def toPlane (D : ℕ) (p : ℤ × ℤ) : Plane :=
  !₂[(p.1 : ℝ) / D, (p.2 : ℝ) / D]

lemma area_toPlane (D : ℕ) (hD : 0 < D) (a b c : ℤ × ℤ) :
    area (toPlane D a) (toPlane D b) (toPlane D c) = |(idet a b c : ℝ)| / (2 * D ^ 2) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  simp only [area, toPlane, idet, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_sub, Int.cast_mul]
  rw [show ((b.1 : ℝ) / D - a.1 / D) * (c.2 / D - a.2 / D) - (c.1 / D - a.1 / D) * (b.2 / D - a.2 / D)
      = ((b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)) / D ^ 2 by
        field_simp]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < D ^ 2)]
  field_simp

/-- The area of a triangle doesn't depend on the order of its vertices. -/
lemma area_swap12 (p q r : Plane) : area q p r = area p q r := by
  unfold area; rw [← abs_neg]; congr 1; ring_nf
lemma area_swap23 (p q r : Plane) : area p r q = area p q r := by
  unfold area; rw [← abs_neg]; congr 1; ring_nf

/-- If `a ≤ area (x i) (x j) (x k)` for all `i < j < k`, then for all distinct
`i, j, k`. -/
lemma of_sorted {n : ℕ} (x : Fin n → Plane) (a : ℝ)
    (h : ∀ i j k : Fin n, i < j → j < k → a ≤ area (x i) (x j) (x k)) :
    ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → a ≤ area (x i) (x j) (x k) := by
  intro i j k hij hjk hik
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
    rcases lt_or_gt_of_ne hik with h3 | h3
  · exact h i j k h1 h2
  · exact absurd (h1.trans h2) (not_lt.mpr h3.le)
  · rw [← area_swap23]; exact h i k j h3 h2
  · rw [← area_swap23, ← area_swap12]; exact h k i j h3 h1
  · rw [← area_swap12]; exact h j i k h1 h3
  · rw [← area_swap12, ← area_swap23]; exact h j k i h2 h3
  · exact absurd (h2.trans h1) (not_lt.mpr h3.le)
  · rw [← area_swap12, ← area_swap23, ← area_swap12]; exact h k j i h2 h1

/-- An accepted list of `n` points in the square gives `H(n) ≥ num / den`. -/
theorem checkSquare_sound (n D : ℕ) (pts : List (ℤ × ℤ)) (num den : ℕ)
    (hlen : pts.length = n) (hden : 0 < den) (h : checkSquare D pts num den = true) :
    LowerBound unitSquare n ((num : ℝ) / den) := by
  simp only [checkSquare, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hD, hin⟩, htri⟩ := h
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  refine ⟨fun i => toPlane D (pts[i.1]'(by rw [hlen]; exact i.2)), ?_, ?_⟩
  · intro i
    have := hin _ (List.getElem_mem (h := by rw [hlen]; exact i.2))
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
    simp only [unitSquare, Set.mem_ofPred_eq, toPlane, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine ⟨div_nonneg (by exact_mod_cast h1) hD'.le, ?_, div_nonneg (by exact_mod_cast h3) hD'.le,
      ?_⟩ <;> rw [div_le_one hD'] <;> exact_mod_cast (by assumption)
  · apply of_sorted
    intro i j k hij hjk
    have := allTriples_spec _ pts htri i j k hij hjk (by omega)
    simp only [decide_eq_true_eq] at this
    rw [area_toPlane D hD, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ hden']
    have : ((2 * (num : ℤ) * D ^ 2 : ℤ) : ℝ) ≤ ((den * |idet _ _ _| : ℤ) : ℝ) :=
      Int.cast_le.mpr this
    push_cast at this
    linarith

/-- An accepted list of `n` points in the triangle gives `Δ(n) ≥ num / den`. -/
theorem checkTriangle_sound (n D : ℕ) (pts : List (ℤ × ℤ)) (num den : ℕ)
    (hlen : pts.length = n) (hden : 0 < den) (h : checkTriangle D pts num den = true) :
    LowerBound unitTriangle n ((num : ℝ) / den / 2) := by
  simp only [checkTriangle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hD, hin⟩, htri⟩ := h
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  refine ⟨fun i => toPlane D (pts[i.1]'(by rw [hlen]; exact i.2)), ?_, ?_⟩
  · intro i
    have := hin _ (List.getElem_mem (h := by rw [hlen]; exact i.2))
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    simp only [unitTriangle, Set.mem_ofPred_eq, toPlane, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine ⟨div_nonneg (by exact_mod_cast h1) hD'.le, div_nonneg (by exact_mod_cast h2) hD'.le, ?_⟩
    rw [← add_div, div_le_one hD']
    exact_mod_cast h3
  · apply of_sorted
    intro i j k hij hjk
    have := allTriples_spec _ pts htri i j k hij hjk (by omega)
    simp only [decide_eq_true_eq] at this
    rw [area_toPlane D hD, div_div, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    have : (((num : ℤ) * D ^ 2 : ℤ) : ℝ) ≤ ((den * |idet _ _ _| : ℤ) : ℝ) :=
      Int.cast_le.mpr this
    push_cast at this
    nlinarith

/-! ## Examples: known configurations with rational coordinates -/

/-- Goldberg's 11 points on a grid of step `1/18` (`heilbronn-square-11`,
from Stead's table): `H(11) ≥ 1/27`. -/
theorem square_11 : SquareRadicalLowerBound 11 [(1, 1)] 27 := by
  have h := checkSquare_sound 11 18
    [(6, 0), (12, 0), (0, 4), (18, 4), (6, 8), (12, 8), (0, 12), (18, 12), (9, 14),
      (3, 18), (15, 18)] 1 27 rfl (by norm_num) (by decide)
  simpa [SquareRadicalLowerBound, radical] using h

/-- The vertices and the centroid, on a grid of step `1/3`: `Δ(4) ≥ 1/3`. -/
theorem triangle_4 : TriangleRadicalLowerBound 4 [(1, 1)] 3 := by
  have h := checkTriangle_sound 4 3 [(0, 0), (3, 0), (0, 3), (1, 1)] 1 3 rfl (by norm_num)
    (by decide)
  simpa [TriangleRadicalLowerBound, radical] using h

end LeapsInBounds.Proofs.HeilbronnCheck
