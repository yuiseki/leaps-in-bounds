module

public import LeapsInBounds.Statements.RectilinearCrossing
import Mathlib.Tactic

/-!
# The rectilinear crossing numbers of `K₅` and `K₆`

- `cr̄(K₅) ≥ 1` (Klein's theorem): among five points with no three on a line,
  two disjoint pairs span crossing segments.
- `cr̄(K₆) ≥ 3`: each of the six ways of leaving out one vertex leaves five
  points with a crossing pair, and a crossing pair, which has four ends, is
  found this way for at most two of the six.

Both match the known drawings, so `cr̄(K₅) = 1` and `cr̄(K₆) = 3`.

The proof of Klein's theorem reduces it to signs. Write `D p i j k` for twice
the signed area of the triangle `p i, p j, p k` (the orientation determinant),
nonzero for distinct indices by general position. The three-term
Grassmann–Plücker identity
`D a b c * D a d e - D a b d * D a c e + D a b e * D a c d = 0` holds for any
five points, so its three terms, all nonzero, do not have a common sign. Two
segments `ab`, `cd` cross when `c, d` are on opposite sides of the line `ab`
and `a, b` on opposite sides of the line `cd` (an explicit common point is
given). `klein_bool` checks, over all `2^10` sign assignments to the ten
triples, that the five sign conditions force such a pair.
-/

public section

namespace LeapsInBounds.Proofs.RectilinearCrossingSmall

open LeapsInBounds RectilinearCrossing

/-- Twice the signed area of the triangle `p i, p j, p k`. -/
@[expose] noncomputable def D {n : ℕ} (p : Fin n → ℝ × ℝ) (i j k : Fin n) : ℝ :=
  ((p j).1 - (p i).1) * ((p k).2 - (p i).2) - ((p k).1 - (p i).1) * ((p j).2 - (p i).2)

/-- The sign of a real number, as a boolean. -/
@[expose] noncomputable def sg (x : ℝ) : Bool := decide (0 < x)

/-- Three nonzero terms with sum 0 don't all have the same sign. -/
@[expose] def gpClause (t₁ t₂ t₃ : Bool) : Bool := !(t₁ && t₂ && t₃) && !(!t₁ && !t₂ && !t₃)

/-- Two pairs of opposite signs: `c, d` on opposite sides of `ab`, and `a, b`
on opposite sides of `cd`. -/
@[expose] def crossCond (u v w z : Bool) : Bool := (u != v) && (w != z)

lemma sg_neg {x : ℝ} (hx : x ≠ 0) : sg (-x) = !sg x := by
  unfold sg
  rcases lt_or_gt_of_ne hx with h | h
  · simp [h.le, neg_pos.mpr h]
  · simp [h, not_lt.mpr (neg_nonpos.mpr h.le)]

lemma sg_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : sg (x * y) = (sg x == sg y) := by
  unfold sg
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with k | k
  · simp [mul_pos_of_neg_of_neg h k, not_lt.mpr h.le, not_lt.mpr k.le]
  · simp [not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h.le k.le), not_lt.mpr h.le, k]
  · simp [not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos h.le k.le), h, not_lt.mpr k.le]
  · simp [mul_pos h k, h, k]

lemma gp_bool {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (h : u + v + w = 0) :
    gpClause (sg u) (sg v) (sg w) = true := by
  unfold gpClause sg
  rcases lt_or_gt_of_ne hu with a | a <;> rcases lt_or_gt_of_ne hv with b | b <;>
    rcases lt_or_gt_of_ne hw with c | c <;>
    simp [a, b, c, not_lt.mpr a.le, not_lt.mpr b.le, not_lt.mpr c.le] <;> linarith

/-- The three-term Grassmann–Plücker relation, as a sign condition. -/
lemma gp_of {n : ℕ} (p : Fin n → ℝ × ℝ) (a b c d e : Fin n) (h₁ : D p a b c ≠ 0)
    (h₂ : D p a d e ≠ 0) (h₃ : D p a b d ≠ 0) (h₄ : D p a c e ≠ 0) (h₅ : D p a b e ≠ 0)
    (h₆ : D p a c d ≠ 0) :
    gpClause (sg (D p a b c) == sg (D p a d e)) (!(sg (D p a b d) == sg (D p a c e)))
      (sg (D p a b e) == sg (D p a c d)) = true := by
  have id : D p a b c * D p a d e + -(D p a b d * D p a c e) + D p a b e * D p a c d = 0 := by
    unfold D; ring
  have := gp_bool (mul_ne_zero h₁ h₂) (neg_ne_zero.mpr (mul_ne_zero h₃ h₄))
    (mul_ne_zero h₅ h₆) id
  rwa [sg_neg (mul_ne_zero h₃ h₄), sg_mul h₁ h₂, sg_mul h₃ h₄, sg_mul h₅ h₆] at this

lemma neg_of_sg_ne {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h : (sg x != sg y) = true) :
    x * y < 0 := by
  have : sg (x * y) = false := by
    rw [sg_mul hx hy]; simpa using h
  unfold sg at this
  simp only [decide_eq_false_iff_not, not_lt] at this
  exact lt_of_le_of_ne this (mul_ne_zero hx hy)

/-- Segments `ab` and `cd` meet when each separates the ends of the other. -/
lemma cross_of {n : ℕ} (p : Fin n → ℝ × ℝ) (a b c d : Fin n) (h₁ : D p a b c ≠ 0)
    (h₂ : D p a b d ≠ 0) (h₃ : D p c d a ≠ 0) (h₄ : D p c d b ≠ 0)
    (h : crossCond (sg (D p a b c)) (sg (D p a b d)) (sg (D p c d a)) (sg (D p c d b)) = true) :
    (segment ℝ (p a) (p b) ∩ segment ℝ (p c) (p d)).Nonempty := by
  unfold crossCond at h
  simp only [Bool.and_eq_true] at h
  have hd := neg_of_sg_ne h₁ h₂ h.1
  have he := neg_of_sg_ne h₃ h₄ h.2
  set d₁ := D p a b c
  set d₂ := D p a b d
  set e₁ := D p c d a
  set e₂ := D p c d b
  have rel : e₁ - e₂ = -(d₁ - d₂) := by
    simp only [d₁, d₂, e₁, e₂, D]; ring
  have hden : d₁ - d₂ ≠ 0 := by
    intro h0
    have : d₁ = d₂ := by linarith
    rw [this] at hd; nlinarith [sq_nonneg d₂]
  have hden' : e₁ - e₂ ≠ 0 := by rw [rel]; exact neg_ne_zero.mpr hden
  -- the parameters along the two segments, both in [0, 1]
  set t := e₁ / (e₁ - e₂)
  set s := d₁ / (d₁ - d₂)
  have unit : ∀ {x y : ℝ}, x * y < 0 → 0 ≤ x / (x - y) ∧ 0 ≤ 1 - x / (x - y) := by
    intro x y hxy
    have hxy' : x - y ≠ 0 := by
      intro h0
      have : x = y := by linarith
      rw [this] at hxy; nlinarith [sq_nonneg y]
    have : 1 - x / (x - y) = -y / (x - y) := by field_simp; ring
    rw [this]
    rcases lt_or_gt_of_ne hxy' with k | k
    · constructor
      · apply div_nonneg_of_nonpos <;> nlinarith
      · apply div_nonneg_of_nonpos <;> nlinarith
    · constructor
      · apply div_nonneg <;> nlinarith
      · apply div_nonneg <;> nlinarith
  obtain ⟨ht0, ht1⟩ := unit he
  obtain ⟨hs0, hs1⟩ := unit hd
  refine ⟨(1 - t) • p a + t • p b, ⟨1 - t, t, ht1, ht0, by ring, rfl⟩,
    ⟨1 - s, s, hs1, hs0, by ring, ?_⟩⟩
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, t, s]
    field_simp
    simp only [d₁, d₂, e₁, e₂, D] at rel ⊢
    linear_combination (0 : ℝ) * rel
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, t, s]
    field_simp
    simp only [d₁, d₂, e₁, e₂, D] at rel ⊢
    linear_combination (0 : ℝ) * rel

/-- The finite core of Klein's theorem: every assignment of orientations to
the ten triples of five points that satisfies the five three-term
Grassmann–Plücker sign conditions has two disjoint pairs whose segments
cross (checked over all `2^10` assignments). -/
theorem klein_bool : ∀ s012 s013 s014 s023 s024 s034 s123 s124 s134 s234 : Bool,
    gpClause (s012 == s034) (!(s013 == s024)) (s014 == s023) = true →
    gpClause ((!s012) == s134) (!((!s013) == s124)) ((!s014) == s123) = true →
    gpClause (s012 == s234) (!((!s023) == (!s124))) ((!s024) == (!s123)) = true →
    gpClause (s013 == (!s234)) (!(s023 == (!s134))) ((!s034) == s123) = true →
    gpClause (s014 == s234) (!(s024 == s134)) (s034 == s124) = true →
    (crossCond s012 s013 s023 s123 ||
      (crossCond s012 s014 s024 s124 ||
      (crossCond s013 s014 s034 s134 ||
      (crossCond (!s012) s023 s013 (!s123) ||
      (crossCond (!s012) s024 s014 (!s124) ||
      (crossCond s023 s024 s034 s234 ||
      (crossCond (!s013) (!s023) s012 s123 ||
      (crossCond (!s013) s034 s014 (!s134) ||
      (crossCond (!s023) s034 s024 (!s234) ||
      (crossCond (!s014) (!s024) s012 s124 ||
      (crossCond (!s014) (!s034) s013 s134 ||
      (crossCond (!s024) (!s034) s023 s234 ||
      (crossCond s123 s124 s134 s234 ||
      (crossCond (!s123) s134 s124 (!s234) ||
      (crossCond (!s124) (!s134) s123 s234))))))))))))))) = true := by
  decide

set_option maxHeartbeats 2000000 in
/-- Klein's theorem: among five points with no three on a line, two disjoint
pairs span crossing segments. -/
theorem klein (p : Fin 5 → ℝ × ℝ)
    (hp : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → D p i j k ≠ 0) :
    ∃ a b c d : Fin 5, a < b ∧ c < d ∧ a < c ∧ b ≠ c ∧ b ≠ d ∧
      (segment ℝ (p a) (p b) ∩ segment ℝ (p c) (p d)).Nonempty := by
  have r021 : sg (D p 0 2 1) = !sg (D p 0 1 2) := by
    rw [show D p 0 2 1 = -D p 0 1 2 by unfold D; ring, sg_neg (hp 0 1 2 (by decide) (by decide) (by decide))]
  have r031 : sg (D p 0 3 1) = !sg (D p 0 1 3) := by
    rw [show D p 0 3 1 = -D p 0 1 3 by unfold D; ring, sg_neg (hp 0 1 3 (by decide) (by decide) (by decide))]
  have r032 : sg (D p 0 3 2) = !sg (D p 0 2 3) := by
    rw [show D p 0 3 2 = -D p 0 2 3 by unfold D; ring, sg_neg (hp 0 2 3 (by decide) (by decide) (by decide))]
  have r041 : sg (D p 0 4 1) = !sg (D p 0 1 4) := by
    rw [show D p 0 4 1 = -D p 0 1 4 by unfold D; ring, sg_neg (hp 0 1 4 (by decide) (by decide) (by decide))]
  have r042 : sg (D p 0 4 2) = !sg (D p 0 2 4) := by
    rw [show D p 0 4 2 = -D p 0 2 4 by unfold D; ring, sg_neg (hp 0 2 4 (by decide) (by decide) (by decide))]
  have r043 : sg (D p 0 4 3) = !sg (D p 0 3 4) := by
    rw [show D p 0 4 3 = -D p 0 3 4 by unfold D; ring, sg_neg (hp 0 3 4 (by decide) (by decide) (by decide))]
  have r102 : sg (D p 1 0 2) = !sg (D p 0 1 2) := by
    rw [show D p 1 0 2 = -D p 0 1 2 by unfold D; ring, sg_neg (hp 0 1 2 (by decide) (by decide) (by decide))]
  have r103 : sg (D p 1 0 3) = !sg (D p 0 1 3) := by
    rw [show D p 1 0 3 = -D p 0 1 3 by unfold D; ring, sg_neg (hp 0 1 3 (by decide) (by decide) (by decide))]
  have r104 : sg (D p 1 0 4) = !sg (D p 0 1 4) := by
    rw [show D p 1 0 4 = -D p 0 1 4 by unfold D; ring, sg_neg (hp 0 1 4 (by decide) (by decide) (by decide))]
  have r120 : sg (D p 1 2 0) = sg (D p 0 1 2) := by
    rw [show D p 1 2 0 = D p 0 1 2 by unfold D; ring]
  have r130 : sg (D p 1 3 0) = sg (D p 0 1 3) := by
    rw [show D p 1 3 0 = D p 0 1 3 by unfold D; ring]
  have r132 : sg (D p 1 3 2) = !sg (D p 1 2 3) := by
    rw [show D p 1 3 2 = -D p 1 2 3 by unfold D; ring, sg_neg (hp 1 2 3 (by decide) (by decide) (by decide))]
  have r140 : sg (D p 1 4 0) = sg (D p 0 1 4) := by
    rw [show D p 1 4 0 = D p 0 1 4 by unfold D; ring]
  have r142 : sg (D p 1 4 2) = !sg (D p 1 2 4) := by
    rw [show D p 1 4 2 = -D p 1 2 4 by unfold D; ring, sg_neg (hp 1 2 4 (by decide) (by decide) (by decide))]
  have r143 : sg (D p 1 4 3) = !sg (D p 1 3 4) := by
    rw [show D p 1 4 3 = -D p 1 3 4 by unfold D; ring, sg_neg (hp 1 3 4 (by decide) (by decide) (by decide))]
  have r201 : sg (D p 2 0 1) = sg (D p 0 1 2) := by
    rw [show D p 2 0 1 = D p 0 1 2 by unfold D; ring]
  have r203 : sg (D p 2 0 3) = !sg (D p 0 2 3) := by
    rw [show D p 2 0 3 = -D p 0 2 3 by unfold D; ring, sg_neg (hp 0 2 3 (by decide) (by decide) (by decide))]
  have r204 : sg (D p 2 0 4) = !sg (D p 0 2 4) := by
    rw [show D p 2 0 4 = -D p 0 2 4 by unfold D; ring, sg_neg (hp 0 2 4 (by decide) (by decide) (by decide))]
  have r213 : sg (D p 2 1 3) = !sg (D p 1 2 3) := by
    rw [show D p 2 1 3 = -D p 1 2 3 by unfold D; ring, sg_neg (hp 1 2 3 (by decide) (by decide) (by decide))]
  have r214 : sg (D p 2 1 4) = !sg (D p 1 2 4) := by
    rw [show D p 2 1 4 = -D p 1 2 4 by unfold D; ring, sg_neg (hp 1 2 4 (by decide) (by decide) (by decide))]
  have r230 : sg (D p 2 3 0) = sg (D p 0 2 3) := by
    rw [show D p 2 3 0 = D p 0 2 3 by unfold D; ring]
  have r231 : sg (D p 2 3 1) = sg (D p 1 2 3) := by
    rw [show D p 2 3 1 = D p 1 2 3 by unfold D; ring]
  have r240 : sg (D p 2 4 0) = sg (D p 0 2 4) := by
    rw [show D p 2 4 0 = D p 0 2 4 by unfold D; ring]
  have r241 : sg (D p 2 4 1) = sg (D p 1 2 4) := by
    rw [show D p 2 4 1 = D p 1 2 4 by unfold D; ring]
  have r243 : sg (D p 2 4 3) = !sg (D p 2 3 4) := by
    rw [show D p 2 4 3 = -D p 2 3 4 by unfold D; ring, sg_neg (hp 2 3 4 (by decide) (by decide) (by decide))]
  have r301 : sg (D p 3 0 1) = sg (D p 0 1 3) := by
    rw [show D p 3 0 1 = D p 0 1 3 by unfold D; ring]
  have r302 : sg (D p 3 0 2) = sg (D p 0 2 3) := by
    rw [show D p 3 0 2 = D p 0 2 3 by unfold D; ring]
  have r304 : sg (D p 3 0 4) = !sg (D p 0 3 4) := by
    rw [show D p 3 0 4 = -D p 0 3 4 by unfold D; ring, sg_neg (hp 0 3 4 (by decide) (by decide) (by decide))]
  have r312 : sg (D p 3 1 2) = sg (D p 1 2 3) := by
    rw [show D p 3 1 2 = D p 1 2 3 by unfold D; ring]
  have r314 : sg (D p 3 1 4) = !sg (D p 1 3 4) := by
    rw [show D p 3 1 4 = -D p 1 3 4 by unfold D; ring, sg_neg (hp 1 3 4 (by decide) (by decide) (by decide))]
  have r324 : sg (D p 3 2 4) = !sg (D p 2 3 4) := by
    rw [show D p 3 2 4 = -D p 2 3 4 by unfold D; ring, sg_neg (hp 2 3 4 (by decide) (by decide) (by decide))]
  have r340 : sg (D p 3 4 0) = sg (D p 0 3 4) := by
    rw [show D p 3 4 0 = D p 0 3 4 by unfold D; ring]
  have r341 : sg (D p 3 4 1) = sg (D p 1 3 4) := by
    rw [show D p 3 4 1 = D p 1 3 4 by unfold D; ring]
  have r342 : sg (D p 3 4 2) = sg (D p 2 3 4) := by
    rw [show D p 3 4 2 = D p 2 3 4 by unfold D; ring]
  have r401 : sg (D p 4 0 1) = sg (D p 0 1 4) := by
    rw [show D p 4 0 1 = D p 0 1 4 by unfold D; ring]
  have r402 : sg (D p 4 0 2) = sg (D p 0 2 4) := by
    rw [show D p 4 0 2 = D p 0 2 4 by unfold D; ring]
  have r403 : sg (D p 4 0 3) = sg (D p 0 3 4) := by
    rw [show D p 4 0 3 = D p 0 3 4 by unfold D; ring]
  have r412 : sg (D p 4 1 2) = sg (D p 1 2 4) := by
    rw [show D p 4 1 2 = D p 1 2 4 by unfold D; ring]
  have r413 : sg (D p 4 1 3) = sg (D p 1 3 4) := by
    rw [show D p 4 1 3 = D p 1 3 4 by unfold D; ring]
  have r423 : sg (D p 4 2 3) = sg (D p 2 3 4) := by
    rw [show D p 4 2 3 = D p 2 3 4 by unfold D; ring]
  have g0 := gp_of p 0 1 2 3 4 (hp 0 1 2 (by decide) (by decide) (by decide)) (hp 0 3 4 (by decide) (by decide) (by decide)) (hp 0 1 3 (by decide) (by decide) (by decide))
    (hp 0 2 4 (by decide) (by decide) (by decide)) (hp 0 1 4 (by decide) (by decide) (by decide)) (hp 0 2 3 (by decide) (by decide) (by decide))
  have g1 := gp_of p 1 0 2 3 4 (hp 1 0 2 (by decide) (by decide) (by decide)) (hp 1 3 4 (by decide) (by decide) (by decide)) (hp 1 0 3 (by decide) (by decide) (by decide))
    (hp 1 2 4 (by decide) (by decide) (by decide)) (hp 1 0 4 (by decide) (by decide) (by decide)) (hp 1 2 3 (by decide) (by decide) (by decide))
  rw [r102, r103, r104] at g1
  have g2 := gp_of p 2 0 1 3 4 (hp 2 0 1 (by decide) (by decide) (by decide)) (hp 2 3 4 (by decide) (by decide) (by decide)) (hp 2 0 3 (by decide) (by decide) (by decide))
    (hp 2 1 4 (by decide) (by decide) (by decide)) (hp 2 0 4 (by decide) (by decide) (by decide)) (hp 2 1 3 (by decide) (by decide) (by decide))
  rw [r201, r203, r214, r204, r213] at g2
  have g3 := gp_of p 3 0 1 2 4 (hp 3 0 1 (by decide) (by decide) (by decide)) (hp 3 2 4 (by decide) (by decide) (by decide)) (hp 3 0 2 (by decide) (by decide) (by decide))
    (hp 3 1 4 (by decide) (by decide) (by decide)) (hp 3 0 4 (by decide) (by decide) (by decide)) (hp 3 1 2 (by decide) (by decide) (by decide))
  rw [r301, r324, r302, r314, r304, r312] at g3
  have g4 := gp_of p 4 0 1 2 3 (hp 4 0 1 (by decide) (by decide) (by decide)) (hp 4 2 3 (by decide) (by decide) (by decide)) (hp 4 0 2 (by decide) (by decide) (by decide))
    (hp 4 1 3 (by decide) (by decide) (by decide)) (hp 4 0 3 (by decide) (by decide) (by decide)) (hp 4 1 2 (by decide) (by decide) (by decide))
  rw [r401, r423, r402, r413, r403, r412] at g4
  have key := klein_bool (sg (D p 0 1 2)) (sg (D p 0 1 3)) (sg (D p 0 1 4)) (sg (D p 0 2 3)) (sg (D p 0 2 4)) (sg (D p 0 3 4)) (sg (D p 1 2 3)) (sg (D p 1 2 4)) (sg (D p 1 3 4)) (sg (D p 2 3 4)) g0 g1 g2 g3 g4
  have c0 := cross_of p 0 1 2 3 (hp 0 1 2 (by decide) (by decide) (by decide)) (hp 0 1 3 (by decide) (by decide) (by decide)) (hp 2 3 0 (by decide) (by decide) (by decide)) (hp 2 3 1 (by decide) (by decide) (by decide))
  rw [r230, r231] at c0
  have c1 := cross_of p 0 1 2 4 (hp 0 1 2 (by decide) (by decide) (by decide)) (hp 0 1 4 (by decide) (by decide) (by decide)) (hp 2 4 0 (by decide) (by decide) (by decide)) (hp 2 4 1 (by decide) (by decide) (by decide))
  rw [r240, r241] at c1
  have c2 := cross_of p 0 1 3 4 (hp 0 1 3 (by decide) (by decide) (by decide)) (hp 0 1 4 (by decide) (by decide) (by decide)) (hp 3 4 0 (by decide) (by decide) (by decide)) (hp 3 4 1 (by decide) (by decide) (by decide))
  rw [r340, r341] at c2
  have c3 := cross_of p 0 2 1 3 (hp 0 2 1 (by decide) (by decide) (by decide)) (hp 0 2 3 (by decide) (by decide) (by decide)) (hp 1 3 0 (by decide) (by decide) (by decide)) (hp 1 3 2 (by decide) (by decide) (by decide))
  rw [r021, r130, r132] at c3
  have c4 := cross_of p 0 2 1 4 (hp 0 2 1 (by decide) (by decide) (by decide)) (hp 0 2 4 (by decide) (by decide) (by decide)) (hp 1 4 0 (by decide) (by decide) (by decide)) (hp 1 4 2 (by decide) (by decide) (by decide))
  rw [r021, r140, r142] at c4
  have c5 := cross_of p 0 2 3 4 (hp 0 2 3 (by decide) (by decide) (by decide)) (hp 0 2 4 (by decide) (by decide) (by decide)) (hp 3 4 0 (by decide) (by decide) (by decide)) (hp 3 4 2 (by decide) (by decide) (by decide))
  rw [r340, r342] at c5
  have c6 := cross_of p 0 3 1 2 (hp 0 3 1 (by decide) (by decide) (by decide)) (hp 0 3 2 (by decide) (by decide) (by decide)) (hp 1 2 0 (by decide) (by decide) (by decide)) (hp 1 2 3 (by decide) (by decide) (by decide))
  rw [r031, r032, r120] at c6
  have c7 := cross_of p 0 3 1 4 (hp 0 3 1 (by decide) (by decide) (by decide)) (hp 0 3 4 (by decide) (by decide) (by decide)) (hp 1 4 0 (by decide) (by decide) (by decide)) (hp 1 4 3 (by decide) (by decide) (by decide))
  rw [r031, r140, r143] at c7
  have c8 := cross_of p 0 3 2 4 (hp 0 3 2 (by decide) (by decide) (by decide)) (hp 0 3 4 (by decide) (by decide) (by decide)) (hp 2 4 0 (by decide) (by decide) (by decide)) (hp 2 4 3 (by decide) (by decide) (by decide))
  rw [r032, r240, r243] at c8
  have c9 := cross_of p 0 4 1 2 (hp 0 4 1 (by decide) (by decide) (by decide)) (hp 0 4 2 (by decide) (by decide) (by decide)) (hp 1 2 0 (by decide) (by decide) (by decide)) (hp 1 2 4 (by decide) (by decide) (by decide))
  rw [r041, r042, r120] at c9
  have c10 := cross_of p 0 4 1 3 (hp 0 4 1 (by decide) (by decide) (by decide)) (hp 0 4 3 (by decide) (by decide) (by decide)) (hp 1 3 0 (by decide) (by decide) (by decide)) (hp 1 3 4 (by decide) (by decide) (by decide))
  rw [r041, r043, r130] at c10
  have c11 := cross_of p 0 4 2 3 (hp 0 4 2 (by decide) (by decide) (by decide)) (hp 0 4 3 (by decide) (by decide) (by decide)) (hp 2 3 0 (by decide) (by decide) (by decide)) (hp 2 3 4 (by decide) (by decide) (by decide))
  rw [r042, r043, r230] at c11
  have c12 := cross_of p 1 2 3 4 (hp 1 2 3 (by decide) (by decide) (by decide)) (hp 1 2 4 (by decide) (by decide) (by decide)) (hp 3 4 1 (by decide) (by decide) (by decide)) (hp 3 4 2 (by decide) (by decide) (by decide))
  rw [r341, r342] at c12
  have c13 := cross_of p 1 3 2 4 (hp 1 3 2 (by decide) (by decide) (by decide)) (hp 1 3 4 (by decide) (by decide) (by decide)) (hp 2 4 1 (by decide) (by decide) (by decide)) (hp 2 4 3 (by decide) (by decide) (by decide))
  rw [r132, r241, r243] at c13
  have c14 := cross_of p 1 4 2 3 (hp 1 4 2 (by decide) (by decide) (by decide)) (hp 1 4 3 (by decide) (by decide) (by decide)) (hp 2 3 1 (by decide) (by decide) (by decide)) (hp 2 3 4 (by decide) (by decide) (by decide))
  rw [r142, r143, r231] at c14
  simp only [Bool.or_eq_true] at key
  rcases key with h | key
  · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, c0 h⟩
  rcases key with h | key
  · exact ⟨0, 1, 2, 4, by decide, by decide, by decide, by decide, by decide, c1 h⟩
  rcases key with h | key
  · exact ⟨0, 1, 3, 4, by decide, by decide, by decide, by decide, by decide, c2 h⟩
  rcases key with h | key
  · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, c3 h⟩
  rcases key with h | key
  · exact ⟨0, 2, 1, 4, by decide, by decide, by decide, by decide, by decide, c4 h⟩
  rcases key with h | key
  · exact ⟨0, 2, 3, 4, by decide, by decide, by decide, by decide, by decide, c5 h⟩
  rcases key with h | key
  · exact ⟨0, 3, 1, 2, by decide, by decide, by decide, by decide, by decide, c6 h⟩
  rcases key with h | key
  · exact ⟨0, 3, 1, 4, by decide, by decide, by decide, by decide, by decide, c7 h⟩
  rcases key with h | key
  · exact ⟨0, 3, 2, 4, by decide, by decide, by decide, by decide, by decide, c8 h⟩
  rcases key with h | key
  · exact ⟨0, 4, 1, 2, by decide, by decide, by decide, by decide, by decide, c9 h⟩
  rcases key with h | key
  · exact ⟨0, 4, 1, 3, by decide, by decide, by decide, by decide, by decide, c10 h⟩
  rcases key with h | key
  · exact ⟨0, 4, 2, 3, by decide, by decide, by decide, by decide, by decide, c11 h⟩
  rcases key with h | key
  · exact ⟨1, 2, 3, 4, by decide, by decide, by decide, by decide, by decide, c12 h⟩
  rcases key with h | key
  · exact ⟨1, 3, 2, 4, by decide, by decide, by decide, by decide, by decide, c13 h⟩
  exact ⟨1, 4, 2, 3, by decide, by decide, by decide, by decide, by decide, c14 key⟩

/-- Three points whose orientation determinant vanishes are on a line. -/
lemma collinear_of_D_eq_zero {n : ℕ} (p : Fin n → ℝ × ℝ) (i j k : Fin n)
    (h : D p i j k = 0) : Collinear ℝ ({p i, p j, p k} : Set (ℝ × ℝ)) := by
  by_cases hij : p i = p j
  · rw [hij, Set.insert_eq_of_mem (by simp)]
    exact collinear_pair ℝ _ _
  rw [collinear_iff_of_mem (p₀ := p i) (by simp)]
  refine ⟨p j - p i, ?_⟩
  have hv : p j - p i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · unfold D at h
    simp only [vadd_eq_add]
    by_cases h1 : (p j).1 - (p i).1 = 0
    · have h2 : (p j).2 - (p i).2 ≠ 0 := by
        intro h2; apply hv; ext <;> simp [h1, h2]
      have hk : (p k).1 - (p i).1 = 0 := by
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at h
        rcases mul_eq_zero.mp h with h3 | h3
        · exact h3
        · exact absurd h3 h2
      refine ⟨((p k).2 - (p i).2) / ((p j).2 - (p i).2), ?_⟩
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        rw [h1]; linarith
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        rw [div_mul_cancel₀ _ h2]; ring
    · refine ⟨((p k).1 - (p i).1) / ((p j).1 - (p i).1), ?_⟩
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        rw [div_mul_cancel₀ _ h1]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        have e : ((p k).1 - (p i).1) * ((p j).2 - (p i).2) =
            ((p k).2 - (p i).2) * ((p j).1 - (p i).1) := by linarith
        rw [div_mul_eq_mul_div, e, mul_div_assoc, div_self h1, mul_one]; ring

/-- In general position, every orientation determinant of distinct indices is
nonzero. -/
lemma D_ne_zero {n : ℕ} {p : Fin n → ℝ × ℝ} (hp : GeneralPosition p) :
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → D p i j k ≠ 0 :=
  fun i j k hij hik hjk h => hp.2 i j k hij hik hjk (collinear_of_D_eq_zero p i j k h)

lemma crossingPairs_finite {n : ℕ} (p : Fin n → ℝ × ℝ) : (crossingPairs p).Finite :=
  Set.toFinite _

/-- `cr̄(K₅) ≥ 1`. -/
theorem lower_5 : RectilinearCrossing.LowerBound 5 1 := by
  intro p hp
  obtain ⟨a, b, c, d, hab, hcd, hac, hbc, hbd, hx⟩ := klein p (D_ne_zero hp)
  have hmem : (a, b, c, d) ∈ crossingPairs p := ⟨hab, hcd, hac, hbc, hbd, hx⟩
  exact (Set.ncard_pos (crossingPairs_finite p)).mpr ⟨_, hmem⟩

/-- Leaving out one vertex of six leaves a crossing pair among the other five,
with ends listed in order. -/
lemma cross_avoiding (p : Fin 6 → ℝ × ℝ) (hp : GeneralPosition p) (v : Fin 6) :
    ∃ q ∈ crossingPairs p, q.1 ≠ v ∧ q.2.1 ≠ v ∧ q.2.2.1 ≠ v ∧ q.2.2.2 ≠ v := by
  let e : Fin 5 → Fin 6 := v.succAbove
  have he : StrictMono e := Fin.strictMono_succAbove v
  have hp' : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → D (p ∘ e) i j k ≠ 0 := fun i j k hij hik hjk =>
    D_ne_zero hp (e i) (e j) (e k) (he.injective.ne hij) (he.injective.ne hik)
      (he.injective.ne hjk)
  obtain ⟨a, b, c, d, hab, hcd, hac, hbc, hbd, hx⟩ := klein (p ∘ e) hp'
  exact ⟨(e a, e b, e c, e d), ⟨he hab, he hcd, he hac, he.injective.ne hbc,
    he.injective.ne hbd, hx⟩, Fin.succAbove_ne v a, Fin.succAbove_ne v b,
    Fin.succAbove_ne v c, Fin.succAbove_ne v d⟩

/-- Four distinct vertices of six leave out two. -/
lemma card_avoid_le : ∀ a b c d : Fin 6, a < b → c < d → a < c → b ≠ c → b ≠ d →
    (Finset.univ.filter (fun v : Fin 6 => v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d)).card ≤ 2 := by
  decide

/-- `cr̄(K₆) ≥ 3`. -/
theorem lower_6 : RectilinearCrossing.LowerBound 6 3 := by
  intro p hp
  choose f hf using cross_avoiding p hp
  have hsub : (Finset.univ.image f : Set (Fin 6 × Fin 6 × Fin 6 × Fin 6)) ⊆
      crossingPairs p := by
    intro q hq
    obtain ⟨v, -, rfl⟩ := Finset.mem_coe.mp hq |> Finset.mem_image.mp
    exact (hf v).1
  -- each crossing pair is found for at most two left-out vertices
  have hcard : (Finset.univ : Finset (Fin 6)).card ≤ 2 * (Finset.univ.image f).card := by
    apply Finset.card_le_mul_card_image
    intro q hq
    obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨⟨h1, h2, h3, h4, h5, -⟩, -⟩ := hf v₀
    refine (Finset.card_le_card ?_).trans (card_avoid_le _ _ _ _ h1 h2 h3 h4 h5)
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨-, a, b, c, d⟩ := hf v
    rw [hv] at a b c d
    exact ⟨a.symm, b.symm, c.symm, d.symm⟩
  have h3 : 3 ≤ (Finset.univ.image f).card := by
    simp only [Finset.card_univ, Fintype.card_fin] at hcard; omega
  calc 3 ≤ (Finset.univ.image f).card := h3
    _ = (Finset.univ.image f : Set (Fin 6 × Fin 6 × Fin 6 × Fin 6)).ncard :=
      (Set.ncard_coe_finset _).symm
    _ ≤ (crossingPairs p).ncard := Set.ncard_le_ncard hsub (crossingPairs_finite p)

end LeapsInBounds.Proofs.RectilinearCrossingSmall
