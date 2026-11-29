module

public import LeapsInBounds.Proofs.RectilinearCrossingSmall
import Mathlib.Tactic

/-!
# Counting crossings from orientations, and a verified checker

- `sign_of_mem_segments`: if the segments `ab` and `cd` share a point, then
  `D a b c` and `D a b d` don't have the same strict sign.
- `crossing_iff`: for distinct ends in general position, the segments `ab`
  and `cd` meet exactly when each separates the ends of the other,
  `D a b c * D a b d < 0` and `D c d a * D c d b < 0`. So the crossings of a
  straight-line drawing of `Kₙ` are determined by the orientations of the
  triples alone.
- `collinear_iff_D_eq_zero`: three points are on a line exactly when their
  orientation determinant vanishes.
- For integer points, `checkGP` (general position) and `crossCount` (the
  number of crossing pairs, counted from integer orientations) are
  executable; `crossings_eq_crossCount` and `upperBound_of_check` turn them
  into `RectilinearCrossing.UpperBound`. The count runs over all `n⁴` index
  tuples, so in the kernel it suits small `n`.
-/

public section

namespace LeapsInBounds.Proofs.RectilinearCrossingCheck

open LeapsInBounds RectilinearCrossing RectilinearCrossingSmall

/-- Three points whose orientation determinant vanishes are on a line, and
conversely. -/
theorem collinear_iff_D_eq_zero {n : ℕ} (p : Fin n → ℝ × ℝ) (i j k : Fin n) :
    Collinear ℝ ({p i, p j, p k} : Set (ℝ × ℝ)) ↔ D p i j k = 0 := by
  refine ⟨fun h => ?_, collinear_of_D_eq_zero p i j k⟩
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  obtain ⟨r, hr⟩ := hv (p i) (by simp)
  obtain ⟨s, hs⟩ := hv (p j) (by simp)
  obtain ⟨t, ht⟩ := hv (p k) (by simp)
  unfold D
  rw [hr, hs, ht]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, vadd_eq_add, Prod.fst_add,
    Prod.snd_add]
  ring

/-- If the segments `ab` and `cd` share a point, `D a b c` and `D a b d` (both
nonzero) have opposite signs. -/
theorem sign_of_mem_segments {n : ℕ} (p : Fin n → ℝ × ℝ) (a b c d : Fin n)
    (hc : D p a b c ≠ 0) (hd : D p a b d ≠ 0)
    (h : (segment ℝ (p a) (p b) ∩ segment ℝ (p c) (p d)).Nonempty) :
    D p a b c * D p a b d < 0 := by
  obtain ⟨X, ⟨α, β, hα, hβ, hαβ, hX⟩, ⟨γ, δ, hγ, hδ, hγδ, hX'⟩⟩ := h
  -- X is on the line ab, and the orientation is affine in its third point
  have h1 : ((p b).1 - (p a).1) * (X.2 - (p a).2) - (X.1 - (p a).1) * ((p b).2 - (p a).2) = 0 := by
    rw [← hX]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have : α = 1 - β := by linarith
    subst this; ring
  have h2 : ((p b).1 - (p a).1) * (X.2 - (p a).2) - (X.1 - (p a).1) * ((p b).2 - (p a).2) =
      γ * D p a b c + δ * D p a b d := by
    rw [← hX']
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, D]
    have : γ = 1 - δ := by linarith
    subst this; ring
  rw [h1] at h2
  have hγ0 : 0 < γ := by
    rcases hγ.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at h2 hγδ
      have : δ = 1 := by linarith
      rw [this] at h2; apply hd; linarith
  have hδ0 : 0 < δ := by
    rcases hδ.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at h2 hγδ
      have : γ = 1 := by linarith
      rw [this] at h2; apply hc; linarith
  have hsq : 0 < D p a b d ^ 2 := by positivity
  have e : γ * (D p a b c * D p a b d) = -(δ * D p a b d ^ 2) := by
    linear_combination (-(D p a b d)) * h2
  have : γ * (D p a b c * D p a b d) < 0 := by rw [e]; nlinarith [mul_pos hδ0 hsq]
  exact neg_of_mul_neg_right this hγ0.le

lemma sg_ne_of_mul_neg {x y : ℝ} (h : x * y < 0) : (sg x != sg y) = true := by
  unfold sg
  rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp at h) with hx | hx
  · have : 0 < y := by nlinarith
    simp [not_lt.mpr hx.le, this]
  · have : y < 0 := by nlinarith
    simp [hx, not_lt.mpr this.le]

/-- **Crossings from orientations.** For distinct ends in general position,
the segments `ab` and `cd` meet exactly when each separates the ends of the
other. -/
theorem crossing_iff {n : ℕ} {p : Fin n → ℝ × ℝ} (hp : GeneralPosition p) {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (segment ℝ (p a) (p b) ∩ segment ℝ (p c) (p d)).Nonempty ↔
      D p a b c * D p a b d < 0 ∧ D p c d a * D p c d b < 0 := by
  have nz := D_ne_zero hp
  constructor
  · intro h
    refine ⟨sign_of_mem_segments p a b c d (nz _ _ _ hab hac hbc) (nz _ _ _ hab had hbd) h,
      sign_of_mem_segments p c d a b (nz _ _ _ hcd hac.symm had.symm)
        (nz _ _ _ hcd hbc.symm hbd.symm) (by rwa [Set.inter_comm])⟩
  · rintro ⟨h1, h2⟩
    refine cross_of p a b c d (nz _ _ _ hab hac hbc) (nz _ _ _ hab had hbd)
      (nz _ _ _ hcd hac.symm had.symm) (nz _ _ _ hcd hbc.symm hbd.symm) ?_
    simp [crossCond, sg_ne_of_mul_neg h1, sg_ne_of_mul_neg h2]

/-! ## Integer points -/

/-- Twice the signed area of an integer triangle. -/
@[expose] def idet {n : ℕ} (q : Fin n → ℤ × ℤ) (i j k : Fin n) : ℤ :=
  ((q j).1 - (q i).1) * ((q k).2 - (q i).2) - ((q k).1 - (q i).1) * ((q j).2 - (q i).2)

/-- The real points of integer points. -/
@[expose] noncomputable def real {n : ℕ} (q : Fin n → ℤ × ℤ) : Fin n → ℝ × ℝ :=
  fun i => (((q i).1 : ℝ), ((q i).2 : ℝ))

lemma D_real {n : ℕ} (q : Fin n → ℤ × ℤ) (i j k : Fin n) :
    D (real q) i j k = (idet q i j k : ℝ) := by
  simp [D, real, idet]

/-- General position of integer points, as a computation. -/
@[expose] def checkGP {n : ℕ} (q : Fin n → ℤ × ℤ) : Bool :=
  decide (∀ i j : Fin n, i < j → q i ≠ q j) &&
    decide (∀ i j k : Fin n, i < j → j < k → idet q i j k ≠ 0)

/-- The crossing condition on an ordered tuple `(a, b, c, d)`, from integer
orientations. -/
@[expose] def crossB {n : ℕ} (q : Fin n → ℤ × ℤ) (t : Fin n × Fin n × Fin n × Fin n) : Bool :=
  decide (t.1 < t.2.1 ∧ t.2.2.1 < t.2.2.2 ∧ t.1 < t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧
    t.2.1 ≠ t.2.2.2 ∧ idet q t.1 t.2.1 t.2.2.1 * idet q t.1 t.2.1 t.2.2.2 < 0 ∧
    idet q t.2.2.1 t.2.2.2 t.1 * idet q t.2.2.1 t.2.2.2 t.2.1 < 0)

/-- The number of crossing pairs, counted from integer orientations. -/
@[expose] def crossCount {n : ℕ} (q : Fin n → ℤ × ℤ) : ℕ :=
  (Finset.univ.filter fun t => crossB q t = true).card

lemma idet_perm {n : ℕ} (q : Fin n → ℤ × ℤ) (i j k : Fin n) :
    idet q j i k = -idet q i j k ∧ idet q j k i = idet q i j k := by
  constructor <;> (unfold idet; ring)

theorem generalPosition_of_check {n : ℕ} (q : Fin n → ℤ × ℤ) (h : checkGP q = true) :
    GeneralPosition (real q) := by
  simp only [checkGP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hinj, hdet⟩ := h
  have nz : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → idet q i j k ≠ 0 := by
    intro i j k hij hik hjk
    have e12 := fun i j k => (idet_perm q i j k).1
    have e23 := fun i j k => (idet_perm q i j k).2
    rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
      rcases lt_or_gt_of_ne hik with h3 | h3
    · exact hdet i j k h1 h2
    · exact absurd (h1.trans h2) (not_lt.mpr h3.le)
    · -- i < k < j
      have := hdet i k j h3 h2
      intro h0; apply this
      have := e23 j i k; have := e12 i j k; have := e12 k i j; have := e23 i k j; linarith
    · -- k < i < j
      have := hdet k i j h3 h1
      intro h0; apply this; have := e23 i j k; linarith [e23 k i j]
    · -- j < i < k
      have := hdet j i k h1 h3
      intro h0; apply this; rw [e12]; simp [h0]
    · -- j < k < i
      have := hdet j k i h2 h3
      intro h0; apply this; rw [e23]; exact h0
    · exact absurd (h2.trans h1) (not_lt.mpr h3.le)
    · -- k < j < i
      have := hdet k j i h2 h1
      intro h0; apply this
      have := e12 k j i; have := e23 j k i; have := e12 j k i; have := e23 i j k; linarith
  refine ⟨fun i j hij => ?_, fun i j k hij hik hjk hcol => ?_⟩
  · by_contra hne
    have hq : q i = q j := by
      have := congrArg (fun z : ℝ × ℝ => z) hij
      simp only [real, Prod.mk.injEq, Int.cast_inj] at this
      exact Prod.ext this.1 this.2
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact hinj i j h1 hq
    · exact hinj j i h1 hq.symm
  · rw [collinear_iff_D_eq_zero, D_real, Int.cast_eq_zero] at hcol
    exact nz i j k hij hik hjk hcol

/-- In general position, the crossings are the crossing pairs counted from
integer orientations. -/
theorem crossings_eq_crossCount {n : ℕ} (q : Fin n → ℤ × ℤ) (hp : GeneralPosition (real q)) :
    crossings (real q) = crossCount q := by
  unfold crossings crossCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨a, b, c, d⟩
  simp only [crossingPairs, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and,
    crossB, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, hx⟩
    have := (crossing_iff hp h1.ne (h3.ne) (h3.trans h2).ne h4 h5 h2.ne).mp hx
    simp only [D_real] at this
    exact ⟨h1, h2, h3, h4, h5, by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, s1, s2⟩
    refine ⟨h1, h2, h3, h4, h5, (crossing_iff hp h1.ne (h3.ne) (h3.trans h2).ne h4 h5 h2.ne).mpr ?_⟩
    simp only [D_real]
    exact ⟨by exact_mod_cast s1, by exact_mod_cast s2⟩

/-- An accepted drawing with at most `c` crossings gives `cr̄(Kₙ) ≤ c`. -/
theorem upperBound_of_check {n : ℕ} (q : Fin n → ℤ × ℤ) (c : ℕ) (hgp : checkGP q = true)
    (hc : crossCount q ≤ c) : RectilinearCrossing.UpperBound n c :=
  ⟨real q, generalPosition_of_check q hgp,
    (crossings_eq_crossCount q (generalPosition_of_check q hgp)).le.trans hc⟩

/-- Example: a triangle with two points inside, `cr̄(K₅) ≤ 1`. -/
theorem upper_5 : RectilinearCrossing.UpperBound 5 1 :=
  upperBound_of_check ![(0, 0), (6, 0), (3, 6), (2, 2), (4, 3)] 1 (by decide +kernel)
    (by decide +kernel)

/-- With the lower bound, `cr̄(K₅) = 1` and `cr̄(K₆) = 3`, all in Lean. -/
theorem upper_6 : RectilinearCrossing.UpperBound 6 3 :=
  upperBound_of_check ![(0, 0), (12, 0), (6, 11), (5, 3), (7, 3), (6, 6)] 3 (by decide +kernel)
    (by decide +kernel)

end LeapsInBounds.Proofs.RectilinearCrossingCheck
