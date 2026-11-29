module

public import LeapsInBounds.Statements.Heilbronn
import Mathlib.Tactic
import Mathlib.Combinatorics.Pigeonhole

/-!
# Upper bounds for the Heilbronn problem from strips

Three points in an axis-parallel rectangle of width `w` and height `h` form a
triangle of area at most `w h / 2`: with the points ordered by `x`, twice the
area is `(x₂ - x₁)(y₃ - y₂) - (x₃ - x₂)(y₂ - y₁)`, of absolute value at most
`(x₃ - x₁) h`.

- `H(n) ≤ 1/2` for every `n ≥ 3`: any three of the points lie in the unit
  square. This gives `H(3) = H(4) = 1/2` with the known configurations.
- `H(2m + 1) ≤ 1/(2m)` (Schwartz's solution of Kung's Problem 745, 1970): cut
  the square into `m` vertical strips of width `1/m`. Some strip holds three of
  the `2m + 1` points, and they form a triangle of area at most `1/(2m)`.
  This gives the recorded bound `H(n) ≤ 1/(n - 1)` for odd `n`.
- `Δ(3) ≤ 1`: three points in the triangle with vertices `(0, 0)`, `(1, 0)`
  and `(0, 1)` form a triangle of area at most its area `1/2`. Twice the area
  is trilinear in the barycentric coordinates of the three points, with
  coefficients `-1`, `0` or `1` at the vertices.

Even `n` are not covered: the strip argument gives only `H(2m) ≤ H(2m - 1) ≤
1/(2m - 2)`, short of the recorded `1/(2m - 1)` (Goldberg 1972, Section 2).
-/

public section

namespace LeapsInBounds.Proofs.HeilbronnStrips

open LeapsInBounds Heilbronn

/-- The value `radical [(1, 1)] d` of a certificate is `1 / d`. -/
lemma radical_one_div (d : ℕ) : radical [(1, 1)] d = 1 / d := by
  simp [radical]

/-- Twice the signed area, for three points ordered by `x`, with the `y`
values in an interval of length `h`. -/
lemma det_le_of_sorted {x₁ x₂ x₃ y₁ y₂ y₃ c h : ℝ} (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃)
    (hy₁ : c ≤ y₁ ∧ y₁ ≤ c + h) (hy₂ : c ≤ y₂ ∧ y₂ ≤ c + h) (hy₃ : c ≤ y₃ ∧ y₃ ≤ c + h) :
    |(x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁)| ≤ (x₃ - x₁) * h := by
  obtain ⟨a₁, b₁⟩ := hy₁
  obtain ⟨a₂, b₂⟩ := hy₂
  obtain ⟨a₃, b₃⟩ := hy₃
  have e : (x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁) =
      (x₂ - x₁) * (y₃ - y₂) - (x₃ - x₂) * (y₂ - y₁) := by ring
  rw [e, abs_le]
  have p1 : 0 ≤ x₂ - x₁ := by linarith
  have p2 : 0 ≤ x₃ - x₂ := by linarith
  constructor
  · nlinarith [mul_nonneg p1 (show 0 ≤ h + (y₃ - y₂) by linarith),
      mul_nonneg p2 (show 0 ≤ h - (y₂ - y₁) by linarith)]
  · nlinarith [mul_nonneg p1 (show 0 ≤ h - (y₃ - y₂) by linarith),
      mul_nonneg p2 (show 0 ≤ h + (y₂ - y₁) by linarith)]

/-- Twice the signed area of the triangle `p q r`. -/
@[expose] noncomputable def det2 (p q r : Plane) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)

lemma area_eq (p q r : Plane) : area p q r = |det2 p q r| / 2 := by
  simp only [area, det2]

lemma det2_swap12 (p q r : Plane) : det2 q p r = -det2 p q r := by
  unfold det2; ring

lemma det2_swap23 (p q r : Plane) : det2 p r q = -det2 p q r := by
  unfold det2; ring

lemma det2_rot (p q r : Plane) : det2 q r p = det2 p q r := by
  unfold det2; ring

/-- Three points in the rectangle `[a, a + w] × [c, c + h]` form a triangle of
area at most `w h / 2`. -/
theorem area_le_of_box {a c w h : ℝ} (hh : 0 ≤ h) {p q r : Plane}
    (hp : (a ≤ p 0 ∧ p 0 ≤ a + w) ∧ (c ≤ p 1 ∧ p 1 ≤ c + h))
    (hq : (a ≤ q 0 ∧ q 0 ≤ a + w) ∧ (c ≤ q 1 ∧ q 1 ≤ c + h))
    (hr : (a ≤ r 0 ∧ r 0 ≤ a + w) ∧ (c ≤ r 1 ∧ r 1 ≤ c + h)) :
    area p q r ≤ w * h / 2 := by
  rw [area_eq]
  -- the sorted case, for any three of the points
  have key : ∀ u v t : Plane,
      ((a ≤ u 0 ∧ u 0 ≤ a + w) ∧ (c ≤ u 1 ∧ u 1 ≤ c + h)) →
      ((a ≤ v 0 ∧ v 0 ≤ a + w) ∧ (c ≤ v 1 ∧ v 1 ≤ c + h)) →
      ((a ≤ t 0 ∧ t 0 ≤ a + w) ∧ (c ≤ t 1 ∧ t 1 ≤ c + h)) →
      u 0 ≤ v 0 → v 0 ≤ t 0 → |det2 u v t| ≤ w * h := by
    intro u v t hu hv ht huv hvt
    have := det_le_of_sorted huv hvt hu.2 hv.2 ht.2
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hu.1.1, ht.1.2]) hh
  have goal : |det2 p q r| ≤ w * h := by
    rcases le_total (p 0) (q 0) with h1 | h1 <;>
    rcases le_total (q 0) (r 0) with h2 | h2 <;>
    rcases le_total (p 0) (r 0) with h3 | h3
    · exact key p q r hp hq hr h1 h2
    · exact key p q r hp hq hr h1 h2
    · have := key p r q hp hr hq h3 h2
      rwa [det2_swap23, abs_neg] at this
    · have := key r p q hr hp hq h3 h1
      rwa [det2_rot, det2_rot] at this
    · have := key q p r hq hp hr h1 h3
      rwa [det2_swap12, abs_neg] at this
    · have := key q r p hq hr hp h2 h3
      rwa [det2_rot] at this
    · have := key r q p hr hq hp h2 h1
      rwa [det2_rot, det2_swap23, abs_neg] at this
    · have := key r q p hr hq hp h2 h1
      rwa [det2_rot, det2_swap23, abs_neg] at this
  linarith

/-- Three points in the unit square form a triangle of area at most `1/2`. -/
theorem area_le_half_of_square {p q r : Plane} (hp : p ∈ unitSquare)
    (hq : q ∈ unitSquare) (hr : r ∈ unitSquare) : area p q r ≤ 1 / 2 := by
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨q1, q2, q3, q4⟩ := hq
  obtain ⟨r1, r2, r3, r4⟩ := hr
  have := area_le_of_box (a := 0) (c := 0) (w := 1) (h := 1) zero_le_one
    (p := p) (q := q) (r := r) ⟨⟨p1, by simpa using p2⟩, ⟨p3, by simpa using p4⟩⟩
    ⟨⟨q1, by simpa using q2⟩, ⟨q3, by simpa using q4⟩⟩
    ⟨⟨r1, by simpa using r2⟩, ⟨r3, by simpa using r4⟩⟩
  linarith

/-- `H(n) ≤ 1/2` for `n ≥ 3`. -/
theorem square_upper_half {n : ℕ} (hn : 3 ≤ n) : UpperBound unitSquare n (1 / 2) := by
  intro b x ⟨hK, hb⟩
  have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have h1 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
  have h2 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
  exact (hb _ _ _ h0 h1 h2).trans (area_le_half_of_square (hK _) (hK _) (hK _))

/-- `H(3) ≤ 1/2`. -/
theorem square_upper_3 : SquareRadicalUpperBound 3 [(1, 1)] 2 := by
  rw [SquareRadicalUpperBound, radical_one_div]
  simpa using square_upper_half (n := 3) le_rfl

/-- `H(4) ≤ 1/2`. -/
theorem square_upper_4 : SquareRadicalUpperBound 4 [(1, 1)] 2 := by
  rw [SquareRadicalUpperBound, radical_one_div]
  simpa using square_upper_half (n := 4) (by norm_num)

/-- The strip of `t ∈ [0, 1]` among `m` strips of width `1/m`. -/
noncomputable def strip (m : ℕ) (t : ℝ) : ℕ := min (⌊t * m⌋₊) (m - 1)

lemma strip_lt {m : ℕ} (hm : 0 < m) (t : ℝ) : strip m t < m := by
  unfold strip; omega

/-- A point of `[0, 1]` lies in its strip `[k/m, (k + 1)/m]`. -/
lemma mem_strip {m : ℕ} (hm : 0 < m) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (strip m t : ℝ) / m ≤ t ∧ t ≤ (strip m t : ℝ) / m + 1 / m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have htm : 0 ≤ t * m := mul_nonneg h0 hmR.le
  rw [div_le_iff₀ hmR, ← add_div, le_div_iff₀ hmR]
  unfold strip
  rcases le_total (⌊t * m⌋₊) (m - 1) with h | h
  · rw [min_eq_left h]
    exact ⟨Nat.floor_le htm, (Nat.lt_floor_add_one _).le⟩
  · rw [min_eq_right h]
    have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hm1]
    constructor
    · have : ((m - 1 : ℕ) : ℝ) ≤ (⌊t * m⌋₊ : ℝ) := by exact_mod_cast h
      rw [hm1] at this
      linarith [Nat.floor_le htm]
    · nlinarith

/-- `H(2m + 1) ≤ 1/(2m)`: three of the points lie in one of `m` vertical
strips of width `1/m`. -/
theorem square_upper_odd {m : ℕ} (hm : 0 < m) :
    UpperBound unitSquare (2 * m + 1) (1 / (2 * m)) := by
  intro b x ⟨hK, hb⟩
  -- pigeonhole: some strip holds three points
  let f : Fin (2 * m + 1) → Fin m := fun i => ⟨strip m (x i 0), strip_lt hm _⟩
  obtain ⟨k, hk⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f
    (n := 2) (by simp; omega)
  obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := Finset.two_lt_card.mp hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hl
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have box : ∀ t, f t = k →
      ((k : ℝ) / m ≤ x t 0 ∧ x t 0 ≤ (k : ℝ) / m + 1 / m) ∧ (0 ≤ x t 1 ∧ x t 1 ≤ 0 + 1) := by
    intro t ht
    obtain ⟨t1, t2, t3, t4⟩ := hK t
    have hs := mem_strip hm t1 t2
    have : strip m (x t 0) = k := by rw [← ht]
    rw [this] at hs
    exact ⟨hs, t3, by simpa using t4⟩
  have := area_le_of_box zero_le_one (box i hi) (box j hj) (box l hl)
  have hb' := hb i j l hij hjl hil
  calc b ≤ area (x i) (x j) (x l) := hb'
    _ ≤ 1 / m * 1 / 2 := this
    _ = 1 / (2 * m) := by field_simp

/-- `H(n) ≤ 1/(n - 1)` for odd `n = 2m + 1`, as a certificate value. -/
theorem square_upper_odd_cert (m : ℕ) (hm : 0 < m) :
    SquareRadicalUpperBound (2 * m + 1) [(1, 1)] (2 * m) := by
  rw [SquareRadicalUpperBound, radical_one_div]
  simpa using square_upper_odd hm

theorem square_upper_9 : SquareRadicalUpperBound 9 [(1, 1)] 8 := square_upper_odd_cert 4 (by norm_num)
theorem square_upper_11 : SquareRadicalUpperBound 11 [(1, 1)] 10 := square_upper_odd_cert 5 (by norm_num)
theorem square_upper_13 : SquareRadicalUpperBound 13 [(1, 1)] 12 := square_upper_odd_cert 6 (by norm_num)
theorem square_upper_15 : SquareRadicalUpperBound 15 [(1, 1)] 14 := square_upper_odd_cert 7 (by norm_num)
theorem square_upper_17 : SquareRadicalUpperBound 17 [(1, 1)] 16 := square_upper_odd_cert 8 (by norm_num)
theorem square_upper_19 : SquareRadicalUpperBound 19 [(1, 1)] 18 := square_upper_odd_cert 9 (by norm_num)
theorem square_upper_21 : SquareRadicalUpperBound 21 [(1, 1)] 20 := square_upper_odd_cert 10 (by norm_num)
theorem square_upper_23 : SquareRadicalUpperBound 23 [(1, 1)] 22 := square_upper_odd_cert 11 (by norm_num)
theorem square_upper_25 : SquareRadicalUpperBound 25 [(1, 1)] 24 := square_upper_odd_cert 12 (by norm_num)
theorem square_upper_27 : SquareRadicalUpperBound 27 [(1, 1)] 26 := square_upper_odd_cert 13 (by norm_num)
theorem square_upper_29 : SquareRadicalUpperBound 29 [(1, 1)] 28 := square_upper_odd_cert 14 (by norm_num)
theorem square_upper_31 : SquareRadicalUpperBound 31 [(1, 1)] 30 := square_upper_odd_cert 15 (by norm_num)
theorem square_upper_33 : SquareRadicalUpperBound 33 [(1, 1)] 32 := square_upper_odd_cert 16 (by norm_num)
theorem square_upper_35 : SquareRadicalUpperBound 35 [(1, 1)] 34 := square_upper_odd_cert 17 (by norm_num)

/-- Twice the signed area of three points of the unit triangle is at most 1 in
absolute value. With barycentric weights `(1 - x - y, x, y)` for each point, it
is trilinear in the weights, with coefficient `-1`, `0` or `1` at each triple of
vertices, and the weights of each point sum to 1. -/
theorem abs_det2_le_one_of_triangle {p q r : Plane} (hp : p ∈ unitTriangle)
    (hq : q ∈ unitTriangle) (hr : r ∈ unitTriangle) : |det2 p q r| ≤ 1 := by
  obtain ⟨p1, p2, p3⟩ := hp
  obtain ⟨q1, q2, q3⟩ := hq
  obtain ⟨r1, r2, r3⟩ := hr
  have p0 : 0 ≤ 1 - p 0 - p 1 := by linarith
  have q0 : 0 ≤ 1 - q 0 - q 1 := by linarith
  have r0 : 0 ≤ 1 - r 0 - r 1 := by linarith
  have h000 := mul_nonneg (mul_nonneg p0 q0) r0
  have h001 := mul_nonneg (mul_nonneg p0 q0) r1
  have h002 := mul_nonneg (mul_nonneg p0 q0) r2
  have h010 := mul_nonneg (mul_nonneg p0 q1) r0
  have h011 := mul_nonneg (mul_nonneg p0 q1) r1
  have h012 := mul_nonneg (mul_nonneg p0 q1) r2
  have h020 := mul_nonneg (mul_nonneg p0 q2) r0
  have h021 := mul_nonneg (mul_nonneg p0 q2) r1
  have h022 := mul_nonneg (mul_nonneg p0 q2) r2
  have h100 := mul_nonneg (mul_nonneg p1 q0) r0
  have h101 := mul_nonneg (mul_nonneg p1 q0) r1
  have h102 := mul_nonneg (mul_nonneg p1 q0) r2
  have h110 := mul_nonneg (mul_nonneg p1 q1) r0
  have h111 := mul_nonneg (mul_nonneg p1 q1) r1
  have h112 := mul_nonneg (mul_nonneg p1 q1) r2
  have h120 := mul_nonneg (mul_nonneg p1 q2) r0
  have h121 := mul_nonneg (mul_nonneg p1 q2) r1
  have h122 := mul_nonneg (mul_nonneg p1 q2) r2
  have h200 := mul_nonneg (mul_nonneg p2 q0) r0
  have h201 := mul_nonneg (mul_nonneg p2 q0) r1
  have h202 := mul_nonneg (mul_nonneg p2 q0) r2
  have h210 := mul_nonneg (mul_nonneg p2 q1) r0
  have h211 := mul_nonneg (mul_nonneg p2 q1) r1
  have h212 := mul_nonneg (mul_nonneg p2 q1) r2
  have h220 := mul_nonneg (mul_nonneg p2 q2) r0
  have h221 := mul_nonneg (mul_nonneg p2 q2) r1
  have h222 := mul_nonneg (mul_nonneg p2 q2) r2
  unfold det2
  rw [abs_le]
  constructor
  · linear_combination h000 + h001 + h002 + h010 + h011 + 2 * h012 + h020 + h022 + h100 +
      h101 + h110 + h111 + h112 + 2 * h120 + h121 + h122 + h200 + 2 * h201 + h202 + h211 +
      h212 + h220 + h221 + h222
  · linear_combination h000 + h001 + h002 + h010 + h011 + h020 + 2 * h021 + h022 + h100 +
      h101 + 2 * h102 + h110 + h111 + h112 + h121 + h122 + h200 + h202 + 2 * h210 + h211 +
      h212 + h220 + h221 + h222

/-- `Δ(3) ≤ 1`. -/
theorem triangle_upper_3 : TriangleRadicalUpperBound 3 [(1, 1)] 1 := by
  rw [TriangleRadicalUpperBound, radical_one_div]
  intro b x ⟨hK, hb⟩
  have := hb 0 1 2 (by decide) (by decide) (by decide)
  have h := abs_det2_le_one_of_triangle (hK 0) (hK 1) (hK 2)
  rw [area_eq] at this
  norm_num
  linarith

end LeapsInBounds.Proofs.HeilbronnStrips
