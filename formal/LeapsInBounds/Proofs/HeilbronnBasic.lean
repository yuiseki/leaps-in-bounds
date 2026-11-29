module

public import LeapsInBounds.Statements.Heilbronn
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# General facts about the Heilbronn numbers

For the definitions of `LeapsInBounds.Statements.Heilbronn`:

- `area_perm₁₂`, `area_perm₂₃`: the area doesn't depend on the order of the
  vertices; `isSpread_comp_perm`: relabelling the points changes nothing.
- `area_reflect`, `area_swapXY`, `reflect_mem_unitSquare`,
  `swapXY_mem_unitSquare`: the reflection `(x, y) ↦ (1 - x, y)` and the swap
  `(x, y) ↦ (y, x)` preserve the unit square and all areas. They generate its
  eight symmetries, so a configuration and its images give the same bounds.
- `LowerBound.of_succ`, `UpperBound.succ`: `H(n + 1) ≤ H(n)` in the form of
  bounds: deleting a point keeps a lower bound, and an upper bound for `n`
  points holds for `n + 1`.
- `exists_optimal`: for `n ≥ 3` and a nonempty compact region, some
  configuration attains the optimum, that is, there is `a` with both
  `LowerBound K n a` and `UpperBound K n a`. The least area is a minimum of
  finitely many continuous functions, hence continuous, on the compact set of
  configurations. This applies to the unit square and the unit triangle
  (`isCompact_unitSquare`, `isCompact_unitTriangle`).
-/

public section

namespace LeapsInBounds.Proofs.HeilbronnBasic

open LeapsInBounds Heilbronn

lemma area_perm₁₂ (p q r : Plane) : area q p r = area p q r := by
  unfold area; rw [← abs_neg]; congr 1; ring_nf

lemma area_perm₂₃ (p q r : Plane) : area p r q = area p q r := by
  unfold area; rw [← abs_neg]; congr 1; ring_nf

/-- Relabelling the points by a permutation keeps every bound. -/
theorem isSpread_comp_perm {n : ℕ} (K : Set Plane) (a : ℝ) (x : Fin n → Plane)
    (σ : Equiv.Perm (Fin n)) : IsSpread K a (x ∘ σ) ↔ IsSpread K a x := by
  constructor
  · rintro ⟨hK, hb⟩
    refine ⟨fun i => by simpa using hK (σ.symm i), fun i j k hij hjk hik => ?_⟩
    have := hb (σ.symm i) (σ.symm j) (σ.symm k) (by simpa using hij) (by simpa using hjk)
      (by simpa using hik)
    simpa using this
  · rintro ⟨hK, hb⟩
    exact ⟨fun i => hK (σ i), fun i j k hij hjk hik =>
      hb (σ i) (σ j) (σ k) (σ.injective.ne hij) (σ.injective.ne hjk) (σ.injective.ne hik)⟩

/-- The reflection `(x, y) ↦ (1 - x, y)`. -/
noncomputable def reflect (p : Plane) : Plane := !₂[1 - p 0, p 1]

/-- The swap `(x, y) ↦ (y, x)`. -/
noncomputable def swapXY (p : Plane) : Plane := !₂[p 1, p 0]

lemma area_reflect (p q r : Plane) : area (reflect p) (reflect q) (reflect r) = area p q r := by
  simp only [area, reflect, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← abs_neg]; congr 1; ring_nf

lemma area_swapXY (p q r : Plane) : area (swapXY p) (swapXY q) (swapXY r) = area p q r := by
  simp only [area, swapXY, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← abs_neg]; congr 1; ring_nf

lemma reflect_mem_unitSquare {p : Plane} (hp : p ∈ unitSquare) : reflect p ∈ unitSquare := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  simp only [unitSquare, Set.mem_ofPred_eq, reflect, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by linarith, h3, h4⟩

lemma swapXY_mem_unitSquare {p : Plane} (hp : p ∈ unitSquare) : swapXY p ∈ unitSquare := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  simp only [unitSquare, Set.mem_ofPred_eq, swapXY, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨h3, h4, h1, h2⟩

/-- A map of the plane that keeps `K` and all areas keeps every bound. -/
theorem isSpread_map {n : ℕ} {K : Set Plane} {a : ℝ} {x : Fin n → Plane} (f : Plane → Plane)
    (hK : ∀ p ∈ K, f p ∈ K) (harea : ∀ p q r, area (f p) (f q) (f r) = area p q r)
    (h : IsSpread K a x) : IsSpread K a (f ∘ x) :=
  ⟨fun i => hK _ (h.1 i), fun i j k hij hjk hik => by
    simpa [harea] using h.2 i j k hij hjk hik⟩

/-- Deleting a point keeps a lower bound: `H(n + 1) ≥ a → H(n) ≥ a`. -/
theorem LowerBound.of_succ {K : Set Plane} {n : ℕ} {a : ℝ} (h : LowerBound K (n + 1) a) :
    LowerBound K n a := by
  obtain ⟨x, hK, hb⟩ := h
  exact ⟨x ∘ Fin.castSucc, fun i => hK _, fun i j k hij hjk hik =>
    hb _ _ _ (Fin.castSucc_injective n |>.ne hij) (Fin.castSucc_injective n |>.ne hjk)
      (Fin.castSucc_injective n |>.ne hik)⟩

/-- An upper bound for `n` points holds for `n + 1`: `H(n) ≤ a → H(n + 1) ≤ a`. -/
theorem UpperBound.succ {K : Set Plane} {n : ℕ} {a : ℝ} (h : UpperBound K n a) :
    UpperBound K (n + 1) a := by
  intro b x ⟨hK, hb⟩
  exact h b (x ∘ Fin.castSucc) ⟨fun i => hK _, fun i j k hij hjk hik =>
    hb _ _ _ (Fin.castSucc_injective n |>.ne hij) (Fin.castSucc_injective n |>.ne hjk)
      (Fin.castSucc_injective n |>.ne hik)⟩

lemma continuous_coord (i : Fin 2) : Continuous fun p : Plane => p i := by fun_prop

lemma continuous_area {n : ℕ} (i j k : Fin n) :
    Continuous fun x : Fin n → Plane => area (x i) (x j) (x k) := by
  unfold area
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  fun_prop

/-- The distinct triples of indices. -/
def triples (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2

lemma triples_nonempty {n : ℕ} (hn : 3 ≤ n) : (triples n).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp [triples, Fin.ext_iff]⟩

/-- The least area of a triangle formed by three of the points. -/
noncomputable def minArea {n : ℕ} (hn : 3 ≤ n) (x : Fin n → Plane) : ℝ :=
  (triples n).inf' (triples_nonempty hn) fun t => area (x t.1) (x t.2.1) (x t.2.2)

lemma continuous_minArea {n : ℕ} (hn : 3 ≤ n) : Continuous (minArea hn) := by
  unfold minArea
  exact Continuous.finset_inf'_apply _ fun t _ => continuous_area _ _ _

lemma isSpread_minArea {n : ℕ} (hn : 3 ≤ n) {K : Set Plane} {x : Fin n → Plane}
    (hK : ∀ i, x i ∈ K) : IsSpread K (minArea hn x) x :=
  ⟨hK, fun i j k hij hjk hik =>
    Finset.inf'_le _ (b := (i, j, k))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hjk, hik⟩)⟩

lemma le_minArea {n : ℕ} (hn : 3 ≤ n) {K : Set Plane} {b : ℝ} {x : Fin n → Plane}
    (h : IsSpread K b x) : b ≤ minArea hn x :=
  Finset.le_inf' _ _ fun t ht => by
    simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact h.2 _ _ _ ht.1 ht.2.1 ht.2.2

/-- **The optimum exists.** For `n ≥ 3` points in a nonempty compact region,
some configuration attains the largest least area: there is `a` with both a
lower and an upper bound `a`. -/
theorem exists_optimal {n : ℕ} (hn : 3 ≤ n) {K : Set Plane} (hc : IsCompact K)
    (hne : K.Nonempty) : ∃ a, LowerBound K n a ∧ UpperBound K n a := by
  let S : Set (Fin n → Plane) := Set.univ.pi fun _ => K
  have hS : IsCompact S := isCompact_univ_pi fun _ => hc
  obtain ⟨p, hp⟩ := hne
  have hSne : S.Nonempty := ⟨fun _ => p, fun _ _ => hp⟩
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn hSne (continuous_minArea hn).continuousOn
  have hxK : ∀ i, x i ∈ K := fun i => hx i (Set.mem_univ _)
  refine ⟨minArea hn x, ⟨x, isSpread_minArea hn hxK⟩, fun b y hy => ?_⟩
  exact (le_minArea hn hy).trans (hmax (fun i _ => hy.1 i))

lemma isCompact_of_coords {K : Set Plane}
    (hK : K = {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} ∨
      K = {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}) : IsCompact K := by
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  have c0 : Continuous fun _ : Plane => (0 : ℝ) := continuous_const
  have c1 : Continuous fun _ : Plane => (1 : ℝ) := continuous_const
  -- both regions lie in the closed ball of radius 2 about the origin
  have hb : K ⊆ Metric.closedBall 0 2 := by
    intro p hp
    have key : 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
      rcases hK with rfl | rfl
      · exact hp
      · obtain ⟨a, b, c⟩ := hp; exact ⟨a, by linarith, b, by linarith⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rw [Real.sqrt_le_left (by norm_num)]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [key.1, key.2.1, key.2.2.1, key.2.2.2]
  refine Metric.isCompact_of_isClosed_isBounded ?_ (Metric.isBounded_closedBall.subset hb)
  rcases hK with rfl | rfl
  · convert ((isClosed_le c0 h0).inter (isClosed_le h0 c1)).inter
      ((isClosed_le c0 h1).inter (isClosed_le h1 c1)) using 1
    ext; simp [and_assoc]
  · convert ((isClosed_le c0 h0).inter (isClosed_le c0 h1)).inter
      (isClosed_le (h0.add h1) c1) using 1
    ext; simp [and_assoc]

lemma isCompact_unitSquare : IsCompact unitSquare := isCompact_of_coords (Or.inl rfl)

lemma isCompact_unitTriangle : IsCompact unitTriangle := isCompact_of_coords (Or.inr rfl)

/-- `H(n)` is attained for every `n ≥ 3`. -/
theorem exists_optimal_square {n : ℕ} (hn : 3 ≤ n) :
    ∃ a, LowerBound unitSquare n a ∧ UpperBound unitSquare n a :=
  exists_optimal hn isCompact_unitSquare ⟨0, by simp [unitSquare]⟩

/-- `Δ(n)` is attained for every `n ≥ 3`. -/
theorem exists_optimal_triangle {n : ℕ} (hn : 3 ≤ n) :
    ∃ a, LowerBound unitTriangle n a ∧ UpperBound unitTriangle n a :=
  exists_optimal hn isCompact_unitTriangle ⟨0, by simp [unitTriangle]⟩

end LeapsInBounds.Proofs.HeilbronnBasic
