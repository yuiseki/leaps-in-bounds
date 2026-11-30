module

public import LeapsInBounds.Statements.Tammes

/-!
# The three-point Tammes upper bound

For three unit vectors, the squared norm of their sum is nonnegative. If every
pair made an angle greater than 120 degrees, each pairwise inner product would
be less than `-1/2`, making that squared norm negative.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.TammesThreeUpper

open LeapsInBounds.Tammes
open scoped RealInnerProductSpace

/-- Any three points on the unit sphere have a pair at angle at most 120°. -/
theorem upper_three : RadicalUpperBound 3 [(120, 1)] 1 := by
  intro b x hx
  have hvalue : radical [(120, 1)] 1 = 120 := by norm_num [radical]
  by_contra hb
  rw [hvalue] at hb
  have hb' : 120 < b := lt_of_not_ge hb
  let p := x 0
  let q := x 1
  let r := x 2
  have hp : ‖p‖ = 1 := hx.1 0
  have hq : ‖q‖ = 1 := hx.1 1
  have hr : ‖r‖ = 1 := hx.1 2
  have hrad : 2 * Real.pi / 3 < b * Real.pi / 180 := by
    have h := mul_lt_mul_of_pos_right hb' (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 180))
    nlinarith [Real.pi_pos]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hpair : ∀ u v : Fin 3, u ≠ v →
      inner ℝ (x u) (x v) < -(1 / 2 : ℝ) := by
    intro u v huv
    have hangle := hx.2 u v huv
    have hangle' : 2 * Real.pi / 3 < InnerProductGeometry.angle (x u) (x v) :=
      lt_of_lt_of_le hrad hangle
    have hcos' := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by positivity : 0 ≤ 2 * Real.pi / 3)
      (InnerProductGeometry.angle_le_pi (x u) (x v)) hangle'
    have hu : ‖x u‖ = 1 := hx.1 u
    have hv : ‖x v‖ = 1 := hx.1 v
    have hinner : inner ℝ (x u) (x v) =
        Real.cos (InnerProductGeometry.angle (x u) (x v)) :=
      InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hv
    rw [hinner]
    rw [hcos] at hcos'
    exact hcos'
  have hsum : 0 ≤ inner ℝ (p + q + r) (p + q + r) := real_inner_self_nonneg
  simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_mul_norm,
    hp, hq, hr, one_mul] at hsum
  have hpq := hpair 0 1 (by decide)
  have hpr := hpair 0 2 (by decide)
  have hqr := hpair 1 2 (by decide)
  have hqp : inner ℝ q p < -(1 / 2 : ℝ) := by
    rw [real_inner_comm]
    exact hpq
  have hrp : inner ℝ r p < -(1 / 2 : ℝ) := by
    rw [real_inner_comm]
    exact hpr
  have hrq : inner ℝ r q < -(1 / 2 : ℝ) := by
    rw [real_inner_comm]
    exact hqr
  nlinarith [hsum, hpq, hpr, hqr, hqp, hrp, hrq]

end LeapsInBounds.Proofs.TammesThreeUpper
