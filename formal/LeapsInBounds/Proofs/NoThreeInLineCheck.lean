module

public import LeapsInBounds.Statements.NoThreeInLine
public import LeapsInBounds.Proofs.TripleCheck
import Mathlib.Tactic

/-!
# A verified checker for lower bounds on the no-three-in-line problem

`checkGrid n pts` checks, by computation, that the points `pts` are distinct,
lie in the `n × n` grid, and that no three of them, in list order, satisfy
the collinearity equation of `LeapsInBounds.Statements.NoThreeInLine`.
`checkGrid_sound` proves that an accepted list gives `D(n) ≥ pts.length`.
Collinearity doesn't depend on the order of the three points, which covers
the triples not in list order.

The check runs by `decide` in the kernel. It looks at all `L choose 3`
triples, so it suits small grids; the certificates for large `n` are checked
by the Python checker.
-/

public section

namespace LeapsInBounds.Proofs.NoThreeInLineCheck

open LeapsInBounds NoThreeInLine TripleCheck

/-- The collinearity test of the statement, as a boolean. -/
@[expose] def collinearB (p q r : ℕ × ℕ) : Bool :=
  ((q.1 : ℤ) - p.1) * ((r.2 : ℤ) - p.2) == ((r.1 : ℤ) - p.1) * ((q.2 : ℤ) - p.2)

/-- The executable check. -/
@[expose] def checkGrid (n : ℕ) (pts : List (ℕ × ℕ)) : Bool :=
  pts.Nodup && pts.all (fun p => p.1 < n && p.2 < n) &&
    allTriples (fun p q r => !collinearB p q r) pts

lemma collinear_iff (p q r : ℕ × ℕ) : Collinear p q r ↔ collinearB p q r = true := by
  simp [Collinear, collinearB]


/-- An accepted list gives `D(n) ≥ pts.length`. -/
theorem checkGrid_sound (n : ℕ) (pts : List (ℕ × ℕ)) (h : checkGrid n pts = true) :
    LowerBound n pts.length := by
  simp only [checkGrid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hnd, hin⟩, htri⟩ := h
  refine ⟨pts.toFinset, ?_, ?_, (List.toFinset_card_of_nodup hnd).ge⟩
  · intro p hp
    have := hin p (List.mem_toFinset.mp hp)
    simpa using this
  · -- in list order no three are collinear, hence for any three distinct points
    have sorted : ∀ i j k (hij : i < j) (hjk : j < k) (hk : k < pts.length),
        ¬ Collinear pts[i] pts[j] pts[k] := by
      intro i j k hij hjk hk hc
      have := allTriples_spec _ pts htri i j k hij hjk hk
      rw [collinear_iff] at hc
      simp [hc] at this
    intro p hp q hq r hr hpq hpr hqr hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hp)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hq)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hr)
    have hij : i ≠ j := fun e => hpq (by subst e; rfl)
    have hik : i ≠ k := fun e => hpr (by subst e; rfl)
    have hjk : j ≠ k := fun e => hqr (by subst e; rfl)
    rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
      rcases lt_or_gt_of_ne hik with h3 | h3
    · exact sorted i j k h1 h2 hk hc
    · omega
    · exact sorted i k j h3 h2 hj (by unfold Collinear at hc ⊢; linear_combination -hc)
    · exact sorted k i j h3 h1 hj (by unfold Collinear at hc ⊢; linear_combination hc)
    · exact sorted j i k h1 h3 hk (by unfold Collinear at hc ⊢; linear_combination -hc)
    · exact sorted j k i h2 h3 hi (by unfold Collinear at hc ⊢; linear_combination hc)
    · omega
    · exact sorted k j i h2 h1 hi (by unfold Collinear at hc ⊢; linear_combination -hc)

/-- Example: `D(4) ≥ 8`. -/
theorem lower_4 : LowerBound 4 8 :=
  checkGrid_sound 4 [(1, 0), (2, 0), (0, 1), (3, 1), (0, 2), (3, 2), (1, 3), (2, 3)]
    (by decide)

end LeapsInBounds.Proofs.NoThreeInLineCheck
