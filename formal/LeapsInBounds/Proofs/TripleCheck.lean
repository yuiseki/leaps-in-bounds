module

import Mathlib.Tactic

/-!
# Checking a condition on every three entries of a list

`allTriples f l` checks `f a b c` for every three entries of `l` in list
order, and `allTriples_spec` turns an accepted check into the statement for
all indices `i < j < k`. Shared by the executable checkers for the Heilbronn
and no-three-in-line problems.
-/

public section

namespace LeapsInBounds.Proofs.TripleCheck

/-- `g b c` for every two entries in list order. -/
@[expose] def allPairs {α : Type} (g : α → α → Bool) : List α → Bool
  | [] => true
  | b :: l => l.all (g b) && allPairs g l

/-- `f a b c` for every three entries in list order. -/
@[expose] def allTriples {α : Type} (f : α → α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => allPairs (f a) l && allTriples f l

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

end LeapsInBounds.Proofs.TripleCheck
