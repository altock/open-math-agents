import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open Finset

namespace PascalCollision

/-- Pair off the even and odd indices in an initial segment of a Pascal row. -/
theorem alternatingPrefix (r k : ℕ) :
    (∑ j ∈ range (k + 1), (r + 1).choose (2*j + 1)) =
    (∑ j ∈ range (k + 1), (r + 1).choose (2*j)) + r.choose (2*k + 1) := by
  induction k with
  | zero => simp [Nat.choose_succ_succ]
  | succ k ih =>
    rw [sum_range_succ (n := k + 1), sum_range_succ (n := k + 1), ih]
    have h : 2 * (k + 1) = (2*k + 1) + 1 := by ring
    rw [Nat.choose_succ_succ r (2*(k+1)), h, Nat.choose_succ_succ r (2*k+1)]
    simp only [Nat.succ_eq_add_one]
    ring_nf

set_option maxRecDepth 4096 in
/-- The two subsets are the even indices through 490 together with 493,
and the odd indices through 491 together with 492. -/
theorem row1189 :
    (∑ j ∈ range 246, Nat.choose 1189 (2*j)) + Nat.choose 1189 493 =
    (∑ j ∈ range 246, Nat.choose 1189 (2*j + 1)) + Nat.choose 1189 492 := by
  have h := alternatingPrefix 1188 245
  simp only [show 1188 + 1 = 1189 by rfl, show 245 + 1 = 246 by rfl,
    show 2 * 245 + 1 = 491 by rfl] at h
  have tail : Nat.choose 1189 493 = Nat.choose 1188 491 + Nat.choose 1189 492 := by
    rw [Nat.choose_eq_fast_choose]
    decide
  rw [h, tail, Nat.add_assoc]

#print axioms row1189

end PascalCollision
