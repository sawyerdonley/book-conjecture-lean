import BookConjecture.Bellman
import Mathlib.Data.Nat.Choose.Sum

open scoped BigOperators
namespace BookConjecture

/-- Positive affine cost at a descendant with i and j steps. -/
def nodeCost (C D x : ℝ) (i j : ℕ) : ℝ := positivePart (x - (i : ℝ)*C - (j : ℝ)*D)

/-- One antidiagonal of the Pascal-weighted formula. -/
def pascalLayer (C D : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (r+1), (r.choose i : ℝ) * nodeCost C D x i (r-i)

lemma pascalLayer_zero (C D x : ℝ) : pascalLayer C D 0 x = positivePart x := by
  simp [pascalLayer, nodeCost]

/-- Pascal's existing binomial identity in Mathlib, applied to the shifted costs. -/
lemma pascalLayer_succ (C D x : ℝ) (r : ℕ) :
    pascalLayer C D (r+1) x = pascalLayer C D r (x-C) + pascalLayer C D r (x-D) := by
  unfold pascalLayer
  rw [Finset.sum_choose_succ_mul (nodeCost C D x) r]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    congr 1
    unfold nodeCost
    congr 1
    push_cast
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    have hil : i ≤ r := by have := Finset.mem_range.mp hi; omega
    have e : r+1-i = (r-i)+1 := by omega
    rw [e]
    congr 1
    unfold nodeCost
    congr 1
    push_cast
    ring

/-- Exact finite Pascal-weighted sum, including the empty terminal sum. -/
theorem bellman_pascal (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (m : ℕ) :
    ∀ x : ℝ, bellman C D m x = ∑ r ∈ Finset.range m, pascalLayer C D r x := by
  induction m with
  | zero => intro x; simp [bellman]
  | succ m ih =>
    intro x
    rw [bellman_expand C D hC hD m x, ih (x-C), ih (x-D), Finset.sum_range_succ']
    simp_rw [pascalLayer_succ, Finset.sum_add_distrib, pascalLayer_zero]
    ring

#print axioms pascalLayer_succ
#print axioms bellman_pascal

end BookConjecture
