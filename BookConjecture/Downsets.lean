import BookConjecture.Pascal
import BookConjecture.Definitions

open scoped BigOperators
namespace BookConjecture

/-- Triangle of depth m, consisting of points of degree strictly below m. -/
def triangle (m : ℕ) : Finset (ℕ × ℕ) := (Finset.range m).biUnion Finset.antidiagonal

@[simp] lemma mem_triangle (m : ℕ) (p : ℕ × ℕ) : p ∈ triangle m ↔ p.1+p.2 < m := by
  simp [triangle, Finset.mem_biUnion, Finset.mem_antidiagonal]

def affineCost (C D x : ℝ) (p : ℕ × ℕ) : ℝ := x - (p.1 : ℝ)*C - (p.2 : ℝ)*D

def weightedCost (C D x : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((p.1+p.2).choose p.1 : ℝ) * affineCost C D x p

def clippedCost (C D x : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((p.1+p.2).choose p.1 : ℝ) * positivePart (affineCost C D x p)

noncomputable def positiveSupport (C D x : ℝ) (m : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (triangle m).filter (fun p => 0 < affineCost C D x p)

lemma triangle_sum (m : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ p ∈ triangle m, f p) = ∑ r ∈ Finset.range m, ∑ i ∈ Finset.range (r+1), f (i,r-i) := by
  unfold triangle
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro r hr
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _
  · intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro p hap hbp
    have ea := Finset.mem_antidiagonal.mp hap
    have eb := Finset.mem_antidiagonal.mp hbp
    exact hab (ea.symm.trans eb)

lemma triangle_clipped_eq_bellman (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (m : ℕ) (x : ℝ) : (∑ p ∈ triangle m, clippedCost C D x p) = bellman C D m x := by
  rw [triangle_sum, bellman_pascal C D hC hD m x]
  apply Finset.sum_congr rfl
  intro r hr
  unfold pascalLayer
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i ≤ r := by have := Finset.mem_range.mp hi; omega
  simp only [clippedCost, affineCost, nodeCost, Nat.add_sub_of_le hil]

lemma clippedCost_nonneg (C D x : ℝ) (p : ℕ × ℕ) : 0 ≤ clippedCost C D x p :=
  mul_nonneg (Nat.cast_nonneg _) (positivePart_nonneg _)

lemma weighted_le_clipped (C D x : ℝ) (p : ℕ × ℕ) : weightedCost C D x p ≤ clippedCost C D x p :=
  mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)

/-- Any subset, and hence any downset, has weighted cost at most the Bellman optimum. -/
theorem subset_cost_le_bellman (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (m : ℕ) (x : ℝ)
    (S : Finset (ℕ × ℕ)) (hS : S ⊆ triangle m) :
    (∑ p ∈ S, weightedCost C D x p) ≤ bellman C D m x := by
  rw [← triangle_clipped_eq_bellman C D hC hD m x]
  calc
    _ ≤ ∑ p ∈ S, clippedCost C D x p := Finset.sum_le_sum (fun p hp => weighted_le_clipped C D x p)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun p hp _ => clippedCost_nonneg C D x p)

lemma positiveSupport_down (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (m : ℕ) (x : ℝ) :
    ∀ p ∈ positiveSupport C D x m, ∀ q : ℕ × ℕ,
      q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ positiveSupport C D x m := by
  classical
  intro p hp q hq1 hq2
  simp only [positiveSupport, Finset.mem_filter, mem_triangle] at hp ⊢
  refine ⟨by omega, ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq1 : (q.1 : ℝ) ≤ p.1) hC
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq2 : (q.2 : ℝ) ≤ p.2) hD
  unfold affineCost at *
  linarith [hp.2]

/-- The maximizing set is the positive affine-cost support, including the empty case. -/
theorem positiveSupport_optimal (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (m : ℕ) (x : ℝ) :
    (∑ p ∈ positiveSupport C D x m, weightedCost C D x p) = bellman C D m x := by
  classical
  rw [← triangle_clipped_eq_bellman C D hC hD m x]
  unfold positiveSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : 0 < affineCost C D x p
  · rw [if_pos h]
    unfold weightedCost clippedCost
    rw [positivePart_of_nonneg h.le]
  · rw [if_neg h]
    unfold clippedCost
    rw [positivePart_of_nonpos (le_of_not_gt h), mul_zero]

/-- Exact finite weighted-downset criterion for the original first family. -/
theorem firstBook_iff_bellman {n : ℕ} (hn : 2 ≤ n) (g : Rank Base) (x y z w : Base)
    (hneg : ingleton g x y z w = -1) (hC : 0 ≤ slope g x y z) (hD : 0 ≤ slope g x y w) :
    FirstBookInequalities n g x y z w ↔
      bellman (slope g x y z) (slope g x y w) (n-1) (1-slope g x y z) ≤ I g x y {z} := by
  classical
  let C := slope g x y z
  let D := slope g x y w
  have sum_eq (S : Finset (ℕ × ℕ)) :
      (∑ p ∈ S, ((p.1+p.2).choose p.1 : ℝ) *
        (ingleton g x y z w + ((p.1 : ℝ)+1)*C + (p.2 : ℝ)*D)) =
      -(∑ p ∈ S, weightedCost C D (1-C) p) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hneg]
    unfold weightedCost affineCost
    ring
  constructor
  · intro H
    let S := positiveSupport C D (1-C) (n-1)
    have hS : BookDownset n S := by
      constructor
      · intro p hp
        have hm : p ∈ triangle (n-1) := by
          exact (Finset.mem_filter.mp hp).1
        have hl := (mem_triangle _ _).mp hm
        omega
      · exact positiveSupport_down C D hC hD (n-1) (1-C)
    have hh := H S hS
    change 0 ≤ I g x y {z} + ∑ p ∈ S, _ at hh
    rw [sum_eq S, positiveSupport_optimal C D hC hD (n-1) (1-C)] at hh
    dsimp [C,D] at hh
    linarith
  · intro H S hS
    have hsub : S ⊆ triangle (n-1) := by
      intro p hp
      have hh := hS.1 p hp
      rw [mem_triangle]
      omega
    have hh := subset_cost_le_bellman C D hC hD (n-1) (1-C) S hsub
    change 0 ≤ I g x y {z} + ∑ p ∈ S, _
    rw [sum_eq S]
    dsimp [C,D] at hh
    linarith

#print axioms positiveSupport_optimal
#print axioms firstBook_iff_bellman

end BookConjecture
