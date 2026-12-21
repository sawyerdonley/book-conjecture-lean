import BookConjecture.Bellman

namespace BookConjecture

lemma F_nonneg (n : ℕ) (C D : ℝ) (k l : ℕ) : 0 ≤ F n C D k l := bellman_nonneg _ _ _ _

lemma F_terminal (n : ℕ) (C D : ℝ) (k l : ℕ) (h : n ≤ k+l) : F n C D k l = 0 := by
  unfold F; rw [Nat.sub_eq_zero_of_le h]; rfl

/-- Exact Bellman equation in the page-count coordinates of the manuscript. -/
theorem F_rec (n : ℕ) (C D : ℝ) (k l : ℕ) (h : k+l<n) :
    F n C D k l = positivePart (1-(k : ℝ)*C-(l : ℝ)*D + F n C D (k+1) l + F n C D k (l+1)) := by
  unfold F
  have e₀ : n-(k+l) = (n-(k+l+1))+1 := by omega
  have e₁ : n-(k+1+l) = n-(k+l+1) := by omega
  rw [e₀, bellman, e₁]
  congr 1
  have h₁ : 1-(k : ℝ)*C-(l : ℝ)*D-C = 1-((k+1 : ℕ) : ℝ)*C-(l : ℝ)*D := by push_cast; ring
  have h₂ : 1-(k : ℝ)*C-(l : ℝ)*D-D = 1-(k : ℝ)*C-((l+1 : ℕ) : ℝ)*D := by push_cast; ring
  rw [h₁,h₂]
  congr 1

theorem F_mono_k (n : ℕ) (C D : ℝ) (hC : 0 ≤ C) (k l : ℕ) (h : k+l<n) :
    F n C D (k+1) l ≤ F n C D k l := by
  let r := n-(k+l+1)
  have e₀ : n-(k+l) = r+1 := by dsimp [r]; omega
  have e₁ : n-(k+1+l) = r := by dsimp [r]; omega
  unfold F; rw [e₀,e₁]
  convert bellman_step_mono C D r (1-(k : ℝ)*C-(l : ℝ)*D) C hC using 1 <;> push_cast <;> ring

theorem F_mono_l (n : ℕ) (C D : ℝ) (hD : 0 ≤ D) (k l : ℕ) (h : k+l<n) :
    F n C D k (l+1) ≤ F n C D k l := by
  let r := n-(k+l+1)
  have e₀ : n-(k+l) = r+1 := by dsimp [r]; omega
  have e₁ : n-(k+(l+1)) = r := by dsimp [r]; omega
  unfold F; rw [e₀,e₁]
  convert bellman_step_mono C D r (1-(k : ℝ)*C-(l : ℝ)*D) D hD using 1 <;> push_cast <;> ring

theorem F_convex_k (n : ℕ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (k l : ℕ) (h : k+l+2≤n) :
    2*F n C D (k+1) l ≤ F n C D k l + F n C D (k+2) l := by
  let r := n-(k+l+2)
  have e₀ : n-(k+l) = r+2 := by dsimp [r]; omega
  have e₁ : n-(k+1+l) = r+1 := by dsimp [r]; omega
  have e₂ : n-(k+2+l) = r := by dsimp [r]; omega
  unfold F; rw [e₀,e₁,e₂]
  convert bellman_convex_C C D hC hD r (1-(k : ℝ)*C-(l : ℝ)*D) using 1 <;> push_cast <;> ring

theorem F_convex_l (n : ℕ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (k l : ℕ) (h : k+l+2≤n) :
    2*F n C D k (l+1) ≤ F n C D k l + F n C D k (l+2) := by
  let r := n-(k+l+2)
  have e₀ : n-(k+l) = r+2 := by dsimp [r]; omega
  have e₁ : n-(k+(l+1)) = r+1 := by dsimp [r]; omega
  have e₂ : n-(k+(l+2)) = r := by dsimp [r]; omega
  unfold F; rw [e₀,e₁,e₂]
  convert bellman_convex_D C D hC hD r (1-(k : ℝ)*C-(l : ℝ)*D) using 1 <;> push_cast <;> ring

theorem F_supermod (n : ℕ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (k l : ℕ) (h : k+l+2≤n) :
    F n C D (k+1) l + F n C D k (l+1) ≤ F n C D k l + F n C D (k+1) (l+1) := by
  let r := n-(k+l+2)
  have e₀ : n-(k+l) = r+2 := by dsimp [r]; omega
  have e₁ : n-(k+1+l) = r+1 := by dsimp [r]; omega
  have e₂ : n-(k+(l+1)) = r+1 := by dsimp [r]; omega
  have e₃ : n-(k+1+(l+1)) = r := by dsimp [r]; omega
  unfold F; rw [e₀,e₁,e₂,e₃]
  convert bellman_supermod C D hC hD r (1-(k : ℝ)*C-(l : ℝ)*D) using 1 <;> push_cast <;> ring

/-- Scalar field itself satisfies every Pascal inequality. -/
theorem F_feasible (n : ℕ) (C D : ℝ) (k l : ℕ) (h : k+l<n) :
    F n C D (k+1) l + F n C D k (l+1) ≤ F n C D k l -1 + (k : ℝ)*C + (l : ℝ)*D := by
  rw [F_rec n C D k l h]
  have hh := le_max_left (1-(k : ℝ)*C-(l : ℝ)*D + F n C D (k+1) l + F n C D k (l+1)) (0 : ℝ)
  change _ ≤ positivePart _ at hh
  linarith

#print axioms F_rec
#print axioms F_supermod
#print axioms F_convex_k
#print axioms F_feasible

end BookConjecture
