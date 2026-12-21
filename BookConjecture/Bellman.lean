import BookConjecture.Compensation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace BookConjecture

/-- The Bellman array indexed by depth remaining and current affine cost.
`bellman C D (n - (k+l)) (1-k*C-l*D)` is equation (5) of the manuscript. -/
def bellman (C D : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, x => positivePart (x + bellman C D m (x-C) + bellman C D m (x-D))

def F (n : ℕ) (C D : ℝ) (k l : ℕ) : ℝ :=
  bellman C D (n - (k+l)) (1 - (k : ℝ)*C - (l : ℝ)*D)

theorem bellman_nonneg (C D : ℝ) (m : ℕ) (x : ℝ) : 0 ≤ bellman C D m x := by
  cases m with
  | zero => simp [bellman]
  | succ m => exact positivePart_nonneg _

theorem bellman_of_nonpos (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (m : ℕ) :
    ∀ x : ℝ, x ≤ 0 → bellman C D m x = 0 := by
  induction m with
  | zero => intro x hx; rfl
  | succ m ih =>
    intro x hx
    rw [bellman, ih _ (by linarith : x-C ≤ 0), ih _ (by linarith : x-D ≤ 0)]
    simpa using positivePart_of_nonpos hx

/-- Since descendant costs cannot increase, the positive part can instead be applied to
just the local affine cost, giving an additive Pascal recursion. -/
theorem bellman_expand (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (m : ℕ) (x : ℝ) :
    bellman C D (m+1) x = positivePart x + bellman C D m (x-C) + bellman C D m (x-D) := by
  by_cases hx : 0 ≤ x
  · rw [bellman, positivePart_of_nonneg hx,
      positivePart_of_nonneg (add_nonneg (add_nonneg hx (bellman_nonneg C D m _)) (bellman_nonneg C D m _))]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [bellman_of_nonpos C D hC hD _ _ hx', positivePart_of_nonpos hx',
      bellman_of_nonpos C D hC hD _ _ (by linarith : x-C ≤ 0),
      bellman_of_nonpos C D hC hD _ _ (by linarith : x-D ≤ 0)]
    simp

theorem bellman_mono_cost (C D : ℝ) (m : ℕ) : Monotone (bellman C D m) := by
  induction m with
  | zero => intro x y h; simp [bellman]
  | succ m ih =>
    intro x y h
    simp only [bellman]
    apply positivePart_mono
    have h₁ := ih (sub_le_sub_right h C)
    have h₂ := ih (sub_le_sub_right h D)
    linarith

theorem bellman_mono_depth (C D : ℝ) (m : ℕ) :
    ∀ x : ℝ, bellman C D m x ≤ bellman C D (m+1) x := by
  induction m with
  | zero => intro x; exact bellman_nonneg C D 1 x
  | succ m ih =>
    intro x
    simp only [bellman]
    apply positivePart_mono
    have h₁ := ih (x-C)
    have h₂ := ih (x-D)
    simp only [bellman] at h₁ h₂
    linarith

/-- Monotonicity of F along either step, expressed in remaining-depth coordinates. -/
theorem bellman_step_mono (C D : ℝ) (r : ℕ) (x t : ℝ) (ht : 0 ≤ t) :
    bellman C D r (x-t) ≤ bellman C D (r+1) x :=
  le_trans (bellman_mono_cost C D r (by linarith)) (bellman_mono_depth C D r x)

lemma affinePart_convex (x t : ℝ) :
    2 * positivePart (x-t) ≤ positivePart x + positivePart (x-2*t) :=
  positivePart_convex x (x-t) (x-2*t) (by linarith)

lemma affinePart_square (x C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    positivePart (x-C) + positivePart (x-D) ≤ positivePart x + positivePart (x-C-D) :=
  positivePart_square x (x-C) (x-D) (x-C-D) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

/-- Axis convexity in remaining-depth coordinates, including the terminal layer. -/
theorem bellman_convex_C (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (r : ℕ) :
    ∀ x : ℝ, 2 * bellman C D (r+1) (x-C) ≤
      bellman C D (r+2) x + bellman C D r (x-2*C) := by
  induction r with
  | zero =>
    intro x
    rw [bellman_expand C D hC hD 1 x]
    simp only [bellman, add_zero]
    have h₁ := positivePart_mono (show x-C ≤ x by linarith)
    have h₂ := positivePart_nonneg (x-D)
    linarith
  | succ r ih =>
    intro x
    rw [bellman_expand C D hC hD (r+1) (x-C),
        bellman_expand C D hC hD (r+2) x,
        bellman_expand C D hC hD r (x-2*C)]
    have h₀ := affinePart_convex x C
    have h₁ := ih (x-C)
    have h₂ := ih (x-D)
    have e₁ : x-C-C = x-2*C := by ring
    have e₂ : x-C-D = x-D-C := by ring
    have e₃ : x-2*C-C = x-C-2*C := by ring
    have e₄ : x-2*C-D = x-D-2*C := by ring
    rw [e₁, e₂, e₃, e₄]
    rw [e₁] at h₁
    linarith

lemma bellman_swap (C D : ℝ) (r : ℕ) : ∀ x : ℝ, bellman C D r x = bellman D C r x := by
  induction r with
  | zero => intro x; rfl
  | succ r ih => intro x; simp only [bellman, ih]; congr 1; ring

theorem bellman_convex_D (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (r : ℕ) (x : ℝ) :
    2 * bellman C D (r+1) (x-D) ≤ bellman C D (r+2) x + bellman C D r (x-2*D) := by
  simpa only [bellman_swap D C] using bellman_convex_C D C hD hC r x

/-- Mixed supermodularity in remaining-depth coordinates, including the terminal layer. -/
theorem bellman_supermod (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (r : ℕ) :
    ∀ x : ℝ, bellman C D (r+1) (x-C) + bellman C D (r+1) (x-D) ≤
      bellman C D (r+2) x + bellman C D r (x-C-D) := by
  induction r with
  | zero =>
    intro x
    rw [bellman_expand C D hC hD 1 x]
    simp only [bellman, add_zero]
    linarith [positivePart_nonneg x]
  | succ r ih =>
    intro x
    rw [bellman_expand C D hC hD (r+1) (x-C),
        bellman_expand C D hC hD (r+1) (x-D),
        bellman_expand C D hC hD (r+2) x,
        bellman_expand C D hC hD r (x-C-D)]
    have h₀ := affinePart_square x C D hC hD
    have h₁ := ih (x-C)
    have h₂ := ih (x-D)
    have e : x-D-C = x-C-D := by ring
    have e' : x-C-D-C = x-C-C-D := by ring
    rw [e, e']
    rw [e] at h₂
    rw [bellman_expand C D hC hD r (x-C-D)] at h₁
    rw [e'] at h₁
    linarith

#print axioms bellman_expand
#print axioms bellman_step_mono
#print axioms bellman_convex_C
#print axioms bellman_convex_D
#print axioms bellman_supermod

end BookConjecture
