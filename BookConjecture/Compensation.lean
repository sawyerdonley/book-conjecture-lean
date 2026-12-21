import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BookConjecture

/-- Positive part of a real number. -/
def positivePart (x : ℝ) : ℝ := max x 0

lemma positivePart_nonneg (x : ℝ) : 0 ≤ positivePart x := le_max_right _ _
lemma positivePart_mono {x y : ℝ} (h : x ≤ y) : positivePart x ≤ positivePart y :=
  max_le_max h le_rfl
lemma positivePart_of_nonneg {x : ℝ} (h : 0 ≤ x) : positivePart x = x := max_eq_left h
lemma positivePart_of_nonpos {x : ℝ} (h : x ≤ 0) : positivePart x = 0 := max_eq_right h

lemma positivePart_sub (x a : ℝ) (ha : 0 ≤ a) :
    positivePart (positivePart x - a) = positivePart (x - a) := by
  by_cases hx : 0 ≤ x
  · rw [positivePart_of_nonneg hx]
  · rw [positivePart_of_nonpos (le_of_not_ge hx)]
    rw [positivePart_of_nonpos (by linarith : 0 - a ≤ 0)]
    rw [positivePart_of_nonpos (by linarith : x - a ≤ 0)]

lemma positivePart_drop (x a : ℝ) (ha : 0 ≤ a) :
    positivePart x - positivePart (x - a) = min a (positivePart x) := by
  by_cases hx : 0 ≤ x
  · rw [positivePart_of_nonneg hx]
    by_cases hxa : a ≤ x
    · rw [positivePart_of_nonneg (by linarith : 0 ≤ x - a), min_eq_left hxa]
      ring
    · rw [positivePart_of_nonpos (by linarith : x - a ≤ 0), min_eq_right (le_of_not_ge hxa)]
      ring
  · rw [positivePart_of_nonpos (le_of_not_ge hx),
      positivePart_of_nonpos (by linarith : x - a ≤ 0), min_eq_right ha]
    ring

lemma min_add_min_ge (a b v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v) :
    min (a + b) v ≤ min a v + min b v := by
  by_cases hav : a ≤ v <;> by_cases hbv : b ≤ v
  · rw [min_eq_left hav, min_eq_left hbv]
    exact min_le_left _ _
  · rw [min_eq_left hav, min_eq_right (le_of_not_ge hbv)]
    exact le_trans (min_le_right _ _) (by linarith)
  · rw [min_eq_right (le_of_not_ge hav), min_eq_left hbv]
    exact le_trans (min_le_right _ _) (by linarith)
  · rw [min_eq_right (le_of_not_ge hav), min_eq_right (le_of_not_ge hbv)]
    exact le_trans (min_le_right _ _) (by linarith)

/-- Key general compensation inequality, Case II, mixed fresh/partner boundary. -/
theorem mixed_compensation (a b x y v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hx : v ≤ positivePart x) (hy : v ≤ positivePart y) :
    0 ≤ (positivePart x - positivePart (x - a)) +
      (positivePart y - positivePart (y - b)) + (positivePart (v - (a + b)) - v) := by
  rw [positivePart_drop x a ha, positivePart_drop y b hb]
  have h₁ : min a v ≤ min a (positivePart x) := min_le_min le_rfl hx
  have h₂ : min b v ≤ min b (positivePart y) := min_le_min le_rfl hy
  have h₃ := min_add_min_ge a b v ha hb hv
  have h₄ := positivePart_drop v (a + b) (add_nonneg ha hb)
  rw [positivePart_of_nonneg hv] at h₄
  linarith

/-- Case-II scalar decrement at occupancy j. -/
def caseIIDelta (a b : ℝ) (j : ℕ) : ℝ := positivePart (1 - (j : ℝ) * (a + b))
/-- The two affine-clamped spine fields on d-only pages. -/
def caseIIA (b : ℝ) (j : ℕ) : ℝ := positivePart (1 + b - (j : ℝ) * b)
def caseIIB (a : ℝ) (j : ℕ) : ℝ := positivePart (1 + a - (j : ℝ) * a)

/-- The precise `E_d,P_c` row of Table 2, with starting occupancy `j+1`. -/
theorem caseII_fresh_partner (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    0 ≤ caseIIA b (j + 1) - caseIIA b (j + 2) +
        (caseIIB a (j + 1) - caseIIB a (j + 2)) +
        (caseIIDelta a b (j + 1) - caseIIDelta a b j) := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  let v := positivePart (1 - (j : ℝ) * (a + b))
  have hx : v ≤ positivePart (1 - (j : ℝ) * b) := by
    apply positivePart_mono
    dsimp [v]
    nlinarith [mul_nonneg hj ha]
  have hy : v ≤ positivePart (1 - (j : ℝ) * a) := by
    apply positivePart_mono
    dsimp [v]
    nlinarith [mul_nonneg hj hb]
  have h := mixed_compensation b a (1 - (j : ℝ) * b) (1 - (j : ℝ) * a)
    v hb ha (positivePart_nonneg _) hx hy
  have hv : positivePart (v - (b + a)) = caseIIDelta a b (j + 1) := by
    dsimp [v, caseIIDelta]
    rw [positivePart_sub _ _ (add_nonneg hb ha)]
    congr 1
    push_cast
    ring
  rw [hv] at h
  unfold caseIIA caseIIB
  change 0 ≤ _ + _ + (caseIIDelta a b (j+1) - v)
  convert h using 1 <;> push_cast <;> ring

/-- Positive-part closure of the monotone square inequality (manuscript Lemma 5). -/
theorem positivePart_square (u v w z : ℝ)
    (huv : v ≤ u) (huw : w ≤ u) (hvz : z ≤ v) (hwz : z ≤ w)
    (h : v + w ≤ u + z) : positivePart v + positivePart w ≤ positivePart u + positivePart z := by
  by_cases hz : 0 ≤ z
  · rw [positivePart_of_nonneg hz, positivePart_of_nonneg (le_trans hz hvz),
      positivePart_of_nonneg (le_trans hz hwz), positivePart_of_nonneg (le_trans (le_trans hz hvz) huv)]
    exact h
  · rw [positivePart_of_nonpos (le_of_not_ge hz), add_zero]
    by_cases hv : 0 ≤ v <;> by_cases hw : 0 ≤ w
    · rw [positivePart_of_nonneg hv, positivePart_of_nonneg hw,
        positivePart_of_nonneg (le_trans hv huv)]
      linarith
    · rw [positivePart_of_nonneg hv, positivePart_of_nonpos (le_of_not_ge hw), add_zero,
        positivePart_of_nonneg (le_trans hv huv)]
      exact huv
    · rw [positivePart_of_nonpos (le_of_not_ge hv), positivePart_of_nonneg hw, zero_add,
        positivePart_of_nonneg (le_trans hw huw)]
      exact huw
    · rw [positivePart_of_nonpos (le_of_not_ge hv), positivePart_of_nonpos (le_of_not_ge hw), zero_add]
      exact positivePart_nonneg _

lemma positivePart_convex (x y z : ℝ) (h : 2 * y ≤ x + z) :
    2 * positivePart y ≤ positivePart x + positivePart z := by
  by_cases hy : 0 ≤ y
  · rw [positivePart_of_nonneg hy]
    have hx : x ≤ positivePart x := le_max_left _ _
    have hz : z ≤ positivePart z := le_max_left _ _
    linarith
  · rw [positivePart_of_nonpos (le_of_not_ge hy), mul_zero]
    exact add_nonneg (positivePart_nonneg _) (positivePart_nonneg _)

#print axioms mixed_compensation
#print axioms caseII_fresh_partner
#print axioms positivePart_square
#print axioms positivePart_convex

end BookConjecture
