import BookConjecture.Bellman

namespace BookConjecture

/-- Same-page difference for a clamped affine spine field. -/
def affineCap (a b t : ℝ) : ℝ :=
  positivePart (1+b-t) + positivePart (1+a-t) - positivePart (1+a+b-t)

lemma affineCap_le (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    affineCap a b t ≤ positivePart (1-t) := by
  unfold affineCap
  by_cases h₁ : 0 ≤ 1+b-t <;> by_cases h₂ : 0 ≤ 1+a-t
  · rw [positivePart_of_nonneg h₁, positivePart_of_nonneg h₂,
        positivePart_of_nonneg (by linarith : 0 ≤ 1+a+b-t)]
    have h := le_max_left (1-t) (0 : ℝ)
    change _ ≤ positivePart _ at h
    linarith
  · rw [positivePart_of_nonpos (le_of_not_ge h₂), add_zero]
    have h := positivePart_mono (show 1+b-t ≤ 1+a+b-t by linarith)
    linarith [positivePart_nonneg (1-t)]
  · rw [positivePart_of_nonpos (le_of_not_ge h₁), zero_add]
    have h := positivePart_mono (show 1+a-t ≤ 1+a+b-t by linarith)
    linarith [positivePart_nonneg (1-t)]
  · rw [positivePart_of_nonpos (le_of_not_ge h₁), positivePart_of_nonpos (le_of_not_ge h₂), zero_add]
    linarith [positivePart_nonneg (1+a+b-t), positivePart_nonneg (1-t)]

lemma affineCap_eq (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t < 1) :
    affineCap a b t = 1-t := by
  unfold affineCap
  rw [positivePart_of_nonneg (by linarith : 0 ≤ 1+b-t),
      positivePart_of_nonneg (by linarith : 0 ≤ 1+a-t),
      positivePart_of_nonneg (by linarith : 0 ≤ 1+a+b-t)]
  ring

lemma clamped_caps_sum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 ≤ a+b) :
    positivePart (1-a) + positivePart (1-b) ≤ 1 := by
  by_cases h₁ : 0 ≤ 1-a <;> by_cases h₂ : 0 ≤ 1-b
  · rw [positivePart_of_nonneg h₁, positivePart_of_nonneg h₂]; linarith
  · rw [positivePart_of_nonneg h₁, positivePart_of_nonpos (le_of_not_ge h₂)]; linarith
  · rw [positivePart_of_nonpos (le_of_not_ge h₁), positivePart_of_nonneg h₂]; linarith
  · rw [positivePart_of_nonpos (le_of_not_ge h₁), positivePart_of_nonpos (le_of_not_ge h₂)]; norm_num

/-- The exact combined Case-I same-page slack, including the zero-cost boundary.
The arguments `ta,tb` are the two nonnegative affine costs at the initial node;
`r+1` is the remaining depth. The children have shifts C and D. -/
theorem caseI_same_page (ac ad bc bd ta tb : ℝ) (hac : 0 ≤ ac) (had : 0 ≤ ad)
    (hbc : 0 ≤ bc) (hbd : 0 ≤ bd) (hta : 0 ≤ ta) (htb : 0 ≤ tb) (r : ℕ) :
    affineCap bc bd ta + affineCap ac ad tb +
      (bellman (ac+bc) (ad+bd) r (1-ta-tb-(ac+bc)) +
       bellman (ac+bc) (ad+bd) r (1-ta-tb-(ad+bd)) -
       bellman (ac+bc) (ad+bd) (r+1) (1-ta-tb)) ≤ 1 := by
  by_cases ht : 1 ≤ ta+tb
  · rw [bellman_of_nonpos _ _ (add_nonneg hac hbc) (add_nonneg had hbd) _ _ (by linarith : 1-ta-tb-(ac+bc) ≤ 0),
        bellman_of_nonpos _ _ (add_nonneg hac hbc) (add_nonneg had hbd) _ _ (by linarith : 1-ta-tb-(ad+bd) ≤ 0),
        bellman_of_nonpos _ _ (add_nonneg hac hbc) (add_nonneg had hbd) _ _ (by linarith : 1-ta-tb ≤ 0)]
    linarith [affineCap_le bc bd ta hbc hbd, affineCap_le ac ad tb hac had, clamped_caps_sum ta tb hta htb ht]
  · rw [affineCap_eq bc bd ta hbc hbd (by linarith), affineCap_eq ac ad tb hac had (by linarith),
        bellman_expand _ _ (add_nonneg hac hbc) (add_nonneg had hbd),
        positivePart_of_nonneg (by linarith : 0 ≤ 1-ta-tb)]
    ring_nf
    linarith

/-- The `p=0`, `P_c` exception is compensated by each spine field separately. -/
theorem caseII_partner_drop (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    caseIIDelta a b j ≤ caseIIA b (j+1) ∧ caseIIDelta a b j ≤ caseIIB a (j+1) := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  unfold caseIIDelta caseIIA caseIIB
  push_cast
  constructor <;> apply positivePart_mono <;> nlinarith [mul_nonneg hj ha, mul_nonneg hj hb]

lemma caseIIDelta_mono (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    caseIIDelta a b (j+1) ≤ caseIIDelta a b j := by
  unfold caseIIDelta
  apply positivePart_mono
  push_cast
  nlinarith

lemma caseIIA_mono (b : ℝ) (hb : 0 ≤ b) (j : ℕ) : caseIIA b (j+1) ≤ caseIIA b j := by
  unfold caseIIA; apply positivePart_mono; push_cast; nlinarith
lemma caseIIB_mono (a : ℝ) (ha : 0 ≤ a) (j : ℕ) : caseIIB a (j+1) ≤ caseIIB a j :=
  caseIIA_mono a ha j

lemma caseIIA_convex (b : ℝ) (j : ℕ) : 2*caseIIA b (j+1) ≤ caseIIA b j + caseIIA b (j+2) := by
  unfold caseIIA; apply positivePart_convex; push_cast; apply le_of_eq; ring
lemma caseIIB_convex (a : ℝ) (j : ℕ) : 2*caseIIB a (j+1) ≤ caseIIB a j + caseIIB a (j+2) :=
  caseIIA_convex a j

lemma caseIIA_ge_delta (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    caseIIDelta a b j ≤ caseIIA b j := by
  unfold caseIIDelta caseIIA
  apply positivePart_mono
  nlinarith [mul_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ)) ha]

/-- All six Table-2 sums when no initial page contains c: the two partner rows
are expressed at occupancy j+1, to avoid truncated subtraction at the empty state. -/
theorem caseII_boundary_sums (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    0 ≤ caseIIA b j - caseIIDelta a b j ∧
    0 ≤ caseIIA b j - caseIIA b (j+1) ∧
    0 ≤ caseIIA b (j+1) - caseIIDelta a b j ∧
    0 ≤ (caseIIA b j + caseIIA b (j+2) - 2*caseIIA b (j+1)) +
        (caseIIB a j + caseIIB a (j+2) - 2*caseIIB a (j+1)) +
        (caseIIDelta a b j - caseIIDelta a b (j+1)) ∧
    0 ≤ caseIIA b (j+1) - caseIIA b (j+2) +
        (caseIIB a (j+1) - caseIIB a (j+2)) +
        (caseIIDelta a b (j+1) - caseIIDelta a b j) ∧
    0 ≤ caseIIA b (j+1) + caseIIB a (j+1) - caseIIDelta a b j := by
  have h := caseII_partner_drop a b ha hb j
  refine ⟨sub_nonneg.mpr (caseIIA_ge_delta a b ha hb j), sub_nonneg.mpr (caseIIA_mono b hb j),
    sub_nonneg.mpr h.1, ?_, caseII_fresh_partner a b ha hb j, ?_⟩
  · linarith [caseIIA_convex b j, caseIIB_convex a j, caseIIDelta_mono a b ha hb j]
  · linarith [h.1, h.2, (show 0 ≤ caseIIB a (j+1) from positivePart_nonneg _)]

#print axioms caseI_same_page
#print axioms caseII_partner_drop
#print axioms caseII_boundary_sums

end BookConjecture
