import BookConjecture.Reduction

/-! Case I sufficiency: negative `[abcd]` and the first book inequalities in both
page orders give a symmetric book. (Claude.) -/

namespace BookConjecture

variable {n : ℕ}

lemma ingleton_swap_zw (g : Rank Base) (x y z w : Base) :
    ingleton g x y z w = ingleton g x y w z := by
  unfold ingleton I cmi
  rw [Finset.union_comm {w} {z}]
  ring

lemma clampField_00 (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : clampField u v 0 0 = 1 + u + v := by
  unfold clampField; rw [positivePart_of_nonneg (by simp; linarith)]; push_cast; ring
lemma clampField_10 (u v : ℝ) (hv : 0 ≤ v) : clampField u v 1 0 = 1 + v := by
  unfold clampField; rw [positivePart_of_nonneg (by simp; linarith)]; push_cast; ring
lemma clampField_01 (u v : ℝ) (hu : 0 ≤ u) : clampField u v 0 1 = 1 + u := by
  unfold clampField; rw [positivePart_of_nonneg (by simp; linarith)]; push_cast; ring

theorem caseI_unit (hn : 2 ≤ n) (g : Rank Base) (hg : IsPolymatroid g)
    (hneg : ingleton g a b c d = -1)
    (h1 : FirstBookInequalities n g a b c d) (h2 : FirstBookInequalities n g a b d c) :
    HasSymmetricBook n g := by
  set ac := I g a c {b} with hac
  set bc := I g b c {a} with hbc
  set ad := I g a d {b} with had
  set bd := I g b d {a} with hbd
  have nac : 0 ≤ ac := hg.cmi_nonneg _ _ _
  have nbc : 0 ≤ bc := hg.cmi_nonneg _ _ _
  have nad : 0 ≤ ad := hg.cmi_nonneg _ _ _
  have nbd : 0 ≤ bd := hg.cmi_nonneg _ _ _
  have hsC : slope g a b c = ac + bc := rfl
  have hsD : slope g a b d = ad + bd := rfl
  have r1 := (firstBook_iff_bellman hn g a b c d hneg (by rw [hsC]; linarith)
    (by rw [hsD]; linarith)).mp h1
  have hneg' : ingleton g a b d c = -1 := by rw [← ingleton_swap_zw]; exact hneg
  have r2 := (firstBook_iff_bellman hn g a b d c hneg' (by rw [hsD]; linarith)
    (by rw [hsC]; linarith)).mp h2
  rw [hsC, hsD] at r1 r2
  have e10 : F n (ac+bc) (ad+bd) 1 0 = bellman (ac+bc) (ad+bd) (n-1) (1-(ac+bc)) := by
    unfold F; simp
  have e01 : F n (ac+bc) (ad+bd) 0 1 = bellman (ac+bc) (ad+bd) (n-1) (1-(ad+bd)) := by
    unfold F; simp
  rw [← bellman_swap] at r2
  have F00 : F n (ac+bc) (ad+bd) 0 0 = 1 + F n (ac+bc) (ad+bd) 1 0 + F n (ac+bc) (ad+bd) 0 1 := by
    have q1 := F_nonneg n (ac+bc) (ad+bd) 1 0
    have q2 := F_nonneg n (ac+bc) (ad+bd) 0 1
    rw [F_rec n _ _ 0 0 (by omega)]
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add]
    rw [positivePart_of_nonneg (by linarith)]
  have dec := caseI_decomp (n := n) g hg.normalized hneg ac bc ad bd rfl rfl rfl rfl
    (clampField_00 _ _ nbc nbd) (clampField_10 _ _ nbd) (clampField_01 _ _ nbc)
    (clampField_00 _ _ nac nad) (clampField_10 _ _ nad) (clampField_01 _ _ nac) F00
  have base := caseI_hasSymmetricBook (n := n) (by omega) nac nbc nad nbd
    (tableValue (caseI_q n ac bc ad bd) (caseI_ua n ac bc ad bd) (caseI_ub n ac bc ad bd)
      (caseI_mu n ac bc ad bd)) (fun X => rfl)
  have c1 : 0 ≤ I g a b {c} - F n (ac+bc) (ad+bd) 1 0 := by rw [e10]; linarith
  have c2 : 0 ≤ I g a b {d} - F n (ac+bc) (ad+bd) 0 1 := by rw [e01]; linarith
  exact hsb_congr dec
    (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled
      (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled base
        c1 book_rho_abd1) c2 book_rho_abc1)
        (hg.cmi_nonneg _ _ _) (book_rho_acd2 n)) (hg.cmi_nonneg _ _ _) (book_rho_bcd2 n))
        (hg.cmi_nonneg _ _ _) book_rho_abcd1) (hg.cmi_nonneg _ _ _) (book_rho_abcd3 n))
        (hg.condRank_nonneg _ _) book_rho_a1) (hg.condRank_nonneg _ _) book_rho_b1)
        (hg.condRank_nonneg _ _) book_rho_c1) (hg.condRank_nonneg _ _) book_rho_d1)

#print axioms caseI_unit

end BookConjecture
