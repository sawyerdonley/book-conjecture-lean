import BookConjecture.CaseIFinal

/-! Case II sufficiency for the chamber `[bdac] = -1`. (Claude.) -/

open scoped BigOperators
namespace BookConjecture

variable {n : ℕ}

def chainS (D : ℝ) (m : ℕ) : ℝ := ∑ r ∈ Finset.range m, positivePart (1 - ((r : ℝ) + 1) * D)

/-- The positive part of a nonincreasing affine chain is attained by an initial segment. -/
lemma chainS_bound (D : ℝ) (hD : 0 ≤ D) (m : ℕ) :
    (0 < 1 - (m : ℝ) * D → chainS D m = m - (m : ℝ) * (m + 1) / 2 * D) ∧
    ∃ t : ℕ, t ≤ m ∧ chainS D m ≤ t - (t : ℝ) * (t + 1) / 2 * D := by
  induction m with
  | zero => exact ⟨fun _ => by simp [chainS], 0, le_rfl, by simp [chainS]⟩
  | succ m ih =>
    have hs : chainS D (m+1) = chainS D m + positivePart (1 - ((m : ℝ) + 1) * D) := by
      simp [chainS, Finset.sum_range_succ]
    have first : 0 < 1 - ((m+1 : ℕ) : ℝ) * D →
        chainS D (m+1) = ((m+1 : ℕ) : ℝ) - ((m+1 : ℕ) : ℝ) * ((m+1 : ℕ) + 1) / 2 * D := by
      intro hp
      push_cast at hp ⊢
      have hm : 0 < 1 - (m : ℝ) * D := by nlinarith
      rw [hs, ih.1 hm, positivePart_of_nonneg hp.le]
      ring
    refine ⟨first, ?_⟩
    by_cases hp : 0 < 1 - ((m+1 : ℕ) : ℝ) * D
    · exact ⟨m+1, le_rfl, (first hp).le⟩
    · obtain ⟨t, ht, hb⟩ := ih.2
      refine ⟨t, by omega, ?_⟩
      rw [hs, positivePart_of_nonpos (by push_cast at hp; linarith)]
      linarith

lemma fII_one_eq (α β : ℝ) : fII n α β 1 = chainS (α+β) (n-1) := by
  unfold fII chainS caseIIDelta
  apply Finset.sum_congr rfl
  intro i _
  congr 1; push_cast; ring

lemma caseII_root (g : Rank Base) (hg : IsPolymatroid g) (hneg : ingleton g b d a c = -1)
    (h2 : SecondBookInequalities n g a b c d) :
    fII n (I g a d {b}) (I g b d {a}) 1 ≤ I g a b {d} := by
  have hD : 0 ≤ I g a d {b} + I g b d {a} := add_nonneg (hg.cmi_nonneg _ _ _) (hg.cmi_nonneg _ _ _)
  obtain ⟨t, ht, hb⟩ := (chainS_bound _ hD (n-1)).2
  rw [fII_one_eq]
  have hI : 0 ≤ I g a b {d} := hg.cmi_nonneg _ _ _
  rcases Nat.eq_zero_or_pos t with h0|hpos
  · subst h0; simp at hb; linarith
  · have hh := h2 t hpos ht
    rw [hneg] at hh
    have hs : slope g a b d = I g a d {b} + I g b d {a} := rfl
    rw [hs] at hh
    linarith

set_option maxHeartbeats 4000000 in
theorem caseII_decomp (g : Rank Base) (h0 : g ∅ = 0) (hneg : ingleton g b d a c = -1)
    (α β : ℝ) (hα : α = I g a d {b}) (hβ : β = I g b d {a})
    (A0 : caseIIA β 0 = 1 + β) (A1 : caseIIA β 1 = 1)
    (B0 : caseIIB α 0 = 1 + α) (B1 : caseIIB α 1 = 1)
    (P1 : phiII n α β 1 = 1 + fII n α β 1) (P2 : phiII n α β 2 = fII n α β 1) :
    ∀ X, g X = tableValue (caseII_q n α β) (caseII_ua α β) (caseII_ub α β) (caseII_mu n α β) X
      + (I g a b {d} - fII n α β 1) * rhoR {a,b} 1 X
      + I g b d {c} * rhoR {a,b,d} 1 X + I g b c {d} * rhoR {b,c} 1 X
      + I g c d {b} * rhoR {c,d} 1 X + I g a c {b} * rhoR {a,b,c} 2 X
      + I g a c {d} * rhoR {a,c,d} 2 X + I g a c ∅ * rhoR {a,b,c,d} 1 X
      + I g b d {a,c} * rhoR {a,b,c,d} 3 X
      + condRank g {b} {a,c,d} * rhoR {b} 1 X + condRank g {d} {a,b,c} * rhoR {d} 1 X
      + condRank g {a} {b,c,d} * rhoR {a} 1 X + condRank g {c} {a,b,d} * rhoR {c} 1 X := by
  norm16h

lemma book_rho_ab1 : HasSymmetricBook n (rhoR {a,b} 1) := by sat_book
lemma book_rho_bc1 : HasSymmetricBook n (rhoR {b,c} 1) := by sat_book
lemma book_rho_abc2 : HasSymmetricBook n (rhoR {a,b,c} 2) := by sat_book

theorem caseII_unit (hn : 2 ≤ n) (g : Rank Base) (hg : IsPolymatroid g)
    (hneg : ingleton g b d a c = -1) (h2 : SecondBookInequalities n g a b c d) :
    HasSymmetricBook n g := by
  set α := I g a d {b} with hαd
  set β := I g b d {a} with hβd
  have nα : 0 ≤ α := hg.cmi_nonneg _ _ _
  have nβ : 0 ≤ β := hg.cmi_nonneg _ _ _
  have root := caseII_root g hg hneg h2
  have A0 : caseIIA β 0 = 1 + β := by
    unfold caseIIA; rw [positivePart_of_nonneg (by simp; linarith)]; simp
  have A1 : caseIIA β 1 = 1 := by
    unfold caseIIA; rw [positivePart_of_nonneg (by simp)]; simp
  have B0 : caseIIB α 0 = 1 + α := by
    unfold caseIIB; rw [positivePart_of_nonneg (by simp; linarith)]; simp
  have B1 : caseIIB α 1 = 1 := by
    unfold caseIIB; rw [positivePart_of_nonneg (by simp)]; simp
  have P1 : phiII n α β 1 = 1 + fII n α β 1 := by
    show fII n α β 0 = _
    rw [fII_succ (show 0 < n by omega)]
    simp [caseIIDelta, positivePart]
  have P2 : phiII n α β 2 = fII n α β 1 := rfl
  have dec := caseII_decomp (n := n) g hg.normalized hneg α β rfl rfl A0 A1 B0 B1 P1 P2
  have base := caseII_hasSymmetricBook (n := n) (by omega) nα nβ
    (tableValue (caseII_q n α β) (caseII_ua α β) (caseII_ub α β) (caseII_mu n α β)) (fun X => rfl)
  have c1 : 0 ≤ I g a b {d} - fII n α β 1 := by linarith
  exact hsb_congr dec
    (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled
      (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled
      (hsb_add_scaled (hsb_add_scaled base
        c1 book_rho_ab1) (hg.cmi_nonneg _ _ _) book_rho_abd1)
        (hg.cmi_nonneg _ _ _) book_rho_bc1) (hg.cmi_nonneg _ _ _) (book_rho_cd1 n))
        (hg.cmi_nonneg _ _ _) book_rho_abc2) (hg.cmi_nonneg _ _ _) (book_rho_acd2 n))
        (hg.cmi_nonneg _ _ _) book_rho_abcd1) (hg.cmi_nonneg _ _ _) (book_rho_abcd3 n))
        (hg.condRank_nonneg _ _) book_rho_b1) (hg.condRank_nonneg _ _) book_rho_d1)
        (hg.condRank_nonneg _ _) book_rho_a1) (hg.condRank_nonneg _ _) book_rho_c1)

#print axioms caseII_unit

end BookConjecture
