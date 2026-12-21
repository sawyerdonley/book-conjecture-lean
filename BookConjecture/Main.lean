import BookConjecture.Transport

/-! Case III, normalization by scaling, and the final assembly. (Claude.) -/

open scoped BigOperators
namespace BookConjecture

variable {n : ℕ}

/-! ### Scaling -/

lemma cmi_scale (s : ℝ) (g : Rank Base) (X Y K : Finset Base) :
    cmi (rankScale s g) X Y K = s * cmi g X Y K := by unfold cmi rankScale; ring
lemma I_scale (s : ℝ) (g : Rank Base) (x y : Base) (K : Finset Base) :
    I (rankScale s g) x y K = s * I g x y K := cmi_scale _ _ _ _ _
lemma ingleton_scale (s : ℝ) (g : Rank Base) (x y z w : Base) :
    ingleton (rankScale s g) x y z w = s * ingleton g x y z w := by
  unfold ingleton; simp only [I_scale]; ring
lemma slope_scale (s : ℝ) (g : Rank Base) (x y z : Base) :
    slope (rankScale s g) x y z = s * slope g x y z := by
  unfold slope; simp only [I_scale]; ring

lemma first_scale {s : ℝ} (hs : 0 ≤ s) {g : Rank Base} {x y z w : Base}
    (h : FirstBookInequalities n g x y z w) : FirstBookInequalities n (rankScale s g) x y z w := by
  intro S hS
  have h1 := mul_nonneg hs (h S hS)
  simp only [I_scale, ingleton_scale, slope_scale]
  convert h1 using 1
  rw [mul_add, mul_finsetSum]
  congr 1
  apply Finset.sum_congr rfl; intro p _; ring

lemma second_scale {s : ℝ} (hs : 0 ≤ s) {g : Rank Base} {x y z w : Base}
    (h : SecondBookInequalities n g x y z w) : SecondBookInequalities n (rankScale s g) x y z w := by
  intro t h1 h2
  have := mul_nonneg hs (h t h1 h2)
  simp only [I_scale, ingleton_scale, slope_scale]
  linarith [this]

/-- Normalize one negative Ingleton expression to `-1`, apply a unit construction, rescale. -/
lemma scale_reduce {G : Rank Base} (hG : IsPolymatroid G) (e : Rank Base → ℝ)
    (he : ∀ s G, e (rankScale s G) = s * e G) (hneg : e G < 0)
    (Q : Rank Base → Prop) (hQ : ∀ s, 0 ≤ s → Q G → Q (rankScale s G)) (hQG : Q G)
    (unit : ∀ G', IsPolymatroid G' → e G' = -1 → Q G' → HasSymmetricBook n G') :
    HasSymmetricBook n G := by
  set t := -e G with ht
  have tpos : 0 < t := by linarith
  have hb := unit (rankScale (1/t) G) (hG.scale _ (by positivity))
    (by rw [he, show e G = -t by linarith, mul_neg, one_div, inv_mul_cancel₀ tpos.ne']) (hQ _ (by positivity) hQG)
  have hb2 := hasSymmetricBook_scale hb t tpos.le
  have : rankScale t (rankScale (1/t) G) = G := by
    funext X; simp only [rankScale]; rw [← mul_assoc, mul_one_div_cancel tpos.ne', one_mul]
  rwa [this] at hb2

/-! ### Case III: negative `[cdab]` -/

def e0abN (X : Finset Base) : ℕ :=
  if X.card = 0 then 0 else if X.card = 1 then 2 else if X.card = 2 then
    (if X = {a,b} then 4 else 3) else 4

def e0ab : Rank Base := fun X => (e0abN X : ℝ)

lemma e0abN_submod : ∀ X Y : Finset Base, e0abN (X ∪ Y) + e0abN (X ∩ Y) ≤ e0abN X + e0abN Y := by
  decide

lemma e0abN_mono : ∀ X Y : Finset Base, X ⊆ Y → e0abN X ≤ e0abN Y := by
  decide

lemma e0ab_isPolymatroid : IsPolymatroid e0ab where
  normalized := by simp [e0ab, e0abN]
  monotone := by intro X Y h; exact Nat.cast_le.mpr (e0abN_mono X Y h)
  submodular X Y := by unfold e0ab; exact_mod_cast e0abN_submod X Y

lemma book_e0ab : HasSymmetricBook n e0ab :=
  saturatedSpine_hasSymmetricBook n _ e0ab_isPolymatroid (by
    simp (config := {decide := true}) [e0ab, e0abN, baseSpine, univ_base, a, b])

set_option hygiene false in
macro "norm16III" : tactic => `(tactic| (
  simp (config := {decide := true}) only [I, cmi, condRank, ingleton, a, b, c, d,
    Finset.union_insert, Finset.insert_union, ← Finset.insert_eq, ← LawfulSingleton.insert_emptyc_eq,
    Finset.empty_union, Finset.union_empty, Finset.insert_comm, Finset.insert_idem] at *
  intro X
  rcases base_exhaust X with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp (config := {decide := true}) only [rhoR, e0ab, e0abN, I, cmi,
    condRank, a, b, c, d, Finset.mem_insert, Finset.mem_singleton, Finset.union_insert,
    Finset.insert_union, ← Finset.insert_eq, ← LawfulSingleton.insert_emptyc_eq, Finset.not_mem_empty,
    Finset.empty_union, Finset.union_empty,
    Finset.insert_comm, Finset.insert_idem, Finset.inter_insert_of_mem, Finset.inter_insert_of_not_mem,
    Finset.insert_inter_of_mem, Finset.insert_inter_of_not_mem,
    Finset.card_insert_of_not_mem, Finset.card_empty, Finset.empty_inter,
    Finset.inter_empty, if_true, if_false, and_true, true_and, and_false, false_and, or_false,
    false_or, not_true, not_false_eq_true, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.cast_add,
    min_self, Nat.min_def] <;>
  norm_num <;> (try simp only [LawfulSingleton.insert_emptyc_eq] at *) <;> linarith))

set_option maxHeartbeats 4000000 in
theorem caseIII_decomp (g : Rank Base) (h0 : g ∅ = 0) (hneg : ingleton g c d a b = -1) :
    ∀ X, g X = e0ab X
      + I g c d {a} * rhoR {b,c,d} 1 X + I g c d {b} * rhoR {a,c,d} 1 X
      + I g c a {d} * rhoR {a,c} 1 X + I g d a {c} * rhoR {a,d} 1 X
      + I g c b {d} * rhoR {b,c} 1 X + I g d b {c} * rhoR {b,d} 1 X
      + I g a b {c} * rhoR {a,b,c} 2 X + I g a b {d} * rhoR {a,b,d} 2 X
      + I g a b ∅ * rhoR {a,b,c,d} 1 X + I g c d {a,b} * rhoR {a,b,c,d} 3 X
      + condRank g {c} {a,b,d} * rhoR {c} 1 X + condRank g {d} {a,b,c} * rhoR {d} 1 X
      + condRank g {a} {b,c,d} * rhoR {a} 1 X + condRank g {b} {a,c,d} * rhoR {b} 1 X := by
  norm16III

lemma book_rho_bcd1 : HasSymmetricBook n (rhoR {b,c,d} 1) := by sat_book
lemma book_rho_acd1 : HasSymmetricBook n (rhoR {a,c,d} 1) := by sat_book
lemma book_rho_ac1 : HasSymmetricBook n (rhoR {a,c} 1) := by sat_book
lemma book_rho_ad1 : HasSymmetricBook n (rhoR {a,d} 1) := by sat_book
lemma book_rho_bd1 : HasSymmetricBook n (rhoR {b,d} 1) := by sat_book
lemma book_rho_abd2 : HasSymmetricBook n (rhoR {a,b,d} 2) := by sat_book

theorem caseIII_unit (g : Rank Base) (hg : IsPolymatroid g) (hneg : ingleton g c d a b = -1) :
    HasSymmetricBook n g :=
  hsb_congr (caseIII_decomp g hg.normalized hneg)
    (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled
      (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled
      (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled (hsb_add_scaled book_e0ab
        (hg.cmi_nonneg _ _ _) book_rho_bcd1) (hg.cmi_nonneg _ _ _) book_rho_acd1)
        (hg.cmi_nonneg _ _ _) book_rho_ac1) (hg.cmi_nonneg _ _ _) book_rho_ad1)
        (hg.cmi_nonneg _ _ _) book_rho_bc1) (hg.cmi_nonneg _ _ _) book_rho_bd1)
        (hg.cmi_nonneg _ _ _) book_rho_abc2) (hg.cmi_nonneg _ _ _) book_rho_abd2)
        (hg.cmi_nonneg _ _ _) book_rho_abcd1) (hg.cmi_nonneg _ _ _) (book_rho_abcd3 n))
        (hg.condRank_nonneg _ _) book_rho_c1) (hg.condRank_nonneg _ _) book_rho_d1)
        (hg.condRank_nonneg _ _) book_rho_a1) (hg.condRank_nonneg _ _) book_rho_b1)

#print axioms caseIII_unit

/-! ### Assembly -/

/-- All six Ingleton expressions are nonnegative. -/
def AllIngletonNonneg (g : Rank Base) : Prop :=
  0 ≤ ingleton g a b c d ∧ 0 ≤ ingleton g a c b d ∧ 0 ≤ ingleton g a d b c ∧
  0 ≤ ingleton g b c a d ∧ 0 ≤ ingleton g b d a c ∧ 0 ≤ ingleton g c d a b

/-- **New mathematics, unconditional.** Sufficiency on every polymatroid with a negative
Ingleton expression (Cases I, II in all four orientations, III). -/
theorem sufficiency_negative_chambers (n : ℕ) (hn : 2 ≤ n) (g : Rank Base) (hg : IsPolymatroid g)
    (hB : BookInequalities n g) (hneg : ¬ AllIngletonNonneg g) : HasSymmetricBook n g := by
  obtain ⟨⟨h1abcd, h2abcd⟩, ⟨_, h2bacd⟩, ⟨h1abdc, h2abdc⟩, ⟨_, h2badc⟩⟩ := hB
  have heI : ∀ x y z w, ∀ s G, ingleton (rankScale s G) x y z w = s * ingleton G x y z w :=
    fun x y z w s G => ingleton_scale s G x y z w
  -- Case I
  by_cases I1 : ingleton g a b c d < 0
  · exact scale_reduce hg (fun G => ingleton G a b c d) (heI a b c d) I1
      (fun G => FirstBookInequalities n G a b c d ∧ FirstBookInequalities n G a b d c)
      (fun s hs h => ⟨first_scale hs h.1, first_scale hs h.2⟩) ⟨h1abcd, h1abdc⟩
      (fun G' hG' he hQ => caseI_unit hn G' hG' he hQ.1 hQ.2)
  -- Case III
  by_cases I3 : ingleton g c d a b < 0
  · exact scale_reduce hg (fun G => ingleton G c d a b) (heI c d a b) I3 (fun _ => True)
      (fun _ _ _ => trivial) trivial (fun G' hG' he _ => caseIII_unit G' hG' he)
  -- Case II, four orientations
  have unitII : ∀ G, IsPolymatroid G → ingleton G b d a c < 0 →
      SecondBookInequalities n G a b c d → HasSymmetricBook n G := by
    intro G hG hI hS
    exact scale_reduce hG (fun G => ingleton G b d a c) (heI b d a c) hI
      (fun G => SecondBookInequalities n G a b c d) (fun s hs h => second_scale hs h) hS
      (fun G' hG' he hQ => caseII_unit hn G' hG' he hQ)
  by_cases I2 : ingleton g b d a c < 0
  · exact unitII g hg I2 h2abcd
  have sAB : ∀ x, swapAB x = if x = a then b else if x = b then a else x := fun _ => rfl
  by_cases I4 : ingleton g a d b c < 0
  · apply hsb_of_relabel_AB
    apply unitII _ (relabel_isPolymatroid _ hg)
    · rw [ingleton_relabel]; simpa (config := {decide := true}) [swapAB, a, b, c, d] using I4
    · rw [second_relabel]; simpa (config := {decide := true}) [swapAB, a, b, c, d] using h2bacd
  by_cases I5 : ingleton g b c a d < 0
  · apply hsb_of_relabel_CD
    apply unitII _ (relabel_isPolymatroid _ hg)
    · rw [ingleton_relabel]; simpa (config := {decide := true}) [swapCD, a, b, c, d] using I5
    · rw [second_relabel]; simpa (config := {decide := true}) [swapCD, a, b, c, d] using h2abdc
  by_cases I6 : ingleton g a c b d < 0
  · apply hsb_of_relabel_AB
    apply hsb_of_relabel_CD
    apply unitII _ (relabel_isPolymatroid _ (relabel_isPolymatroid _ hg))
    · rw [ingleton_relabel, ingleton_relabel]
      simpa (config := {decide := true}) [swapAB, swapCD, a, b, c, d] using I6
    · rw [second_relabel, second_relabel]
      simpa (config := {decide := true}) [swapAB, swapCD, a, b, c, d] using h2badc
  exact absurd ⟨not_lt.mp I1, not_lt.mp I6, not_lt.mp I4, not_lt.mp I5, not_lt.mp I2,
    not_lt.mp I3⟩ hneg

#print axioms sufficiency_negative_chambers

/-- Literature input (Matúš–Studený 1995 Ingleton-cone theorem combined with the
subspace book construction of manuscript Section 2): NOT formalized here. -/
def IngletonRegionBooks : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ g : Rank Base, IsPolymatroid g → AllIngletonNonneg g → HasSymmetricBook n g

/-- Sufficiency, conditional only on the Ingleton-region input. -/
theorem bookSufficiency_of_ingletonRegion (hMS : IngletonRegionBooks) : BookSufficiency := by
  intro n hn g hg hB
  by_cases h : AllIngletonNonneg g
  · exact hMS n hn g hg h
  · exact sufficiency_negative_chambers n hn g hg hB h

/-- Conjecture 9, conditional on two published results: the Ingleton-region input and
Csirmaz's necessity theorem (Theorem 10). -/
theorem conjecture9_of_literature (hMS : IngletonRegionBooks) (hN : PublishedNecessity) :
    Conjecture9 :=
  conjecture_of_directions (bookSufficiency_of_ingletonRegion hMS) hN

#print axioms bookSufficiency_of_ingletonRegion
#print axioms conjecture9_of_literature

end BookConjecture
