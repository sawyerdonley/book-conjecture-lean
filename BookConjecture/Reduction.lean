import BookConjecture.Modular
import BookConjecture.CaseII
import BookConjecture.Downsets

/-! Chamber reduction (manuscript Lemma 6) for the negative chambers: the retained
marginal is the case table and the removed part is a nonnegative combination of
uniform summands, each with a book. (Claude.) -/

open scoped BigOperators
namespace BookConjecture

variable {n : ℕ}

lemma IsPolymatroid.cmi_nonneg {g : Rank Base} (hg : IsPolymatroid g) (X Y K : Finset Base) :
    0 ≤ cmi g X Y K := by
  unfold cmi
  have h1 := hg.submodular (X ∪ K) (Y ∪ K)
  have e : X ∪ K ∪ (Y ∪ K) = X ∪ Y ∪ K := by ext; simp only [Finset.mem_union]; tauto
  have h2 := hg.monotone (show K ⊆ (X ∪ K) ∩ (Y ∪ K) from fun x hx => by simp [hx])
  rw [e] at h1; linarith

lemma IsPolymatroid.condRank_nonneg {g : Rank Base} (hg : IsPolymatroid g) (X K : Finset Base) :
    0 ≤ condRank g X K := by
  unfold condRank; linarith [hg.monotone (show K ⊆ X ∪ K from Finset.subset_union_right)]

lemma hsb_congr {g g' : Rank Base} (h : ∀ X, g X = g' X) (hb : HasSymmetricBook n g') :
    HasSymmetricBook n g := by
  have : g = g' := funext h
  rw [this]; exact hb

lemma hsb_add_scaled {g ρ : Rank Base} (hg : HasSymmetricBook n g) {t : ℝ} (ht : 0 ≤ t)
    (hρ : HasSymmetricBook n ρ) : HasSymmetricBook n (fun X => g X + t * ρ X) :=
  hasSymmetricBook_add hg (hasSymmetricBook_scale hρ t ht)

lemma univ_base : (Finset.univ : Finset Base) = {0,1,2,3} := by decide

set_option hygiene false in
macro "sat_book" : tactic => `(tactic| (
  apply rhoR_saturated_book
  simp (config := {decide := true}) [rhoR, baseSpine, univ_base, a, b, c, d]))

lemma book_rho_abd1 : HasSymmetricBook n (rhoR {a,b,d} 1) := by sat_book
lemma book_rho_abc1 : HasSymmetricBook n (rhoR {a,b,c} 1) := by sat_book
lemma book_rho_abcd1 : HasSymmetricBook n (rhoR {a,b,c,d} 1) := by sat_book
lemma book_rho_a1 : HasSymmetricBook n (rhoR {a} 1) := by sat_book
lemma book_rho_b1 : HasSymmetricBook n (rhoR {b} 1) := by sat_book

-- Normalizer for rank expressions on concrete subsets of `abcd`.
set_option hygiene false in
macro "norm16" : tactic => `(tactic| (
  intro X
  rcases base_exhaust X with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp (config := {decide := true}) only [rhoR, tableValue, baseState, Arr3.at, zext, I, cmi,
    condRank, a, b, c, d, Finset.mem_insert, Finset.mem_singleton, Finset.union_insert,
    Finset.insert_union, ← Finset.insert_eq, ← LawfulSingleton.insert_emptyc_eq, Finset.not_mem_empty, Finset.empty_union, Finset.union_empty,
    Finset.insert_comm, Finset.insert_idem, Finset.inter_insert_of_mem, Finset.inter_insert_of_not_mem,
    Finset.insert_inter_of_mem, Finset.insert_inter_of_not_mem, Finset.singleton_inter_of_mem,
    Finset.singleton_inter_of_not_mem, Finset.inter_singleton_of_mem, Finset.inter_singleton_of_not_mem,
    Finset.card_insert_of_not_mem, Finset.card_singleton, Finset.card_empty, Finset.empty_inter,
    Finset.inter_empty, if_true, if_false, and_true, true_and, and_false, false_and, or_false,
    false_or, not_true, not_false_eq_true, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;>
  norm_num))

set_option hygiene false in
macro "norm16h" : tactic => `(tactic| (
  simp (config := {decide := true}) only [I, cmi, condRank, ingleton, a, b, c, d,
    Finset.union_insert, Finset.insert_union, ← Finset.insert_eq, ← LawfulSingleton.insert_emptyc_eq,
    Finset.empty_union, Finset.union_empty, Finset.insert_comm, Finset.insert_idem] at *
  intro X
  rcases base_exhaust X with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp (config := {decide := true}) only [rhoR, tableValue, baseState, Arr3.at, zext, monly,
    caseI_ua, caseI_ub, caseI_mu, caseI_q, caseII_ua, caseII_ub, caseII_mu, caseII_q, I, cmi,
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
theorem caseI_decomp (g : Rank Base) (h0 : g ∅ = 0) (hneg : ingleton g a b c d = -1)
    (ac bc ad bd : ℝ) (hac : ac = I g a c {b}) (hbc : bc = I g b c {a}) (had : ad = I g a d {b})
    (hbd : bd = I g b d {a})
    (A00 : clampField bc bd 0 0 = 1 + bc + bd) (A10 : clampField bc bd 1 0 = 1 + bd)
    (A01 : clampField bc bd 0 1 = 1 + bc)
    (B00 : clampField ac ad 0 0 = 1 + ac + ad) (B10 : clampField ac ad 1 0 = 1 + ad)
    (B01 : clampField ac ad 0 1 = 1 + ac)
    (F00 : F n (ac+bc) (ad+bd) 0 0 = 1 + F n (ac+bc) (ad+bd) 1 0 + F n (ac+bc) (ad+bd) 0 1) :
    ∀ X, g X = tableValue (caseI_q n ac bc ad bd) (caseI_ua n ac bc ad bd) (caseI_ub n ac bc ad bd)
        (caseI_mu n ac bc ad bd) X
      + (I g a b {c} - F n (ac+bc) (ad+bd) 1 0) * rhoR {a,b,d} 1 X
      + (I g a b {d} - F n (ac+bc) (ad+bd) 0 1) * rhoR {a,b,c} 1 X
      + I g c d {a} * rhoR {a,c,d} 2 X + I g c d {b} * rhoR {b,c,d} 2 X
      + I g c d ∅ * rhoR {a,b,c,d} 1 X + I g a b {c,d} * rhoR {a,b,c,d} 3 X
      + condRank g {a} {b,c,d} * rhoR {a} 1 X + condRank g {b} {a,c,d} * rhoR {b} 1 X
      + condRank g {c} {a,b,d} * rhoR {c} 1 X + condRank g {d} {a,b,c} * rhoR {d} 1 X := by
  norm16h

end BookConjecture
