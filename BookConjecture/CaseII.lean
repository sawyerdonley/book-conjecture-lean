import BookConjecture.CaseI
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Manuscript Section 6 (Case II, normalized `[bdac] = -1`): the arrays (13)–(14)
satisfy every elemental condition. (Claude.) -/

open scoped BigOperators
namespace BookConjecture

section CaseII
variable (n : ℕ) (α β : ℝ)

/-- `f_j = ∑_{r=j}^{n-1} [1 - rD]_+`, manuscript eq. (15). -/
def fII (j : ℕ) : ℝ := ∑ i ∈ Finset.range (n - j), caseIIDelta α β (j + i)

/-- Shifted scalar sequence: `phiII (s+1) = f_s`, and `phiII 0 = f_0 + 1`. -/
def phiII : ℕ → ℝ
  | 0 => fII n α β 0 + 1
  | s+1 => fII n α β s

def caseII_ua (_α β : ℝ) : Arr3 := fun k l m => if k + m = 0 then caseIIA β l else 0
def caseII_ub (α _β : ℝ) : Arr3 := fun _ l m => if m = 0 then caseIIB α l else 0
def caseII_mu : Arr3 := fun k l m => if k + m = 0 then phiII n α β (l+1) else phiII n α β (k+l+m)
def caseII_q : ℝ := 3 + α + β + fII n α β 1

variable {n α β}

lemma caseIIDelta_nonneg (j : ℕ) : 0 ≤ caseIIDelta α β j := positivePart_nonneg _

lemma fII_succ {j : ℕ} (hj : j < n) : fII n α β j = caseIIDelta α β j + fII n α β (j+1) := by
  unfold fII
  rw [show n - j = (n - (j+1)) + 1 by omega, Finset.sum_range_succ']
  simp only [add_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  omega

lemma fII_zero {j : ℕ} (hj : n ≤ j) : fII n α β j = 0 := by
  simp [fII, Nat.sub_eq_zero_of_le hj]

lemma fII_nonneg (j : ℕ) : 0 ≤ fII n α β j :=
  Finset.sum_nonneg (fun i _ => caseIIDelta_nonneg _)

lemma fII_anti (j : ℕ) : fII n α β (j+1) ≤ fII n α β j := by
  by_cases hj : j < n
  · rw [fII_succ hj]; linarith [caseIIDelta_nonneg (α := α) (β := β) j]
  · rw [fII_zero (by omega), fII_zero (by omega)]

lemma fII_conv (hα : 0 ≤ α) (hβ : 0 ≤ β) (j : ℕ) :
    2 * fII n α β (j+1) ≤ fII n α β j + fII n α β (j+2) := by
  by_cases hj : j + 1 < n
  · rw [fII_succ (show j < n by omega), fII_succ hj]
    linarith [caseIIDelta_mono α β hα hβ j]
  · rw [fII_zero (show n ≤ j+1 by omega), fII_zero (show n ≤ j+2 by omega)]
    linarith [fII_nonneg (n := n) (α := α) (β := β) j]

lemma phiII_nonneg (j : ℕ) : 0 ≤ phiII n α β j := by
  cases j with
  | zero => simp only [phiII]; linarith [fII_nonneg (n := n) (α := α) (β := β) 0]
  | succ j => exact fII_nonneg j

lemma phiII_anti (j : ℕ) : phiII n α β (j+1) ≤ phiII n α β j := by
  cases j with
  | zero => simp only [phiII]; linarith
  | succ j => exact fII_anti j

lemma phiII_conv (hn : 1 ≤ n) (hα : 0 ≤ α) (hβ : 0 ≤ β) (j : ℕ) :
    2 * phiII n α β (j+1) ≤ phiII n α β j + phiII n α β (j+2) := by
  cases j with
  | zero =>
    simp only [phiII]
    rw [fII_succ (show 0 < n by omega)]
    have : caseIIDelta α β 0 = 1 := by simp [caseIIDelta, positivePart]
    linarith
  | succ j => exact fII_conv hα hβ j

lemma phiII_succ {j : ℕ} (hj : j < n) :
    phiII n α β (j+1) = caseIIDelta α β j + phiII n α β (j+2) := fII_succ hj

lemma caseIIA_nonneg (b : ℝ) (j : ℕ) : 0 ≤ caseIIA b j := positivePart_nonneg _
lemma caseIIB_nonneg (a : ℝ) (j : ℕ) : 0 ≤ caseIIB a j := positivePart_nonneg _
lemma caseIIB_le_one (a : ℝ) (ha : 0 ≤ a) (j : ℕ) : caseIIB a (j+1) ≤ 1 := by
  unfold caseIIB positivePart
  apply max_le _ (by norm_num)
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) ha]

set_option hygiene false in
macro "caseII_hintsL" : tactic => `(tactic| (
  have := Pd l; have := Pd (l+1); have := Ag l; have := Am l; have := Am (l+1);
  have := Bm l; have := Bm (l+1); have := Ac l; have := Bc l; have := Dm l; have := FP l;
  have := An l; have := An (l+1); have := An (l+2); have := Bn l; have := Bn (l+1);
  have := Bn (l+2); have := Dn l; have := Dn (l+1); have := B1 l; have := Pn (l+1);
  have := Pn (l+2); have := Pn (l+3); have := Pa (l+1); have := Pa (l+2); have := Pc (l+1)))

set_option hygiene false in
macro "caseII_hintsP" : tactic => `(tactic| (
  have := Pa (k+l+m); have := Pa (k+l+m+1); have := Pc (k+l+m); have := Pn (k+l+m);
  have := Pn (k+l+m+1); have := Pn (k+l+m+2); have := Bm l; have := Bm (l+1); have := Bc l;
  have := Bn l; have := Bn (l+1); have := Bn (l+2); have := An l; have := An (l+1);
  have := An (l+2); have := B1 l; have := Am l; have := Am (l+1)))

macro "caseII_close" : tactic =>
  `(tactic| (split_ifs <;> (try omega) <;> (try ring_nf at *) <;> (try contradiction) <;> linarith))

set_option hygiene false in
macro "caseII_setup" : tactic => `(tactic| (
  have Pd := caseII_partner_drop α β hα hβ
  have Ag := caseIIA_ge_delta α β hα hβ
  have Am := caseIIA_mono β hβ
  have Bm := caseIIB_mono α hα
  have Ac := caseIIA_convex β
  have Bc := caseIIB_convex α
  have Dm := caseIIDelta_mono α β hα hβ
  have FP := caseII_fresh_partner α β hα hβ
  have An := caseIIA_nonneg β
  have Bn := caseIIB_nonneg α
  have Dn := caseIIDelta_nonneg (α := α) (β := β)
  have Pn := phiII_nonneg (n := n) (α := α) (β := β)
  have Pa := phiII_anti (n := n) (α := α) (β := β)
  have Pc := phiII_conv hn hα hβ
  have B1 := caseIIB_le_one α hα))

set_option hygiene false in
macro "caseII_drop" : tactic => `(tactic| (
  caseII_setup
  intro k l m hv
  by_cases h0 : k = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := h0
    caseII_hintsL
    have := phiII_succ (n := n) (α := α) (β := β) (j := l) (by omega)
    simp only [caseII_ua, caseII_ub, caseII_mu]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> caseII_close
  · have hp : 1 ≤ k + m := by omega
    caseII_hintsP
    simp only [caseII_ua, caseII_ub, caseII_mu]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> caseII_close))

set_option hygiene false in
macro "caseII_same" : tactic => `(tactic| (
  caseII_setup
  intro k l m hv
  by_cases h0 : k = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := h0
    caseII_hintsL
    have := phiII_succ (n := n) (α := α) (β := β) (j := l) (by omega)
    simp only [caseII_ua, caseII_ub, caseII_mu]
    caseII_close
  · have hp : 1 ≤ k + m := by omega
    caseII_hintsP
    simp only [caseII_ua, caseII_ub, caseII_mu]
    caseII_close))

set_option hygiene false in
macro "caseII_mixed" : tactic => `(tactic| (
  caseII_setup
  intro k l m hv
  by_cases h0 : k = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := h0
    caseII_hintsL
    have := phiII_succ (n := n) (α := α) (β := β) (j := l) (by omega)
    have := phiII_succ (n := n) (α := α) (β := β) (j := l+1) (by omega)
    clear Pd Ag Am Bm Ac Bc Dm FP An Bn Dn Pn Pa Pc B1
    simp only [caseII_ua, caseII_ub, caseII_mu]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> caseII_close
  · have hp : 1 ≤ k + m := by omega
    caseII_hintsP
    clear Pd Ag Am Bm Ac Bc Dm FP An Bn Dn Pn Pa Pc B1
    simp only [caseII_ua, caseII_ub, caseII_mu]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> caseII_close))

variable (hn : 1 ≤ n) (hα : 0 ≤ α) (hβ : 0 ≤ β)
include hn hα hβ

lemma caseII_drop_a : DropOK n (caseII_ua α β) := by caseII_drop
lemma caseII_drop_b : DropOK n (caseII_ub α β) := by caseII_drop
lemma caseII_drop_amu : DropOK n (fun k l m => caseII_ua α β k l m + caseII_mu n α β k l m) := by
  caseII_drop
lemma caseII_drop_bmu : DropOK n (fun k l m => caseII_ub α β k l m + caseII_mu n α β k l m) := by
  caseII_drop
lemma caseII_same_a : SameOK n (caseII_ua α β) := by caseII_same
lemma caseII_same_b : SameOK n (caseII_ub α β) := by caseII_same
lemma caseII_same_0 : SameOK n (fun k l m => caseII_ua α β k l m + caseII_ub α β k l m +
    caseII_mu n α β k l m) := by caseII_same
set_option maxHeartbeats 1000000 in
lemma caseII_mixed_a : MixedOK n (caseII_ua α β) := by caseII_mixed
set_option maxHeartbeats 1000000 in
lemma caseII_mixed_b : MixedOK n (caseII_ub α β) := by caseII_mixed
set_option maxHeartbeats 1000000 in
lemma caseII_mixed_0 : MixedOK n (fun k l m => caseII_ua α β k l m + caseII_ub α β k l m +
    caseII_mu n α β k l m) := by caseII_mixed

omit hn hα hβ in
theorem caseII_conditions (hn : 1 ≤ n) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    CountConditions n (caseII_q n α β) (caseII_ua α β) (caseII_ub α β) (caseII_mu n α β) := by
  caseII_setup
  refine ⟨?norm, ?ta, ?tb, ?mu, caseII_drop_a hn hα hβ, caseII_drop_b hn hα hβ,
    caseII_drop_amu hn hα hβ, caseII_drop_bmu hn hα hβ, caseII_same_a hn hα hβ,
    caseII_same_b hn hα hβ, caseII_same_0 hn hα hβ, caseII_mixed_a hn hα hβ,
    caseII_mixed_b hn hα hβ, caseII_mixed_0 hn hα hβ⟩
  · simp only [caseII_ua, caseII_ub, caseII_mu, caseII_q, add_zero, if_true, phiII]
    rw [fII_succ (show 0 < n by omega)]
    simp only [caseIIA, caseIIB, caseIIDelta, positivePart, Nat.cast_zero, zero_mul, sub_zero]
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by norm_num)]
    ring
  · simp only [caseII_ua]; split_ifs
    · exact An _
    · exact le_refl _
  · simp only [caseII_ub]; split_ifs
    · exact Bn _
    · exact le_refl _
  · intro k l m _; simp only [caseII_mu]; split_ifs <;> exact Pn _

#print axioms caseII_conditions

omit hn hα hβ in
theorem caseII_hasSymmetricBook (hn : 1 ≤ n) (hα : 0 ≤ α) (hβ : 0 ≤ β) (g : Rank Base)
    (hg : ∀ X, g X = tableValue (caseII_q n α β) (caseII_ua α β) (caseII_ub α β)
      (caseII_mu n α β) X) : HasSymmetricBook n g :=
  hasSymmetricBook_of_counts (caseII_conditions hn hα hβ) g hg

#print axioms caseII_hasSymmetricBook

end CaseII
end BookConjecture
