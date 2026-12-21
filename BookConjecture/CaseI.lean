import BookConjecture.CountBook
import BookConjecture.Grid
import BookConjecture.CaseChecks

/-! Manuscript Section 5 (Case I): the count arrays `(A,B,F)` on `m = 0`, zero on `m ≥ 1`,
satisfy all elemental conditions. (Claude.) -/

namespace BookConjecture

/-- Zero extension from the `m = 0` layer. -/
def zext (V : ℕ → ℕ → ℝ) : Arr3 := fun k l m => if m = 0 then V k l else 0

structure Shape2 (n : ℕ) (V : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ k l, k+l ≤ n → 0 ≤ V k l
  monoK : ∀ k l, k+l+1 ≤ n → V (k+1) l ≤ V k l
  monoL : ∀ k l, k+l+1 ≤ n → V k (l+1) ≤ V k l
  convK : ∀ k l, k+l+2 ≤ n → 2 * V (k+1) l ≤ V k l + V (k+2) l
  convL : ∀ k l, k+l+2 ≤ n → 2 * V k (l+1) ≤ V k l + V k (l+2)
  smod : ∀ k l, k+l+2 ≤ n → V (k+1) l + V k (l+1) ≤ V k l + V (k+1) (l+1)

lemma Shape2.add {n : ℕ} {V W : ℕ → ℕ → ℝ} (hV : Shape2 n V) (hW : Shape2 n W) :
    Shape2 n (fun k l => V k l + W k l) where
  nonneg k l h := add_nonneg (hV.nonneg k l h) (hW.nonneg k l h)
  monoK k l h := add_le_add (hV.monoK k l h) (hW.monoK k l h)
  monoL k l h := add_le_add (hV.monoL k l h) (hW.monoL k l h)
  convK k l h := by linarith [hV.convK k l h, hW.convK k l h]
  convL k l h := by linarith [hV.convL k l h, hW.convL k l h]
  smod k l h := by linarith [hV.smod k l h, hW.smod k l h]

lemma zext_add (V W : ℕ → ℕ → ℝ) :
    (fun k l m => zext V k l m + zext W k l m) = zext (fun k l => V k l + W k l) := by
  funext k l m; unfold zext; split_ifs <;> simp

lemma Shape2.drop {n : ℕ} {V : ℕ → ℕ → ℝ} (h : Shape2 n V) : DropOK n (zext V) := by
  intro k l m hv
  unfold zext
  by_cases hm : m = 0
  · subst hm
    simp only [if_true, Nat.zero_add, one_ne_zero, if_false]
    exact ⟨h.monoK k l (by omega), h.monoL k l (by omega), h.nonneg _ _ (by omega),
      h.nonneg _ _ (by omega)⟩
  · simp [hm]

lemma Shape2.mixed {n : ℕ} {V : ℕ → ℕ → ℝ} (h : Shape2 n V) : MixedOK n (zext V) := by
  intro k l m hv
  unfold zext
  by_cases hm : m = 0
  · subst hm
    simp only [if_true, Nat.zero_add, one_ne_zero, if_false, show (2:ℕ) ≠ 0 by omega, add_zero,
      zero_add, mul_zero]
    refine ⟨h.convK k l (by omega), h.convL k l (by omega), h.smod k l (by omega),
      h.monoK (k+1) l (by omega), h.monoK k (l+1) (by omega), h.monoL (k+1) l (by omega),
      h.monoL k (l+1) (by omega), h.nonneg _ _ (by omega), h.nonneg _ _ (by omega),
      h.nonneg _ _ (by omega)⟩
  · simp [hm]

/-- A clamped affine field `[1 + u + v - k u - l v]_+`. -/
def clampField (u v : ℝ) (k l : ℕ) : ℝ := positivePart (1 + u + v - (k : ℝ) * u - (l : ℝ) * v)

lemma clampField_shape (n : ℕ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : Shape2 n (clampField u v) where
  nonneg k l _ := positivePart_nonneg _
  monoK k l _ := positivePart_mono (by push_cast; linarith)
  monoL k l _ := positivePart_mono (by push_cast; linarith)
  convK k l _ := positivePart_convex _ _ _ (by push_cast; linarith)
  convL k l _ := positivePart_convex _ _ _ (by push_cast; linarith)
  smod k l _ := positivePart_square _ _ _ _ (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)

lemma F_shape (n : ℕ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) : Shape2 n (F n C D) where
  nonneg k l _ := F_nonneg n C D k l
  monoK k l h := F_mono_k n C D hC k l (by omega)
  monoL k l h := F_mono_l n C D hD k l (by omega)
  convK k l h := F_convex_k n C D hC hD k l h
  convL k l h := F_convex_l n C D hC hD k l h
  smod k l h := F_supermod n C D hC hD k l h

/-- Same-page slack of a clamped affine field is at most `[1 - t]_+`. -/
lemma clampField_same (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (k l : ℕ) :
    clampField u v (k+1) l + clampField u v k (l+1) - clampField u v k l ≤
      positivePart (1 - ((k : ℝ) * u + (l : ℝ) * v)) := by
  have h := affineCap_le u v ((k : ℝ) * u + (l : ℝ) * v) hu hv
  unfold affineCap at h
  unfold clampField
  push_cast
  have e1 : 1 + u + v - ((k : ℝ) + 1) * u - (l : ℝ) * v = 1 + v - ((k : ℝ) * u + (l : ℝ) * v) := by ring
  have e2 : 1 + u + v - (k : ℝ) * u - ((l : ℝ) + 1) * v = 1 + u - ((k : ℝ) * u + (l : ℝ) * v) := by ring
  have e3 : 1 + u + v - (k : ℝ) * u - (l : ℝ) * v = 1 + u + v - ((k : ℝ) * u + (l : ℝ) * v) := by ring
  rw [e1, e2, e3]
  linarith

lemma posPart_one_sub_le_one (t : ℝ) (ht : 0 ≤ t) : positivePart (1 - t) ≤ 1 := by
  unfold positivePart; exact max_le (by linarith) (by norm_num)

section CaseI

def caseI_ua (_n : ℕ) (_ac bc _ad bd : ℝ) : Arr3 := zext (clampField bc bd)
def caseI_ub (_n : ℕ) (ac _bc ad _bd : ℝ) : Arr3 := zext (clampField ac ad)
def caseI_mu (n : ℕ) (ac bc ad bd : ℝ) : Arr3 := zext (F n (ac+bc) (ad+bd))
def caseI_q (n : ℕ) (ac bc ad bd : ℝ) : ℝ :=
  3 + (ac+bc) + (ad+bd) + F n (ac+bc) (ad+bd) 1 0 + F n (ac+bc) (ad+bd) 0 1

variable {n : ℕ} {ac bc ad bd : ℝ}

theorem caseI_conditions (hn : 1 ≤ n) (hac : 0 ≤ ac) (hbc : 0 ≤ bc) (had : 0 ≤ ad) (hbd : 0 ≤ bd) :
    CountConditions n (caseI_q n ac bc ad bd) (caseI_ua n ac bc ad bd) (caseI_ub n ac bc ad bd)
      (caseI_mu n ac bc ad bd) := by
  have hC : 0 ≤ ac + bc := add_nonneg hac hbc
  have hD : 0 ≤ ad + bd := add_nonneg had hbd
  have sA := clampField_shape n bc bd hbc hbd
  have sB := clampField_shape n ac ad hac had
  have sF := F_shape n (ac+bc) (ad+bd) hC hD
  have e0 : (fun k l m => caseI_ua n ac bc ad bd k l m + caseI_ub n ac bc ad bd k l m +
      caseI_mu n ac bc ad bd k l m) =
      zext (fun k l => (clampField bc bd k l + clampField ac ad k l) + F n (ac+bc) (ad+bd) k l) := by
    funext k l m; simp only [caseI_ua, caseI_ub, caseI_mu, zext]; split_ifs <;> simp
  have ea : (fun k l m => caseI_ua n ac bc ad bd k l m + caseI_mu n ac bc ad bd k l m) =
      zext (fun k l => clampField bc bd k l + F n (ac+bc) (ad+bd) k l) := zext_add _ _
  have eb : (fun k l m => caseI_ub n ac bc ad bd k l m + caseI_mu n ac bc ad bd k l m) =
      zext (fun k l => clampField ac ad k l + F n (ac+bc) (ad+bd) k l) := zext_add _ _
  have s0 := (sA.add sB).add sF
  refine ⟨?norm, ?ta, ?tb, ?mu, sA.drop, sB.drop, ?_, ?_, ?sa, ?sb, ?s0, sA.mixed, sB.mixed, ?_⟩
  · -- normalization: F(0,0) = 1 + F(1,0) + F(0,1)
    have hrec := F_rec n (ac+bc) (ad+bd) 0 0 (by omega)
    have h10 := F_nonneg n (ac+bc) (ad+bd) 1 0
    have h01 := F_nonneg n (ac+bc) (ad+bd) 0 1
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add] at hrec
    rw [positivePart_of_nonneg (by linarith)] at hrec
    simp only [caseI_ua, caseI_ub, caseI_mu, caseI_q, zext, if_true, clampField, Nat.cast_zero,
      zero_mul, sub_zero]
    rw [positivePart_of_nonneg (by linarith), positivePart_of_nonneg (by linarith), hrec]
    ring
  · simp only [caseI_ua, zext]; split_ifs
    · exact positivePart_nonneg _
    · exact le_refl _
  · simp only [caseI_ub, zext]; split_ifs
    · exact positivePart_nonneg _
    · exact le_refl _
  · intro k l m hv; simp only [caseI_mu, zext]; split_ifs
    · exact F_nonneg _ _ _ _ _
    · exact le_refl _
  · rw [ea]; exact (sA.add sF).drop
  · rw [eb]; exact (sB.add sF).drop
  · intro k l m hv
    simp only [caseI_ua, zext]
    by_cases hm : m = 0
    · subst hm; simp only [if_true, Nat.zero_add, one_ne_zero, if_false, sub_zero]
      exact le_trans (clampField_same bc bd hbc hbd k l)
        (posPart_one_sub_le_one _ (by positivity))
    · simp [hm]
  · intro k l m hv
    simp only [caseI_ub, zext]
    by_cases hm : m = 0
    · subst hm; simp only [if_true, Nat.zero_add, one_ne_zero, if_false, sub_zero]
      exact le_trans (clampField_same ac ad hac had k l)
        (posPart_one_sub_le_one _ (by positivity))
    · simp [hm]
  · rw [e0]
    intro k l m hv
    simp only [zext]
    by_cases hm : m = 0
    · subst hm
      simp only [if_true, one_ne_zero, if_false, sub_zero]
      -- the exact Case I same-page computation
      have key := caseI_same_page ac ad bc bd ((k : ℝ) * bc + (l : ℝ) * bd)
        ((k : ℝ) * ac + (l : ℝ) * ad) hac had hbc hbd (by positivity) (by positivity) (n-(k+l+1))
      have hA := clampField_same bc bd hbc hbd k l
      unfold affineCap at key
      have r1 : F n (ac+bc) (ad+bd) (k+1) l = bellman (ac+bc) (ad+bd) (n-(k+l+1))
          (1 - ((k : ℝ) * bc + (l : ℝ) * bd) - ((k : ℝ) * ac + (l : ℝ) * ad) - (ac+bc)) := by
        unfold F; rw [show n-(k+1+l) = n-(k+l+1) by omega]; congr 1; push_cast; ring
      have r2 : F n (ac+bc) (ad+bd) k (l+1) = bellman (ac+bc) (ad+bd) (n-(k+l+1))
          (1 - ((k : ℝ) * bc + (l : ℝ) * bd) - ((k : ℝ) * ac + (l : ℝ) * ad) - (ad+bd)) := by
        unfold F; rw [show n-(k+(l+1)) = n-(k+l+1) by omega]; congr 1; push_cast; ring
      have r3 : F n (ac+bc) (ad+bd) k l = bellman (ac+bc) (ad+bd) (n-(k+l+1)+1)
          (1 - ((k : ℝ) * bc + (l : ℝ) * bd) - ((k : ℝ) * ac + (l : ℝ) * ad)) := by
        unfold F; rw [show n-(k+l) = n-(k+l+1)+1 by omega]; congr 1; push_cast; ring
      rw [r1, r2, r3]
      unfold clampField at *
      push_cast at *
      have e1 : ∀ u v t : ℝ, 1 + u + v - ((k:ℝ) + 1) * u - (l:ℝ) * v = 1 + v - ((k:ℝ)*u + (l:ℝ)*v) := by
        intros; ring
      have e2 : ∀ u v : ℝ, 1 + u + v - (k:ℝ) * u - ((l:ℝ) + 1) * v = 1 + u - ((k:ℝ)*u + (l:ℝ)*v) := by
        intros; ring
      have e3 : ∀ u v : ℝ, 1 + u + v - (k:ℝ) * u - (l:ℝ) * v = 1 + u + v - ((k:ℝ)*u + (l:ℝ)*v) := by
        intros; ring
      simp only [e1 _ _ 0, e2, e3]
      linarith
    · simp [hm]
  · rw [e0]; exact s0.mixed

#print axioms caseI_conditions

/-- Case I extension for any rank function with the prescribed conditional table. -/
theorem caseI_hasSymmetricBook (hn : 1 ≤ n) (hac : 0 ≤ ac) (hbc : 0 ≤ bc) (had : 0 ≤ ad)
    (hbd : 0 ≤ bd) (g : Rank Base)
    (hg : ∀ X, g X = tableValue (caseI_q n ac bc ad bd) (caseI_ua n ac bc ad bd)
      (caseI_ub n ac bc ad bd) (caseI_mu n ac bc ad bd) X) : HasSymmetricBook n g :=
  hasSymmetricBook_of_counts (caseI_conditions hn hac hbc had hbd) g hg

#print axioms caseI_hasSymmetricBook

end CaseI
end BookConjecture
