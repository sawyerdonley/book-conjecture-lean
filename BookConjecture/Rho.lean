import BookConjecture.CountBook
import Mathlib.Data.Fintype.Powerset

/-! Uniform-matroid summands `ρ_{P,r}(X) = min(r, |X ∩ P|)` of the chamber basis
(manuscript Table 1) and books for each of them. (Claude.) -/

open scoped BigOperators
namespace BookConjecture

def rhoR (P : Finset Base) (r : ℕ) : Rank Base := fun X => ((min r (X ∩ P).card : ℕ) : ℝ)

theorem rhoR_isPolymatroid (P : Finset Base) (r : ℕ) : IsPolymatroid (rhoR P r) where
  normalized := by simp [rhoR]
  monotone := by
    intro X Y h
    unfold rhoR
    exact Nat.cast_le.mpr (min_le_min le_rfl (Finset.card_le_card (Finset.inter_subset_inter_right h)))
  submodular X Y := by
    unfold rhoR
    have hu := Finset.card_union_add_card_inter (X ∩ P) (Y ∩ P)
    have e1 : (X ∪ Y) ∩ P = X ∩ P ∪ Y ∩ P := Finset.union_inter_distrib_right X Y P
    have e2 : (X ∩ Y) ∩ P = X ∩ P ∩ (Y ∩ P) := by ext; simp only [Finset.mem_inter]; tauto
    have hx := Finset.card_le_card (show X ∩ P ∩ (Y ∩ P) ⊆ X ∩ P from Finset.inter_subset_left)
    have hy := Finset.card_le_card (show X ∩ P ∩ (Y ∩ P) ⊆ Y ∩ P from Finset.inter_subset_right)
    rw [e1, e2]
    have : min r (X ∩ P ∪ Y ∩ P).card + min r (X ∩ P ∩ (Y ∩ P)).card ≤
        min r (X ∩ P).card + min r (Y ∩ P).card := by omega
    exact_mod_cast this

/-- Summands that are saturated by the spine have the collapsed book. -/
theorem rhoR_saturated_book (n : ℕ) (P : Finset Base) (r : ℕ)
    (h : rhoR P r baseSpine = rhoR P r Finset.univ) : HasSymmetricBook n (rhoR P r) :=
  saturatedSpine_hasSymmetricBook n _ (rhoR_isPolymatroid P r) h

/-! Count books for arrays depending only on the number `m` of complete pages. -/

def monly (w : ℕ → ℝ) : Arr3 := fun _ _ m => w m

lemma monly_drop (n : ℕ) (w : ℕ → ℝ) (hw : ∀ m, w (m+1) ≤ w m) : DropOK n (monly w) := by
  intro k l m _; simp only [monly]; exact ⟨le_rfl, le_rfl, hw m, hw m⟩

lemma monly_same (n : ℕ) (w : ℕ → ℝ) (hw : ∀ m, w m - w (m+1) ≤ 1) : SameOK n (monly w) := by
  intro k l m _; simp only [monly]; linarith [hw m]

lemma monly_mixed (n : ℕ) (w : ℕ → ℝ) (hw : ∀ m, w (m+1) ≤ w m)
    (hc : ∀ m, 2 * w (m+1) ≤ w m + w (m+2)) : MixedOK n (monly w) := by
  intro k l m _; simp only [monly]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    hc m, hc m, by linarith [hc m]⟩

lemma monly_add (v w : ℕ → ℝ) : (fun k l m => monly v k l m + monly w k l m) =
    monly (fun m => v m + w m) := rfl

lemma monly_add3 (u v w : ℕ → ℝ) :
    (fun k l m => monly u k l m + monly v k l m + monly w k l m) =
    monly (fun m => u m + v m + w m) := rfl

def ind0 : ℕ → ℝ := fun m => if m = 0 then 1 else 0
def ind1 : ℕ → ℝ := fun m => if m = 1 then 1 else 0

lemma ind0_anti (m : ℕ) : ind0 (m+1) ≤ ind0 m := by unfold ind0; split_ifs <;> simp_all
lemma ind0_conv (m : ℕ) : 2 * ind0 (m+1) ≤ ind0 m + ind0 (m+2) := by unfold ind0; split_ifs <;> simp_all
lemma ind0_nonneg (m : ℕ) : 0 ≤ ind0 m := by unfold ind0; split_ifs <;> norm_num
lemma ind1_nonneg (m : ℕ) : 0 ≤ ind1 m := by unfold ind1; split_ifs <;> norm_num


lemma base_exhaust (X : Finset Base) : X = ∅ ∨ X = {0} ∨ X = {1} ∨ X = {2} ∨ X = {3} ∨
    X = {0,1} ∨ X = {0,2} ∨ X = {0,3} ∨ X = {1,2} ∨ X = {1,3} ∨ X = {2,3} ∨ X = {0,1,2} ∨
    X = {0,1,3} ∨ X = {0,2,3} ∨ X = {1,2,3} ∨ X = {0,1,2,3} := by
  revert X; decide

theorem monly_conditions (n : ℕ) (q : ℝ) (wa wb wm : ℕ → ℝ)
    (hnorm : wa 0 + wb 0 + wm 0 = q)
    (ha0 : ∀ m, 0 ≤ wa m) (hb0 : ∀ m, 0 ≤ wb m) (hm0 : ∀ m, 0 ≤ wm m)
    (hda : ∀ m, wa (m+1) ≤ wa m) (hdb : ∀ m, wb (m+1) ≤ wb m)
    (hdam : ∀ m, wa (m+1) + wm (m+1) ≤ wa m + wm m) (hdbm : ∀ m, wb (m+1) + wm (m+1) ≤ wb m + wm m)
    (hsa : ∀ m, wa m - wa (m+1) ≤ 1) (hsb : ∀ m, wb m - wb (m+1) ≤ 1)
    (hs0 : ∀ m, (wa m + wb m + wm m) - (wa (m+1) + wb (m+1) + wm (m+1)) ≤ 1)
    (hca : ∀ m, 2 * wa (m+1) ≤ wa m + wa (m+2)) (hcb : ∀ m, 2 * wb (m+1) ≤ wb m + wb (m+2))
    (hc0 : ∀ m, 2 * (wa (m+1) + wb (m+1) + wm (m+1)) ≤
      (wa m + wb m + wm m) + (wa (m+2) + wb (m+2) + wm (m+2))) :
    CountConditions n q (monly wa) (monly wb) (monly wm) where
  norm := hnorm
  top_a := ha0 n
  top_b := hb0 n
  mu_nonneg k l m _ := hm0 m
  drop_a := monly_drop n wa hda
  drop_b := monly_drop n wb hdb
  drop_amu := by rw [monly_add]; exact monly_drop n _ hdam
  drop_bmu := by rw [monly_add]; exact monly_drop n _ hdbm
  same_a := monly_same n wa hsa
  same_b := monly_same n wb hsb
  same_0 := by rw [monly_add3]; exact monly_same n _ hs0
  mixed_a := monly_mixed n wa hda hca
  mixed_b := monly_mixed n wb hdb hcb
  mixed_0 := by
    rw [monly_add3]
    exact monly_mixed n _ (fun m => by linarith [hda m, hdb m, hdam m, hdbm m]) hc0

macro "mcase" : tactic => `(tactic| (intro m; rcases m with _|_|m <;> simp [ind0, ind1] <;> norm_num))

set_option hygiene false in
macro "table16" : tactic => `(tactic| (
  intro X
  rcases base_exhaust X with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp (config := {decide := true}) [rhoR, tableValue, baseState, monly, ind0, ind1, Arr3.at,
    a, b, c, d] <;> norm_num))

theorem book_rho_acd2 (n : ℕ) : HasSymmetricBook n (rhoR {a,c,d} 2) := by
  refine hasSymmetricBook_of_counts (q := 1) (ua := monly 0) (ub := monly ind0) (mu := monly 0)
    (monly_conditions n 1 0 ind0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) _ ?table
  case table => table16
  all_goals first | mcase | (simp [ind0])

theorem book_rho_bcd2 (n : ℕ) : HasSymmetricBook n (rhoR {b,c,d} 2) := by
  refine hasSymmetricBook_of_counts (q := 1) (ua := monly ind0) (ub := monly 0) (mu := monly 0)
    (monly_conditions n 1 ind0 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) _ ?table
  case table => table16
  all_goals first | mcase | (simp [ind0])

theorem book_rho_cd1 (n : ℕ) : HasSymmetricBook n (rhoR {c,d} 1) := by
  refine hasSymmetricBook_of_counts (q := 0) (ua := monly 0) (ub := monly 0) (mu := monly 0)
    (monly_conditions n 0 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) _ ?table
  case table => table16
  all_goals first | mcase | (simp)

theorem book_rho_abcd3 (n : ℕ) : HasSymmetricBook n (rhoR {a,b,c,d} 3) := by
  refine hasSymmetricBook_of_counts (q := 2) (ua := monly ind0) (ub := monly ind0) (mu := monly ind1)
    (monly_conditions n 2 ind0 ind0 ind1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) _ ?table
  case table => table16
  all_goals first | mcase | (simp [ind0, ind1]; norm_num)

#print axioms book_rho_abcd3
#print axioms book_rho_acd2

end BookConjecture
