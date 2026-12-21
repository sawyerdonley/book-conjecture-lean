import BookConjecture.Elemental
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

namespace BookConjecture

variable {P : Type*} [Fintype P] [DecidableEq P]

abbrev SpineGround (P : Type*) := Fin 2 ⊕ P

def pageSelection (S : Finset (SpineGround P)) : Finset P :=
  Finset.univ.filter (fun x => Sum.inr x ∈ S)

@[simp] lemma mem_pageSelection {S : Finset (SpineGround P)} {x : P} :
    x ∈ pageSelection S ↔ Sum.inr x ∈ S := by simp [pageSelection]

@[simp] lemma pageSelection_empty : pageSelection (∅ : Finset (SpineGround P)) = ∅ := by
  ext x; simp
@[simp] lemma pageSelection_univ : pageSelection (Finset.univ : Finset (SpineGround P)) = Finset.univ := by
  ext x; simp
@[simp] lemma pageSelection_insert_spine (x : Fin 2) (S : Finset (SpineGround P)) :
    pageSelection (insert (Sum.inl x) S) = pageSelection S := by
  ext y; simp [Finset.mem_insert]
@[simp] lemma pageSelection_insert_page (x : P) (S : Finset (SpineGround P)) :
    pageSelection (insert (Sum.inr x) S) = insert x (pageSelection S) := by
  ext y; simp [Finset.mem_insert]
@[simp] lemma pageSelection_erase_spine (x : Fin 2) (S : Finset (SpineGround P)) :
    pageSelection (S.erase (Sum.inl x)) = pageSelection S := by
  ext y; simp [Finset.mem_erase]
@[simp] lemma pageSelection_erase_page (x : P) (S : Finset (SpineGround P)) :
    pageSelection (S.erase (Sum.inr x)) = (pageSelection S).erase x := by
  ext y; simp [Finset.mem_erase]

/-- The four spine layers. Each field is indexed by an actual subset of page elements. -/
structure ConditionalFields (P : Type*) where
  Q : Rank P
  Ua : Rank P
  Ub : Rank P
  mu : Rank P

def ConditionalFields.U0 (F : ConditionalFields P) (K : Finset P) : ℝ :=
  F.Ua K + F.Ub K + F.mu K

def ConditionalFields.toRank (F : ConditionalFields P) (S : Finset (SpineGround P)) : ℝ :=
  let K := pageSelection S
  if Sum.inl 0 ∈ S then
    if Sum.inl 1 ∈ S then F.Q K else F.Q K - F.Ua K
  else if Sum.inl 1 ∈ S then F.Q K - F.Ub K else F.Q K - F.U0 K

/-- General top-layer-relative version of the elemental criterion. For a book's additive
occupancy top layer, the page-pair allowance is one on an empty common page and zero
on distinct pages. This formulation proves the complete orbit reduction algebra first. -/
structure FieldConditions (F : ConditionalFields P) : Prop where
  normalized : F.Q ∅ = F.U0 ∅
  top_a : 0 ≤ F.Ua Finset.univ
  top_b : 0 ≤ F.Ub Finset.univ
  top_page : ∀ x : P, F.Q (Finset.univ.erase x) ≤ F.Q Finset.univ
  mu_nonneg : ∀ K, 0 ≤ F.mu K
  ua_drop : ∀ (K : Finset P) x, x ∉ K → F.Ua (insert x K) ≤ F.Ua K
  ub_drop : ∀ (K : Finset P) x, x ∉ K → F.Ub (insert x K) ≤ F.Ub K
  uamu_drop : ∀ (K : Finset P) x, x ∉ K →
    F.Ua (insert x K) + F.mu (insert x K) ≤ F.Ua K + F.mu K
  ubmu_drop : ∀ (K : Finset P) x, x ∉ K →
    F.Ub (insert x K) + F.mu (insert x K) ≤ F.Ub K + F.mu K
  q_pair : ∀ (K : Finset P) x y, x ≠ y → x ∉ K → y ∉ K → 0 ≤ elemCMI F.Q x y K
  ua_pair : ∀ (K : Finset P) x y, x ≠ y → x ∉ K → y ∉ K →
    elemCMI F.Ua x y K ≤ elemCMI F.Q x y K
  ub_pair : ∀ (K : Finset P) x y, x ≠ y → x ∉ K → y ∉ K →
    elemCMI F.Ub x y K ≤ elemCMI F.Q x y K
  u0_pair : ∀ (K : Finset P) x y, x ≠ y → x ∉ K → y ∉ K →
    elemCMI F.U0 x y K ≤ elemCMI F.Q x y K

/-- Exhaustion of the two spine labels. -/
lemma finTwo_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  have hx := x.isLt
  have h : x.val = 0 ∨ x.val = 1 := by omega
  rcases h with h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

lemma elemCMI_comm {E : Type*} [DecidableEq E] (g : Rank E) (x y : E) (K : Finset E) :
    elemCMI g x y K = elemCMI g y x K := by
  unfold elemCMI
  rw [Finset.insert_comm x y K]
  linarith

/-- Pair of spine elements: the slack is exactly the scalar field. -/
lemma ConditionalFields.spinePair (F : ConditionalFields P) (S : Finset (SpineGround P))
    (ha : Sum.inl (0 : Fin 2) ∉ S) (hb : Sum.inl (1 : Fin 2) ∉ S) :
    elemCMI F.toRank (Sum.inl 0) (Sum.inl 1) S = F.mu (pageSelection S) := by
  simp [elemCMI, ConditionalFields.toRank, ConditionalFields.U0, ha, hb, Finset.mem_insert]
  linarith

/-- Complete elemental pair check for a spine element and an added page element. -/
lemma FieldConditions.spinePage (F : ConditionalFields P) (h : FieldConditions F)
    (i : Fin 2) (x : P) (S : Finset (SpineGround P))
    (hi : Sum.inl i ∉ S) (hx : Sum.inr x ∉ S) :
    0 ≤ elemCMI F.toRank (Sum.inl i) (Sum.inr x) S := by
  have hx' : x ∉ pageSelection S := by simpa using hx
  rcases finTwo_cases i with hi0|hi1
  · subst i
    by_cases hb : Sum.inl (1 : Fin 2) ∈ S
    · simp [elemCMI, ConditionalFields.toRank, hi, hb, Finset.mem_insert]
      linarith [h.ub_drop (pageSelection S) x hx']
    · simp [elemCMI, ConditionalFields.toRank, ConditionalFields.U0, hi, hb, Finset.mem_insert]
      linarith [h.ubmu_drop (pageSelection S) x hx']
  · subst i
    by_cases ha : Sum.inl (0 : Fin 2) ∈ S
    · simp [elemCMI, ConditionalFields.toRank, hi, ha, Finset.mem_insert]
      linarith [h.ua_drop (pageSelection S) x hx']
    · simp [elemCMI, ConditionalFields.toRank, ConditionalFields.U0, hi, ha, Finset.mem_insert]
      linarith [h.uamu_drop (pageSelection S) x hx']

/-- Complete elemental pair check for two distinct page elements, all four spine masks. -/
lemma FieldConditions.pagePair (F : ConditionalFields P) (h : FieldConditions F)
    (x y : P) (S : Finset (SpineGround P)) (hxy : x ≠ y)
    (hx : Sum.inr x ∉ S) (hy : Sum.inr y ∉ S) :
    0 ≤ elemCMI F.toRank (Sum.inr x) (Sum.inr y) S := by
  have hx' : x ∉ pageSelection S := by simpa using hx
  have hy' : y ∉ pageSelection S := by simpa using hy
  by_cases ha : Sum.inl (0 : Fin 2) ∈ S <;> by_cases hb : Sum.inl (1 : Fin 2) ∈ S
  · simpa [elemCMI, ConditionalFields.toRank, ha, hb, Finset.mem_insert] using h.q_pair _ x y hxy hx' hy'
  · have hh := h.ua_pair (pageSelection S) x y hxy hx' hy'
    simp [elemCMI, ConditionalFields.toRank, ha, hb, Finset.mem_insert]
    unfold elemCMI at hh
    linarith
  · have hh := h.ub_pair (pageSelection S) x y hxy hx' hy'
    simp [elemCMI, ConditionalFields.toRank, ha, hb, Finset.mem_insert]
    unfold elemCMI at hh
    linarith
  · have hh := h.u0_pair (pageSelection S) x y hxy hx' hy'
    simp [elemCMI, ConditionalFields.toRank, ha, hb, Finset.mem_insert]
    unfold elemCMI at hh
    linarith

/-- All normalized elemental inequalities follow from the field conditions above. -/
theorem FieldConditions.toElemental (F : ConditionalFields P) (h : FieldConditions F) :
    ElementalShannon F.toRank where
  normalized := by
    simp [ConditionalFields.toRank]
    linarith [h.normalized]
  topIncrement x := by
    cases x with
    | inl i =>
      rcases finTwo_cases i with hi|hi <;> subst i
      · simp [ConditionalFields.toRank, Finset.mem_erase]
        linarith [h.top_b]
      · simp [ConditionalFields.toRank, Finset.mem_erase]
        linarith [h.top_a]
    | inr x =>
      simpa [ConditionalFields.toRank, Finset.mem_erase] using h.top_page x
  pair x y K hxy hx hy := by
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        rcases finTwo_cases i with hi|hi <;> rcases finTwo_cases j with hj|hj <;> subst i <;> subst j
        · exact absurd rfl hxy
        · rw [F.spinePair K hx hy]; exact h.mu_nonneg _
        · rw [elemCMI_comm, F.spinePair K hy hx]; exact h.mu_nonneg _
        · exact absurd rfl hxy
      | inr y => exact h.spinePage F i y K hx hy
    | inr x =>
      cases y with
      | inl j => rw [elemCMI_comm]; exact h.spinePage F j x K hy hx
      | inr y => exact h.pagePair F x y K (fun e => hxy (congrArg Sum.inr e)) hx hy

theorem FieldConditions.isPolymatroid (F : ConditionalFields P) (h : FieldConditions F) :
    IsPolymatroid F.toRank := (h.toElemental F).toPolymatroid

#print axioms FieldConditions.isPolymatroid

end BookConjecture
