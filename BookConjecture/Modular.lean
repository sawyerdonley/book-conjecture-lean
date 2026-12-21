import BookConjecture.Rho

/-! Books of the modular summands `ρ_{c,1}` and `ρ_{d,1}`: count the copies. (Claude.) -/

open scoped BigOperators
namespace BookConjecture

variable {n : ℕ}

/-- All copies of the page label `t` (0 for `c`, 1 for `d`). -/
def copies (n : ℕ) (t : Fin 2) : Finset (PageGround n) :=
  Finset.univ.map ⟨fun i => Sum.inr (i,t), fun i j h => by simpa using h⟩

lemma mem_copies (t : Fin 2) (y : PageGround n) : y ∈ copies n t ↔ ∃ i, y = Sum.inr (i,t) := by
  simp [copies, eq_comm]

def modBook (n : ℕ) (t : Fin 2) : Rank (PageGround n) := fun S => ((S ∩ copies n t).card : ℝ)

lemma modBook_isPolymatroid (t : Fin 2) : IsPolymatroid (modBook n t) where
  normalized := by simp [modBook]
  monotone := by
    intro X Y h; unfold modBook
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right h))
  submodular X Y := by
    unfold modBook
    have hu := Finset.card_union_add_card_inter (X ∩ copies n t) (Y ∩ copies n t)
    have e1 : (X ∪ Y) ∩ copies n t = X ∩ copies n t ∪ Y ∩ copies n t :=
      Finset.union_inter_distrib_right _ _ _
    have e2 : (X ∩ Y) ∩ copies n t = X ∩ copies n t ∩ (Y ∩ copies n t) := by
      ext; simp only [Finset.mem_inter]; tauto
    rw [e1, e2]
    exact_mod_cast hu.le

def tLabel (t : Fin 2) : Base := if t = 0 then c else d

lemma pageMap_tLabel (i : Fin n) (t : Fin 2) : pageMap i (tLabel t) = Sum.inr (i,t) := by
  rcases finTwo_cases t with h|h <;> subst h <;> simp [tLabel, pageMap, a, b, c, d]

lemma image_inter_copies (i : Fin n) (X : Finset Base) (t : Fin 2) :
    X.image (pageMap i) ∩ copies n t = if tLabel t ∈ X then {Sum.inr (i,t)} else ∅ := by
  ext y
  rw [Finset.mem_inter, mem_copies]
  constructor
  · rintro ⟨hy, j, rfl⟩
    rw [inr_mem_image] at hy
    obtain ⟨rfl, h⟩ := hy
    rcases finTwo_cases t with ht|ht <;> subst ht <;> simp_all [tLabel]
  · intro h
    split_ifs at h with hx
    · rw [Finset.mem_singleton] at h; subst h
      refine ⟨?_, i, rfl⟩
      rw [← pageMap_tLabel]; exact Finset.mem_image_of_mem _ hx
    · simp at h

theorem modBook_isBook (t : Fin 2) : IsBook (rhoR {tLabel t} 1) (modBook n t) where
  polymatroid := modBook_isPolymatroid t
  marginal i X := by
    unfold modBook rhoR
    rw [image_inter_copies]
    have : X ∩ {tLabel t} = if tLabel t ∈ X then {tLabel t} else ∅ := by
      split_ifs with h
      · exact Finset.inter_singleton_of_mem h
      · exact Finset.inter_singleton_of_not_mem h
    rw [this]; split_ifs <;> simp
  independence K hK := by
    have hsp : rhoR {tLabel t} 1 baseSpine = 0 := by
      rcases finTwo_cases t with ht|ht <;> subst ht <;>
        simp (config := {decide := true}) [rhoR, tLabel, baseSpine, a, b, c, d]
    have hcond : ∀ i : Fin n, condRank (rhoR {tLabel t} 1) (pagePart K i) baseSpine =
        if Sum.inr (i,t) ∈ K then 1 else 0 := by
      intro i
      unfold condRank
      rw [hsp, sub_zero]
      have hmem : tLabel t ∈ pagePart K i ↔ Sum.inr (i,t) ∈ K := by
        rcases finTwo_cases t with ht|ht <;> subst ht <;>
          simp [pagePart, tLabel, pageMap, a, b, c, d]
      have hnot : tLabel t ∉ baseSpine := by
        rcases finTwo_cases t with ht|ht <;> subst ht <;>
          simp (config := {decide := true}) [tLabel, baseSpine, a, b, c, d]
      unfold rhoR
      by_cases h : Sum.inr (i,t) ∈ K
      · rw [if_pos h, Finset.inter_singleton_of_mem (Finset.mem_union_left _ (hmem.mpr h))]; simp
      · rw [if_neg h, Finset.inter_singleton_of_not_mem]
        · simp
        · rw [Finset.mem_union, not_or]; exact ⟨fun h' => h (hmem.mp h'), hnot⟩
    simp only [hcond]
    have hs : (spine n ∪ K) ∩ copies n t = K ∩ copies n t := by
      ext y; simp only [Finset.mem_inter, Finset.mem_union, mem_copies, spine, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨(h|h)|h, j, rfl⟩
        · simp at h
        · simp at h
        · exact ⟨h, j, rfl⟩
      · rintro ⟨h, hj⟩; exact ⟨Or.inr h, hj⟩
    have hc : K ∩ copies n t = (Finset.univ.filter (fun i => Sum.inr (i,t) ∈ K)).map
        ⟨fun i => Sum.inr (i,t), fun i j h => by simpa using h⟩ := by
      ext y; simp only [Finset.mem_inter, mem_copies, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h, j, rfl⟩; exact ⟨j, h, rfl⟩
      · rintro ⟨j, h, rfl⟩; exact ⟨h, j, rfl⟩
    unfold modBook
    rw [hs, hc, Finset.card_map, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp [hsp]

lemma permutePage_injective (π : Equiv.Perm (Fin n)) : Function.Injective (permutePage π) := by
  intro x y h
  cases x with
  | inl s => cases y with
    | inl t => simpa [permutePage] using h
    | inr q => obtain ⟨j,t⟩ := q; simp [permutePage] at h
  | inr p => cases y with
    | inl t => obtain ⟨i,s⟩ := p; simp [permutePage] at h
    | inr q =>
      obtain ⟨i,s⟩ := p; obtain ⟨j,t⟩ := q
      simp only [permutePage, Sum.inr.injEq, Prod.mk.injEq] at h
      rw [π.injective h.1, h.2]

theorem modBook_symmetric (t : Fin 2) : PageSymmetric (modBook n t) := by
  intro π S
  unfold modBook
  have : S.image (permutePage π) ∩ copies n t = (S ∩ copies n t).image (permutePage π) := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_image, mem_copies]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, j, hj⟩
      cases x with
      | inl s => simp [permutePage] at hj
      | inr p =>
        obtain ⟨i, s⟩ := p
        simp only [permutePage, Sum.inr.injEq, Prod.mk.injEq] at hj
        exact ⟨Sum.inr (i,s), ⟨hx, i, by rw [hj.2]⟩, rfl⟩
    · rintro ⟨x, ⟨hx, i, rfl⟩, rfl⟩
      exact ⟨⟨_, hx, rfl⟩, π i, rfl⟩
  rw [this, Finset.card_image_of_injective _ (permutePage_injective π)]

theorem book_rho_label (t : Fin 2) : HasSymmetricBook n (rhoR {tLabel t} 1) :=
  ⟨_, modBook_isBook t, modBook_symmetric t⟩

theorem book_rho_c1 : HasSymmetricBook n (rhoR {c} 1) := book_rho_label (n := n) 0
theorem book_rho_d1 : HasSymmetricBook n (rhoR {d} 1) := book_rho_label (n := n) 1

#print axioms book_rho_c1
#print axioms book_rho_d1

end BookConjecture
