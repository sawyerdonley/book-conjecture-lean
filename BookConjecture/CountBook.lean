import BookConjecture.CountFields
import BookConjecture.Closure

/-! From count conditions to an actual symmetric book: one-page marginals (via the
16-entry conditional table), total conditional page independence, page symmetry. (Claude.) -/

open scoped BigOperators
namespace BookConjecture

/-- Count state of a subset of `abcd` restricted to its page part. -/
def baseState (X : Finset Base) : ℕ × ℕ × ℕ :=
  if c ∈ X then (if d ∈ X then (0,0,1) else (1,0,0)) else (if d ∈ X then (0,1,0) else (0,0,0))

/-- The rank of `X ⊆ abcd` prescribed by equation (12) of the manuscript. -/
def tableValue (q : ℝ) (ua ub mu : Arr3) (X : Finset Base) : ℝ :=
  let s := baseState X
  let Q := q + ((s.1 + s.2.1 + s.2.2 : ℕ) : ℝ)
  if a ∈ X then (if b ∈ X then Q else Q - ua.at s)
  else if b ∈ X then Q - ub.at s else Q - (ua.at s + ub.at s + mu.at s)

variable {n : ℕ}

lemma pageMap_eq_inl {i : Fin n} {x : Base} {t : Fin 2} :
    pageMap i x = Sum.inl t ↔ (x = a ∧ t = 0) ∨ (x = b ∧ t = 1) := by
  rcases base_cases x with h|h|h|h <;> subst h <;>
    rcases finTwo_cases t with ht|ht <;> subst ht <;> simp [pageMap, a, b, c, d]

lemma pageMap_eq_inr {i : Fin n} {x : Base} {j : Fin n} {t : Fin 2} :
    pageMap i x = Sum.inr (j,t) ↔ j = i ∧ ((x = c ∧ t = 0) ∨ (x = d ∧ t = 1)) := by
  rcases base_cases x with h|h|h|h <;> subst h <;>
    rcases finTwo_cases t with ht|ht <;> subst ht <;> simp [pageMap, a, b, c, d, eq_comm]

lemma inl_mem_image (i : Fin n) (X : Finset Base) (t : Fin 2) :
    (Sum.inl t : PageGround n) ∈ X.image (pageMap i) ↔ (t = 0 ∧ a ∈ X) ∨ (t = 1 ∧ b ∈ X) := by
  simp only [Finset.mem_image, pageMap_eq_inl]
  constructor
  · rintro ⟨x, hx, (⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    · exact Or.inl ⟨rfl, hx⟩
    · exact Or.inr ⟨rfl, hx⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact ⟨a, h, Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨b, h, Or.inr ⟨rfl,rfl⟩⟩

lemma inr_mem_image (i : Fin n) (X : Finset Base) (j : Fin n) (t : Fin 2) :
    (Sum.inr (j,t) : PageGround n) ∈ X.image (pageMap i) ↔
      j = i ∧ ((t = 0 ∧ c ∈ X) ∨ (t = 1 ∧ d ∈ X)) := by
  simp only [Finset.mem_image, pageMap_eq_inr]
  constructor
  · rintro ⟨x, hx, rfl, (⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    · exact ⟨rfl, Or.inl ⟨rfl, hx⟩⟩
    · exact ⟨rfl, Or.inr ⟨rfl, hx⟩⟩
  · rintro ⟨rfl, (⟨rfl,h⟩|⟨rfl,h⟩)⟩
    · exact ⟨c, h, rfl, Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨d, h, rfl, Or.inr ⟨rfl,rfl⟩⟩

lemma st_page (i : Fin n) (X : Finset Base) :
    st (pageSelection (X.image (pageMap i))) = baseState X := by
  have hm : ∀ (j : Fin n) (t : Fin 2), ((j,t) : PageElements n) ∈ pageSelection (X.image (pageMap i))
      ↔ j = i ∧ ((t = 0 ∧ c ∈ X) ∨ (t = 1 ∧ d ∈ X)) := by
    intro j t; rw [mem_pageSelection, inr_mem_image]
  have e1 : cOnly (pageSelection (X.image (pageMap i))) = if c ∈ X ∧ d ∉ X then {i} else ∅ := by
    ext j; by_cases hc : c ∈ X <;> by_cases hd : d ∈ X <;> simp [cOnly, hm, hc, hd]
  have e2 : dOnly (pageSelection (X.image (pageMap i))) = if c ∉ X ∧ d ∈ X then {i} else ∅ := by
    ext j; by_cases hc : c ∈ X <;> by_cases hd : d ∈ X <;> simp [dOnly, hm, hc, hd]
  have e3 : bothP (pageSelection (X.image (pageMap i))) = if c ∈ X ∧ d ∈ X then {i} else ∅ := by
    ext j; by_cases hc : c ∈ X <;> by_cases hd : d ∈ X <;> simp [bothP, hm, hc, hd]
  simp only [st, e1, e2, e3, baseState]
  by_cases hc : c ∈ X <;> by_cases hd : d ∈ X <;> simp [hc, hd]

/-- The book built from count arrays. -/
def countBook (n : ℕ) (q : ℝ) (ua ub mu : Arr3) : Rank (PageGround n) :=
  (countFields (n := n) q ua ub mu).toRank

lemma countBook_marginal (q : ℝ) (ua ub mu : Arr3) (i : Fin n) (X : Finset Base) :
    countBook n q ua ub mu (X.image (pageMap i)) = tableValue q ua ub mu X := by
  have ha := inl_mem_image i X 0
  have hb := inl_mem_image i X 1
  simp only [fin2_zero_ne_one, fin2_one_ne_zero, true_and, false_and, or_false, false_or] at ha hb
  simp only [countBook, ConditionalFields.toRank, countFields, ConditionalFields.U0, tableValue,
    occupancyTop, occ_eq, st_page, Arr3.field, ha, hb]

lemma pagePart_nonempty_iff (K : Finset (PageGround n)) (i : Fin n) :
    (c ∈ pagePart K i ∨ d ∈ pagePart K i) ↔ i ∈ (pageSelection K).image Prod.fst := by
  simp only [pagePart, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    mem_pageSelection]
  constructor
  · rintro (⟨_, h⟩|⟨_, h⟩)
    · exact ⟨(i,0), by simpa [pageMap, c, a, b] using h, rfl⟩
    · exact ⟨(i,1), by simpa [pageMap, c, d, a, b] using h, rfl⟩
  · rintro ⟨⟨j,t⟩, h, rfl⟩
    rcases finTwo_cases t with ht|ht <;> subst ht
    · exact Or.inl ⟨by simp [c, d], by simpa [pageMap, c, a, b] using h⟩
    · exact Or.inr ⟨by simp [c, d], by simpa [pageMap, c, d, a, b] using h⟩

/-- Main bridge: count conditions plus the conditional table give a symmetric book. -/
theorem countBook_isBook {q : ℝ} {ua ub mu : Arr3} (hC : CountConditions n q ua ub mu)
    (g : Rank Base) (hg : ∀ X, g X = tableValue q ua ub mu X) :
    IsBook g (countBook n q ua ub mu) where
  polymatroid := hC.isPolymatroid
  marginal i X := by rw [countBook_marginal, hg]
  independence K hK := by
    have hspine : g baseSpine = q := by
      rw [hg]; simp [tableValue, baseSpine, baseState, a, b, c, d]
    have hcond : ∀ i : Fin n, condRank g (pagePart K i) baseSpine =
        if (c ∈ pagePart K i ∨ d ∈ pagePart K i) then 1 else 0 := by
      intro i
      unfold condRank
      rw [hg, hg]
      have hab : ∀ Y : Finset Base, a ∈ Y ∪ baseSpine ∧ b ∈ Y ∪ baseSpine := by
        intro Y; simp [baseSpine]
      have hcd : c ∉ baseSpine ∧ d ∉ baseSpine := by simp [baseSpine, a, b, c, d]
      simp only [tableValue, (hab _).1, (hab _).2, if_true, baseState, Finset.mem_union, hcd.1, hcd.2,
        or_false]
      have ha' : a ∈ baseSpine := by simp [baseSpine]
      have hb' : b ∈ baseSpine := by simp [baseSpine]
      have hc' : c ∉ baseSpine := hcd.1
      have hd' : d ∉ baseSpine := hcd.2
      simp only [ha', hb', hc', hd', if_true, if_false]
      by_cases h1 : c ∈ pagePart K i <;> by_cases h2 : d ∈ pagePart K i <;> simp [h1, h2]
    have hsel : pageSelection (spine n ∪ K) = pageSelection K := by
      ext x; simp [spine]
    simp only [countBook, ConditionalFields.toRank, countFields, occupancyTop, hsel]
    rw [if_pos (by simp [spine]), if_pos (by simp [spine]), hspine]
    simp only [hcond, pagePart_nonempty_iff]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter]

/-- Page permutations act on page elements. -/
def permPE (π : Equiv.Perm (Fin n)) (x : PageElements n) : PageElements n := (π x.1, x.2)

lemma mem_image_permPE (π : Equiv.Perm (Fin n)) (K : Finset (PageElements n)) (j : Fin n) (t : Fin 2) :
    ((j,t) : PageElements n) ∈ K.image (permPE π) ↔ (π.symm j, t) ∈ K := by
  simp only [Finset.mem_image, permPE]
  constructor
  · rintro ⟨⟨i,s⟩, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simpa using h
  · intro h; exact ⟨(π.symm j, t), h, by simp⟩

lemma st_image_perm (π : Equiv.Perm (Fin n)) (K : Finset (PageElements n)) :
    st (K.image (permPE π)) = st K := by
  have h1 : cOnly (K.image (permPE π)) = (cOnly K).map π.toEmbedding := by
    ext j; simp only [cOnly, Finset.mem_filter, Finset.mem_univ, true_and, mem_image_permPE,
      Finset.mem_map_equiv]
  have h2 : dOnly (K.image (permPE π)) = (dOnly K).map π.toEmbedding := by
    ext j; simp only [dOnly, Finset.mem_filter, Finset.mem_univ, true_and, mem_image_permPE,
      Finset.mem_map_equiv]
  have h3 : bothP (K.image (permPE π)) = (bothP K).map π.toEmbedding := by
    ext j; simp only [bothP, Finset.mem_filter, Finset.mem_univ, true_and, mem_image_permPE,
      Finset.mem_map_equiv]
  simp only [st, h1, h2, h3, Finset.card_map]

lemma pageSelection_image_perm (π : Equiv.Perm (Fin n)) (S : Finset (PageGround n)) :
    pageSelection (S.image (permutePage π)) = (pageSelection S).image (permPE π) := by
  ext ⟨j,t⟩
  rw [mem_pageSelection, mem_image_permPE, mem_pageSelection]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, he⟩
    cases x with
    | inl y => simp [permutePage] at he
    | inr p =>
      obtain ⟨i,s⟩ := p
      simp only [permutePage, Sum.inr.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simpa using hx
  · intro h; exact ⟨Sum.inr (π.symm j, t), h, by simp [permutePage]⟩

lemma spine_mem_image_perm (π : Equiv.Perm (Fin n)) (S : Finset (PageGround n)) (t : Fin 2) :
    (Sum.inl t : PageGround n) ∈ S.image (permutePage π) ↔ Sum.inl t ∈ S := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, he⟩
    cases x with
    | inl y => simp only [permutePage, Sum.inl.injEq] at he; subst he; exact hx
    | inr p => simp [permutePage] at he
  · intro h; exact ⟨Sum.inl t, h, rfl⟩

theorem countBook_symmetric (q : ℝ) (ua ub mu : Arr3) : PageSymmetric (countBook n q ua ub mu) := by
  intro π S
  simp only [countBook, ConditionalFields.toRank, countFields, ConditionalFields.U0,
    spine_mem_image_perm, pageSelection_image_perm, Arr3.field, st_image_perm, occupancyTop, occ_eq]

theorem hasSymmetricBook_of_counts {q : ℝ} {ua ub mu : Arr3} (hC : CountConditions n q ua ub mu)
    (g : Rank Base) (hg : ∀ X, g X = tableValue q ua ub mu X) : HasSymmetricBook n g :=
  ⟨_, countBook_isBook hC g hg, countBook_symmetric q ua ub mu⟩

#print axioms hasSymmetricBook_of_counts

end BookConjecture
