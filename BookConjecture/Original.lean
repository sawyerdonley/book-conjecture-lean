import BookConjecture.Main

/-! # Csirmaz's original book definition

`IsBook` (Definitions.lean) imposes equation (1) of the manuscript for every subset `K`.
Csirmaz's original definition only asks that the complete pages be mutually independent
over the spine. Every `IsBook` is an original book, so sufficiency transfers verbatim. -/

namespace BookConjecture

open Finset

variable {n : ℕ}

/-- All page (non-spine) elements. -/
def allPages (n : ℕ) : Finset (PageGround n) := univ.filter (fun y => y.isRight)

/-- Original definition: each one-page restriction is `g`, and the complete pages are
mutually independent over the spine `ab`. -/
structure IsBookOriginal {n : ℕ} (g : Rank Base) (h : Rank (PageGround n)) : Prop where
  polymatroid : IsPolymatroid h
  marginal : ∀ (i : Fin n) (X : Finset Base), h (X.image (pageMap i)) = g X
  independence : h univ - h (spine n) =
    ∑ i : Fin n, (h ((univ : Finset Base).image (pageMap i)) - h (spine n))

def HasBookOriginal (n : ℕ) (g : Rank Base) : Prop := ∃ h, IsBookOriginal (n := n) g h

/-- Conjecture 9 with Csirmaz's original book definition. -/
def Conjecture9Original : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (g : Rank Base), IsPolymatroid g →
    (HasBookOriginal n g ↔ BookInequalities n g)

/-- Csirmaz 2014, Theorem 10 (necessity), for original books. NOT formalized here. -/
def PublishedNecessityOriginal : Prop := ∀ n : ℕ, 2 ≤ n → ∀ g : Rank Base,
  IsPolymatroid g → HasBookOriginal n g → BookInequalities n g

lemma pagePart_allPages (i : Fin n) : pagePart (allPages n) i = {c, d} := by
  ext x
  simp only [pagePart, mem_filter, allPages, mem_univ, true_and]
  constructor
  · exact fun h => h.1
  · intro hx; refine ⟨hx, ?_⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp (config := {decide := true}) [pageMap, a, b, c, d]

lemma spine_union_allPages : spine n ∪ allPages n = univ := by
  ext y; rcases y with x | ⟨i, t⟩
  · simp only [spine, allPages, mem_union, mem_insert, mem_singleton, mem_filter, mem_univ,
      true_and, Sum.isRight_inl, iff_true]
    rcases finTwo_cases x with rfl | rfl <;> simp
  · simp [allPages]

lemma allPages_disjoint : Disjoint (allPages n) (spine n) := by
  rw [Finset.disjoint_left]; intro y hy hs
  simp only [spine, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl <;> simp [allPages] at hy

/-- Every book in the sense of equation (1) is a book in Csirmaz's original sense. -/
theorem IsBook.toOriginal {g : Rank Base} {h : Rank (PageGround n)} (H : IsBook g h) :
    IsBookOriginal g h where
  polymatroid := H.polymatroid
  marginal := H.marginal
  independence := by
    have h0 := H.independence ∅ (Finset.disjoint_empty_left _)
    have h1 := H.independence (allPages n) allPages_disjoint
    have hpe : ∀ i, pagePart (∅ : Finset (PageGround n)) i = ∅ := by
      intro i; simp [pagePart]
    simp only [union_empty, hpe, condRank, empty_union, sub_self, sum_const_zero,
      add_zero] at h0
    rw [spine_union_allPages] at h1
    simp only [pagePart_allPages, condRank] at h1
    have hcd : ({c, d} : Finset Base) ∪ baseSpine = univ := by decide
    have hm : ∀ i : Fin n, h ((univ : Finset Base).image (pageMap i)) = g univ :=
      fun i => H.marginal i univ
    simp only [hm, hcd] at h1 ⊢
    rw [h0, h1]; simp

theorem hasBookOriginal_of_hasBook {g : Rank Base} : HasBook n g → HasBookOriginal n g :=
  fun ⟨h, H⟩ => ⟨h, H.toOriginal⟩

/-- Conjecture 9 with the original book definition, conditional on the two
literature inputs named in the hypotheses. -/
theorem conjecture9Original_of_literature (hMS : IngletonRegionBooks)
    (hN : PublishedNecessityOriginal) : Conjecture9Original := by
  intro n hn g hg
  refine ⟨hN n hn g hg, fun hB => ?_⟩
  obtain ⟨h, H, -⟩ := bookSufficiency_of_ingletonRegion hMS n hn g hg hB
  exact ⟨h, H.toOriginal⟩

end BookConjecture

#print axioms BookConjecture.IsBook.toOriginal
#print axioms BookConjecture.conjecture9Original_of_literature
