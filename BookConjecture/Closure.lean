import BookConjecture.Elemental
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace BookConjecture

variable {E : Type*} [DecidableEq E]

lemma mul_finsetSum {ι : Type*} (s : Finset ι) (r : ℝ) (f : ι → ℝ) :
    r * ∑ i ∈ s, f i = ∑ i ∈ s, r * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, mul_add, ih]

def rankAdd (g h : Rank E) : Rank E := fun K => g K + h K
def rankScale (r : ℝ) (g : Rank E) : Rank E := fun K => r*g K

lemma IsPolymatroid.add {g h : Rank E} (hg : IsPolymatroid g) (hh : IsPolymatroid h) :
    IsPolymatroid (rankAdd g h) where
  normalized := by simp [rankAdd, hg.normalized, hh.normalized]
  monotone := by intro S T hST; exact add_le_add (hg.monotone hST) (hh.monotone hST)
  submodular S T := by
    unfold rankAdd
    linarith [hg.submodular S T, hh.submodular S T]

lemma IsPolymatroid.scale {g : Rank E} (hg : IsPolymatroid g) (r : ℝ) (hr : 0 ≤ r) :
    IsPolymatroid (rankScale r g) where
  normalized := by simp [rankScale,hg.normalized]
  monotone := by intro S T hST; exact mul_le_mul_of_nonneg_left (hg.monotone hST) hr
  submodular S T := by
    unfold rankScale
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (hg.submodular S T) hr

lemma condRank_add (g h : Rank E) (X K : Finset E) :
    condRank (rankAdd g h) X K = condRank g X K + condRank h X K := by
  unfold condRank rankAdd; ring

lemma condRank_scale (r : ℝ) (g : Rank E) (X K : Finset E) :
    condRank (rankScale r g) X K = r * condRank g X K := by
  unfold condRank rankScale; ring

/-- Add page books on their common extension ground set. -/
lemma IsBook.add {n : ℕ} {g₁ g₂ : Rank Base} {h₁ h₂ : Rank (PageGround n)}
    (H₁ : IsBook g₁ h₁) (H₂ : IsBook g₂ h₂) : IsBook (rankAdd g₁ g₂) (rankAdd h₁ h₂) where
  polymatroid := H₁.polymatroid.add H₂.polymatroid
  marginal := by intro i X; simp [rankAdd, H₁.marginal, H₂.marginal]
  independence := by
    intro K hK
    rw [rankAdd, H₁.independence K hK, H₂.independence K hK]
    simp only [rankAdd, condRank_add, Finset.sum_add_distrib]
    ring

lemma IsBook.scale {n : ℕ} {g : Rank Base} {h : Rank (PageGround n)}
    (H : IsBook g h) (r : ℝ) (hr : 0 ≤ r) : IsBook (rankScale r g) (rankScale r h) where
  polymatroid := H.polymatroid.scale r hr
  marginal := by intro i X; simp [rankScale, H.marginal]
  independence := by
    intro K hK
    rw [rankScale, H.independence K hK]
    simp only [rankScale, condRank_scale, mul_finsetSum, mul_add]

theorem hasSymmetricBook_add {n : ℕ} {g h : Rank Base}
    (hg : HasSymmetricBook n g) (hh : HasSymmetricBook n h) : HasSymmetricBook n (rankAdd g h) := by
  obtain ⟨f, hf, hs⟩ := hg
  obtain ⟨j, hj, ht⟩ := hh
  refine ⟨rankAdd f j, hf.add hj, ?_⟩
  intro π K
  simp [rankAdd, hs π K, ht π K]

theorem hasSymmetricBook_scale {n : ℕ} {g : Rank Base}
    (hg : HasSymmetricBook n g) (r : ℝ) (hr : 0 ≤ r) : HasSymmetricBook n (rankScale r g) := by
  obtain ⟨f, hf, hs⟩ := hg
  refine ⟨rankScale r f, hf.scale r hr, ?_⟩
  intro π K; simp [rankScale, hs π K]

/-- Pullback along any map of finite ground sets. Noninjective maps are allowed. -/
def pullback {A : Type*} (g : Rank E) (φ : A → E) : Rank A := fun K => g (K.image φ)

theorem pullback_isPolymatroid {A : Type*} [DecidableEq A] {g : Rank E}
    (h : IsPolymatroid g) (φ : A → E) : IsPolymatroid (pullback g φ) where
  normalized := by simp [pullback, h.normalized]
  monotone := by intro S T hST; exact h.monotone (Finset.image_subset_image hST)
  submodular S T := by
    unfold pullback
    rw [Finset.image_union]
    have h₁ := h.submodular (S.image φ) (T.image φ)
    have h₂ : (S ∩ T).image φ ⊆ S.image φ ∩ T.image φ := by
      intro x hx
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
      have hy' := Finset.mem_inter.mp hy
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨y,hy'.1,he⟩, Finset.mem_image.mpr ⟨y,hy'.2,he⟩⟩
    linarith [h.monotone h₂]

/-- Map identifying all c copies and all d copies. -/
def collapseBook {n : ℕ} : PageGround n → Base
  | Sum.inl i => if i = 0 then a else b
  | Sum.inr (_, t) => if t = 0 then c else d

lemma base_cases (x : Base) : x = a ∨ x = b ∨ x = c ∨ x = d := by
  have hx := x.isLt
  have h : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 := by omega
  rcases h with h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

@[simp] lemma collapse_pageMap {n : ℕ} (i : Fin n) (x : Base) : collapseBook (pageMap i x) = x := by
  rcases base_cases x with h|h|h|h <;> subst h <;> simp [collapseBook, pageMap, a, b, c, d]

@[simp] lemma collapse_spine (n : ℕ) : (spine n).image collapseBook = baseSpine := by
  simp [spine, collapseBook, baseSpine]

lemma saturation {g : Rank Base} (hg : IsPolymatroid g) (heq : g baseSpine = g Finset.univ)
    (X : Finset Base) : g (baseSpine ∪ X) = g baseSpine := by
  apply le_antisymm
  · rw [heq]; exact hg.monotone (Finset.subset_univ _)
  · exact hg.monotone Finset.subset_union_left

/-- Case III: if the whole page adds zero rank over ab, the collapsed book works for every n. -/
theorem saturatedSpine_hasSymmetricBook (n : ℕ) (g : Rank Base) (hg : IsPolymatroid g)
    (hs : g baseSpine = g Finset.univ) : HasSymmetricBook n g := by
  refine ⟨pullback g collapseBook, ?_, ?_⟩
  · refine ⟨pullback_isPolymatroid hg collapseBook, ?_, ?_⟩
    · intro i X
      unfold pullback
      rw [Finset.image_image]
      simp [Function.comp_def]
    · intro K hK
      unfold pullback
      rw [Finset.image_union, collapse_spine, saturation hg hs]
      have hh (i : Fin n) : condRank g (pagePart K i) baseSpine = 0 := by
        unfold condRank
        rw [Finset.union_comm, saturation hg hs, sub_self]
      simp [hh]
  · intro π K
    unfold pullback
    rw [Finset.image_image]
    congr 2
    funext x
    cases x <;> rfl

#print axioms hasSymmetricBook_add
#print axioms hasSymmetricBook_scale
#print axioms saturatedSpine_hasSymmetricBook

end BookConjecture
