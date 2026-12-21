import BookConjecture.CaseIIFinal

/-! Spine-preserving relabelings and positive scaling: books and book inequalities
transport. (Claude.) -/

open scoped BigOperators
namespace BookConjecture

variable {n : ℕ}

def relabel (σ : Base → Base) (g : Rank Base) : Rank Base := fun X => g (X.image σ)

lemma cmi_relabel (σ : Base → Base) (g : Rank Base) (X Y K : Finset Base) :
    cmi (relabel σ g) X Y K = cmi g (X.image σ) (Y.image σ) (K.image σ) := by
  simp [cmi, relabel, Finset.image_union]

lemma I_relabel (σ : Base → Base) (g : Rank Base) (x y : Base) (K : Finset Base) :
    I (relabel σ g) x y K = I g (σ x) (σ y) (K.image σ) := by
  simp [I, cmi_relabel]

lemma ingleton_relabel (σ : Base → Base) (g : Rank Base) (x y z w : Base) :
    ingleton (relabel σ g) x y z w = ingleton g (σ x) (σ y) (σ z) (σ w) := by
  simp [ingleton, I_relabel]

lemma slope_relabel (σ : Base → Base) (g : Rank Base) (x y z : Base) :
    slope (relabel σ g) x y z = slope g (σ x) (σ y) (σ z) := by
  simp [slope, I_relabel]

lemma first_relabel (σ : Base → Base) (g : Rank Base) (x y z w : Base) :
    FirstBookInequalities n (relabel σ g) x y z w ↔
      FirstBookInequalities n g (σ x) (σ y) (σ z) (σ w) := by
  simp only [FirstBookInequalities, I_relabel, ingleton_relabel, slope_relabel,
    Finset.image_singleton]

lemma second_relabel (σ : Base → Base) (g : Rank Base) (x y z w : Base) :
    SecondBookInequalities n (relabel σ g) x y z w ↔
      SecondBookInequalities n g (σ x) (σ y) (σ z) (σ w) := by
  simp only [SecondBookInequalities, I_relabel, ingleton_relabel, slope_relabel,
    Finset.image_singleton]

lemma relabel_isPolymatroid (σ : Base → Base) {g : Rank Base} (hg : IsPolymatroid g) :
    IsPolymatroid (relabel σ g) := pullback_isPolymatroid hg σ

/-- Book transport along a spine-preserving involution `σ` with lift `τ`. -/
theorem hsb_of_relabel (σ : Base → Base) (τ : PageGround n → PageGround n)
    (hσσ : ∀ x, σ (σ x) = x) (hττ : ∀ y, τ (τ y) = y)
    (hτ : ∀ i x, τ (pageMap i x) = pageMap i (σ x))
    (hτs : ∀ t, ∃ t', τ (Sum.inl t) = Sum.inl t')
    (hτp : ∀ p, ∃ p', τ (Sum.inr p) = Sum.inr p')
    (hσab : baseSpine.image σ = baseSpine)
    (hσcd : ∀ x, (x = c ∨ x = d) ↔ (σ x = c ∨ σ x = d))
    (hperm : ∀ (π : Equiv.Perm (Fin n)) y, τ (permutePage π y) = permutePage π (τ y))
    {g : Rank Base} (hb : HasSymmetricBook n (relabel σ g)) : HasSymmetricBook n g := by
  obtain ⟨h, hB, hS⟩ := hb
  have hσσ' : ∀ X : Finset Base, (X.image σ).image σ = X := by
    intro X; rw [Finset.image_image]; ext x; simp [hσσ]
  have hτ' : ∀ S : Finset (PageGround n), (S.image τ).image τ = S := by
    intro S; rw [Finset.image_image]; ext x; simp [hττ]
  have mem_τ : ∀ (S : Finset (PageGround n)) y, y ∈ S.image τ ↔ τ y ∈ S := by
    intro S y; constructor
    · rintro hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; rwa [hττ]
    · intro hy; exact Finset.mem_image.mpr ⟨τ y, hy, hττ y⟩
  have hspine : (spine n).image τ = spine n := by
    ext y; rw [mem_τ]
    constructor
    · intro hy
      simp only [spine, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      rcases hy with hy|hy
      · have := congrArg τ hy; rw [hττ] at this
        obtain ⟨t', ht'⟩ := hτs 0; rw [this, ht']
        rcases finTwo_cases t' with h|h <;> simp [h]
      · have := congrArg τ hy; rw [hττ] at this
        obtain ⟨t', ht'⟩ := hτs 1; rw [this, ht']
        rcases finTwo_cases t' with h|h <;> simp [h]
    · intro hy
      simp only [spine, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      rcases hy with rfl|rfl
      · obtain ⟨t', ht'⟩ := hτs 0; rw [ht']; rcases finTwo_cases t' with h|h <;> simp [h]
      · obtain ⟨t', ht'⟩ := hτs 1; rw [ht']; rcases finTwo_cases t' with h|h <;> simp [h]
  refine ⟨pullback h τ, ⟨pullback_isPolymatroid hB.polymatroid τ, ?_, ?_⟩, ?_⟩
  · intro i X
    unfold pullback
    rw [Finset.image_image]
    have : (τ ∘ pageMap i) = (pageMap i ∘ σ) := funext (fun x => hτ i x)
    rw [this, ← Finset.image_image, hB.marginal]
    simp [relabel, hσσ']
  · intro K hK
    unfold pullback
    have hK' : Disjoint (K.image τ) (spine n) := by
      rw [Finset.disjoint_left]; intro y hy hs
      rw [mem_τ] at hy
      rw [← hspine, mem_τ] at hs
      exact Finset.disjoint_left.mp hK hy hs
    rw [Finset.image_union, hspine, hB.independence _ hK']
    have hpp : ∀ i, pagePart (K.image τ) i = (pagePart K i).image σ := by
      intro i; ext x
      simp only [pagePart, Finset.mem_filter, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton, mem_τ, hτ]
      constructor
      · rintro ⟨hx, hk⟩
        exact ⟨σ x, ⟨(hσcd x).mp hx, hk⟩, hσσ x⟩
      · rintro ⟨y, ⟨hy, hk⟩, rfl⟩
        refine ⟨(hσcd y).mp hy, ?_⟩
        rwa [hσσ]
    have hab : relabel σ g baseSpine = g baseSpine := by simp [relabel, hσab]
    have hc : ∀ i, condRank (relabel σ g) (pagePart (K.image τ) i) baseSpine =
        condRank g (pagePart K i) baseSpine := by
      intro i
      simp only [condRank, relabel, hpp, Finset.image_union, hσσ', hσab]
    simp only [hab, hc]
  · intro π S
    unfold pullback
    rw [Finset.image_image]
    have : (τ ∘ permutePage π) = (permutePage π ∘ τ) := funext (fun y => hperm π y)
    rw [this, ← Finset.image_image, hS]

/-! The two generating spine-preserving swaps. -/

def swapAB (x : Base) : Base := if x = a then b else if x = b then a else x
def swapCD (x : Base) : Base := if x = c then d else if x = d then c else x

def tauAB : PageGround n → PageGround n
  | Sum.inl t => Sum.inl (if t = 0 then 1 else 0)
  | Sum.inr p => Sum.inr p

def tauCD : PageGround n → PageGround n
  | Sum.inl t => Sum.inl t
  | Sum.inr (i,t) => Sum.inr (i, if t = 0 then 1 else 0)

set_option hygiene false in
macro "base_dec" : tactic => `(tactic| (
  intro x; rcases base_cases x with h|h|h|h <;> subst h <;>
    simp (config := {decide := true}) [swapAB, swapCD, a, b, c, d]))

theorem hsb_of_relabel_AB {g : Rank Base} (hb : HasSymmetricBook n (relabel swapAB g)) :
    HasSymmetricBook n g := by
  refine hsb_of_relabel swapAB tauAB (by base_dec) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb
  · intro y; cases y with
    | inl t => rcases finTwo_cases t with h|h <;> subst h <;> simp [tauAB]
    | inr p => rfl
  · intro i x; rcases base_cases x with h|h|h|h <;> subst h <;>
      simp (config := {decide := true}) [tauAB, pageMap, swapAB, a, b, c, d]
  · intro t; exact ⟨_, rfl⟩
  · intro p; exact ⟨p, rfl⟩
  · simp (config := {decide := true}) [baseSpine, swapAB, a, b]
  · base_dec
  · intro π y; cases y with
    | inl t => rfl
    | inr p => obtain ⟨i,t⟩ := p; rfl

theorem hsb_of_relabel_CD {g : Rank Base} (hb : HasSymmetricBook n (relabel swapCD g)) :
    HasSymmetricBook n g := by
  refine hsb_of_relabel swapCD tauCD (by base_dec) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb
  · intro y; cases y with
    | inl t => rfl
    | inr p => obtain ⟨i,t⟩ := p; rcases finTwo_cases t with h|h <;> subst h <;> simp [tauCD]
  · intro i x; rcases base_cases x with h|h|h|h <;> subst h <;>
      simp (config := {decide := true}) [tauCD, pageMap, swapCD, a, b, c, d]
  · intro t; exact ⟨t, rfl⟩
  · intro p; obtain ⟨i,t⟩ := p; exact ⟨_, rfl⟩
  · simp (config := {decide := true}) [baseSpine, swapCD, a, b]
  · base_dec
  · intro π y; cases y with
    | inl t => rfl
    | inr p => obtain ⟨i,t⟩ := p; rfl

#print axioms hsb_of_relabel_AB
#print axioms hsb_of_relabel_CD

end BookConjecture
