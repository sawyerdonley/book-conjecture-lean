import BookConjecture.Necessity

/-! # Final assembly (Claude)

1. Csirmaz's original book definition (complete pages mutually independent over the spine)
   implies equation (1) for every subset `K`, for `n ≥ 1`. Hence the two book notions agree.
2. Conjecture 9 holds unconditionally for both book notions. -/

open scoped BigOperators
namespace BookConjecture
open Finset

section Chain
variable {E ι : Type*} [DecidableEq E] [DecidableEq ι] {h : Rank E}

lemma dr (hh : IsPolymatroid h) {A B C : Finset E} (hCA : C ⊆ A) :
    h (A ∪ B) + h C ≤ h A + h (C ∪ B) := by
  have := hh.sm (X := A) (Y := C ∪ B) (Z := C)
    (fun x hx => Finset.mem_inter.mpr ⟨hCA hx, Finset.mem_union_left _ hx⟩)
  rwa [← Finset.union_assoc, Finset.union_eq_left.mpr hCA] at this

lemma chain_upper (hh : IsPolymatroid h) (S : Finset E) (X Y : ι → Finset E)
    (hXY : ∀ i, X i ⊆ Y i) (T : Finset ι) :
    h (S ∪ T.biUnion Y) - h (S ∪ T.biUnion X) ≤ ∑ i ∈ T, (h (S ∪ Y i) - h (S ∪ X i)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.sum_insert hj]
    have hB : T.biUnion X ⊆ T.biUnion Y := Finset.biUnion_mono (fun i _ => hXY i)
    have hj' := hXY j
    have t1 := dr hh (A := S ∪ (X j ∪ T.biUnion Y)) (B := Y j) (C := S ∪ X j)
      (by intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto)
    have t2 := dr hh (A := S ∪ (X j ∪ T.biUnion X)) (B := T.biUnion Y) (C := S ∪ T.biUnion X)
      (by intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto)
    have e1 : S ∪ (X j ∪ T.biUnion Y) ∪ Y j = S ∪ (Y j ∪ T.biUnion Y) := by
      ext x; have := @hj' x; simp only [Finset.mem_union]; tauto
    have e2 : S ∪ X j ∪ Y j = S ∪ Y j := by
      ext x; have := @hj' x; simp only [Finset.mem_union]; tauto
    have e3 : S ∪ (X j ∪ T.biUnion X) ∪ T.biUnion Y = S ∪ (X j ∪ T.biUnion Y) := by
      ext x; have := @hB x; simp only [Finset.mem_union]; tauto
    have e4 : S ∪ T.biUnion X ∪ T.biUnion Y = S ∪ T.biUnion Y := by
      ext x; have := @hB x; simp only [Finset.mem_union]; tauto
    rw [e1, e2] at t1
    rw [e3, e4] at t2
    linarith

lemma chain_lower (hh : IsPolymatroid h) (S : Finset E) (X : ι → Finset E) (T : Finset ι) :
    h (S ∪ T.biUnion X) ≤ h S + ∑ i ∈ T, (h (S ∪ X i) - h S) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    have t := hh.sm (X := S ∪ X j) (Y := S ∪ T.biUnion X) (Z := S)
      (fun x hx => Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, Finset.mem_union_left _ hx⟩)
    have e : S ∪ X j ∪ (S ∪ T.biUnion X) = S ∪ (X j ∪ T.biUnion X) := by
      ext x; simp only [Finset.mem_union]; tauto
    rw [e] at t
    linarith

end Chain

section Original
variable {n : ℕ} {g : Rank Base} {h : Rank (PageGround n)}

lemma image_baseSpine (i : Fin n) : baseSpine.image (pageMap i) = spine n := by
  simp [baseSpine, spine, Finset.image_insert, pm_a, pm_b, pA, pB]

/-- Csirmaz's original book condition implies equation (1) for every `K` (`n ≥ 1`). -/
theorem IsBookOriginal.toIsBook (H : IsBookOriginal g h) (hn : 0 < n) : IsBook g h where
  polymatroid := H.polymatroid
  marginal := H.marginal
  independence := by
    intro K hK
    let X : Fin n → Finset (PageGround n) := fun i => (pagePart K i).image (pageMap i)
    let Y : Fin n → Finset (PageGround n) := fun i => ({c, d} : Finset Base).image (pageMap i)
    have hXY : ∀ i, X i ⊆ Y i := fun i => Finset.image_subset_image (Finset.filter_subset _ _)
    have hSX : ∀ i, h (spine n ∪ X i) = g (pagePart K i ∪ baseSpine) := by
      intro i
      rw [← H.marginal i, Finset.image_union, image_baseSpine, Finset.union_comm]
    have hSY : ∀ i, h (spine n ∪ Y i) = h ((univ : Finset Base).image (pageMap i)) := by
      intro i
      rw [← image_baseSpine i, ← Finset.image_union,
        show baseSpine ∪ ({c, d} : Finset Base) = univ by decide]
    have hKX : univ.biUnion X = K := by
      ext y
      simp only [X, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, pagePart,
        Finset.mem_filter]
      constructor
      · rintro ⟨i, x, ⟨-, hx⟩, rfl⟩; exact hx
      · intro hy
        rcases y with t | ⟨i, t⟩
        · exfalso
          have hs : (Sum.inl t : PageGround n) ∈ spine n := by
            rcases finTwo_cases t with rfl | rfl <;> simp [spine]
          exact Finset.disjoint_left.mp hK hy hs
        · rcases finTwo_cases t with rfl | rfl
          · refine ⟨i, c, ⟨by simp, ?_⟩, ?_⟩ <;> rw [pm_c] <;> simp [cp, hy]
          · refine ⟨i, d, ⟨by simp, ?_⟩, ?_⟩ <;> rw [pm_d] <;> simp [dp, hy]
    have hU : spine n ∪ univ.biUnion Y = univ := by
      ext y
      simp only [Y, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, iff_true]
      rcases y with t | ⟨i, t⟩
      · left; rcases finTwo_cases t with rfl | rfl <;> simp [spine]
      · right
        rcases finTwo_cases t with rfl | rfl
        · exact ⟨i, c, by simp, by rw [pm_c]; rfl⟩
        · exact ⟨i, d, by simp, by rw [pm_d]; rfl⟩
    have h0 : h (spine n) = g baseSpine := by
      rw [← image_baseSpine ⟨0, hn⟩]; exact H.marginal _ _
    have up := chain_upper H.polymatroid (spine n) X Y hXY univ
    have lo := chain_lower H.polymatroid (spine n) X univ
    rw [hKX] at up lo
    rw [hU] at up
    simp only [hSX, hSY] at up lo
    have ind := H.independence
    have split : (∑ i : Fin n, (h ((univ : Finset Base).image (pageMap i)) - h (spine n))) =
        (∑ i : Fin n, (h ((univ : Finset Base).image (pageMap i)) -
          g (pagePart K i ∪ baseSpine))) +
        ∑ i : Fin n, (g (pagePart K i ∪ baseSpine) - h (spine n)) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    unfold condRank
    rw [h0] at lo split ind
    linarith

theorem hasBook_iff_hasBookOriginal (hn : 0 < n) : HasBook n g ↔ HasBookOriginal n g :=
  ⟨hasBookOriginal_of_hasBook, fun ⟨h, H⟩ => ⟨h, H.toIsBook hn⟩⟩

end Original

section Literal
variable {n : ℕ} {g : Rank Base} {h : Rank (PageGround n)}

/-- The complete pages with indices in `I`. -/
def pagesOf (I : Finset (Fin n)) : Finset (PageGround n) := KS I I

/-- Csirmaz's Definition 2 (i) read literally: for any two disjoint sets of page indices the
corresponding unions of pages are independent over the spine. -/
structure IsBookLiteral (g : Rank Base) (h : Rank (PageGround n)) : Prop where
  polymatroid : IsPolymatroid h
  marginal : ∀ (i : Fin n) (X : Finset Base), h (X.image (pageMap i)) = g X
  independence : ∀ I J : Finset (Fin n), Disjoint I J →
    cmi h (pagesOf I) (pagesOf J) (spine n) = 0

lemma pagesOf_union (I J : Finset (Fin n)) : pagesOf I ∪ pagesOf J = pagesOf (I ∪ J) := by
  ext y; simp only [pagesOf, KS, Finset.mem_union, Finset.image_union]; tauto

lemma pagesOf_empty : pagesOf (∅ : Finset (Fin n)) = ∅ := by simp [pagesOf, KS]

lemma full_pages (hB : IsBook g h) (I : Finset (Fin n)) :
    h (pagesOf I ∪ spine n) = g (maskSet 3) + (I.card : ℝ) * (g (maskSet 15) - g (maskSet 3)) := by
  rw [Finset.union_comm, spine_union, pagesOf, indep_KS hB, Finset.inter_self]; ring

theorem IsBook.toLiteral (hB : IsBook g h) : IsBookLiteral g h where
  polymatroid := hB.polymatroid
  marginal := hB.marginal
  independence := by
    intro I J hIJ
    have hs := full_pages hB ∅
    rw [pagesOf_empty, Finset.empty_union, Finset.card_empty] at hs
    unfold cmi
    rw [pagesOf_union, full_pages hB, full_pages hB, full_pages hB, hs,
      Finset.card_union_of_disjoint hIJ]
    push_cast; ring

lemma pagesOf_singleton_spine (i : Fin n) :
    pagesOf {i} ∪ spine n = (univ : Finset Base).image (pageMap i) := by
  rw [show (univ : Finset Base) = {a, b, c, d} by decide]
  simp only [Finset.image_insert, Finset.image_singleton, pm_a, pm_b, pm_c, pm_d]
  ext y; simp only [pagesOf, KS, spine, pA, pB, Finset.mem_union, Finset.mem_image,
    Finset.mem_singleton, Finset.mem_insert, exists_eq_left]; tauto

lemma pagesOf_univ_spine : pagesOf (univ : Finset (Fin n)) ∪ spine n = univ := by
  ext y; simp only [Finset.mem_univ, iff_true, pagesOf, KS, spine, Finset.mem_union,
    Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, true_and]
  rcases y with t | ⟨i, t⟩
  · right; rcases finTwo_cases t with rfl | rfl <;> simp
  · left; rcases finTwo_cases t with rfl | rfl
    · left; exact ⟨i, rfl⟩
    · right; exact ⟨i, rfl⟩

theorem IsBookLiteral.toOriginal (H : IsBookLiteral g h) : IsBookOriginal g h where
  polymatroid := H.polymatroid
  marginal := H.marginal
  independence := by
    have tc : ∀ T : Finset (Fin n), h (pagesOf T ∪ spine n) - h (spine n) =
        ∑ i ∈ T, (h (pagesOf {i} ∪ spine n) - h (spine n)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [pagesOf_empty]
      | insert j T hj ih =>
        have hi := H.independence {j} T (Finset.disjoint_singleton_left.mpr hj)
        unfold cmi at hi
        rw [pagesOf_union, ← Finset.insert_eq] at hi
        rw [Finset.sum_insert hj]
        linarith
    have := tc univ
    rw [pagesOf_univ_spine] at this
    simp only [pagesOf_singleton_spine] at this
    exact this

/-- A book in the literal sense of Csirmaz's Definition 2, over an arbitrary ground set `M`:
`sA, sB` form the spine `S = ab`, `φ i` is the bijection of `abcd` onto `P_i ∪ S` (identity on
the spine), the pages `P_i = φ_i(cd)` and `S` partition `M`, each pullback `φ_i⁻¹ h` is `g`,
and the pages are totally independent over `S`. -/
structure IsBookAbstract {M : Type} [DecidableEq M] (n : ℕ) (g : Rank Base) (h : Rank M)
    (sA sB : M) (φ : Fin n → Base → M) : Prop where
  polymatroid : IsPolymatroid h
  spine_a : ∀ i, φ i a = sA
  spine_b : ∀ i, φ i b = sB
  inj : ∀ i j x y, φ i x = φ j y → x = y ∧ (x = a ∨ x = b ∨ i = j)
  cover : ∀ m : M, ∃ i x, φ i x = m
  marginal : ∀ (i : Fin n) (X : Finset Base), h (X.image (φ i)) = g X
  independence : ∀ I J : Finset (Fin n), Disjoint I J →
    cmi h (I.biUnion fun i => ({c, d} : Finset Base).image (φ i))
      (J.biUnion fun i => ({c, d} : Finset Base).image (φ i)) {sA, sB} = 0

def HasBookAbstract (n : ℕ) (g : Rank Base) : Prop :=
  ∃ (M : Type) (inst : DecidableEq M) (h : Rank M) (sA sB : M) (φ : Fin n → Base → M),
    @IsBookAbstract M inst n g h sA sB φ

lemma pagesOf_eq (I : Finset (Fin n)) :
    pagesOf I = I.biUnion fun i => ({c, d} : Finset Base).image (pageMap i) := by
  ext y
  simp only [pagesOf, KS, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton,
    pm_c, pm_d]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, hi, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inr rfl⟩
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

def psi {M : Type} (sA sB : M) (φ : Fin n → Base → M) : PageGround n → M
  | Sum.inl t => if t = 0 then sA else sB
  | Sum.inr (i, t) => if t = 0 then φ i c else φ i d

lemma psi_pageMap {M : Type} {sA sB : M} {φ : Fin n → Base → M} (hA : ∀ i, φ i a = sA)
    (hB : ∀ i, φ i b = sB) (i : Fin n) : psi sA sB φ ∘ pageMap i = φ i := by
  funext x
  rcases base_cases x with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [psi, pm_a, pm_b, pm_c, pm_d, pA, pB, cp, dp, hA, hB]

theorem hasBook_of_abstract (hn : 0 < n) (hb : HasBookAbstract n g) : HasBook n g := by
  obtain ⟨M, inst, h, sA, sB, φ, H⟩ := hb
  have hpsi := psi_pageMap H.spine_a H.spine_b
  refine ⟨_, IsBookOriginal.toIsBook (IsBookLiteral.toOriginal
    (h := pullback h (psi sA sB φ)) ⟨pullback_isPolymatroid H.polymatroid _, ?_, ?_⟩) hn⟩
  · intro i X
    unfold pullback
    rw [Finset.image_image, hpsi]; exact H.marginal i X
  · intro I J hIJ
    have hS : (spine n).image (psi sA sB φ) = {sA, sB} := by
      simp (config := {decide := true}) [spine, psi]
    have hP : ∀ K : Finset (Fin n), (pagesOf K).image (psi sA sB φ) =
        K.biUnion fun i => ({c, d} : Finset Base).image (φ i) := by
      intro K
      rw [pagesOf_eq, Finset.biUnion_image]
      apply Finset.biUnion_congr rfl
      intro i _
      rw [Finset.image_image, hpsi]
    have := H.independence I J hIJ
    rw [← hP, ← hP, ← hS] at this
    simpa only [cmi, pullback, Finset.image_union] using this

theorem abstract_of_hasBook (hn : 0 < n) (hb : HasBook n g) : HasBookAbstract n g := by
  obtain ⟨h, hB⟩ := hb
  refine ⟨PageGround n, inferInstance, h, pA, pB, pageMap,
    ⟨hB.polymatroid, pm_a, pm_b, ?_, ?_, hB.marginal, ?_⟩⟩
  · intro i j x y hxy
    rcases base_cases x with rfl | rfl | rfl | rfl <;>
      rcases base_cases y with rfl | rfl | rfl | rfl <;>
      simp only [pm_a, pm_b, pm_c, pm_d] at hxy <;>
      simp (config := {decide := true}) [pA, pB, cp, dp, a, b, c, d] at hxy ⊢ <;> exact hxy
  · intro m
    rcases m with t | ⟨i, t⟩
    · rcases finTwo_cases t with rfl | rfl
      · exact ⟨⟨0, hn⟩, a, pm_a _⟩
      · exact ⟨⟨0, hn⟩, b, pm_b _⟩
    · rcases finTwo_cases t with rfl | rfl
      · exact ⟨i, c, pm_c _⟩
      · exact ⟨i, d, pm_d _⟩
  · intro I J hIJ
    have := hB.toLiteral.independence I J hIJ
    rwa [pagesOf_eq, pagesOf_eq] at this

theorem hasBook_iff_abstract (hn : 0 < n) : HasBook n g ↔ HasBookAbstract n g :=
  ⟨abstract_of_hasBook hn, hasBook_of_abstract hn⟩

end Literal

/-- Conjecture 9 exactly as published: books in the sense of Definition 2 over an arbitrary
finite ground set, and the inequalities of Definition 8 with their `a ↔ b`, `c ↔ d` versions. -/
def Conjecture9Literal : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (g : Rank Base), IsPolymatroid g →
    (HasBookAbstract n g ↔ BookInequalities n g)

/-- Csirmaz 2014, Theorem 10 (necessity), for books in Csirmaz's original sense. -/
theorem publishedNecessityOriginal : PublishedNecessityOriginal :=
  fun _ hn _ hg hb => necessity hn hg ((hasBook_iff_hasBookOriginal (by omega)).mpr hb)

/-- **Conjecture 9 (Csirmaz 2014), original book definition**: for every `n ≥ 2` and every
real polymatroid `g` on `{a,b,c,d}`, `g` has an `n`-page book (complete pages mutually
independent over the spine `ab`, each page with the spine a copy of `g`) iff `g` satisfies all
book inequalities. Unconditional. -/
theorem conjecture9Original : Conjecture9Original :=
  conjecture9Original_of_necessity publishedNecessityOriginal

/-- **Conjecture 9 (Csirmaz 2014), literal form.** Unconditional. -/
theorem conjecture9Literal : Conjecture9Literal := by
  intro n hn g hg
  rw [← hasBook_iff_abstract (by omega)]
  exact conjecture9 n hn g hg

#print axioms IsBookOriginal.toIsBook
#print axioms conjecture9Literal
#print axioms conjecture9
#print axioms conjecture9Original

end BookConjecture
