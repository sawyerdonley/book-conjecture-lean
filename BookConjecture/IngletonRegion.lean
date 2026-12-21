import BookConjecture.IngletonFaces
import BookConjecture.IngletonBooks

/-! # Book sufficiency, unconditionally

`ingletonRegionBooks` discharges the former literature hypothesis `IngletonRegionBooks`
(Matúš–Studený cone theorem + linear books): the cone theorem is `Cone.cone_theorem`, and
every one of the 35 rays has a symmetric book (`ray_books`). -/

namespace BookConjecture
open Cone

theorem book_of_GenV (n : ℕ) : ∀ x : V, GenV x → ∀ g : Rank Base, g ∅ = 0 →
    (∀ i < 15, g (maskSet (i+1)) = x i) → HasSymmetricBook n g := by
  intro x hx
  induction hx with
  | zero x h0 =>
    intro g hg0 hgx
    have hz : ∀ X, g X = 0 := by
      intro X
      rw [← maskSet_maskOf X]
      by_cases hm : maskOf X = 0
      · rw [hm, maskSet_zero, hg0]
      · have hlt := maskOf_lt X
        have := hgx (maskOf X - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        rw [this, h0 _ (by omega)]
    refine hsb_congr (g' := rankScale 0 (rayRank 0)) (fun X => by simp [rankScale, hz X]) ?_
    exact hasSymmetricBook_scale (ray_books 0 (by norm_num)) 0 le_rfl
  | add y x j hj t ht _ hxy ih =>
    intro g hg0 hgx
    have hb' := ih (fun X => g X - t * rayRank j X)
      (by simp [hg0, rayRank, rayZ, maskOf])
      (fun i hi => by
        simp only [rayRank, rayZ]
        rw [maskOf_maskSet (i+1) (by omega), hgx i hi, hxy i hi]
        simp)
    exact hsb_congr (fun X => by ring) (hsb_add_scaled hb' ht (ray_books j hj))

/-- **The Ingleton region has books** (formerly an unproved literature hypothesis). -/
theorem ingletonRegionBooks : IngletonRegionBooks := by
  intro n _ g hg hI
  exact book_of_GenV n _ (cone_theorem _ (IR_vecOf g hg hI)) g hg.normalized (fun i _ => rfl)

/-- **Sufficiency in Csirmaz's Conjecture 9, unconditional**: every four-element polymatroid
satisfying the book inequalities has a symmetric `n`-page book, for every `n ≥ 2`. -/
theorem bookSufficiency : BookSufficiency :=
  bookSufficiency_of_ingletonRegion ingletonRegionBooks

/-- Conjecture 9 (equation-(1) books), conditional only on Csirmaz's Theorem 10. -/
theorem conjecture9_of_necessity (hN : PublishedNecessity) : Conjecture9 :=
  conjecture9_of_literature ingletonRegionBooks hN

/-- Conjecture 9 (Csirmaz's original book definition), conditional only on his Theorem 10. -/
theorem conjecture9Original_of_necessity (hN : PublishedNecessityOriginal) :
    Conjecture9Original :=
  conjecture9Original_of_literature ingletonRegionBooks hN

end BookConjecture

#print axioms BookConjecture.Cone.cone_theorem
#print axioms BookConjecture.ingletonRegionBooks
#print axioms BookConjecture.bookSufficiency
#print axioms BookConjecture.conjecture9_of_necessity
#print axioms BookConjecture.conjecture9Original_of_necessity
