import BookConjecture.Fields
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

namespace BookConjecture

abbrev PageElements (n : ℕ) := Fin n × Fin 2

/-- One unit of conditional rank per occupied page, as in manuscript equation (12). -/
def occupancyTop {n : ℕ} (baseRank : ℝ) (K : Finset (PageElements n)) : ℝ :=
  baseRank + ((K.image Prod.fst).card : ℝ)

lemma occupancyTop_monotone {n : ℕ} (q : ℝ) : Monotone (occupancyTop (n := n) q) := by
  intro S T hST
  unfold occupancyTop
  exact add_le_add_left (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hST))) q

/-- Distinct elements of the same two-element page cannot have some third element on it. -/
lemma unused_same_page {n : ℕ} (K : Finset (PageElements n)) (x y : PageElements n)
    (hx : x ∉ K) (hy : y ∉ K) (hne : x ≠ y) (hpage : x.1 = y.1) :
    x.1 ∉ K.image Prod.fst := by
  intro hm
  obtain ⟨z,hz,hzpage⟩ := Finset.mem_image.mp hm
  have hxy : x.2 ≠ y.2 := fun he => hne (Prod.ext hpage he)
  rcases finTwo_cases z.2 with hz0|hz1 <;> rcases finTwo_cases x.2 with hx0|hx1 <;>
    rcases finTwo_cases y.2 with hy0|hy1
  all_goals first
    | exact hxy (by simpa [hx0,hy0])
    | exact hxy (by simpa [hx1,hy1])
    | exact hx (Prod.ext hzpage (by simpa [hz0,hx0]) ▸ hz)
    | exact hx (Prod.ext hzpage (by simpa [hz1,hx1]) ▸ hz)
    | exact hy (Prod.ext (hzpage.trans hpage) (by simpa [hz0,hy0]) ▸ hz)
    | exact hy (Prod.ext (hzpage.trans hpage) (by simpa [hz1,hy1]) ▸ hz)

/-- Exact top-layer Shannon contribution: one for the two elements of an empty page,
zero for distinct-page additions. -/
theorem occupancyTop_pair {n : ℕ} (q : ℝ) (K : Finset (PageElements n)) (x y : PageElements n)
    (hxy : x ≠ y) (hx : x ∉ K) (hy : y ∉ K) :
    elemCMI (occupancyTop q) x y K = if x.1 = y.1 then 1 else 0 := by
  unfold elemCMI occupancyTop
  simp only [Finset.image_insert]
  by_cases hp : x.1 = y.1
  · have hm := unused_same_page K x y hx hy hxy hp
    rw [← hp]
    simp [hm, Finset.card_insert_eq_ite, Finset.mem_insert]
  · by_cases hx' : x.1 ∈ K.image Prod.fst <;> by_cases hy' : y.1 ∈ K.image Prod.fst
    all_goals simp [hp, hx', hy', Finset.card_insert_eq_ite, Finset.mem_insert]
    all_goals push_cast
    all_goals ring

/-- Specialization of the general conditional-field criterion to the exact unit
occupancy top layer. The `cap` is 1 for same-page and 0 for cross-page moves. -/
structure UnitFieldConditions {n : ℕ} (F : ConditionalFields (PageElements n)) (q : ℝ) : Prop where
  top : F.Q = occupancyTop q
  normalized : F.U0 ∅ = q
  top_a : 0 ≤ F.Ua Finset.univ
  top_b : 0 ≤ F.Ub Finset.univ
  mu_nonneg : ∀ K, 0 ≤ F.mu K
  ua_drop : ∀ (K : Finset (PageElements n)) x, x ∉ K → F.Ua (insert x K) ≤ F.Ua K
  ub_drop : ∀ (K : Finset (PageElements n)) x, x ∉ K → F.Ub (insert x K) ≤ F.Ub K
  uamu_drop : ∀ (K : Finset (PageElements n)) x, x ∉ K →
    F.Ua (insert x K) + F.mu (insert x K) ≤ F.Ua K + F.mu K
  ubmu_drop : ∀ (K : Finset (PageElements n)) x, x ∉ K →
    F.Ub (insert x K) + F.mu (insert x K) ≤ F.Ub K + F.mu K
  ua_pair : ∀ (K : Finset (PageElements n)) x y, x ≠ y → x ∉ K → y ∉ K →
    elemCMI F.Ua x y K ≤ if x.1 = y.1 then 1 else 0
  ub_pair : ∀ (K : Finset (PageElements n)) x y, x ≠ y → x ∉ K → y ∉ K →
    elemCMI F.Ub x y K ≤ if x.1 = y.1 then 1 else 0
  u0_pair : ∀ (K : Finset (PageElements n)) x y, x ≠ y → x ∉ K → y ∉ K →
    elemCMI F.U0 x y K ≤ if x.1 = y.1 then 1 else 0

/-- Manuscript Lemma 7 sufficiency, on the actual page subsets, with the exact caps. -/
theorem UnitFieldConditions.isPolymatroid {n : ℕ} (F : ConditionalFields (PageElements n))
    (q : ℝ) (h : UnitFieldConditions F q) : IsPolymatroid F.toRank := by
  apply FieldConditions.isPolymatroid F
  refine ⟨?_,h.top_a,h.top_b,?_,h.mu_nonneg,h.ua_drop,h.ub_drop,h.uamu_drop,h.ubmu_drop,?_,?_,?_,?_⟩
  · rw [h.top, h.normalized]; simp [occupancyTop]
  · intro x; rw [h.top]; exact occupancyTop_monotone q (Finset.erase_subset _ _)
  · intro K x y hxy hx hy
    rw [h.top, occupancyTop_pair q K x y hxy hx hy]
    split <;> norm_num
  · intro K x y hxy hx hy
    rw [h.top, occupancyTop_pair q K x y hxy hx hy]
    exact h.ua_pair K x y hxy hx hy
  · intro K x y hxy hx hy
    rw [h.top, occupancyTop_pair q K x y hxy hx hy]
    exact h.ub_pair K x y hxy hx hy
  · intro K x y hxy hx hy
    rw [h.top, occupancyTop_pair q K x y hxy hx hy]
    exact h.u0_pair K x y hxy hx hy

#print axioms occupancyTop_pair
#print axioms UnitFieldConditions.isPolymatroid

end BookConjecture
