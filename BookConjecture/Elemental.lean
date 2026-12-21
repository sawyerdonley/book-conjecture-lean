import BookConjecture.Definitions
import Mathlib.Tactic.Linarith

namespace BookConjecture

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {g : Rank E}

def increment (g : Rank E) (x : E) (S : Finset E) : ℝ := g (insert x S) - g S

/-- Repeated elemental pair inequalities imply diminishing returns before adding a new element. -/
lemma ElementalShannon.dr_union (h : ElementalShannon g) (U : Finset E) :
    ∀ (S : Finset E) (x : E), x ∉ S ∪ U →
      increment g x (S ∪ U) ≤ increment g x S := by
  induction U using Finset.induction_on with
  | empty => intro S x hx; simp
  | @insert y U hy ih =>
    intro S x hx
    have hxS : x ∉ S := fun hm => hx (Finset.mem_union_left _ hm)
    have hxy : x ≠ y := fun he => hx (Finset.mem_union_right _ (by simp [he]))
    have hx' : x ∉ insert y S ∪ U := by
      simpa [Finset.insert_union, Finset.union_insert] using hx
    have hstep : increment g x (insert y S) ≤ increment g x S := by
      by_cases hyS : y ∈ S
      · rw [Finset.insert_eq_of_mem hyS]
      · have hh := h.pair x y S hxy hxS hyS
        unfold increment elemCMI at *
        linarith
    rw [Finset.union_insert, ← Finset.insert_union]
    exact le_trans (ih (insert y S) x hx') hstep

lemma ElementalShannon.dr_of_subset (h : ElementalShannon g) {S T : Finset E} {x : E}
    (hs : S ⊆ T) (hx : x ∉ T) : increment g x T ≤ increment g x S := by
  have he : S ∪ T = T := Finset.union_eq_right.mpr hs
  simpa [he] using h.dr_union T S x (by simpa [he] using hx)

lemma ElementalShannon.increment_nonneg (h : ElementalShannon g) (S : Finset E) (x : E) :
    0 ≤ increment g x S := by
  by_cases hx : x ∈ S
  · simp [increment, Finset.insert_eq_of_mem hx]
  · have hsub : S ⊆ (Finset.univ : Finset E).erase x :=
      Finset.subset_erase.mpr ⟨Finset.subset_univ _, hx⟩
    have hstep := h.dr_of_subset hsub (Finset.not_mem_erase x _)
    have htop := h.topIncrement x
    have huniv : insert x ((Finset.univ : Finset E).erase x) = Finset.univ :=
      Finset.insert_erase (Finset.mem_univ x)
    unfold increment at *
    rw [huniv] at hstep
    linarith

lemma ElementalShannon.mono_union (h : ElementalShannon g) (U : Finset E) :
    ∀ S : Finset E, g S ≤ g (S ∪ U) := by
  induction U using Finset.induction_on with
  | empty => intro S; simp
  | @insert y U hy ih =>
    intro S
    have hi := h.increment_nonneg S y
    have hh := ih (insert y S)
    rw [Finset.union_insert, ← Finset.insert_union]
    unfold increment at hi
    linarith

lemma ElementalShannon.monotone (h : ElementalShannon g) {S T : Finset E} (hs : S ⊆ T) :
    g S ≤ g T := by
  simpa [Finset.union_eq_right.mpr hs] using h.mono_union T S

/-- Diminishing returns allowing already included elements. -/
lemma ElementalShannon.dr (h : ElementalShannon g) {S T : Finset E} {x : E}
    (hs : S ⊆ T) : increment g x T ≤ increment g x S := by
  by_cases hx : x ∈ T
  · simp [increment, Finset.insert_eq_of_mem hx]
    exact sub_nonneg.mp (h.increment_nonneg S x)
  · exact h.dr_of_subset hs hx

lemma ElementalShannon.multi_dr (h : ElementalShannon g) (U : Finset E) :
    ∀ S T : Finset E, S ⊆ T → g (T ∪ U) - g T ≤ g (S ∪ U) - g S := by
  induction U using Finset.induction_on with
  | empty => intro S T hST; simp
  | @insert y U hy ih =>
    intro S T hST
    have h₁ := h.dr (x := y) hST
    have h₂ := ih (insert y S) (insert y T) (Finset.insert_subset_insert y hST)
    rw [Finset.union_insert, ← Finset.insert_union, Finset.union_insert, ← Finset.insert_union]
    unfold increment at h₁
    linarith

/-- The elemental Shannon inequalities imply full monotonicity and submodularity. -/
theorem ElementalShannon.toPolymatroid (h : ElementalShannon g) : IsPolymatroid g where
  normalized := h.normalized
  monotone := by
    intro X Y hs
    exact h.monotone hs
  submodular X Y := by
    have hh := h.multi_dr Y (X ∩ Y) X Finset.inter_subset_left
    have he : (X ∩ Y) ∪ Y = Y := Finset.union_eq_right.mpr Finset.inter_subset_right
    rw [he] at hh
    linarith

/-- The converse of the elemental criterion. -/
theorem IsPolymatroid.toElemental (h : IsPolymatroid g) : ElementalShannon g where
  normalized := h.normalized
  topIncrement x := h.monotone (Finset.erase_subset x _)
  pair x y K hxy hx hy := by
    have hh := h.submodular (insert x K) (insert y K)
    have hu : insert x K ∪ insert y K = insert x (insert y K) := by
      simp [Finset.insert_comm]
    have hi : insert x K ∩ insert y K = K := by
      rw [Finset.insert_inter_of_not_mem (by simp [hxy, hx]),
          Finset.inter_insert_of_not_mem hy, Finset.inter_self]
    rw [hu, hi] at hh
    unfold elemCMI
    linarith

theorem elemental_iff_polymatroid : ElementalShannon g ↔ IsPolymatroid g :=
  ⟨ElementalShannon.toPolymatroid, IsPolymatroid.toElemental⟩

#print axioms elemental_iff_polymatroid

end BookConjecture
