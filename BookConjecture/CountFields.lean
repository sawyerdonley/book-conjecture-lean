import BookConjecture.Counts

/-! Manuscript Lemma 7 (elemental criterion) in count coordinates: arrays on `(k,l,m)`
satisfying conditions I–IV give a polymatroid on the book ground set. (Claude.) -/

namespace BookConjecture

abbrev Arr3 := ℕ → ℕ → ℕ → ℝ

def Arr3.at (U : Arr3) (s : ℕ × ℕ × ℕ) : ℝ := U s.1 s.2.1 s.2.2

/-- Condition II for one field: nonincrease under each of the four moves. -/
def DropOK (n : ℕ) (V : Arr3) : Prop :=
  ∀ k l m, k+l+m+1 ≤ n →
    V (k+1) l m ≤ V k l m ∧ V k (l+1) m ≤ V k l m ∧
    V k l (m+1) ≤ V (k+1) l m ∧ V k l (m+1) ≤ V k (l+1) m

/-- Condition III: same-page slack at most one. -/
def SameOK (n : ℕ) (U : Arr3) : Prop :=
  ∀ k l m, k+l+m+1 ≤ n → U (k+1) l m + U k (l+1) m - U k l m - U k l (m+1) ≤ 1

/-- Condition IV: all ten unordered pairs of moves on distinct pages. -/
def MixedOK (n : ℕ) (U : Arr3) : Prop :=
  ∀ k l m, k+l+m+2 ≤ n →
  (2*U (k+1) l m ≤ U k l m + U (k+2) l m) ∧                                   -- EcEc
  (2*U k (l+1) m ≤ U k l m + U k (l+2) m) ∧                                   -- EdEd
  (U (k+1) l m + U k (l+1) m ≤ U k l m + U (k+1) (l+1) m) ∧                   -- EcEd
  (U (k+2) l m + U k l (m+1) ≤ U (k+1) l m + U (k+1) l (m+1)) ∧               -- EcPd
  (U (k+1) (l+1) m + U k l (m+1) ≤ U k (l+1) m + U (k+1) l (m+1)) ∧           -- EcPc
  (U (k+1) (l+1) m + U k l (m+1) ≤ U (k+1) l m + U k (l+1) (m+1)) ∧           -- EdPd
  (U k (l+2) m + U k l (m+1) ≤ U k (l+1) m + U k (l+1) (m+1)) ∧               -- EdPc
  (2*U (k+1) l (m+1) ≤ U (k+2) l m + U k l (m+2)) ∧                           -- PdPd
  (2*U k (l+1) (m+1) ≤ U k (l+2) m + U k l (m+2)) ∧                           -- PcPc
  (U (k+1) l (m+1) + U k (l+1) (m+1) ≤ U (k+1) (l+1) m + U k l (m+2))         -- PcPd

structure CountConditions (n : ℕ) (q : ℝ) (ua ub mu : Arr3) : Prop where
  norm : ua 0 0 0 + ub 0 0 0 + mu 0 0 0 = q
  top_a : 0 ≤ ua 0 0 n
  top_b : 0 ≤ ub 0 0 n
  mu_nonneg : ∀ k l m, k+l+m ≤ n → 0 ≤ mu k l m
  drop_a : DropOK n ua
  drop_b : DropOK n ub
  drop_amu : DropOK n (fun k l m => ua k l m + mu k l m)
  drop_bmu : DropOK n (fun k l m => ub k l m + mu k l m)
  same_a : SameOK n ua
  same_b : SameOK n ub
  same_0 : SameOK n (fun k l m => ua k l m + ub k l m + mu k l m)
  mixed_a : MixedOK n ua
  mixed_b : MixedOK n ub
  mixed_0 : MixedOK n (fun k l m => ua k l m + ub k l m + mu k l m)

lemma DropOK.move {n : ℕ} {V : Arr3} (h : DropOK n V) (e : Move) (s : ℕ × ℕ × ℕ)
    (hp : e.pre s) (hv : (e.app s).1 + (e.app s).2.1 + (e.app s).2.2 ≤ n) :
    V.at (e.app s) ≤ V.at s := by
  obtain ⟨k,l,m⟩ := s
  cases e <;> simp only [Move.app, Move.pre, Arr3.at] at hp hv ⊢
  · exact (h k l m (by omega)).1
  · exact (h k l m (by omega)).2.1
  · obtain ⟨l, rfl⟩ : ∃ l', l = l'+1 := ⟨l-1, by omega⟩
    simpa using (h k l m (by omega)).2.2.2
  · obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    simpa using (h k l m (by omega)).2.2.1

/-- Two moves on distinct pages. -/
lemma MixedOK.moves {n : ℕ} {U : Arr3} (h : MixedOK n U) (e f : Move) (s : ℕ × ℕ × ℕ)
    (he : e.pre s) (hf : f.pre s) (hfe : f.pre (e.app s))
    (hv : (f.app (e.app s)).1 + (f.app (e.app s)).2.1 + (f.app (e.app s)).2.2 ≤ n) :
    U.at (e.app s) + U.at (f.app s) ≤ U.at s + U.at (f.app (e.app s)) := by
  obtain ⟨k,l,m⟩ := s
  cases e <;> cases f <;> simp only [Move.app, Move.pre, Arr3.at] at he hf hfe hv ⊢
  -- Ec Ec
  · have := (h k l m (by omega)).1; linarith
  -- Ec Ed
  · have := (h k l m (by omega)).2.2.1; linarith
  -- Ec Pc
  · obtain ⟨l, rfl⟩ : ∃ l', l = l'+1 := ⟨l-1, by omega⟩
    have := (h k l m (by omega)).2.2.2.2.1; simp at this ⊢; linarith
  -- Ec Pd
  · obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    have := (h k l m (by omega)).2.2.2.1; simp at this ⊢; linarith
  -- Ed Ec
  · have := (h k l m (by omega)).2.2.1; linarith
  -- Ed Ed
  · have := (h k l m (by omega)).2.1; linarith
  -- Ed Pc
  · obtain ⟨l, rfl⟩ : ∃ l', l = l'+1 := ⟨l-1, by omega⟩
    have := (h k l m (by omega)).2.2.2.2.2.2.1; simp at this ⊢; linarith
  -- Ed Pd
  · obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    have := (h k l m (by omega)).2.2.2.2.2.1; simp at this ⊢; linarith
  -- Pc Ec
  · obtain ⟨l, rfl⟩ : ∃ l', l = l'+1 := ⟨l-1, by omega⟩
    have := (h k l m (by omega)).2.2.2.2.1; simp at this ⊢; linarith
  -- Pc Ed
  · obtain ⟨l, rfl⟩ : ∃ l', l = l'+1 := ⟨l-1, by omega⟩
    have := (h k l m (by omega)).2.2.2.2.2.2.1; simp at this ⊢; linarith
  -- Pc Pc
  · obtain ⟨l, rfl⟩ : ∃ l', l = l'+2 := ⟨l-2, by omega⟩
    have := (h k l m (by omega)).2.2.2.2.2.2.2.2.1
    simp only [show l+2-1 = l+1 by omega, show l+1-1 = l by omega] at this ⊢; linarith
  -- Pc Pd
  · obtain ⟨l, rfl⟩ : ∃ l', l = l'+1 := ⟨l-1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    have := (h k l m (by omega)).2.2.2.2.2.2.2.2.2; simp at this ⊢; linarith
  -- Pd Ec
  · obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    have := (h k l m (by omega)).2.2.2.1; simp at this ⊢; linarith
  -- Pd Ed
  · obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    have := (h k l m (by omega)).2.2.2.2.2.1; simp at this ⊢; linarith
  -- Pd Pc
  · obtain ⟨l, rfl⟩ : ∃ l', l = l'+1 := ⟨l-1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    have := (h k l m (by omega)).2.2.2.2.2.2.2.2.2; simp at this ⊢; linarith
  -- Pd Pd
  · obtain ⟨k, rfl⟩ : ∃ k', k = k'+2 := ⟨k-2, by omega⟩
    have := (h k l m (by omega)).2.2.2.2.2.2.2.1
    simp only [show k+2-1 = k+1 by omega, show k+1-1 = k by omega] at this ⊢; linarith

variable {n : ℕ}

/-- The field on actual page subsets induced by a count array. -/
def Arr3.field (U : Arr3) : Rank (PageElements n) := fun K => U.at (st K)

lemma drop_field {V : Arr3} (h : DropOK n V) (K : Finset (PageElements n)) (x : PageElements n)
    (hx : x ∉ K) : V.field (insert x K) ≤ V.field K := by
  obtain ⟨he, hp⟩ := st_insert K x hx
  have hv := st_valid (insert x K)
  rw [he] at hv
  unfold Arr3.field; rw [he]
  exact h.move _ _ hp hv

lemma pair_field {U : Arr3} (hS : SameOK n U) (hM : MixedOK n U) (K : Finset (PageElements n))
    (x y : PageElements n) (hxy : x ≠ y) (hx : x ∉ K) (hy : y ∉ K) :
    elemCMI U.field x y K ≤ if x.1 = y.1 then 1 else 0 := by
  by_cases hp : x.1 = y.1
  · rw [if_pos hp]
    -- same page: the pair is {c_i, d_i} on an empty page
    have key : ∀ i : Fin n, ((i,0) : PageElements n) ∉ K → ((i,1) : PageElements n) ∉ K →
        elemCMI U.field (i,0) (i,1) K ≤ 1 := by
      intro i hc hd
      have h1 := st_insert_c_free K i hc hd
      have h2 := st_insert_d_free K i hc hd
      have hc' : ((i,0) : PageElements n) ∉ insert (i,1) K := by simp [hc]
      have hd' : ((i,1) : PageElements n) ∈ insert (i,1) K := Finset.mem_insert_self _ _
      obtain ⟨h3, h3p⟩ := st_insert_c_partner (insert (i,1) K) i hc' hd'
      have hv := st_valid (insert (i,0) (insert (i,1) K))
      rw [h3, h2] at hv
      unfold elemCMI Arr3.field
      rw [h3, h1, h2]
      generalize st K = s at hv ⊢
      obtain ⟨k,l,m⟩ := s
      simp only [Move.app, Arr3.at, Nat.add_sub_cancel] at hv ⊢
      have := hS k l m (by omega)
      linarith
    rcases pe_cases x with hx'|hx' <;> rcases pe_cases y with hy'|hy'
    · exact absurd (Prod.ext hp (by rw [hx', hy'])) hxy
    · rw [hx', hy', ← hp]; rw [hx'] at hx; rw [hy', ← hp] at hy; exact key _ hx hy
    · rw [hx', hy', ← hp, elemCMI_comm]; rw [hx'] at hx; rw [hy', ← hp] at hy; exact key _ hy hx
    · exact absurd (Prod.ext hp (by rw [hx', hy'])) hxy
  · rw [if_neg hp]
    obtain ⟨hex, hpx⟩ := st_insert K x hx
    obtain ⟨hey, hpy⟩ := st_insert K y hy
    have hx2 : x ∉ insert y K := by simp [hx, hxy]
    obtain ⟨hexy, hpxy⟩ := st_insert (insert y K) x hx2
    rw [moveOf_insert_other K x y hp, hey] at hexy hpxy
    have hv := st_valid (insert x (insert y K))
    rw [hexy] at hv
    have := hM.moves (moveOf K y) (moveOf K x) (st K) hpy hpx hpxy hv
    unfold elemCMI Arr3.field
    rw [hex, hey, hexy]
    linarith

/-- The conditional fields induced by three count arrays over the occupancy top layer. -/
def countFields (q : ℝ) (ua ub mu : Arr3) : ConditionalFields (PageElements n) where
  Q := occupancyTop q
  Ua := ua.field
  Ub := ub.field
  mu := mu.field

theorem CountConditions.unit {q : ℝ} {ua ub mu : Arr3} (h : CountConditions n q ua ub mu) :
    UnitFieldConditions (countFields (n := n) q ua ub mu) q where
  top := rfl
  normalized := by
    simp [ConditionalFields.U0, countFields, Arr3.field, Arr3.at, h.norm]
  top_a := by simpa [countFields, Arr3.field, Arr3.at] using h.top_a
  top_b := by simpa [countFields, Arr3.field, Arr3.at] using h.top_b
  mu_nonneg K := h.mu_nonneg _ _ _ (st_valid K)
  ua_drop K x hx := drop_field h.drop_a K x hx
  ub_drop K x hx := drop_field h.drop_b K x hx
  uamu_drop K x hx := drop_field (V := fun k l m => ua k l m + mu k l m) h.drop_amu K x hx
  ubmu_drop K x hx := drop_field (V := fun k l m => ub k l m + mu k l m) h.drop_bmu K x hx
  ua_pair K x y hxy hx hy := pair_field h.same_a h.mixed_a K x y hxy hx hy
  ub_pair K x y hxy hx hy := pair_field h.same_b h.mixed_b K x y hxy hx hy
  u0_pair K x y hxy hx hy :=
    pair_field (U := fun k l m => ua k l m + ub k l m + mu k l m) h.same_0 h.mixed_0 K x y hxy hx hy

theorem CountConditions.isPolymatroid {q : ℝ} {ua ub mu : Arr3}
    (h : CountConditions n q ua ub mu) : IsPolymatroid (countFields (n := n) q ua ub mu).toRank :=
  UnitFieldConditions.isPolymatroid _ q h.unit

#print axioms CountConditions.isPolymatroid

end BookConjecture
