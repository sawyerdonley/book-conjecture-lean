import BookConjecture.Occupancy

/-! Page-count states `(k,l,m)` of subsets of page elements and the four page moves
`E_c, E_d, P_c, P_d` of manuscript Section 4. (Claude, continuing the Codex checkpoint.) -/

namespace BookConjecture

variable {n : ℕ}

section States
variable (K : Finset (PageElements n))

def cOnly : Finset (Fin n) := Finset.univ.filter (fun i => (i,0) ∈ K ∧ (i,1) ∉ K)
def dOnly : Finset (Fin n) := Finset.univ.filter (fun i => (i,0) ∉ K ∧ (i,1) ∈ K)
def bothP : Finset (Fin n) := Finset.univ.filter (fun i => (i,0) ∈ K ∧ (i,1) ∈ K)

/-- The count state `(k,l,m)`: pages with only `c`, only `d`, and both. -/
def st : ℕ × ℕ × ℕ := ((cOnly K).card, (dOnly K).card, (bothP K).card)

end States

lemma pe_cases (x : PageElements n) : x = (x.1,0) ∨ x = (x.1,1) := by
  rcases finTwo_cases x.2 with h|h
  · exact Or.inl (Prod.ext rfl h)
  · exact Or.inr (Prod.ext rfl h)

@[simp] lemma fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide
@[simp] lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

/-- The four moves. `Ec,Ed` use an empty page; `Pc` adds `c` to a `d`-only page and
`Pd` adds `d` to a `c`-only page. -/
inductive Move | Ec | Ed | Pc | Pd
deriving DecidableEq

def Move.pre : Move → ℕ × ℕ × ℕ → Prop
  | .Ec, _ => True
  | .Ed, _ => True
  | .Pc, s => 1 ≤ s.2.1
  | .Pd, s => 1 ≤ s.1

def Move.app : Move → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | .Ec, s => (s.1+1, s.2.1, s.2.2)
  | .Ed, s => (s.1, s.2.1+1, s.2.2)
  | .Pc, s => (s.1, s.2.1-1, s.2.2+1)
  | .Pd, s => (s.1-1, s.2.1, s.2.2+1)

/-- Which move adding `x` to `K` performs. -/
def moveOf (K : Finset (PageElements n)) (x : PageElements n) : Move :=
  if x.2 = 0 then (if (x.1,1) ∈ K then .Pc else .Ec) else (if (x.1,0) ∈ K then .Pd else .Ed)

section Transitions
variable (K : Finset (PageElements n)) (i : Fin n)

lemma st_insert_c_free (hc : (i,0) ∉ K) (hd : (i,1) ∉ K) :
    st (insert (i,0) K) = Move.app .Ec (st K) := by
  have h1 : cOnly (insert (i,0) K) = insert i (cOnly K) := by
    ext j; by_cases hj : j = i
    · subst hj; simp [cOnly, hc, hd]
    · simp [cOnly, hj]
  have hi : i ∉ cOnly K := by simp [cOnly, hc]
  have h2 : dOnly (insert (i,0) K) = dOnly K := by
    ext j; by_cases hj : j = i
    · subst hj; simp [dOnly, hc, hd]
    · simp [dOnly, hj]
  have h3 : bothP (insert (i,0) K) = bothP K := by
    ext j; by_cases hj : j = i
    · subst hj; simp [bothP, hc, hd]
    · simp [bothP, hj]
  simp [st, Move.app, h1, h2, h3, Finset.card_insert_of_not_mem hi]

lemma st_insert_d_free (hc : (i,0) ∉ K) (hd : (i,1) ∉ K) :
    st (insert (i,1) K) = Move.app .Ed (st K) := by
  have h1 : dOnly (insert (i,1) K) = insert i (dOnly K) := by
    ext j; by_cases hj : j = i
    · subst hj; simp [dOnly, hc, hd]
    · simp [dOnly, hj]
  have hi : i ∉ dOnly K := by simp [dOnly, hd]
  have h2 : cOnly (insert (i,1) K) = cOnly K := by
    ext j; by_cases hj : j = i
    · subst hj; simp [cOnly, hc, hd]
    · simp [cOnly, hj]
  have h3 : bothP (insert (i,1) K) = bothP K := by
    ext j; by_cases hj : j = i
    · subst hj; simp [bothP, hc, hd]
    · simp [bothP, hj]
  simp [st, Move.app, h1, h2, h3, Finset.card_insert_of_not_mem hi]

lemma st_insert_c_partner (hc : (i,0) ∉ K) (hd : (i,1) ∈ K) :
    st (insert (i,0) K) = Move.app .Pc (st K) ∧ Move.pre .Pc (st K) := by
  have h1 : dOnly K = insert i (dOnly (insert (i,0) K)) := by
    ext j; by_cases hj : j = i
    · subst hj; simp [dOnly, hc, hd]
    · simp [dOnly, hj]
  have hi : i ∉ dOnly (insert (i,0) K) := by simp [dOnly]
  have h2 : cOnly (insert (i,0) K) = cOnly K := by
    ext j; by_cases hj : j = i
    · subst hj; simp [cOnly, hc, hd]
    · simp [cOnly, hj]
  have h3 : bothP (insert (i,0) K) = insert i (bothP K) := by
    ext j; by_cases hj : j = i
    · subst hj; simp [bothP, hc, hd]
    · simp [bothP, hj]
  have hi' : i ∉ bothP K := by simp [bothP, hc]
  have hcard : (dOnly K).card = (dOnly (insert (i,0) K)).card + 1 := by
    rw [h1, Finset.card_insert_of_not_mem hi]
  refine ⟨?_, ?_⟩
  · simp only [st, Move.app, h2, h3, Finset.card_insert_of_not_mem hi', hcard]
    simp
  · simp [Move.pre, st, hcard]

lemma st_insert_d_partner (hc : (i,0) ∈ K) (hd : (i,1) ∉ K) :
    st (insert (i,1) K) = Move.app .Pd (st K) ∧ Move.pre .Pd (st K) := by
  have h1 : cOnly K = insert i (cOnly (insert (i,1) K)) := by
    ext j; by_cases hj : j = i
    · subst hj; simp [cOnly, hc, hd]
    · simp [cOnly, hj]
  have hi : i ∉ cOnly (insert (i,1) K) := by simp [cOnly]
  have h2 : dOnly (insert (i,1) K) = dOnly K := by
    ext j; by_cases hj : j = i
    · subst hj; simp [dOnly, hc, hd]
    · simp [dOnly, hj]
  have h3 : bothP (insert (i,1) K) = insert i (bothP K) := by
    ext j; by_cases hj : j = i
    · subst hj; simp [bothP, hc, hd]
    · simp [bothP, hj]
  have hi' : i ∉ bothP K := by simp [bothP, hd]
  have hcard : (cOnly K).card = (cOnly (insert (i,1) K)).card + 1 := by
    rw [h1, Finset.card_insert_of_not_mem hi]
  refine ⟨?_, ?_⟩
  · simp only [st, Move.app, h2, h3, Finset.card_insert_of_not_mem hi', hcard]
    simp
  · simp [Move.pre, st, hcard]

end Transitions

/-- Every insertion of a new page element is one of the four moves. -/
lemma st_insert (K : Finset (PageElements n)) (x : PageElements n) (hx : x ∉ K) :
    st (insert x K) = Move.app (moveOf K x) (st K) ∧ Move.pre (moveOf K x) (st K) := by
  rcases pe_cases x with h|h <;> rw [h] at hx ⊢
  · by_cases hd : (x.1,1) ∈ K
    · simpa [moveOf, hd] using st_insert_c_partner K x.1 hx hd
    · simpa [moveOf, hd, Move.pre] using st_insert_c_free K x.1 hx hd
  · by_cases hc : (x.1,0) ∈ K
    · simpa [moveOf, hc] using st_insert_d_partner K x.1 hc hx
    · simpa [moveOf, hc, Move.pre] using st_insert_d_free K x.1 hc hx

/-- Adding an element of another page does not change the type of a move. -/
lemma moveOf_insert_other (K : Finset (PageElements n)) (x y : PageElements n)
    (hp : x.1 ≠ y.1) : moveOf (insert y K) x = moveOf K x := by
  have h0 : ((x.1,0) : PageElements n) ≠ y := fun e => hp (by rw [← e])
  have h1 : ((x.1,1) : PageElements n) ≠ y := fun e => hp (by rw [← e])
  simp [moveOf, Finset.mem_insert, h0, h1]

/-- The three classes are disjoint, so the total count is the occupancy. -/
lemma image_fst_eq (K : Finset (PageElements n)) :
    K.image Prod.fst = cOnly K ∪ dOnly K ∪ bothP K := by
  ext i
  simp only [Finset.mem_image, Finset.mem_union, cOnly, dOnly, bothP, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases pe_cases x with h|h <;> rw [h] at hx
    · by_cases hd : (x.1,1) ∈ K <;> simp [hx, hd]
    · by_cases hc : (x.1,0) ∈ K <;> simp [hx, hc]
  · rintro ((⟨h,_⟩|⟨_,h⟩)|⟨h,_⟩)
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩

lemma occ_eq (K : Finset (PageElements n)) :
    (K.image Prod.fst).card = (st K).1 + (st K).2.1 + (st K).2.2 := by
  rw [image_fst_eq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · rfl
  · rw [Finset.disjoint_left]; intro i h1 h2
    simp [cOnly, dOnly] at h1 h2; exact h2.1 h1.1
  · rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_union, cOnly, dOnly, bothP, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with h1|h1
    · exact h1.2 h2.2
    · exact h1.1 h2.1

lemma st_valid (K : Finset (PageElements n)) : (st K).1 + (st K).2.1 + (st K).2.2 ≤ n := by
  rw [← occ_eq]
  simpa using Finset.card_le_univ (K.image Prod.fst)

@[simp] lemma st_empty : st (∅ : Finset (PageElements n)) = (0,0,0) := by
  simp [st, cOnly, dOnly, bothP]

@[simp] lemma st_univ : st (Finset.univ : Finset (PageElements n)) = (0,0,n) := by
  simp [st, cOnly, dOnly, bothP]

end BookConjecture
