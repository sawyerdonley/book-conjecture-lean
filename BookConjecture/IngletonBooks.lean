import BookConjecture.IngletonCone
import BookConjecture.Original

/-! # Books on the Ingleton region

Every polymatroid on `abcd` with all six Ingleton expressions nonnegative is a nonnegative
combination of the 35 rays (`Cone.cone_theorem`), and each ray has a symmetric `n`-page book
over `ab`. Hence `IngletonRegionBooks` holds, and Conjecture 9 reduces to Csirmaz's published
necessity theorem alone. -/

namespace BookConjecture
open Cone Finset

variable {n : ℕ}

/-! ### Masks -/

def maskSet (m : ℕ) : Finset Base := univ.filter (fun x : Base => m.testBit x.val)

def maskOf (X : Finset Base) : ℕ :=
  (if a ∈ X then 1 else 0) + (if b ∈ X then 2 else 0) + (if c ∈ X then 4 else 0) +
    (if d ∈ X then 8 else 0)

lemma maskSet_maskOf : ∀ X : Finset Base, maskSet (maskOf X) = X := by decide
lemma maskOf_maskSet : ∀ m < 16, maskOf (maskSet m) = m := by decide
lemma maskSet_zero : maskSet 0 = ∅ := by decide
lemma maskOf_eq_zero (X : Finset Base) (h : maskOf X = 0) : X = ∅ := by
  rw [← maskSet_maskOf X, h, maskSet_zero]
lemma maskOf_lt (X : Finset Base) : maskOf X < 16 := by unfold maskOf; split_ifs <;> norm_num
lemma maskOf_union : ∀ X Y : Finset Base, maskOf (X ∪ Y) = maskOf X ||| maskOf Y := by decide
lemma maskOf_inter : ∀ X Y : Finset Base, maskOf (X ∩ Y) = maskOf X &&& maskOf Y := by decide

lemma maskSet_or (p q : ℕ) : maskSet (p ||| q) = maskSet p ∪ maskSet q := by
  ext x; simp [maskSet, Nat.testBit_or]

lemma sa : ({a} : Finset Base) = maskSet 1 := by decide
lemma sb : ({b} : Finset Base) = maskSet 2 := by decide
lemma sc : ({c} : Finset Base) = maskSet 4 := by decide
lemma sd : ({d} : Finset Base) = maskSet 8 := by decide
lemma s0 : (∅ : Finset Base) = maskSet 0 := by decide

/-! ### From rank functions to cone vectors -/

def vecOf (g : Rank Base) : V := fun i => g (maskSet (i+1))

def ext (x : V) (m : ℕ) : ℝ := if m = 0 then 0 else x (m - 1)

def specVal : List (ℕ × ℤ) → V → ℝ
  | [], _ => 0
  | p :: L, x => p.2 * ext x p.1 + specVal L x

def specCoef : List (ℕ × ℤ) → ℕ → ℤ
  | [], _ => 0
  | p :: L, i => (if p.1 = i + 1 then p.2 else 0) + specCoef L i

lemma ext_eq_sum (m : ℕ) (hm : m < 16) (x : V) :
    ext x m = ∑ i ∈ range 15, (if m = i + 1 then (1:ℝ) else 0) * x i := by
  unfold ext
  split_ifs with h0
  · subst h0; simp
  · rw [Finset.sum_eq_single (m - 1)]
    · rw [if_pos (by omega)]; ring
    · intro i _ hi; rw [if_neg (by omega)]; ring
    · intro h; exact absurd (mem_range.mpr (by omega)) h

lemma specVal_eq (L : List (ℕ × ℤ)) (hL : ∀ p ∈ L, p.1 < 16) (x : V) :
    specVal L x = ∑ i ∈ range 15, (specCoef L i : ℝ) * x i := by
  induction L with
  | nil => simp [specVal, specCoef]
  | cons p L ih =>
    simp only [specVal, specCoef]
    rw [ih (fun q hq => hL q (by simp [hq])), ext_eq_sum p.1 (hL p (by simp)) x, mul_finsetSum,
      ← sum_add_distrib]
    apply sum_congr rfl; intro i _; split_ifs <;> push_cast <;> ring

lemma form_spec (k : ℕ) (L : List (ℕ × ℤ))
    (h : ((List.range 15).all (fun i => decide (A k i = specCoef L i)) &&
      L.all (fun p => decide (p.1 < 16))) = true) (x : V) : form k x = specVal L x := by
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  rw [specVal_eq L h.2, form]; apply sum_congr rfl; intro i hi; rw [h.1 i (mem_range.mp hi)]

lemma ext_vecOf (g : Rank Base) (h0 : g ∅ = 0) (m : ℕ) : ext (vecOf g) m = g (maskSet m) := by
  unfold ext vecOf; split_ifs with hm
  · subst hm; rw [maskSet_zero, h0]
  · rw [Nat.sub_add_cancel (by omega)]

set_option maxHeartbeats 4000000 in
theorem IR_vecOf (g : Rank Base) (hg : IsPolymatroid g) (hI : AllIngletonNonneg g) :
    IR (vecOf g) := by
  obtain ⟨hI1, hI2, hI3, hI4, hI5, hI6⟩ := hI
  intro k hk
  rcases lt34_cases k hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [form_spec 0 [(14, -1), (15, 1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.monotone (show maskSet 14 ⊆ maskSet 15 by decide); linarith
  · rw [form_spec 1 [(13, -1), (15, 1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.monotone (show maskSet 13 ⊆ maskSet 15 by decide); linarith
  · rw [form_spec 2 [(11, -1), (15, 1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.monotone (show maskSet 11 ⊆ maskSet 15 by decide); linarith
  · rw [form_spec 3 [(7, -1), (15, 1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.monotone (show maskSet 7 ⊆ maskSet 15 by decide); linarith
  · rw [form_spec 4 [(1, 1), (2, 1), (3, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 1) (maskSet 2)
    rw [show maskSet 1 ∪ maskSet 2 = maskSet 3 by decide, show maskSet 1 ∩ maskSet 2 = maskSet 0 by decide] at this
    rw [maskSet_zero, hg.normalized] at this; linarith
  · rw [form_spec 5 [(4, -1), (5, 1), (6, 1), (7, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 5) (maskSet 6)
    rw [show maskSet 5 ∪ maskSet 6 = maskSet 7 by decide, show maskSet 5 ∩ maskSet 6 = maskSet 4 by decide] at this
    linarith
  · rw [form_spec 6 [(8, -1), (9, 1), (10, 1), (11, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 9) (maskSet 10)
    rw [show maskSet 9 ∪ maskSet 10 = maskSet 11 by decide, show maskSet 9 ∩ maskSet 10 = maskSet 8 by decide] at this
    linarith
  · rw [form_spec 7 [(12, -1), (13, 1), (14, 1), (15, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 13) (maskSet 14)
    rw [show maskSet 13 ∪ maskSet 14 = maskSet 15 by decide, show maskSet 13 ∩ maskSet 14 = maskSet 12 by decide] at this
    linarith
  · rw [form_spec 8 [(1, 1), (4, 1), (5, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 1) (maskSet 4)
    rw [show maskSet 1 ∪ maskSet 4 = maskSet 5 by decide, show maskSet 1 ∩ maskSet 4 = maskSet 0 by decide] at this
    rw [maskSet_zero, hg.normalized] at this; linarith
  · rw [form_spec 9 [(2, -1), (3, 1), (6, 1), (7, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 3) (maskSet 6)
    rw [show maskSet 3 ∪ maskSet 6 = maskSet 7 by decide, show maskSet 3 ∩ maskSet 6 = maskSet 2 by decide] at this
    linarith
  · rw [form_spec 10 [(8, -1), (9, 1), (12, 1), (13, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 9) (maskSet 12)
    rw [show maskSet 9 ∪ maskSet 12 = maskSet 13 by decide, show maskSet 9 ∩ maskSet 12 = maskSet 8 by decide] at this
    linarith
  · rw [form_spec 11 [(10, -1), (11, 1), (14, 1), (15, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 11) (maskSet 14)
    rw [show maskSet 11 ∪ maskSet 14 = maskSet 15 by decide, show maskSet 11 ∩ maskSet 14 = maskSet 10 by decide] at this
    linarith
  · rw [form_spec 12 [(1, 1), (8, 1), (9, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 1) (maskSet 8)
    rw [show maskSet 1 ∪ maskSet 8 = maskSet 9 by decide, show maskSet 1 ∩ maskSet 8 = maskSet 0 by decide] at this
    rw [maskSet_zero, hg.normalized] at this; linarith
  · rw [form_spec 13 [(2, -1), (3, 1), (10, 1), (11, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 3) (maskSet 10)
    rw [show maskSet 3 ∪ maskSet 10 = maskSet 11 by decide, show maskSet 3 ∩ maskSet 10 = maskSet 2 by decide] at this
    linarith
  · rw [form_spec 14 [(4, -1), (5, 1), (12, 1), (13, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 5) (maskSet 12)
    rw [show maskSet 5 ∪ maskSet 12 = maskSet 13 by decide, show maskSet 5 ∩ maskSet 12 = maskSet 4 by decide] at this
    linarith
  · rw [form_spec 15 [(6, -1), (7, 1), (14, 1), (15, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 7) (maskSet 14)
    rw [show maskSet 7 ∪ maskSet 14 = maskSet 15 by decide, show maskSet 7 ∩ maskSet 14 = maskSet 6 by decide] at this
    linarith
  · rw [form_spec 16 [(2, 1), (4, 1), (6, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 2) (maskSet 4)
    rw [show maskSet 2 ∪ maskSet 4 = maskSet 6 by decide, show maskSet 2 ∩ maskSet 4 = maskSet 0 by decide] at this
    rw [maskSet_zero, hg.normalized] at this; linarith
  · rw [form_spec 17 [(1, -1), (3, 1), (5, 1), (7, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 3) (maskSet 5)
    rw [show maskSet 3 ∪ maskSet 5 = maskSet 7 by decide, show maskSet 3 ∩ maskSet 5 = maskSet 1 by decide] at this
    linarith
  · rw [form_spec 18 [(8, -1), (10, 1), (12, 1), (14, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 10) (maskSet 12)
    rw [show maskSet 10 ∪ maskSet 12 = maskSet 14 by decide, show maskSet 10 ∩ maskSet 12 = maskSet 8 by decide] at this
    linarith
  · rw [form_spec 19 [(9, -1), (11, 1), (13, 1), (15, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 11) (maskSet 13)
    rw [show maskSet 11 ∪ maskSet 13 = maskSet 15 by decide, show maskSet 11 ∩ maskSet 13 = maskSet 9 by decide] at this
    linarith
  · rw [form_spec 20 [(2, 1), (8, 1), (10, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 2) (maskSet 8)
    rw [show maskSet 2 ∪ maskSet 8 = maskSet 10 by decide, show maskSet 2 ∩ maskSet 8 = maskSet 0 by decide] at this
    rw [maskSet_zero, hg.normalized] at this; linarith
  · rw [form_spec 21 [(1, -1), (3, 1), (9, 1), (11, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 3) (maskSet 9)
    rw [show maskSet 3 ∪ maskSet 9 = maskSet 11 by decide, show maskSet 3 ∩ maskSet 9 = maskSet 1 by decide] at this
    linarith
  · rw [form_spec 22 [(4, -1), (6, 1), (12, 1), (14, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 6) (maskSet 12)
    rw [show maskSet 6 ∪ maskSet 12 = maskSet 14 by decide, show maskSet 6 ∩ maskSet 12 = maskSet 4 by decide] at this
    linarith
  · rw [form_spec 23 [(5, -1), (7, 1), (13, 1), (15, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 7) (maskSet 13)
    rw [show maskSet 7 ∪ maskSet 13 = maskSet 15 by decide, show maskSet 7 ∩ maskSet 13 = maskSet 5 by decide] at this
    linarith
  · rw [form_spec 24 [(4, 1), (8, 1), (12, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 4) (maskSet 8)
    rw [show maskSet 4 ∪ maskSet 8 = maskSet 12 by decide, show maskSet 4 ∩ maskSet 8 = maskSet 0 by decide] at this
    rw [maskSet_zero, hg.normalized] at this; linarith
  · rw [form_spec 25 [(1, -1), (5, 1), (9, 1), (13, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 5) (maskSet 9)
    rw [show maskSet 5 ∪ maskSet 9 = maskSet 13 by decide, show maskSet 5 ∩ maskSet 9 = maskSet 1 by decide] at this
    linarith
  · rw [form_spec 26 [(2, -1), (6, 1), (10, 1), (14, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 6) (maskSet 10)
    rw [show maskSet 6 ∪ maskSet 10 = maskSet 14 by decide, show maskSet 6 ∩ maskSet 10 = maskSet 2 by decide] at this
    linarith
  · rw [form_spec 27 [(3, -1), (7, 1), (11, 1), (15, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hg.submodular (maskSet 7) (maskSet 11)
    rw [show maskSet 7 ∪ maskSet 11 = maskSet 15 by decide, show maskSet 7 ∩ maskSet 11 = maskSet 3 by decide] at this
    linarith
  · rw [form_spec 28 [(1, -1), (2, -1), (3, 1), (5, 1), (6, 1), (7, -1), (9, 1), (10, 1), (11, -1), (12, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hI1
    simp only [ingleton, I, cmi, sa, sb, sc, sd, s0, ← maskSet_or, Nat.reduceOr] at this
    try norm_num at this
    rw [maskSet_zero, hg.normalized] at this; linarith
  · rw [form_spec 29 [(1, -1), (3, 1), (4, -1), (5, 1), (6, 1), (7, -1), (9, 1), (10, -1), (12, 1), (13, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hI2
    simp only [ingleton, I, cmi, sa, sb, sc, sd, s0, ← maskSet_or, Nat.reduceOr] at this
    try norm_num at this
    rw [maskSet_zero, hg.normalized] at this; linarith
  · rw [form_spec 30 [(1, -1), (3, 1), (5, 1), (6, -1), (8, -1), (9, 1), (10, 1), (11, -1), (12, 1), (13, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hI3
    simp only [ingleton, I, cmi, sa, sb, sc, sd, s0, ← maskSet_or, Nat.reduceOr] at this
    try norm_num at this
    rw [maskSet_zero, hg.normalized] at this; linarith
  · rw [form_spec 31 [(2, -1), (3, 1), (4, -1), (5, 1), (6, 1), (7, -1), (9, -1), (10, 1), (12, 1), (14, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hI4
    simp only [ingleton, I, cmi, sa, sb, sc, sd, s0, ← maskSet_or, Nat.reduceOr] at this
    try norm_num at this
    rw [maskSet_zero, hg.normalized] at this; linarith
  · rw [form_spec 32 [(2, -1), (3, 1), (5, -1), (6, 1), (8, -1), (9, 1), (10, 1), (11, -1), (12, 1), (14, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hI5
    simp only [ingleton, I, cmi, sa, sb, sc, sd, s0, ← maskSet_or, Nat.reduceOr] at this
    try norm_num at this
    rw [maskSet_zero, hg.normalized] at this; linarith
  · rw [form_spec 33 [(3, -1), (4, -1), (5, 1), (6, 1), (8, -1), (9, 1), (10, 1), (12, 1), (13, -1), (14, -1)] (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast
    have := hI6
    simp only [ingleton, I, cmi, sa, sb, sc, sd, s0, ← maskSet_or, Nat.reduceOr] at this
    try norm_num at this
    rw [maskSet_zero, hg.normalized] at this; linarith

/-! ### The 35 rays as rank functions -/

def rayZ (j m : ℕ) : ℤ := if m = 0 then 0 else R j (m - 1)

def rayRank (j : ℕ) : Rank Base := fun X => (rayZ j (maskOf X) : ℝ)

lemma rayRank_isPolymatroid (j : ℕ)
    (hm : ∀ p < 16, ∀ q < 16, p &&& q = p → rayZ j p ≤ rayZ j q)
    (hs : ∀ p < 16, ∀ q < 16, rayZ j (p ||| q) + rayZ j (p &&& q) ≤ rayZ j p + rayZ j q) :
    IsPolymatroid (rayRank j) where
  normalized := by simp [rayRank, rayZ, maskOf]
  monotone := by
    intro X Y hXY
    have h1 : maskOf X &&& maskOf Y = maskOf X := by
      rw [← maskOf_inter, Finset.inter_eq_left.mpr hXY]
    simp only [rayRank]; exact_mod_cast hm _ (maskOf_lt X) _ (maskOf_lt Y) h1
  submodular X Y := by
    have := hs _ (maskOf_lt X) _ (maskOf_lt Y)
    simp only [rayRank, maskOf_union, maskOf_inter]; exact_mod_cast this

lemma rayRank_saturated (j : ℕ) (h : rayZ j 3 = rayZ j 15) :
    rayRank j baseSpine = rayRank j univ := by
  simp only [rayRank, show maskOf baseSpine = 3 by decide, show maskOf univ = 15 by decide, h]

lemma rayRank_rhoR (j : ℕ) (P : Finset Base) (r : ℕ)
    (h : ∀ X : Finset Base, rayZ j (maskOf X) = ((min r (X ∩ P).card : ℕ) : ℤ)) :
    ∀ X, rayRank j X = rhoR P r X := by
  intro X; simp only [rayRank, rhoR, h X]; push_cast; rfl

def castA (f : ℕ → ℕ → ℕ → ℤ) : Arr3 := fun k l m => (f k l m : ℝ)

def tableValueZ (q : ℤ) (ua ub mu : ℕ → ℕ → ℕ → ℤ) (X : Finset Base) : ℤ :=
  let s := baseState X
  let Q := q + ((s.1 + s.2.1 + s.2.2 : ℕ) : ℤ)
  if a ∈ X then (if b ∈ X then Q else Q - ua s.1 s.2.1 s.2.2)
  else if b ∈ X then Q - ub s.1 s.2.1 s.2.2
  else Q - (ua s.1 s.2.1 s.2.2 + ub s.1 s.2.1 s.2.2 + mu s.1 s.2.1 s.2.2)

lemma rayRank_table (j : ℕ) (q : ℤ) (ua ub mu : ℕ → ℕ → ℕ → ℤ)
    (h : ∀ X : Finset Base, rayZ j (maskOf X) = tableValueZ q ua ub mu X) :
    ∀ X, rayRank j X = tableValue (q : ℝ) (castA ua) (castA ub) (castA mu) X := by
  intro X
  simp only [rayRank, h X, tableValueZ, tableValue, Arr3.at, castA]
  split_ifs <;> push_cast <;> ring

/-! Count arrays for the three rays without a saturated spine or a uniform form. -/

def zeroZ (_ _ _ : ℕ) : ℤ := 0
def m0Z (_ _ m : ℕ) : ℤ := if m = 0 then 1 else 0
def lineUZ (_ l m : ℕ) : ℤ := if l + m = 0 then 1 else 0
def lineMZ (_ l m : ℕ) : ℤ := if 0 < l ∧ m = 0 then 1 else 0
def lineU2Z (k _ m : ℕ) : ℤ := if k + m = 0 then 1 else 0
def lineM2Z (k _ m : ℕ) : ℤ := if 0 < k ∧ m = 0 then 1 else 0

set_option hygiene false in
macro "zfield" : tactic => `(tactic| (
  simp only [DropOK, SameOK, MixedOK, castA]
  intro k l m _
  (try refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  (try refine ⟨?_, ?_, ?_, ?_⟩)
  all_goals (try norm_cast)
  all_goals (rcases k with _|k <;> rcases l with _|l <;> rcases m with _|m <;>
    simp [zeroZ, m0Z, lineUZ, lineMZ, lineU2Z, lineM2Z] <;> omega)))

set_option maxHeartbeats 4000000 in
lemma cond_0 (n : ℕ) : CountConditions n ((2:ℤ):ℝ) (castA lineUZ) (castA lineUZ) (castA lineMZ) where
  norm := by simp only [castA, zeroZ, m0Z, lineUZ, lineMZ, lineU2Z, lineM2Z]; norm_num
  top_a := by simp only [castA, zeroZ, m0Z, lineUZ, lineMZ, lineU2Z, lineM2Z]; (try split_ifs) <;> norm_num
  top_b := by simp only [castA, zeroZ, m0Z, lineUZ, lineMZ, lineU2Z, lineM2Z]; (try split_ifs) <;> norm_num
  mu_nonneg := by intro k l m _; simp only [castA, zeroZ, m0Z, lineUZ, lineMZ, lineU2Z, lineM2Z]; (try split_ifs) <;> norm_num
  drop_a := by zfield
  drop_b := by zfield
  drop_amu := by zfield
  drop_bmu := by zfield
  same_a := by zfield
  same_b := by zfield
  same_0 := by zfield
  mixed_a := by zfield
  mixed_b := by zfield
  mixed_0 := by zfield

set_option maxHeartbeats 4000000 in
lemma cond_2 (n : ℕ) : CountConditions n ((2:ℤ):ℝ) (castA lineU2Z) (castA lineU2Z) (castA lineM2Z) where
  norm := by simp only [castA, zeroZ, m0Z, lineUZ, lineMZ, lineU2Z, lineM2Z]; norm_num
  top_a := by simp only [castA, zeroZ, m0Z, lineUZ, lineMZ, lineU2Z, lineM2Z]; (try split_ifs) <;> norm_num
  top_b := by simp only [castA, zeroZ, m0Z, lineUZ, lineMZ, lineU2Z, lineM2Z]; (try split_ifs) <;> norm_num
  mu_nonneg := by intro k l m _; simp only [castA, zeroZ, m0Z, lineUZ, lineMZ, lineU2Z, lineM2Z]; (try split_ifs) <;> norm_num
  drop_a := by zfield
  drop_b := by zfield
  drop_amu := by zfield
  drop_bmu := by zfield
  same_a := by zfield
  same_b := by zfield
  same_0 := by zfield
  mixed_a := by zfield
  mixed_b := by zfield
  mixed_0 := by zfield

set_option maxHeartbeats 4000000 in
lemma cond_1 (n : ℕ) : CountConditions n ((1:ℤ):ℝ) (castA zeroZ) (castA zeroZ) (castA m0Z) where
  norm := by simp only [castA, zeroZ, m0Z, lineUZ, lineMZ, lineU2Z, lineM2Z]; norm_num
  top_a := by simp only [castA, zeroZ, m0Z, lineUZ, lineMZ, lineU2Z, lineM2Z]; (try split_ifs) <;> norm_num
  top_b := by simp only [castA, zeroZ, m0Z, lineUZ, lineMZ, lineU2Z, lineM2Z]; (try split_ifs) <;> norm_num
  mu_nonneg := by intro k l m _; simp only [castA, zeroZ, m0Z, lineUZ, lineMZ, lineU2Z, lineM2Z]; (try split_ifs) <;> norm_num
  drop_a := by zfield
  drop_b := by zfield
  drop_amu := by zfield
  drop_bmu := by zfield
  same_a := by zfield
  same_b := by zfield
  same_0 := by zfield
  mixed_a := by zfield
  mixed_b := by zfield
  mixed_0 := by zfield

lemma lt35_cases (j : ℕ) (hj : j < 35) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 := by omega

lemma ray_book_0 : HasSymmetricBook n (rayRank 0) :=
  hasSymmetricBook_of_counts (q := ((2:ℤ):ℝ)) (cond_0 n) _
    (rayRank_table 0 2 lineUZ lineUZ lineMZ (by decide))

lemma ray_book_1 : HasSymmetricBook n (rayRank 1) :=
  hasSymmetricBook_of_counts (q := ((1:ℤ):ℝ)) (cond_1 n) _
    (rayRank_table 1 1 zeroZ zeroZ m0Z (by decide))

lemma ray_book_2 : HasSymmetricBook n (rayRank 2) :=
  hasSymmetricBook_of_counts (q := ((2:ℤ):ℝ)) (cond_2 n) _
    (rayRank_table 2 2 lineU2Z lineU2Z lineM2Z (by decide))

lemma ray_book_3 : HasSymmetricBook n (rayRank 3) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 3 (by decide) (by decide))
    (rayRank_saturated 3 (by decide))

lemma ray_book_4 : HasSymmetricBook n (rayRank 4) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 4 (by decide) (by decide))
    (rayRank_saturated 4 (by decide))

lemma ray_book_5 : HasSymmetricBook n (rayRank 5) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 5 (by decide) (by decide))
    (rayRank_saturated 5 (by decide))

lemma ray_book_6 : HasSymmetricBook n (rayRank 6) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 6 (by decide) (by decide))
    (rayRank_saturated 6 (by decide))

lemma ray_book_7 : HasSymmetricBook n (rayRank 7) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 7 (by decide) (by decide))
    (rayRank_saturated 7 (by decide))

lemma ray_book_8 : HasSymmetricBook n (rayRank 8) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 8 (by decide) (by decide))
    (rayRank_saturated 8 (by decide))

lemma ray_book_9 : HasSymmetricBook n (rayRank 9) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 9 (by decide) (by decide))
    (rayRank_saturated 9 (by decide))

lemma ray_book_10 : HasSymmetricBook n (rayRank 10) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 10 (by decide) (by decide))
    (rayRank_saturated 10 (by decide))

lemma ray_book_11 : HasSymmetricBook n (rayRank 11) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 11 (by decide) (by decide))
    (rayRank_saturated 11 (by decide))

lemma ray_book_12 : HasSymmetricBook n (rayRank 12) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 12 (by decide) (by decide))
    (rayRank_saturated 12 (by decide))

lemma ray_book_13 : HasSymmetricBook n (rayRank 13) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 13 (by decide) (by decide))
    (rayRank_saturated 13 (by decide))

lemma ray_book_14 : HasSymmetricBook n (rayRank 14) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 14 (by decide) (by decide))
    (rayRank_saturated 14 (by decide))

lemma ray_book_15 : HasSymmetricBook n (rayRank 15) :=
  hsb_congr (rayRank_rhoR 15 {b,c,d} 2 (by decide)) (book_rho_bcd2 n)

lemma ray_book_16 : HasSymmetricBook n (rayRank 16) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 16 (by decide) (by decide))
    (rayRank_saturated 16 (by decide))

lemma ray_book_17 : HasSymmetricBook n (rayRank 17) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 17 (by decide) (by decide))
    (rayRank_saturated 17 (by decide))

lemma ray_book_18 : HasSymmetricBook n (rayRank 18) :=
  hsb_congr (rayRank_rhoR 18 {a,c,d} 2 (by decide)) (book_rho_acd2 n)

lemma ray_book_19 : HasSymmetricBook n (rayRank 19) :=
  hsb_congr (rayRank_rhoR 19 {c,d} 1 (by decide)) (book_rho_cd1 n)

lemma ray_book_20 : HasSymmetricBook n (rayRank 20) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 20 (by decide) (by decide))
    (rayRank_saturated 20 (by decide))

lemma ray_book_21 : HasSymmetricBook n (rayRank 21) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 21 (by decide) (by decide))
    (rayRank_saturated 21 (by decide))

lemma ray_book_22 : HasSymmetricBook n (rayRank 22) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 22 (by decide) (by decide))
    (rayRank_saturated 22 (by decide))

lemma ray_book_23 : HasSymmetricBook n (rayRank 23) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 23 (by decide) (by decide))
    (rayRank_saturated 23 (by decide))

lemma ray_book_24 : HasSymmetricBook n (rayRank 24) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 24 (by decide) (by decide))
    (rayRank_saturated 24 (by decide))

lemma ray_book_25 : HasSymmetricBook n (rayRank 25) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 25 (by decide) (by decide))
    (rayRank_saturated 25 (by decide))

lemma ray_book_26 : HasSymmetricBook n (rayRank 26) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 26 (by decide) (by decide))
    (rayRank_saturated 26 (by decide))

lemma ray_book_27 : HasSymmetricBook n (rayRank 27) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 27 (by decide) (by decide))
    (rayRank_saturated 27 (by decide))

lemma ray_book_28 : HasSymmetricBook n (rayRank 28) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 28 (by decide) (by decide))
    (rayRank_saturated 28 (by decide))

lemma ray_book_29 : HasSymmetricBook n (rayRank 29) :=
  hsb_congr (rayRank_rhoR 29 {a,b,c,d} 3 (by decide)) (book_rho_abcd3 n)

lemma ray_book_30 : HasSymmetricBook n (rayRank 30) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 30 (by decide) (by decide))
    (rayRank_saturated 30 (by decide))

lemma ray_book_31 : HasSymmetricBook n (rayRank 31) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 31 (by decide) (by decide))
    (rayRank_saturated 31 (by decide))

lemma ray_book_32 : HasSymmetricBook n (rayRank 32) :=
  hsb_congr (rayRank_rhoR 32 {c} 1 (by decide)) (book_rho_c1)

lemma ray_book_33 : HasSymmetricBook n (rayRank 33) :=
  hsb_congr (rayRank_rhoR 33 {d} 1 (by decide)) (book_rho_d1)

lemma ray_book_34 : HasSymmetricBook n (rayRank 34) :=
  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid 34 (by decide) (by decide))
    (rayRank_saturated 34 (by decide))

lemma ray_books : ∀ j < 35, HasSymmetricBook n (rayRank j) := by
  intro j hj
  rcases lt35_cases j hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ray_book_0
  · exact ray_book_1
  · exact ray_book_2
  · exact ray_book_3
  · exact ray_book_4
  · exact ray_book_5
  · exact ray_book_6
  · exact ray_book_7
  · exact ray_book_8
  · exact ray_book_9
  · exact ray_book_10
  · exact ray_book_11
  · exact ray_book_12
  · exact ray_book_13
  · exact ray_book_14
  · exact ray_book_15
  · exact ray_book_16
  · exact ray_book_17
  · exact ray_book_18
  · exact ray_book_19
  · exact ray_book_20
  · exact ray_book_21
  · exact ray_book_22
  · exact ray_book_23
  · exact ray_book_24
  · exact ray_book_25
  · exact ray_book_26
  · exact ray_book_27
  · exact ray_book_28
  · exact ray_book_29
  · exact ray_book_30
  · exact ray_book_31
  · exact ray_book_32
  · exact ray_book_33
  · exact ray_book_34

#print axioms ray_books
#print axioms IR_vecOf

end BookConjecture
