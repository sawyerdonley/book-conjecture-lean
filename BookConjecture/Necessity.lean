import BookConjecture.IngletonRegion
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Necessity: Csirmaz 2014, Theorem 10 (formalized by Claude)

Every polymatroid `g` with an `n`-page book (`IsBook`, equation (1)) satisfies all book
inequalities. We follow Csirmaz's Claims 11-13 and Lemma 14, but avoid his symmetrization
(Proposition 4): instead of a single value `(a,b|c^k d^l)` we prove the bound for every
placement of the `c`s on a page set `P` and the `d`s on a disjoint page set `Q`, and the
binomially weighted downset sums are handled through the Bellman recursion of
`Bellman.lean`/`Downsets.lean`. -/

open scoped BigOperators
namespace BookConjecture
open Finset

section Generic
variable {E : Type*} [DecidableEq E]

lemma IsPolymatroid.cmi_nonneg_gen {h : Rank E} (hh : IsPolymatroid h) (X Y K : Finset E) :
    0 ≤ cmi h X Y K := by
  unfold cmi
  have h1 := hh.submodular (X ∪ K) (Y ∪ K)
  have e : X ∪ K ∪ (Y ∪ K) = X ∪ Y ∪ K := by ext; simp only [Finset.mem_union]; tauto
  have h2 := hh.monotone (show K ⊆ (X ∪ K) ∩ (Y ∪ K) from fun x hx => by simp [hx])
  rw [e] at h1; linarith

lemma IsPolymatroid.sm {h : Rank E} (hh : IsPolymatroid h) {X Y Z : Finset E}
    (hZ : Z ⊆ X ∩ Y) : h (X ∪ Y) + h Z ≤ h X + h Y := by
  have := hh.submodular X Y; have := hh.monotone hZ; linarith

lemma cmi_pt (h : Rank E) (x y : E) (K : Finset E) :
    cmi h {x} {y} K = h (insert x K) + h (insert y K) - h (insert x (insert y K)) - h K := by
  unfold cmi
  simp only [← Finset.insert_eq, Finset.insert_union]

lemma sm_insert {h : Rank E} (hh : IsPolymatroid h) (x e : E) (K : Finset E) :
    h (insert x (insert e K)) ≤ h (insert x K) + h {x, e} - h {x} := by
  have := hh.sm (X := insert x K) (Y := {x, e}) (Z := {x})
    (by intro y hy; simp only [Finset.mem_singleton] at hy; simp [hy])
  have e1 : insert x K ∪ {x, e} = insert x (insert e K) := by
    ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [e1] at this; linarith

/-- Element-wise subadditivity over a base point (skeleton of Claim 12). -/
lemma insert_le_sum {h : Rank E} (hh : IsPolymatroid h) (x : E) (K : Finset E) :
    h (insert x K) ≤ h {x} + ∑ e ∈ K, (h {x, e} - h {x}) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert e K he ih =>
    rw [Finset.sum_insert he]
    have := sm_insert hh x e K
    linarith

end Generic

section Book
variable {n : ℕ} {g : Rank Base} {h : Rank (PageGround n)}

def pA : PageGround n := Sum.inl 0
def pB : PageGround n := Sum.inl 1
def cp (i : Fin n) : PageGround n := Sum.inr (i, 0)
def dp (i : Fin n) : PageGround n := Sum.inr (i, 1)

/-- `c` on the pages `P` and `d` on the pages `Q`. -/
def KS (P Q : Finset (Fin n)) : Finset (PageGround n) := P.image cp ∪ Q.image dp

lemma pm_a (i : Fin n) : pageMap i a = pA := by simp [pageMap, pA]
lemma pm_b (i : Fin n) : pageMap i b = pB := by
  simp (config := {decide := true}) [pageMap, pB, a, b]
lemma pm_c (i : Fin n) : pageMap i c = cp i := by
  simp (config := {decide := true}) [pageMap, cp, a, b, c]
lemma pm_d (i : Fin n) : pageMap i d = dp i := by
  simp (config := {decide := true}) [pageMap, dp, a, b, c, d]

lemma KS_insert_c (p : Fin n) (P Q : Finset (Fin n)) :
    KS (insert p P) Q = insert (cp p) (KS P Q) := by
  simp [KS, Finset.image_insert, Finset.insert_union]

lemma KS_insert_d (p : Fin n) (P Q : Finset (Fin n)) :
    KS P (insert p Q) = insert (dp p) (KS P Q) := by
  simp [KS, Finset.image_insert, Finset.union_insert]

lemma KS_empty_left (Q : Finset (Fin n)) : KS ∅ Q = Q.image dp := by simp [KS]

lemma sum_KS (f : PageGround n → ℝ) (P Q : Finset (Fin n)) :
    ∑ e ∈ KS P Q, f e = ∑ i ∈ P, f (cp i) + ∑ i ∈ Q, f (dp i) := by
  have hdis : Disjoint (P.image cp) (Q.image dp) := by
    rw [Finset.disjoint_left]; intro y hy hy'
    simp only [Finset.mem_image, cp, dp] at hy hy'
    obtain ⟨i, -, rfl⟩ := hy; obtain ⟨j, -, hj⟩ := hy'
    simp at hj
  rw [KS, Finset.sum_union hdis, Finset.sum_image, Finset.sum_image]
  · intro x _ y _ hxy; simpa [dp] using hxy
  · intro x _ y _ hxy; simpa [cp] using hxy

lemma marg (hB : IsBook g h) (i : Fin n) (m : ℕ) {S : Finset (PageGround n)}
    (hS : (maskSet m).image (pageMap i) = S) : h S = g (maskSet m) := by
  rw [← hS]; exact hB.marginal i _

lemma m_a (hB : IsBook g h) (i : Fin n) : h {pA} = g (maskSet 1) := marg hB i 1 (by
  rw [show maskSet 1 = {a} by decide]; simp only [image_singleton, pm_a])
lemma m_b (hB : IsBook g h) (i : Fin n) : h {pB} = g (maskSet 2) := marg hB i 2 (by
  rw [show maskSet 2 = {b} by decide]; simp only [image_singleton, pm_b])

/-! Marginal values needed below. -/
section Marg
variable (hB : IsBook g h) (i : Fin n)
include hB

lemma m_d : h {dp i} = g (maskSet 8) := marg hB i 8 (by
  rw [show maskSet 8 = {d} by decide]; simp only [image_singleton, pm_d])
lemma m_c : h {cp i} = g (maskSet 4) := marg hB i 4 (by
  rw [show maskSet 4 = {c} by decide]; simp only [image_singleton, pm_c])
lemma m_ac : h {pA, cp i} = g (maskSet 5) := marg hB i 5 (by
  rw [show maskSet 5 = {a, c} by decide]; simp only [image_insert, image_singleton, pm_a, pm_c])
lemma m_ad : h {pA, dp i} = g (maskSet 9) := marg hB i 9 (by
  rw [show maskSet 9 = {a, d} by decide]; simp only [image_insert, image_singleton, pm_a, pm_d])
lemma m_bc : h {pB, cp i} = g (maskSet 6) := marg hB i 6 (by
  rw [show maskSet 6 = {b, c} by decide]; simp only [image_insert, image_singleton, pm_b, pm_c])
lemma m_bd : h {pB, dp i} = g (maskSet 10) := marg hB i 10 (by
  rw [show maskSet 10 = {b, d} by decide]; simp only [image_insert, image_singleton, pm_b, pm_d])
lemma m_cd : h {cp i, dp i} = g (maskSet 12) := marg hB i 12 (by
  rw [show maskSet 12 = {c, d} by decide]; simp only [image_insert, image_singleton, pm_c, pm_d])
lemma m_dc : h {dp i, cp i} = g (maskSet 12) := marg hB i 12 (by
  rw [show maskSet 12 = {d, c} by decide]; simp only [image_insert, image_singleton, pm_c, pm_d])
lemma m_bcd : h {pB, cp i, dp i} = g (maskSet 14) := marg hB i 14 (by
  rw [show maskSet 14 = {b, c, d} by decide]
  simp only [image_insert, image_singleton, pm_b, pm_c, pm_d])
lemma m_bdc : h {pB, dp i, cp i} = g (maskSet 14) := marg hB i 14 (by
  rw [show maskSet 14 = {b, d, c} by decide]
  simp only [image_insert, image_singleton, pm_b, pm_c, pm_d])
lemma m_abc : h {pA, pB, cp i} = g (maskSet 7) := marg hB i 7 (by
  rw [show maskSet 7 = {a, b, c} by decide]
  simp only [image_insert, image_singleton, pm_a, pm_b, pm_c])
lemma m_abcd : h {pA, pB, cp i, dp i} = g (maskSet 15) := marg hB i 15 (by
  rw [show maskSet 15 = {a, b, c, d} by decide]
  simp only [image_insert, image_singleton, pm_a, pm_b, pm_c, pm_d])
lemma m_abdc : h {pA, pB, dp i, cp i} = g (maskSet 15) := marg hB i 15 (by
  rw [show maskSet 15 = {a, b, d, c} by decide]
  simp only [image_insert, image_singleton, pm_a, pm_b, pm_c, pm_d])

end Marg

/-! Claim 11: values on spine ∪ K, from the independence condition (1). -/

lemma mem_KS_c (i : Fin n) (P Q : Finset (Fin n)) : cp i ∈ KS P Q ↔ i ∈ P := by
  simp [KS, cp, dp]

lemma mem_KS_d (i : Fin n) (P Q : Finset (Fin n)) : dp i ∈ KS P Q ↔ i ∈ Q := by
  simp [KS, cp, dp]

lemma KS_disjoint (P Q : Finset (Fin n)) : Disjoint (KS P Q) (spine n) := by
  rw [Finset.disjoint_left]; intro y hy hs
  simp only [spine, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> simp [KS, cp, dp] at hy

lemma spine_union (K : Finset (PageGround n)) : spine n ∪ K = insert pA (insert pB K) := by
  ext y; simp [spine, pA, pB]

theorem indep_KS (hB : IsBook g h) (P Q : Finset (Fin n)) :
    h (insert pA (insert pB (KS P Q))) = g (maskSet 3) +
      (P.card : ℝ) * (g (maskSet 7) - g (maskSet 3)) +
      (Q.card : ℝ) * (g (maskSet 11) - g (maskSet 3)) +
      ((P ∩ Q).card : ℝ) * (g (maskSet 15) - g (maskSet 7) - g (maskSet 11) + g (maskSet 3)) := by
  have := hB.independence (KS P Q) (KS_disjoint P Q)
  rw [spine_union] at this
  rw [this]
  have hp : ∀ i, condRank g (pagePart (KS P Q) i) baseSpine =
      (if i ∈ P then g (maskSet 7) - g (maskSet 3) else 0) +
      (if i ∈ Q then g (maskSet 11) - g (maskSet 3) else 0) +
      (if i ∈ P ∩ Q then g (maskSet 15) - g (maskSet 7) - g (maskSet 11) + g (maskSet 3)
        else 0) := by
    intro i
    have mc : pageMap i c ∈ KS P Q ↔ i ∈ P := by rw [pm_c]; exact mem_KS_c i P Q
    have md : pageMap i d ∈ KS P Q ↔ i ∈ Q := by rw [pm_d]; exact mem_KS_d i P Q
    unfold condRank pagePart
    rw [show baseSpine = maskSet 3 by decide]
    by_cases hP : i ∈ P <;> by_cases hQ : i ∈ Q
    · simp only [Finset.filter_insert, Finset.filter_singleton, mc, md, hP, hQ, if_true,
        Finset.mem_inter, and_self]
      rw [show (({c, d} : Finset Base) ∪ maskSet 3) = maskSet 15 by decide]; ring
    · simp only [Finset.filter_insert, Finset.filter_singleton, mc, md, hP, hQ, if_true,
        if_false, Finset.mem_inter, and_false]
      rw [show ((insert c ∅ : Finset Base) ∪ maskSet 3) = maskSet 7 by decide]; ring
    · simp only [Finset.filter_insert, Finset.filter_singleton, mc, md, hP, hQ, if_true,
        if_false, Finset.mem_inter, false_and]
      rw [show (({d} : Finset Base) ∪ maskSet 3) = maskSet 11 by decide]; ring
    · simp only [Finset.filter_insert, Finset.filter_singleton, mc, md, hP, hQ,
        if_false, Finset.mem_inter, false_and, Finset.empty_union]; ring
  rw [Finset.sum_congr rfl (fun i _ => hp i)]
  simp only [Finset.sum_add_distrib, Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  rw [show baseSpine = maskSet 3 by decide]; ring

theorem indepD (hB : IsBook g h) {P Q : Finset (Fin n)} (hPQ : Disjoint P Q) :
    h (insert pA (insert pB (KS P Q))) = g (maskSet 3) +
      (P.card : ℝ) * (g (maskSet 7) - g (maskSet 3)) +
      (Q.card : ℝ) * (g (maskSet 11) - g (maskSet 3)) := by
  rw [indep_KS hB, Finset.disjoint_iff_inter_eq_empty.mp hPQ]; simp

/-! Claim 12. -/

theorem c12A (hB : IsBook g h) (i0 : Fin n) (P Q : Finset (Fin n)) :
    h (insert pA (KS P Q)) ≤ g (maskSet 1) + (P.card : ℝ) * (g (maskSet 5) - g (maskSet 1)) +
      (Q.card : ℝ) * (g (maskSet 9) - g (maskSet 1)) := by
  have := insert_le_sum hB.polymatroid pA (KS P Q)
  rw [sum_KS] at this
  simp only [m_ac hB, m_ad hB, m_a hB i0, Finset.sum_const, nsmul_eq_mul] at this
  linarith

theorem c12B (hB : IsBook g h) (i0 : Fin n) (P Q : Finset (Fin n)) :
    h (insert pB (KS P Q)) ≤ g (maskSet 2) + (P.card : ℝ) * (g (maskSet 6) - g (maskSet 2)) +
      (Q.card : ℝ) * (g (maskSet 10) - g (maskSet 2)) := by
  have := insert_le_sum hB.polymatroid pB (KS P Q)
  rw [sum_KS] at this
  simp only [m_bc hB, m_bd hB, m_b hB i0, Finset.sum_const, nsmul_eq_mul] at this
  linarith

/-! Claim 13. -/

section C13
variable (hB : IsBook g h) {P Q : Finset (Fin n)} (hPQ : Disjoint P Q) {p : Fin n}
  (hpP : p ∉ P) (hpQ : p ∉ Q)
include hB hPQ hpP hpQ

lemma full_value :
    h (insert pA (insert pB (insert (cp p) (insert (dp p) (KS P Q))))) = g (maskSet 3) +
      (P.card : ℝ) * (g (maskSet 7) - g (maskSet 3)) +
      (Q.card : ℝ) * (g (maskSet 11) - g (maskSet 3)) + g (maskSet 15) - g (maskSet 3) := by
  have := indep_KS hB (insert p P) (insert p Q)
  rw [KS_insert_c, KS_insert_d] at this
  rw [this, Finset.card_insert_of_not_mem hpP, Finset.card_insert_of_not_mem hpQ,
    ← Finset.insert_inter_distrib, Finset.disjoint_iff_inter_eq_empty.mp hPQ]
  simp only [LawfulSingleton.insert_empty_eq, Finset.card_singleton]
  push_cast; ring

lemma c13cd :
    g (maskSet 12) + (P.card : ℝ) * (g (maskSet 7) - g (maskSet 3)) +
      (Q.card : ℝ) * (g (maskSet 11) - g (maskSet 3)) ≤
    h (insert (cp p) (insert (dp p) (KS P Q))) := by
  have hs := hB.polymatroid.sm (X := insert (cp p) (insert (dp p) (KS P Q)))
    (Y := {pA, pB, cp p, dp p}) (Z := {cp p, dp p})
    (by intro y hy; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        tauto)
  rw [show insert (cp p) (insert (dp p) (KS P Q)) ∪ {pA, pB, cp p, dp p} =
      insert pA (insert pB (insert (cp p) (insert (dp p) (KS P Q)))) by
    ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto] at hs
  rw [full_value hB hPQ hpP hpQ, m_cd hB, m_abcd hB] at hs
  linarith

lemma c13bdc :
    g (maskSet 14) + (P.card : ℝ) * (g (maskSet 7) - g (maskSet 3)) +
      (Q.card : ℝ) * (g (maskSet 11) - g (maskSet 3)) ≤
    h (insert pB (insert (dp p) (insert (cp p) (KS P Q)))) := by
  have hs := hB.polymatroid.sm (X := insert pB (insert (dp p) (insert (cp p) (KS P Q))))
    (Y := {pA, pB, dp p, cp p}) (Z := {pB, dp p, cp p})
    (by intro y hy; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        tauto)
  rw [show insert pB (insert (dp p) (insert (cp p) (KS P Q))) ∪ {pA, pB, dp p, cp p} =
      insert pA (insert pB (insert (cp p) (insert (dp p) (KS P Q)))) by
    ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto] at hs
  rw [full_value hB hPQ hpP hpQ, m_bdc hB, m_abdc hB] at hs
  linarith

lemma c13ac :
    g (maskSet 5) + (P.card : ℝ) * (g (maskSet 7) - g (maskSet 3)) +
      (Q.card : ℝ) * (g (maskSet 11) - g (maskSet 3)) ≤
    h (insert pA (insert (cp p) (KS P Q))) := by
  have hs := hB.polymatroid.sm (X := insert pA (insert (cp p) (KS P Q)))
    (Y := {pA, pB, cp p}) (Z := {pA, cp p})
    (by intro y hy; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        tauto)
  rw [show insert pA (insert (cp p) (KS P Q)) ∪ {pA, pB, cp p} =
      insert pA (insert pB (KS (insert p P) Q)) by
    rw [KS_insert_c]; ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto] at hs
  have hd : Disjoint (insert p P) Q := Finset.disjoint_insert_left.mpr ⟨hpQ, hPQ⟩
  rw [indepD hB hd, Finset.card_insert_of_not_mem hpP, m_ac hB, m_abc hB] at hs
  push_cast at hs
  linarith

end C13

/-! Expansions of the information quantities of `g` in mask coordinates. -/

lemma g0 (hg : IsPolymatroid g) : g (maskSet 0) = 0 := by rw [maskSet_zero]; exact hg.normalized

macro "gexp" : tactic => `(tactic| (simp only [ingleton, slope, I, cmi, sa, sb, sc, sd, s0,
  ← maskSet_or, Nat.reduceOr]))

/-! Lemma 14, inequality (4), for an arbitrary placement. -/

theorem lemma14_first (hB : IsBook g h) (hg : IsPolymatroid g) {P Q : Finset (Fin n)}
    (hPQ : Disjoint P Q) {p : Fin n} (hpP : p ∉ P) (hpQ : p ∉ Q) :
    cmi h {pA} {pB} (KS (insert p P) Q) + cmi h {pA} {pB} (KS P (insert p Q)) ≤
      ingleton g a b c d + (P.card : ℝ) * slope g a b c + (Q.card : ℝ) * slope g a b d +
      cmi h {pA} {pB} (KS P Q) := by
  have hh := hB.polymatroid
  have f9 := hh.cmi_nonneg_gen {cp p} {dp p} (KS P Q)
  rw [cmi_pt] at f9
  rw [KS_insert_c, KS_insert_d, cmi_pt, cmi_pt, cmi_pt]
  have f1 := sm_insert hh pA (cp p) (KS P Q)
  have f2 := sm_insert hh pB (dp p) (KS P Q)
  have f3 := indepD hB (show Disjoint P (insert p Q) from
    Finset.disjoint_insert_right.mpr ⟨hpP, hPQ⟩)
  have f4 := indepD hB (show Disjoint (insert p P) Q from
    Finset.disjoint_insert_left.mpr ⟨hpQ, hPQ⟩)
  have f5 := c12A hB p P (insert p Q)
  have f6 := c12B hB p (insert p P) Q
  have f7 := c13cd hB hPQ hpP hpQ
  have f8 := indepD hB hPQ
  rw [KS_insert_d, Finset.card_insert_of_not_mem hpQ] at f3 f5
  rw [KS_insert_c, Finset.card_insert_of_not_mem hpP] at f4 f6
  rw [m_ac hB, m_a hB p] at f1
  rw [m_bd hB, m_b hB p] at f2
  push_cast at f3 f4 f5 f6
  have z := g0 hg
  gexp
  linarith

/-- Lemma 14, inequality (5), for `d`s on an arbitrary page set. -/
theorem lemma14_second (hB : IsBook g h) (hg : IsPolymatroid g) {Q : Finset (Fin n)}
    {p : Fin n} (hpQ : p ∉ Q) :
    cmi h {pA} {pB} (KS ∅ (insert p Q)) ≤
      ingleton g b d a c + (Q.card : ℝ) * slope g a b d + cmi h {pA} {pB} (KS ∅ Q) := by
  have hh := hB.polymatroid
  have hpP : p ∉ (∅ : Finset (Fin n)) := Finset.not_mem_empty p
  have hPQ : Disjoint (∅ : Finset (Fin n)) Q := Finset.disjoint_empty_left Q
  have n1 := hh.cmi_nonneg_gen {pA} {cp p} (KS ∅ Q)
  have n2 := hh.cmi_nonneg_gen {pB} {dp p} (insert (cp p) (KS ∅ Q))
  rw [cmi_pt] at n1 n2
  rw [KS_insert_d, cmi_pt, cmi_pt]
  have f1 := sm_insert hh (dp p) (cp p) (KS ∅ Q)
  have f2 := sm_insert hh pB (dp p) (KS ∅ Q)
  have f3 := indepD hB (show Disjoint (∅ : Finset (Fin n)) (insert p Q) from
    Finset.disjoint_empty_left _)
  have f4 := c12A hB p ∅ (insert p Q)
  have f5 := c12B hB p (insert p ∅) Q
  have f6 := c13ac hB hPQ hpP hpQ
  have f7 := c13bdc hB hPQ hpP hpQ
  have f8 := indepD hB hPQ
  rw [KS_insert_d, Finset.card_insert_of_not_mem hpQ] at f3 f4
  rw [KS_insert_c, Finset.card_insert_of_not_mem hpP] at f5
  rw [m_dc hB, m_d hB p] at f1
  rw [m_bd hB, m_b hB p] at f2
  simp only [Finset.card_empty] at f3 f4 f5 f6 f7 f8
  push_cast at f3 f4 f5 f6 f7 f8
  have z := g0 hg
  gexp
  linarith

end Book

/-! ## The two inequality families in the order `a b c d` -/

section Families
variable {n : ℕ} {g : Rank Base} {h : Rank (PageGround n)}

lemma exists_fresh {P Q : Finset (Fin n)} (hc : P.card + Q.card < n) :
    ∃ p, p ∉ P ∧ p ∉ Q := by
  by_contra hne
  push_neg at hne
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ P ∪ Q := by
    intro p _
    by_cases hp : p ∈ P
    · exact Finset.mem_union_left _ hp
    · exact Finset.mem_union_right _ (hne p hp)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le P Q
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- Backward induction over the page grid: for every placement of `k` `c`s and `l` `d`s,
the Bellman value `F(k,l)` is at most `(a,b | c^k d^l)`. Uses Lemma 14 (4). -/
theorem bellman_le_cmi (hB : IsBook g h) (hg : IsPolymatroid g) :
    ∀ m : ℕ, ∀ P Q : Finset (Fin n), Disjoint P Q → P.card + Q.card + m = n →
      bellman (slope g a b c) (slope g a b d) m
        (-ingleton g a b c d - (P.card : ℝ) * slope g a b c - (Q.card : ℝ) * slope g a b d) ≤
      cmi h {pA} {pB} (KS P Q) := by
  intro m
  induction m with
  | zero => intro P Q _ _; simp only [bellman]; exact hB.polymatroid.cmi_nonneg_gen _ _ _
  | succ m ih =>
    intro P Q hPQ hcard
    obtain ⟨p, hpP, hpQ⟩ := exists_fresh (P := P) (Q := Q) (by omega)
    have step := lemma14_first hB hg hPQ hpP hpQ
    have ih1 := ih (insert p P) Q (Finset.disjoint_insert_left.mpr ⟨hpQ, hPQ⟩)
      (by rw [Finset.card_insert_of_not_mem hpP]; omega)
    have ih2 := ih P (insert p Q) (Finset.disjoint_insert_right.mpr ⟨hpP, hPQ⟩)
      (by rw [Finset.card_insert_of_not_mem hpQ]; omega)
    rw [Finset.card_insert_of_not_mem hpP] at ih1
    rw [Finset.card_insert_of_not_mem hpQ] at ih2
    push_cast at ih1 ih2
    rw [bellman]
    unfold positivePart
    apply max_le _ (hB.polymatroid.cmi_nonneg_gen _ _ _)
    have e1 : -ingleton g a b c d - (P.card : ℝ) * slope g a b c - (Q.card : ℝ) * slope g a b d
        - slope g a b c = -ingleton g a b c d - ((P.card : ℝ) + 1) * slope g a b c -
        (Q.card : ℝ) * slope g a b d := by ring
    have e2 : -ingleton g a b c d - (P.card : ℝ) * slope g a b c - (Q.card : ℝ) * slope g a b d
        - slope g a b d = -ingleton g a b c d - (P.card : ℝ) * slope g a b c -
        ((Q.card : ℝ) + 1) * slope g a b d := by ring
    rw [e1, e2]
    linarith

/-- First family of Theorem 10 (inequality (2)), order `a b c d`. -/
theorem firstFamily (hn : 2 ≤ n) (hg : IsPolymatroid g) (hB : IsBook g h) :
    FirstBookInequalities n g a b c d := by
  have hC : 0 ≤ slope g a b c := add_nonneg (hg.cmi_nonneg _ _ _) (hg.cmi_nonneg _ _ _)
  have hD : 0 ≤ slope g a b d := add_nonneg (hg.cmi_nonneg _ _ _) (hg.cmi_nonneg _ _ _)
  let p0 : Fin n := ⟨0, by omega⟩
  have key : bellman (slope g a b c) (slope g a b d) (n-1)
      (-ingleton g a b c d - slope g a b c) ≤ I g a b {c} := by
    have := bellman_le_cmi hB hg (n-1) {p0} ∅ (Finset.disjoint_empty_right _)
      (by simp only [Finset.card_singleton, Finset.card_empty]; omega)
    simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero, one_mul,
      zero_mul, sub_zero] at this
    have hK : KS {p0} (∅ : Finset (Fin n)) = {cp p0} := by simp [KS]
    rw [hK, cmi_pt, m_ac hB, m_bc hB, m_abc hB, m_c hB] at this
    have hI : I g a b {c} = g (maskSet 5) + g (maskSet 6) - g (maskSet 7) - g (maskSet 4) := by
      gexp
    linarith
  intro S hS
  have hsub : S ⊆ triangle (n-1) := by
    intro q hq; rw [mem_triangle]; have := hS.1 q hq; omega
  have hh := subset_cost_le_bellman (slope g a b c) (slope g a b d) hC hD (n-1)
    (-ingleton g a b c d - slope g a b c) S hsub
  have sum_eq : (∑ q ∈ S, ((q.1+q.2).choose q.1 : ℝ) *
      (ingleton g a b c d + ((q.1 : ℝ)+1) * slope g a b c + (q.2 : ℝ) * slope g a b d)) =
      -(∑ q ∈ S, weightedCost (slope g a b c) (slope g a b d)
        (-ingleton g a b c d - slope g a b c) q) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q _
    unfold weightedCost affineCost
    ring
  change 0 ≤ I g a b {c} + ∑ q ∈ S, _
  rw [sum_eq]
  linarith

theorem second_aux (hn : 2 ≤ n) (hg : IsPolymatroid g) (hB : IsBook g h) :
    ∀ t : ℕ, 1 ≤ t → t ≤ n → ∃ Q : Finset (Fin n), Q.card = t ∧
      cmi h {pA} {pB} (KS ∅ Q) ≤ I g a b {d} + ((t : ℝ) - 1) * ingleton g b d a c +
        (((t : ℝ) - 1) * t / 2) * slope g a b d := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro _
    let p0 : Fin n := ⟨0, by omega⟩
    refine ⟨{p0}, Finset.card_singleton _, ?_⟩
    have hK : KS ∅ ({p0} : Finset (Fin n)) = {dp p0} := by simp [KS]
    rw [hK, cmi_pt, m_ad hB, m_bd hB, m_d hB]
    have e1 : h (insert pA (insert pB {dp p0})) = g (maskSet 11) := marg hB p0 11 (by
      rw [show maskSet 11 = {a, b, d} by decide]
      simp only [image_insert, image_singleton, pm_a, pm_b, pm_d])
    rw [e1]
    have hI : I g a b {d} = g (maskSet 9) + g (maskSet 10) - g (maskSet 11) - g (maskSet 8) := by
      gexp
    push_cast
    linarith
  | succ t ht1 ih =>
    intro htn
    obtain ⟨Q, hQ, hb⟩ := ih (by omega)
    obtain ⟨p, -, hpQ⟩ := exists_fresh (P := (∅ : Finset (Fin n))) (Q := Q)
      (by simp only [Finset.card_empty]; omega)
    refine ⟨insert p Q, by rw [Finset.card_insert_of_not_mem hpQ, hQ], ?_⟩
    have step := lemma14_second hB hg hpQ
    rw [hQ] at step
    push_cast
    linarith

/-- Second family of Theorem 10 (inequality (3)), order `a b c d`. -/
theorem secondFamily (hn : 2 ≤ n) (hg : IsPolymatroid g) (hB : IsBook g h) :
    SecondBookInequalities n g a b c d := by
  intro t ht1 htn
  obtain ⟨Q, -, hb⟩ := second_aux hn hg hB (t+1) (by omega) (by omega)
  have := hB.polymatroid.cmi_nonneg_gen {pA} {pB} (KS ∅ Q)
  push_cast at hb
  have e : ((t : ℝ) + 1 - 1) = t := by ring
  rw [e] at hb
  linarith

theorem necessity_abcd (hn : 2 ≤ n) (hg : IsPolymatroid g) (hB : IsBook g h) :
    BookInequalitiesOrder n g a b c d :=
  ⟨firstFamily hn hg hB, secondFamily hn hg hB⟩

end Families

/-! ## Relabelling books along the spine-preserving swaps -/

section Relabel
variable {n : ℕ}

theorem isBook_of_relabel (σ : Base → Base) (τ : PageGround n → PageGround n)
    (hσσ : ∀ x, σ (σ x) = x) (hττ : ∀ y, τ (τ y) = y)
    (hτ : ∀ i x, τ (pageMap i x) = pageMap i (σ x))
    (hτs : ∀ t, ∃ t', τ (Sum.inl t) = Sum.inl t')
    (hσab : baseSpine.image σ = baseSpine)
    (hσcd : ∀ x, (x = c ∨ x = d) ↔ (σ x = c ∨ σ x = d))
    {g : Rank Base} {h : Rank (PageGround n)} (hB : IsBook (relabel σ g) h) :
    IsBook g (pullback h τ) := by
  have hσσ' : ∀ X : Finset Base, (X.image σ).image σ = X := by
    intro X; rw [Finset.image_image]; ext x; simp [hσσ]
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
  refine ⟨pullback_isPolymatroid hB.polymatroid τ, ?_, ?_⟩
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

lemma relabel_relabel (σ : Base → Base) (hσσ : ∀ x, σ (σ x) = x) (g : Rank Base) :
    relabel σ (relabel σ g) = g := by
  funext X
  simp only [relabel, Finset.image_image]
  congr 1; ext x; simp [hσσ]

theorem hasBook_relabel_AB {g : Rank Base} (hb : HasBook n g) :
    HasBook n (relabel swapAB g) := by
  obtain ⟨h, hB⟩ := hb
  have hB' : IsBook (relabel swapAB (relabel swapAB g)) h := by
    rwa [relabel_relabel swapAB (by base_dec)]
  refine ⟨_, isBook_of_relabel swapAB tauAB (by base_dec) ?_ ?_ ?_ ?_ ?_ hB'⟩
  · intro y; cases y with
    | inl t => rcases finTwo_cases t with h|h <;> subst h <;> simp [tauAB]
    | inr p => rfl
  · intro i x; rcases base_cases x with h|h|h|h <;> subst h <;>
      simp (config := {decide := true}) [tauAB, pageMap, swapAB, a, b, c, d]
  · intro t; exact ⟨_, rfl⟩
  · simp (config := {decide := true}) [baseSpine, swapAB, a, b]
  · base_dec

theorem hasBook_relabel_CD {g : Rank Base} (hb : HasBook n g) :
    HasBook n (relabel swapCD g) := by
  obtain ⟨h, hB⟩ := hb
  have hB' : IsBook (relabel swapCD (relabel swapCD g)) h := by
    rwa [relabel_relabel swapCD (by base_dec)]
  refine ⟨_, isBook_of_relabel swapCD tauCD (by base_dec) ?_ ?_ ?_ ?_ ?_ hB'⟩
  · intro y; cases y with
    | inl t => rfl
    | inr p => obtain ⟨i,t⟩ := p; rcases finTwo_cases t with h|h <;> subst h <;> simp [tauCD]
  · intro i x; rcases base_cases x with h|h|h|h <;> subst h <;>
      simp (config := {decide := true}) [tauCD, pageMap, swapCD, a, b, c, d]
  · intro t; exact ⟨t, rfl⟩
  · simp (config := {decide := true}) [baseSpine, swapCD, a, b]
  · base_dec

lemma sAB_a : swapAB a = b := by decide
lemma sAB_b : swapAB b = a := by decide
lemma sAB_c : swapAB c = c := by decide
lemma sAB_d : swapAB d = d := by decide
lemma sCD_a : swapCD a = a := by decide
lemma sCD_b : swapCD b = b := by decide
lemma sCD_c : swapCD c = d := by decide
lemma sCD_d : swapCD d = c := by decide

end Relabel

/-! ## Csirmaz 2014, Theorem 10, and Conjecture 9 -/

theorem necessity {n : ℕ} (hn : 2 ≤ n) {g : Rank Base} (hg : IsPolymatroid g)
    (hb : HasBook n g) : BookInequalities n g := by
  have core : ∀ g' : Rank Base, IsPolymatroid g' → HasBook n g' →
      BookInequalitiesOrder n g' a b c d := by
    intro g' hg' ⟨h', hB'⟩; exact necessity_abcd hn hg' hB'
  refine ⟨core g hg hb, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := core _ (relabel_isPolymatroid swapAB hg) (hasBook_relabel_AB hb)
    rw [first_relabel, sAB_a, sAB_b, sAB_c, sAB_d] at h1
    rw [second_relabel, sAB_a, sAB_b, sAB_c, sAB_d] at h2
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := core _ (relabel_isPolymatroid swapCD hg) (hasBook_relabel_CD hb)
    rw [first_relabel, sCD_a, sCD_b, sCD_c, sCD_d] at h1
    rw [second_relabel, sCD_a, sCD_b, sCD_c, sCD_d] at h2
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := core _ (relabel_isPolymatroid swapAB (relabel_isPolymatroid swapCD hg))
      (hasBook_relabel_AB (hasBook_relabel_CD hb))
    rw [first_relabel, sAB_a, sAB_b, sAB_c, sAB_d, first_relabel, sCD_a, sCD_b, sCD_c,
      sCD_d] at h1
    rw [second_relabel, sAB_a, sAB_b, sAB_c, sAB_d, second_relabel, sCD_a, sCD_b, sCD_c,
      sCD_d] at h2
    exact ⟨h1, h2⟩

/-- Csirmaz 2014, Theorem 10 (necessity), machine-checked. -/
theorem publishedNecessity : PublishedNecessity :=
  fun _ hn _ hg hb => necessity hn hg hb

/-- **Conjecture 9 (Csirmaz 2014)**, with books in the sense of equation (1): for every
`n ≥ 2` and every real polymatroid `g` on `{a,b,c,d}`, `g` has an `n`-page book with spine
`ab` iff `g` satisfies all book inequalities. Unconditional. -/
theorem conjecture9 : Conjecture9 := conjecture9_of_necessity publishedNecessity

#print axioms lemma14_first
#print axioms lemma14_second
#print axioms publishedNecessity
#print axioms conjecture9

end BookConjecture
