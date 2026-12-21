import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace BookConjecture

abbrev Rank (E : Type*) := Finset E → ℝ

/-- Normalized real-valued monotone submodular rank functions. -/
structure IsPolymatroid {E : Type*} [DecidableEq E] (g : Rank E) : Prop where
  normalized : g ∅ = 0
  monotone : ∀ ⦃X Y : Finset E⦄, X ⊆ Y → g X ≤ g Y
  submodular : ∀ X Y : Finset E, g (X ∪ Y) + g (X ∩ Y) ≤ g X + g Y

def condRank {E : Type*} [DecidableEq E] (g : Rank E) (X K : Finset E) : ℝ :=
  g (X ∪ K) - g K

def cmi {E : Type*} [DecidableEq E] (g : Rank E) (X Y K : Finset E) : ℝ :=
  g (X ∪ K) + g (Y ∪ K) - g (X ∪ Y ∪ K) - g K

def elemCMI {E : Type*} [DecidableEq E] (g : Rank E) (x y : E) (K : Finset E) : ℝ :=
  g (insert x K) + g (insert y K) - g (insert x (insert y K)) - g K

/-- All elemental Shannon inequalities plus normalization, on a finite ground set. -/
structure ElementalShannon {E : Type*} [Fintype E] [DecidableEq E] (g : Rank E) : Prop where
  normalized : g ∅ = 0
  topIncrement : ∀ x : E, g (Finset.univ.erase x) ≤ g Finset.univ
  pair : ∀ (x y : E) (K : Finset E), x ≠ y → x ∉ K → y ∉ K → 0 ≤ elemCMI g x y K

abbrev Base := Fin 4
abbrev PageGround (n : ℕ) := Fin 2 ⊕ (Fin n × Fin 2)

def a : Base := 0
def b : Base := 1
def c : Base := 2
def d : Base := 3

def baseSpine : Finset Base := {a,b}

def spine (n : ℕ) : Finset (PageGround n) := {Sum.inl 0, Sum.inl 1}

/-- Bijection from the four base labels onto the designated page together with the spine. -/
def pageMap {n : ℕ} (i : Fin n) (x : Base) : PageGround n :=
  if x = a then Sum.inl 0 else if x = b then Sum.inl 1 else
    if x = c then Sum.inr (i,0) else Sum.inr (i,1)

/-- The base page labels selected by a subset on page i. -/
def pagePart {n : ℕ} (K : Finset (PageGround n)) (i : Fin n) : Finset Base :=
  ({c,d} : Finset Base).filter (fun x => pageMap i x ∈ K)

/-- Preserve every one-page restriction and impose total conditional page independence. -/
structure IsBook {n : ℕ} (g : Rank Base) (h : Rank (PageGround n)) : Prop where
  polymatroid : IsPolymatroid h
  marginal : ∀ (i : Fin n) (X : Finset Base), h (X.image (pageMap i)) = g X
  independence : ∀ K : Finset (PageGround n), Disjoint K (spine n) →
    h (spine n ∪ K) = g baseSpine + ∑ i : Fin n, condRank g (pagePart K i) baseSpine

def permutePage {n : ℕ} (π : Equiv.Perm (Fin n)) : PageGround n → PageGround n
  | Sum.inl x => Sum.inl x
  | Sum.inr (i,t) => Sum.inr (π i,t)

def PageSymmetric {n : ℕ} (h : Rank (PageGround n)) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (K : Finset (PageGround n)), h (K.image (permutePage π)) = h K

def HasBook (n : ℕ) (g : Rank Base) : Prop := ∃ h, IsBook (n := n) g h

def HasSymmetricBook (n : ℕ) (g : Rank Base) : Prop :=
  ∃ h, IsBook (n := n) g h ∧ PageSymmetric h

def I (g : Rank Base) (x y : Base) (K : Finset Base := ∅) : ℝ := cmi g {x} {y} K

def ingleton (g : Rank Base) (x y z w : Base) : ℝ :=
  - I g x y ∅ + I g x y {z} + I g x y {w} + I g z w ∅

def slope (g : Rank Base) (x y z : Base) : ℝ := I g x z {y} + I g y z {x}

/-- Downsets of the nonnegative integer triangle `i + j ≤ n - 2`. -/
def BookDownset (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ S, p.1 + p.2 ≤ n - 2) ∧
  (∀ p ∈ S, ∀ q : ℕ × ℕ, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ S)

/-- Definition 8, first inequality family, in an arbitrary specified label order. -/
def FirstBookInequalities (n : ℕ) (g : Rank Base) (x y z w : Base) : Prop :=
  ∀ S : Finset (ℕ × ℕ), BookDownset n S →
    0 ≤ I g x y {z} + ∑ p ∈ S, ((p.1+p.2).choose p.1 : ℝ) *
      (ingleton g x y z w + ((p.1 : ℝ)+1) * slope g x y z + (p.2 : ℝ) * slope g x y w)

/-- Definition 8, second inequality family, for the mixed Ingleton chamber. -/
def SecondBookInequalities (n : ℕ) (g : Rank Base) (x y z w : Base) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ n-1 →
    0 ≤ I g x y {w} + (t : ℝ) * ingleton g y w x z +
      ((t : ℝ) * ((t : ℝ)+1) / 2) * slope g x y w

def BookInequalitiesOrder (n : ℕ) (g : Rank Base) (x y z w : Base) : Prop :=
  FirstBookInequalities n g x y z w ∧ SecondBookInequalities n g x y z w

/-- All book inequalities and the two spine-preserving swaps (four orders). -/
def BookInequalities (n : ℕ) (g : Rank Base) : Prop :=
  BookInequalitiesOrder n g a b c d ∧ BookInequalitiesOrder n g b a c d ∧
  BookInequalitiesOrder n g a b d c ∧ BookInequalitiesOrder n g b a d c

/-- Exact target, including the original nonsymmetric existential extension.
The empty downset, permitted here, only adds the Shannon inequality I(a;b|c) ≥ 0
and its swaps on the polymatroid domain. -/
def Conjecture9 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (g : Rank Base), IsPolymatroid g →
    (HasBook n g ↔ BookInequalities n g)

/-- The sufficiency and necessity directions are stated separately. -/
def BookSufficiency : Prop := ∀ n : ℕ, 2 ≤ n → ∀ g : Rank Base,
  IsPolymatroid g → BookInequalities n g → HasSymmetricBook n g

def PublishedNecessity : Prop := ∀ n : ℕ, 2 ≤ n → ∀ g : Rank Base,
  IsPolymatroid g → HasBook n g → BookInequalities n g

/-- Purely logical assembly, conditional on both actual mathematical directions. -/
theorem conjecture_of_directions (hs : BookSufficiency) (hn : PublishedNecessity) : Conjecture9 := by
  intro n h₂ g hg
  constructor
  · exact hn n h₂ g hg
  · intro hi
    obtain ⟨h, hb, _⟩ := hs n h₂ g hg hi
    exact ⟨h, hb⟩

#print axioms conjecture_of_directions

end BookConjecture
