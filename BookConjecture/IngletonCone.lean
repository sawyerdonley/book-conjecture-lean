import BookConjecture.Closure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-! # The four-element Ingleton cone: data and generic peeling lemmas

Coordinates: a rank function on `abcd` with `g ∅ = 0` is the vector `x : ℕ → ℝ` with
`x i = g (mask (i+1))`, `i < 15`. `formsL` lists the 28 elemental Shannon forms and the six
Ingleton forms; `raysL` lists 35 integer rank vectors. All facts about these finite tables are
checked by `decide`; the real-variable arguments below are general. -/

namespace BookConjecture
namespace Cone

open Finset

def formsL : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1],
  [1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1],
  [1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
  [1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1],
  [0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1],
  [0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0],
  [-1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0],
  [0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0],
  [0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0],
  [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1],
  [-1, -1, 1, 0, 1, 1, -1, 0, 1, 1, -1, -1, 0, 0, 0],
  [-1, 0, 1, -1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0],
  [-1, 0, 1, 0, 1, -1, 0, -1, 1, 1, -1, 1, -1, 0, 0],
  [0, -1, 1, -1, 1, 1, -1, 0, -1, 1, 0, 1, 0, -1, 0],
  [0, -1, 1, 0, -1, 1, 0, -1, 1, 1, -1, 1, 0, -1, 0],
  [0, 0, -1, -1, 1, 1, 0, -1, 1, 1, 0, 1, -1, -1, 0]]

def raysL : List (List ℤ) := [[1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3],
  [1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2],
  [1, 1, 2, 2, 3, 3, 3, 1, 2, 2, 3, 3, 3, 3, 3],
  [1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2],
  [1, 1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2],
  [1, 1, 2, 1, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2],
  [2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2],
  [1, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2],
  [1, 1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 2, 2],
  [1, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2],
  [1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2],
  [1, 1, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2],
  [1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [1, 2, 3, 1, 2, 3, 3, 1, 2, 3, 3, 2, 3, 3, 3],
  [2, 1, 3, 1, 3, 2, 3, 1, 3, 2, 3, 2, 3, 3, 3],
  [0, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2],
  [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 0, 1, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2],
  [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1],
  [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 2, 0, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2],
  [0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1],
  [1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1],
  [1, 1, 2, 1, 2, 2, 2, 0, 1, 1, 2, 1, 2, 2, 2],
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 3],
  [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
  [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
  [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

def permL : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14],
  [0, 3, 4, 1, 2, 5, 6, 7, 8, 11, 12, 9, 10, 13, 14],
  [0, 3, 4, 7, 8, 11, 12, 1, 2, 5, 6, 9, 10, 13, 14],
  [0, 7, 8, 1, 2, 9, 10, 3, 4, 11, 12, 5, 6, 13, 14],
  [0, 7, 8, 3, 4, 11, 12, 1, 2, 9, 10, 5, 6, 13, 14],
  [1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12, 14],
  [1, 0, 2, 7, 9, 8, 10, 3, 5, 4, 6, 11, 13, 12, 14],
  [1, 3, 5, 0, 2, 4, 6, 7, 9, 11, 13, 8, 10, 12, 14],
  [1, 3, 5, 7, 9, 11, 13, 0, 2, 4, 6, 8, 10, 12, 14],
  [1, 7, 9, 0, 2, 8, 10, 3, 5, 11, 13, 4, 6, 12, 14],
  [1, 7, 9, 3, 5, 11, 13, 0, 2, 8, 10, 4, 6, 12, 14],
  [3, 0, 4, 1, 5, 2, 6, 7, 11, 8, 12, 9, 13, 10, 14],
  [3, 0, 4, 7, 11, 8, 12, 1, 5, 2, 6, 9, 13, 10, 14],
  [3, 1, 5, 0, 4, 2, 6, 7, 11, 9, 13, 8, 12, 10, 14],
  [3, 1, 5, 7, 11, 9, 13, 0, 4, 2, 6, 8, 12, 10, 14],
  [3, 7, 11, 0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14],
  [3, 7, 11, 1, 5, 9, 13, 0, 4, 8, 12, 2, 6, 10, 14],
  [7, 0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14],
  [7, 0, 8, 3, 11, 4, 12, 1, 9, 2, 10, 5, 13, 6, 14],
  [7, 1, 9, 0, 8, 2, 10, 3, 11, 5, 13, 4, 12, 6, 14],
  [7, 1, 9, 3, 11, 5, 13, 0, 8, 2, 10, 4, 12, 6, 14],
  [7, 3, 11, 0, 8, 4, 12, 1, 9, 5, 13, 2, 10, 6, 14],
  [7, 3, 11, 1, 9, 5, 13, 0, 8, 4, 12, 2, 10, 6, 14]]

def fpL : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33],
  [0, 1, 3, 2, 4, 6, 5, 7, 12, 13, 14, 15, 8, 9, 10, 11, 20, 21, 22, 23, 16, 17, 18, 19, 24, 25, 26, 27, 28, 30, 29, 32, 31, 33],
  [0, 2, 1, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 14, 13, 15, 16, 17, 18, 19, 24, 25, 26, 27, 20, 21, 22, 23, 29, 28, 30, 31, 33, 32],
  [0, 2, 3, 1, 8, 10, 9, 11, 12, 14, 13, 15, 4, 5, 6, 7, 24, 25, 26, 27, 16, 17, 18, 19, 20, 21, 22, 23, 29, 30, 28, 33, 31, 32],
  [0, 3, 1, 2, 12, 13, 14, 15, 4, 6, 5, 7, 8, 10, 9, 11, 20, 21, 22, 23, 24, 25, 26, 27, 16, 17, 18, 19, 30, 28, 29, 32, 33, 31],
  [0, 3, 2, 1, 12, 14, 13, 15, 8, 10, 9, 11, 4, 6, 5, 7, 24, 25, 26, 27, 20, 21, 22, 23, 16, 17, 18, 19, 30, 29, 28, 33, 32, 31],
  [1, 0, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15, 24, 26, 25, 27, 28, 31, 32, 29, 30, 33],
  [1, 0, 3, 2, 4, 6, 5, 7, 20, 21, 22, 23, 16, 17, 18, 19, 12, 13, 14, 15, 8, 9, 10, 11, 24, 26, 25, 27, 28, 32, 31, 30, 29, 33],
  [1, 2, 0, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 22, 21, 23, 8, 9, 10, 11, 24, 26, 25, 27, 12, 13, 14, 15, 31, 28, 32, 29, 33, 30],
  [1, 2, 3, 0, 16, 18, 17, 19, 20, 22, 21, 23, 4, 5, 6, 7, 24, 26, 25, 27, 8, 9, 10, 11, 12, 13, 14, 15, 31, 32, 28, 33, 29, 30],
  [1, 3, 0, 2, 20, 21, 22, 23, 4, 6, 5, 7, 16, 18, 17, 19, 12, 13, 14, 15, 24, 26, 25, 27, 8, 9, 10, 11, 32, 28, 31, 30, 33, 29],
  [1, 3, 2, 0, 20, 22, 21, 23, 16, 18, 17, 19, 4, 6, 5, 7, 24, 26, 25, 27, 12, 13, 14, 15, 8, 9, 10, 11, 32, 31, 28, 33, 30, 29],
  [2, 0, 1, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27, 4, 5, 6, 7, 12, 14, 13, 15, 20, 22, 21, 23, 29, 31, 33, 28, 30, 32],
  [2, 0, 3, 1, 8, 10, 9, 11, 24, 25, 26, 27, 16, 17, 18, 19, 12, 14, 13, 15, 4, 5, 6, 7, 20, 22, 21, 23, 29, 33, 31, 30, 28, 32],
  [2, 1, 0, 3, 16, 17, 18, 19, 8, 9, 10, 11, 24, 26, 25, 27, 4, 5, 6, 7, 20, 22, 21, 23, 12, 14, 13, 15, 31, 29, 33, 28, 32, 30],
  [2, 1, 3, 0, 16, 18, 17, 19, 24, 26, 25, 27, 8, 9, 10, 11, 20, 22, 21, 23, 4, 5, 6, 7, 12, 14, 13, 15, 31, 33, 29, 32, 28, 30],
  [2, 3, 0, 1, 24, 25, 26, 27, 8, 10, 9, 11, 16, 18, 17, 19, 12, 14, 13, 15, 20, 22, 21, 23, 4, 5, 6, 7, 33, 29, 31, 30, 32, 28],
  [2, 3, 1, 0, 24, 26, 25, 27, 16, 18, 17, 19, 8, 10, 9, 11, 20, 22, 21, 23, 12, 14, 13, 15, 4, 5, 6, 7, 33, 31, 29, 32, 30, 28],
  [3, 0, 1, 2, 12, 13, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 4, 6, 5, 7, 8, 10, 9, 11, 16, 18, 17, 19, 30, 32, 33, 28, 29, 31],
  [3, 0, 2, 1, 12, 14, 13, 15, 24, 25, 26, 27, 20, 21, 22, 23, 8, 10, 9, 11, 4, 6, 5, 7, 16, 18, 17, 19, 30, 33, 32, 29, 28, 31],
  [3, 1, 0, 2, 20, 21, 22, 23, 12, 13, 14, 15, 24, 26, 25, 27, 4, 6, 5, 7, 16, 18, 17, 19, 8, 10, 9, 11, 32, 30, 33, 28, 31, 29],
  [3, 1, 2, 0, 20, 22, 21, 23, 24, 26, 25, 27, 12, 13, 14, 15, 16, 18, 17, 19, 4, 6, 5, 7, 8, 10, 9, 11, 32, 33, 30, 31, 28, 29],
  [3, 2, 0, 1, 24, 25, 26, 27, 12, 14, 13, 15, 20, 22, 21, 23, 8, 10, 9, 11, 16, 18, 17, 19, 4, 6, 5, 7, 33, 30, 32, 29, 31, 28],
  [3, 2, 1, 0, 24, 26, 25, 27, 20, 22, 21, 23, 12, 14, 13, 15, 16, 18, 17, 19, 8, 10, 9, 11, 4, 6, 5, 7, 33, 32, 30, 31, 29, 28]]

def rpL : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34],
  [2, 1, 0, 3, 5, 4, 6, 8, 7, 9, 10, 12, 11, 13, 14, 15, 17, 16, 18, 19, 20, 21, 27, 26, 25, 24, 23, 22, 28, 29, 30, 31, 33, 32, 34],
  [0, 4, 13, 3, 1, 5, 6, 7, 10, 11, 8, 9, 12, 2, 14, 15, 16, 21, 22, 23, 24, 17, 18, 19, 20, 25, 26, 27, 28, 29, 30, 32, 31, 33, 34],
  [2, 5, 13, 3, 1, 4, 6, 8, 10, 12, 7, 9, 11, 0, 14, 15, 17, 21, 27, 26, 25, 16, 18, 19, 20, 24, 23, 22, 28, 29, 30, 33, 31, 32, 34],
  [13, 4, 0, 3, 5, 1, 6, 10, 7, 11, 8, 12, 9, 2, 14, 15, 21, 16, 22, 23, 24, 17, 27, 26, 25, 20, 19, 18, 28, 29, 30, 32, 33, 31, 34],
  [13, 5, 2, 3, 4, 1, 6, 10, 8, 12, 7, 11, 9, 0, 14, 15, 21, 17, 27, 26, 25, 16, 22, 23, 24, 20, 19, 18, 28, 29, 30, 33, 32, 31, 34],
  [0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11, 12, 14, 13, 18, 16, 17, 15, 19, 20, 28, 22, 25, 26, 23, 24, 27, 21, 29, 31, 30, 32, 33, 34],
  [2, 1, 0, 3, 8, 7, 9, 5, 4, 6, 10, 12, 11, 14, 13, 18, 17, 16, 15, 19, 20, 28, 27, 24, 23, 26, 25, 22, 21, 29, 31, 30, 33, 32, 34],
  [0, 4, 13, 3, 7, 10, 11, 1, 5, 6, 8, 9, 12, 14, 2, 22, 16, 21, 15, 23, 24, 28, 18, 25, 26, 19, 20, 27, 17, 29, 32, 30, 31, 33, 34],
  [2, 5, 13, 3, 8, 10, 12, 1, 4, 6, 7, 9, 11, 14, 0, 27, 17, 21, 15, 26, 25, 28, 18, 24, 23, 19, 20, 22, 16, 29, 33, 30, 31, 32, 34],
  [13, 4, 0, 3, 10, 7, 11, 5, 1, 6, 8, 12, 9, 14, 2, 22, 21, 16, 15, 23, 24, 28, 27, 20, 19, 26, 25, 18, 17, 29, 32, 30, 33, 31, 34],
  [13, 5, 2, 3, 10, 8, 12, 4, 1, 6, 7, 11, 9, 14, 0, 27, 21, 17, 15, 26, 25, 28, 22, 20, 19, 23, 24, 18, 16, 29, 33, 30, 32, 31, 34],
  [0, 7, 14, 3, 1, 8, 9, 4, 10, 11, 5, 6, 12, 2, 13, 18, 16, 28, 22, 25, 26, 17, 15, 19, 20, 23, 24, 27, 21, 29, 31, 32, 30, 33, 34],
  [2, 8, 14, 3, 1, 7, 9, 5, 10, 12, 4, 6, 11, 0, 13, 18, 17, 28, 27, 24, 23, 16, 15, 19, 20, 26, 25, 22, 21, 29, 31, 33, 30, 32, 34],
  [0, 7, 14, 3, 4, 10, 11, 1, 8, 9, 5, 6, 12, 13, 2, 22, 16, 28, 18, 25, 26, 21, 15, 23, 24, 19, 20, 27, 17, 29, 32, 31, 30, 33, 34],
  [2, 8, 14, 3, 5, 10, 12, 1, 7, 9, 4, 6, 11, 13, 0, 27, 17, 28, 18, 24, 23, 21, 15, 26, 25, 19, 20, 22, 16, 29, 33, 31, 30, 32, 34],
  [13, 10, 14, 3, 4, 7, 11, 5, 8, 12, 1, 6, 9, 0, 2, 22, 21, 28, 27, 20, 19, 16, 15, 23, 24, 26, 25, 18, 17, 29, 32, 33, 30, 31, 34],
  [13, 10, 14, 3, 5, 8, 12, 4, 7, 11, 1, 6, 9, 2, 0, 27, 21, 28, 22, 20, 19, 17, 15, 26, 25, 23, 24, 18, 16, 29, 33, 32, 30, 31, 34],
  [14, 7, 0, 3, 8, 1, 9, 10, 4, 11, 5, 12, 6, 2, 13, 18, 28, 16, 22, 25, 26, 17, 27, 24, 23, 20, 19, 15, 21, 29, 31, 32, 33, 30, 34],
  [14, 8, 2, 3, 7, 1, 9, 10, 5, 12, 4, 11, 6, 0, 13, 18, 28, 17, 27, 24, 23, 16, 22, 25, 26, 20, 19, 15, 21, 29, 31, 33, 32, 30, 34],
  [14, 7, 0, 3, 10, 4, 11, 8, 1, 9, 5, 12, 6, 13, 2, 22, 28, 16, 18, 25, 26, 21, 27, 20, 19, 24, 23, 15, 17, 29, 32, 31, 33, 30, 34],
  [14, 8, 2, 3, 10, 5, 12, 7, 1, 9, 4, 11, 6, 13, 0, 27, 28, 17, 18, 24, 23, 21, 22, 20, 19, 25, 26, 15, 16, 29, 33, 31, 32, 30, 34],
  [14, 10, 13, 3, 7, 4, 11, 8, 5, 12, 1, 9, 6, 0, 2, 22, 28, 21, 27, 20, 19, 16, 18, 25, 26, 24, 23, 15, 17, 29, 32, 33, 31, 30, 34],
  [14, 10, 13, 3, 8, 5, 12, 7, 4, 11, 1, 9, 6, 2, 0, 27, 28, 21, 22, 20, 19, 17, 18, 24, 23, 25, 26, 15, 16, 29, 33, 32, 31, 30, 34]]

def invL : List ℕ := [0, 1, 2, 4, 3, 5, 6, 7, 12, 18, 13, 19, 8, 10, 14, 20, 16, 22, 9, 11, 15, 21, 17, 23]

def A (k i : ℕ) : ℤ := (formsL.getD k []).getD i 0
def R (j i : ℕ) : ℤ := (raysL.getD j []).getD i 0
def pp (σ i : ℕ) : ℕ := (permL.getD σ []).getD i 0
def fp (σ s : ℕ) : ℕ := (fpL.getD σ []).getD s 0
def rp (σ j : ℕ) : ℕ := (rpL.getD σ []).getD j 0
def inv (σ : ℕ) : ℕ := invL.getD σ 0

def dotN : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => dotN n f + f n

def AR (k j : ℕ) : ℤ := dotN 15 (fun i => A k i * R j i)

lemma ray_IR : ∀ j < 35, ∀ k < 34, 0 ≤ AR k j := by decide

lemma perm_data : ∀ σ < 24, inv σ < 24 ∧
    (∀ i < 15, pp σ i < 15 ∧ pp (inv σ) (pp σ i) = i ∧ pp σ (pp (inv σ) i) = i) ∧
    (∀ s < 34, fp σ s < 34 ∧ ∀ i < 15, A (fp σ s) (pp σ i) = A s i) ∧
    (∀ j < 35, rp σ j < 35 ∧ ∀ i < 15, R (rp σ j) i = R j (pp σ i)) := by decide

/-! ### Real vectors, forms, rays -/

abbrev V := ℕ → ℝ

def form (k : ℕ) (x : V) : ℝ := ∑ i ∈ range 15, (A k i : ℝ) * x i

def IR (x : V) : Prop := ∀ k < 34, 0 ≤ form k x

/-- Nonnegative combinations of the 35 rays (only coordinates `< 15` matter). -/
inductive GenV : V → Prop
  | zero (x : V) : (∀ i < 15, x i = 0) → GenV x
  | add (y x : V) (j : ℕ) (hj : j < 35) (t : ℝ) (ht : 0 ≤ t) :
      GenV y → (∀ i < 15, x i = y i + t * R j i) → GenV x

lemma GenV.congr {x y : V} (hy : GenV y) (h : ∀ i < 15, x i = y i) : GenV x :=
  GenV.add y x 0 (by norm_num) 0 le_rfl hy (fun i hi => by rw [h i hi]; ring)

lemma dotN_cast (n : ℕ) (f : ℕ → ℤ) : ((dotN n f : ℤ) : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [dotN]
  | succ n ih => simp [dotN, Finset.sum_range_succ, ih]

lemma form_sub_ray (k j : ℕ) (x : V) (t : ℝ) :
    form k (fun i => x i - t * R j i) = form k x - t * AR k j := by
  simp only [form, AR, dotN_cast, mul_sub, Finset.sum_sub_distrib, mul_finsetSum]
  congr 1; apply Finset.sum_congr rfl; intro i _; push_cast; ring

/-! ### Peeling one ray -/

theorem peel (x : V) (hx : IR x) (j : ℕ) (hj : j < 35) (hpos : ∃ k < 34, 0 < AR k j) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ k < 34, 0 < AR k j ∧ IR (fun i => x i - t * R j i) ∧
      form k (fun i => x i - t * R j i) = 0 := by
  classical
  set C := (range 34).filter (fun k => 0 < AR k j) with hCdef
  have hC : C.Nonempty := by
    obtain ⟨k, hk, hk'⟩ := hpos; exact ⟨k, by simp [C, hk, hk']⟩
  obtain ⟨k, hkC, hmin⟩ := C.exists_min_image (fun k => form k x / AR k j) hC
  simp only [C, mem_filter, mem_range] at hkC hmin
  have hkpos : (0:ℝ) < AR k j := by exact_mod_cast hkC.2
  refine ⟨form k x / AR k j, div_nonneg (hx k hkC.1) hkpos.le, k, hkC.1, hkC.2, ?_, ?_⟩
  · intro s hs
    rw [form_sub_ray]
    rcases (ray_IR j hj s hs).lt_or_eq with h | h
    · have h1 := hmin s ⟨hs, h⟩
      have hspos : (0:ℝ) < AR s j := by exact_mod_cast h
      have h2 := (le_div_iff₀ hspos).mp h1
      linarith
    · rw [← h]; simp only [Int.cast_zero, mul_zero, sub_zero]; exact hx s hs
  · rw [form_sub_ray, div_mul_cancel₀ _ hkpos.ne', sub_self]

theorem peel_face (Z : List ℕ) (j : ℕ) (hj : j < 35) (hrZ : ∀ s ∈ Z, AR s j = 0)
    (hpos : ∃ k < 34, 0 < AR k j)
    (children : ∀ k < 34, 0 < AR k j → ∀ y : V, IR y → (∀ s ∈ Z, form s y = 0) →
      form k y = 0 → GenV y)
    (x : V) (hx : IR x) (hz : ∀ s ∈ Z, form s x = 0) : GenV x := by
  obtain ⟨t, ht, k, hk, hkpos, hIR, hk0⟩ := peel x hx j hj hpos
  have hy := children k hk hkpos _ hIR
    (fun s hs => by rw [form_sub_ray, hrZ s hs, hz s hs]; simp) hk0
  exact GenV.add _ x j hj t ht hy (fun i _ => by ring)

/-! ### Farkas certificates for derived zeros -/

def combo : List (ℕ × ℤ) → ℕ → ℤ
  | [], _ => 0
  | p :: L, i => p.2 * A p.1 i + combo L i

def comboR : List (ℕ × ℤ) → V → ℝ
  | [], _ => 0
  | p :: L, x => p.2 * form p.1 x + comboR L x

lemma comboR_eq (L : List (ℕ × ℤ)) (x : V) :
    comboR L x = ∑ i ∈ range 15, (combo L i : ℝ) * x i := by
  induction L with
  | nil => simp [comboR, combo]
  | cons p L ih =>
    simp only [comboR, combo]
    rw [ih, form, mul_finsetSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; push_cast; ring

lemma comboR_nonneg (L : List (ℕ × ℤ)) (x : V) (hx : IR x)
    (hL : ∀ p ∈ L, p.1 < 34 ∧ 0 ≤ p.2) : 0 ≤ comboR L x := by
  induction L with
  | nil => simp [comboR]
  | cons p L ih =>
    simp only [comboR]
    have h1 := hL p (by simp)
    have h2 := ih (fun q hq => hL q (by simp [hq]))
    have h3 := hx p.1 h1.1
    have h4 : (0:ℝ) ≤ p.2 := by exact_mod_cast h1.2
    nlinarith

lemma comboR_zero (L : List (ℕ × ℤ)) (x : V) (S : List ℕ) (hS : ∀ s ∈ S, form s x = 0)
    (hL : ∀ p ∈ L, p.1 ∈ S) : comboR L x = 0 := by
  induction L with
  | nil => simp [comboR]
  | cons p L ih =>
    simp only [comboR]
    rw [hS p.1 (hL p (by simp)), ih (fun q hq => hL q (by simp [hq]))]; ring

abbrev Cert := ℕ × List (ℕ × ℤ) × List (ℕ × ℤ)

def checkCert (S : List ℕ) (t : ℕ) (c : Cert) : Bool :=
  decide (0 < c.1) && decide (t < 34) &&
  c.2.1.all (fun p => decide (p.1 < 34) && decide (0 ≤ p.2)) &&
  c.2.2.all (fun p => decide (p.1 ∈ S)) &&
  (List.range 15).all (fun i => decide ((c.1 : ℤ) * A t i + combo c.2.1 i = combo c.2.2 i))

theorem cert_sound {S : List ℕ} {t : ℕ} {c : Cert} (h : checkCert S t c = true)
    {x : V} (hx : IR x) (hS : ∀ s ∈ S, form s x = 0) : form t x = 0 := by
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨hc, ht⟩, hν⟩, hμ⟩, hid⟩ := h
  have key : (c.1 : ℝ) * form t x + comboR c.2.1 x = comboR c.2.2 x := by
    rw [comboR_eq, comboR_eq, form, mul_finsetSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    have h' : ((c.1 : ℤ) * A t i + combo c.2.1 i : ℤ) = combo c.2.2 i :=
      hid i (mem_range.mp hi)
    have h'' : ((c.1 : ℝ) * (A t i : ℝ) + (combo c.2.1 i : ℝ)) = (combo c.2.2 i : ℝ) := by
      exact_mod_cast h'
    rw [← h'']; ring
  have h1 := comboR_nonneg _ x hx hν
  have h2 := comboR_zero _ x S hS hμ
  have h3 := hx t ht
  have hc' : (0:ℝ) < c.1 := by exact_mod_cast hc
  nlinarith

/-! ### Relabelling the four base elements -/

def permV (σ : ℕ) (x : V) : V := fun i => x (pp σ i)

lemma form_perm {σ : ℕ} (hσ : σ < 24) {s : ℕ} (hs : s < 34) (x : V) :
    form s (permV σ x) = form (fp σ s) x := by
  obtain ⟨_, hpi, hfp, _⟩ := perm_data σ hσ
  unfold form permV
  rw [show ∑ i ∈ range 15, (A s i : ℝ) * x (pp σ i) =
      ∑ i ∈ range 15, (A (fp σ s) (pp σ i) : ℝ) * x (pp σ i) from
    Finset.sum_congr rfl (fun i hi => by rw [(hfp s hs).2 i (mem_range.mp hi)])]
  exact Finset.sum_nbij' (pp σ) (pp (inv σ))
    (fun i hi => mem_range.mpr (hpi i (mem_range.mp hi)).1)
    (fun i hi => mem_range.mpr ((perm_data (inv σ) (perm_data σ hσ).1).2.1 i
      (mem_range.mp hi)).1)
    (fun i hi => (hpi i (mem_range.mp hi)).2.1)
    (fun i hi => (hpi i (mem_range.mp hi)).2.2)
    (fun i _ => rfl)

lemma IR_perm {σ : ℕ} (hσ : σ < 24) {x : V} (hx : IR x) : IR (permV σ x) := fun s hs => by
  rw [form_perm hσ hs]; exact hx _ ((perm_data σ hσ).2.2.1 s hs).1

lemma GenV_perm {σ : ℕ} (hσ : σ < 24) {x : V} (hx : GenV x) : GenV (permV σ x) := by
  obtain ⟨_, hpi, _, hrp⟩ := perm_data σ hσ
  induction hx with
  | zero x h0 => exact GenV.zero _ (fun i hi => h0 _ (hpi i hi).1)
  | add y x j hj t ht _ hxy ih =>
    refine GenV.add (permV σ y) (permV σ x) (rp σ j) (hrp j hj).1 t ht ih (fun i hi => ?_)
    simp only [permV]; rw [hxy _ (hpi i hi).1, (hrp j hj).2 i hi]

lemma GenV_of_perm {σ : ℕ} (hσ : σ < 24) {x : V} (hx : GenV (permV σ x)) : GenV x := by
  have h := GenV_perm (perm_data σ hσ).1 hx
  refine h.congr (fun i hi => ?_)
  simp only [permV]; rw [((perm_data σ hσ).2.1 i hi).2.2]

def checkEdge (σ : ℕ) (S Zc : List ℕ) (certs : List (ℕ × Cert)) : Bool :=
  decide (σ < 24) && Zc.all (fun s => decide (s < 34)) &&
  Zc.all (fun s => decide (fp σ s ∈ S) || certs.any (fun p => p.1 == s)) &&
  certs.all (fun p => checkCert S (fp σ p.1) p.2)

/-- Pass from a face to a relabelled child face, deriving the child's zero forms. -/
theorem edge (σ : ℕ) (S Zc : List ℕ) (certs : List (ℕ × Cert))
    (hcheck : checkEdge σ S Zc certs = true)
    (child : ∀ x : V, IR x → (∀ s ∈ Zc, form s x = 0) → GenV x)
    (y : V) (hy : IR y) (hS : ∀ s ∈ S, form s y = 0) : GenV y := by
  simp only [checkEdge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, beq_iff_eq] at hcheck
  obtain ⟨⟨⟨hσ, hZ⟩, hcov⟩, hc⟩ := hcheck
  apply GenV_of_perm hσ
  refine child _ (IR_perm hσ hy) (fun s hs => ?_)
  rw [form_perm hσ (hZ s hs)]
  rcases hcov s hs with hmem | ⟨p, hp, rfl⟩
  · exact hS _ hmem
  · exact cert_sound (hc p hp) hy hS

lemma lt34_cases (k : ℕ) (hk : k < 34) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 := by omega

/-- Derive every form's vanishing from a generating list of zero forms. -/
theorem all_zero_of (S : List ℕ) (certs : List (ℕ × Cert))
    (hcheck : ((List.range 34).all (fun s => decide (s ∈ S) || certs.any (fun p => p.1 == s)) &&
      certs.all (fun p => checkCert S p.1 p.2)) = true)
    (x : V) (hx : IR x) (hS : ∀ s ∈ S, form s x = 0) : ∀ s < 34, form s x = 0 := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, beq_iff_eq, List.mem_range] at hcheck
  intro s hs
  rcases hcheck.1 s hs with hmem | ⟨p, hp, rfl⟩
  · exact hS _ hmem
  · exact cert_sound (hcheck.2 p hp) hx hS

/-- The zero face: all forms vanish, so the vector is zero. -/
theorem face_zero_of (cs : List (ℕ × List (ℕ × ℤ)))
    (hcheck : (List.range 15).all (fun e => cs.any (fun p => p.1 == e &&
      p.2.all (fun q => decide (q.1 < 34)) &&
      (List.range 15).all (fun i => decide (combo p.2 i = if i = e then 1 else 0)))) = true)
    (x : V) (hz : ∀ s < 34, form s x = 0) : GenV x := by
  refine GenV.zero x (fun e he => ?_)
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hcheck
  obtain ⟨p, _, ⟨rfl, hlt⟩, hid⟩ := hcheck e he
  have h0 := comboR_zero p.2 x (List.range 34) (fun s hs => hz s (List.mem_range.mp hs))
    (fun q hq => List.mem_range.mpr (hlt q hq))
  rw [comboR_eq] at h0
  rw [← h0, Finset.sum_eq_single p.1]
  · rw [hid p.1 he]; simp
  · intro i hi hne; rw [hid i (mem_range.mp hi), if_neg hne]; simp
  · intro h; exact absurd (mem_range.mpr he) h

end Cone
end BookConjecture
