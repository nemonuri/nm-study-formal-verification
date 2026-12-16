module


public import Nemonuri.Interleaver.Multivariate.Box
public import Mathlib.CategoryTheory.Monoidal.Category


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.MvInterleaver

universe u

def MonCat : List (Interleaver.Cat.{u}) → Type (u+1)
  | [] => PUnit
  | cat::cats => Box (cat::cats)

/-
inductive MonCat : List (Interleaver.Cat.{u}) → Type (u+1) where
  | unit : MonCat []
-/

end Nemonuri.MvInterleaver

end
