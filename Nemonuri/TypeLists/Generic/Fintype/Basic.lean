module

public import Nemonuri.TypeLists.Generic.Basic
public import Nemonuri.TypeLists.TypeIndex.FinEnum
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic

universe u u2

variable {Ty: Type u} {tys: List (Type u)} {arity: Nat}


theorem card_of_domain : Fintype.card (List.Vector (TypeIndex Ty tys) arity) = (tys.length + 1) ^ arity := by
  simp
  dsimp only [Fintype.card, Finset.univ, Fintype.elems]
  simp
  dsimp only [FinEnum.card]
  congr
  rw [TypeList.range_length]
  dsimp [TypeList.length]

def cardOfDomainDiff (len arity: Nat) : Nat := ((len + 1) ^ arity) - (len ^ arity)

theorem cardOfDomainDiff_def (len arity: Nat) : cardOfDomainDiff len arity = ((len + 1) ^ arity) - (len ^ arity) := rfl

theorem cardOfDomainDiff_of_arity_zero (len: Nat) : cardOfDomainDiff len 0 = 0 := by
  dsimp [cardOfDomainDiff]

theorem cardOfDomainDiff_of_arity_one (len: Nat) : cardOfDomainDiff len 1 = 1 := by
  dsimp [cardOfDomainDiff]
  simp

theorem cardOfDomainDiff_of_arity_two (len: Nat) : cardOfDomainDiff len 2 = ((len * 2) + 1) := by
  dsimp [cardOfDomainDiff]
  simp [Nat.pow_add_one, Nat.add_mul, Nat.mul_add]
  generalize len * len = len2
  omega

theorem cardOfDomainDiff_of_arity_three (len: Nat) : cardOfDomainDiff len 3 = ((len^2) * 3) + (len * 3) + 1 := by
  dsimp [cardOfDomainDiff]
  conv => lhs; simp [Nat.pow_add_one, Nat.add_mul, Nat.mul_add]
  generalize len * len * len = len3
  have lm1 : (len^2) = len*len := by dsimp only [HPow.hPow, Pow.pow, Monoid.npow, NatPow.pow, Nat.pow]; simp
  simp [lm1]
  generalize lm2: len * len = len2
  omega




end Nemonuri.TypeLists.Generic

end
