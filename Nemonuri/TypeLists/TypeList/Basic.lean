module


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists

universe u

inductive TypeList (Ty: Type u) (tys: List (Type u)) : Prop where | mk

namespace TypeList

variable {Ty: Type u} {tys: List (Type u)}

variable (Ty tys) in
theorem of : TypeList Ty tys := .mk

def length (_: TypeList Ty tys) : Nat := tys.length + 1

theorem length_pos (tl: TypeList Ty tys) : 0 < tl.length := by dsimp [length]; exact Nat.zero_lt_succ _

instance (tl: TypeList Ty tys) : NeZero (tl.length) where
  out := Nat.ne_zero_of_lt tl.length_pos


def cons (Ty0: Type u) (_: TypeList Ty tys) : TypeList Ty0 (Ty::tys) := .mk

@[defeq]
theorem cons_length {Ty0: Type u} {tl: TypeList Ty tys} : (tl.cons Ty0).length = tl.length + 1 := by
  dsimp [length]

def tail {Ty0: Type u} (_: TypeList Ty0 (Ty::tys)) : TypeList Ty tys := .mk

@[defeq]
theorem tail_length {Ty0: Type u} (tl: TypeList Ty0 (Ty::tys)) : tl.length = tl.tail.length + 1 := by
  dsimp [length]

/-
instance : Subsingleton (TypeList Ty tys) where
  allEq _ _ := rfl
-/

instance : Inhabited (TypeList Ty tys) where
  default := .mk

def HeadType (_: TypeList Ty tys) : Type u := Ty

def TailTypes (_: TypeList Ty tys) : List (Type u) := tys

end TypeList

end Nemonuri.TypeLists

end
