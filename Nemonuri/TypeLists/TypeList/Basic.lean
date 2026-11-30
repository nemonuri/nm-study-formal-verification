module


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists

universe u

inductive TypeList (Ty: Type u) (tys: List (Type u)) where | mk

namespace TypeList

variable {Ty: Type u} {tys: List (Type u)}

def length (_: TypeList Ty tys) : Nat := tys.length + 1

def cons (Ty0: Type u) (_: TypeList Ty tys) : TypeList Ty0 (Ty::tys) := .mk

def tail {Ty0: Type u} (_: TypeList Ty0 (Ty::tys)) : TypeList Ty tys := .mk

instance : Subsingleton (TypeList Ty tys) where
  allEq _ _ := rfl

instance : Inhabited (TypeList Ty tys) where
  default := .mk

def HeadType (_: TypeList Ty tys) : Type u := Ty

def TailTypes (_: TypeList Ty tys) : List (Type u) := tys

end TypeList

end Nemonuri.TypeLists

end
