module


public import Nemonuri.TypeLists.Generic.Constructor.Basic
public import Nemonuri.TypeLists.Generic.Builder.Basic

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic.Constructor

universe u u2

variable {Ty: Type u} {tys: List (Type u)} {arity: Nat}

/-
set_option genSizeOfSpec false in
inductive Builder (Ty: Type u) (tys: List (Type u)) (bd: Generic.Builder Ty tys) : List (TypeIndex Ty tys) → Sort _ where
  | none (args: List (TypeIndex Ty tys)) : Builder Ty tys bd args
  | some ()
-/
/-
set_option genSizeOfSpec false in
inductive Builder (gns: Generic.Schema arity) (Ty: Type u) (tys: List (Type u)) where
  | empty : Builder gns Ty tys
  | elem : (gns.T) → Builder gns Ty tys
  | fn : (TypeIndex Ty tys → Builder gns Ty tys) → Builder gns Ty tys
-/


end Nemonuri.TypeLists.Generic.Constructor

end
