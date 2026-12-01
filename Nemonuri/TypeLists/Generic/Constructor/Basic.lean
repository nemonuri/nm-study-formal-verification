module


public import Nemonuri.TypeLists.Generic.Basic
public import Nemonuri.TypeLists.Generic.Schema.Basic


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic

universe u u2

variable {Ty: Type u} {tys: List (Type u)} {arity: Nat}

/-
structure Constructor (gn: Generic Ty tys arity) where
  construct (args: Vector (TypeIndex Ty tys) arity) : gn.ToType args
-/

structure Constructor (gns: Generic.Schema arity) where
  construct (args: Vector (TypeIndex Ty tys) arity) : gns.ToType args



end Nemonuri.TypeLists.Generic

end
