module


public import Nemonuri.TypeLists.TypeIndex.Basic


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists

universe u u2


structure Generic (Ty: Type u) (tys: List (Type u)) (arity: Nat) where
  ofType ::
  ToType (args: Vector (TypeIndex Ty tys) arity) : Sort u2

namespace Generic

variable {Ty: Type u} {tys: List (Type u)} {arity: Nat}

protected def Nonempty (gn: Generic Ty tys arity) : Prop := ∀(args), Nonempty (gn.ToType args)

@[defeq]
theorem nonempty_def {gn: Generic Ty tys arity} : gn.Nonempty = ((args : Vector (TypeIndex Ty tys) arity) → Nonempty (gn.ToType args)) := rfl


end Generic

end Nemonuri.TypeLists

end
