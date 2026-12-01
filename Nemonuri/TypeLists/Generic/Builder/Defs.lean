module


public meta import Nemonuri.TypeLists.Generic.Attributes
public import Nemonuri.TypeLists.Generic.Basic



@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic

universe u u2

set_option genSizeOfSpec false in
inductive Builder (Ty: Type u) (tys: List (Type u)) where
  | empty : Builder Ty tys
  | sort : Sort u2 → Builder Ty tys
  | fn : (TypeIndex Ty tys → Builder Ty tys) → Builder Ty tys

namespace Builder

def ToType {Ty: Type u} {tys: List (Type u)} (bd: Builder Ty tys) (args: List (TypeIndex Ty tys)) : Sort u2 :=
  match bd, args with
  | .empty, [] | .empty, _::_ => PEmpty
  | .sort S, [] => S
  | .sort _, _::_ => PEmpty
  | .fn app, ti::tis => ToType (app ti) tis
  | .fn _, [] => PEmpty

variable {Ty: Type u} {tys: List (Type u)}

@[infer_build_nonempty]
theorem empty_toType_eq_PEmpty {args} : (Builder.empty: Builder Ty tys).ToType args = PEmpty := by
  rcases args <;> dsimp [ToType]

@[defeq, infer_build_nonempty]
theorem sort_nil_toType_eq_self {S} : (Builder.sort S: Builder Ty tys).ToType [] = S := rfl

@[defeq, infer_build_nonempty]
theorem sort_cons_toType_eq_PEmpty {arg: TypeIndex Ty tys} {args: List (TypeIndex Ty tys)} : (Builder.empty: Builder Ty tys).ToType (arg::args) = PEmpty := rfl



def build (bd: Builder Ty tys) (arity: Nat) : Generic Ty tys arity where
  ToType args := bd.ToType args.toList



end Builder

end Nemonuri.TypeLists.Generic

end
