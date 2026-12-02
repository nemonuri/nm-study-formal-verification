module


public import Nemonuri.TypeLists.Generic.Basic
--public import Nemonuri.TypeLists.Generic.Schema.Basic


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic

universe u u2

variable {Ty: Type u} {tys: List (Type u)} {arity: Nat}


structure Constructor (gn: Generic Ty tys arity) where
  construct (args: List.Vector (TypeIndex Ty tys) arity) : gn.ToType args

/-
structure Constructor (gns: Generic.Schema arity) where
  construct (args: Vector (TypeIndex Ty tys) arity) : gns.ToType args
-/

namespace Constructor

def zero (gn: Generic Ty tys 0) (a: gn.ToType (List.Vector.nil)) : Constructor gn := ⟨fun x => a |> cast (by congr; exact Subsingleton.elim _ _)⟩




def generalize (f1: TypeIndex Ty tys → List.Vector (TypeIndex Ty tys) arity → Sort u2)
               (f2: (arg: TypeIndex Ty tys) → (args: List.Vector (TypeIndex Ty tys) arity) → f1 arg args)
               (args: List.Vector (TypeIndex Ty tys) (arity+1)) : f1 (args.head) (args.tail) :=
  f2 (args.head) (args.tail)


def succ (f1: TypeIndex Ty tys → Generic Ty tys arity) (f2: (ti: TypeIndex Ty tys) → Constructor (f1 ti)) : Constructor (Generic.succ f1) :=
  ⟨generalize (fun ti => (f1 ti).ToType) (fun ti => (f2 ti).construct)⟩


/-
def specialize (f: Vector (TypeIndex Ty tys) arity → Sort u2) (ti: TypeIndex Ty tys) (args: (Vector (TypeIndex Ty tys) (arity - 1))) : Sort u2 :=
  match arity with
  | 0 => f args
  | arity+1 => f ⟨⟨ti::args.toList⟩, by simp⟩
-/

def specialize (f1: List.Vector (TypeIndex Ty tys) (arity+1) → Sort u2) (f2: (args: List.Vector (TypeIndex Ty tys) (arity+1)) → f1 args)
               (arg: TypeIndex Ty tys) (args: (List.Vector (TypeIndex Ty tys) (arity)))
               : f1 (arg ::ᵥ args) :=
  f2 (arg ::ᵥ args)


def pred (gn: Generic Ty tys arity) (ct: Constructor gn) (arg: TypeIndex Ty tys) : Constructor (gn.pred arg) :=
  match arity with
  | 0 => ct
  | _+1 => ⟨specialize gn.ToType ct.construct arg⟩



end Constructor



end Nemonuri.TypeLists.Generic

end
