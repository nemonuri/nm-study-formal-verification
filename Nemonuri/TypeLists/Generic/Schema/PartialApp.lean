module

public import Nemonuri.TypeLists.Generic.Schema.Basic

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists

universe u u2

namespace Generic.Schema

/-
inductive Explicit {arity: Nat} (gs: Generic.Schema arity) (Ty: Type u) (tys: List (Type u)) : List (TypeIndex Ty tys) → Sort _ where
  | init : Explicit gs Ty tys []
  | specialize (its: List (TypeIndex Ty tys)) (req: its.length < arity) (it: TypeIndex Ty tys)
        : Explicit gs Ty tys its → Explicit gs Ty tys (it::its)
-/
--List (TypeIndex Ty tys)

inductive PartialApp {arity: Nat} (gs: Generic.Schema arity) (Ty: Type u) (tys: List (Type u)) : Nat → Type _ where
  | init : PartialApp gs Ty tys 0
  | specialize (i: Nat) (req: i < arity) (it: TypeIndex Ty tys) : PartialApp gs Ty tys i → PartialApp gs Ty tys (i+1)

namespace PartialApp

def toTypeIndexList {arity: Nat} {gs: Generic.Schema arity} {Ty: Type u} {tys: List (Type u)} {appCount: Nat} : PartialApp gs Ty tys appCount → List (TypeIndex Ty tys)
  | .init => []
  | .specialize _ _ it pa => it::(toTypeIndexList pa)

theorem toTypeIndexList_length {arity: Nat} {gs: Generic.Schema arity} {Ty: Type u} {tys: List (Type u)} {appCount: Nat} (pa: PartialApp gs Ty tys appCount)
  : pa.toTypeIndexList.length = appCount := by
  rcases pa with _ | ⟨_,_,_,pa⟩
  · dsimp [toTypeIndexList]
  · simp [toTypeIndexList]
    exact toTypeIndexList_length pa

end PartialApp


abbrev FullApp {arity: Nat} (gs: Generic.Schema arity) (Ty: Type u) (tys: List (Type u)) : Type _ := PartialApp gs Ty tys arity

variable {arity: Nat} {gs: Generic.Schema arity} {Ty: Type u} {tys: List (Type u)}

@[defeq]
theorem fullApp_def : (FullApp gs Ty tys) = (PartialApp gs Ty tys arity) := rfl





namespace FullApp

def partialApp (fa: FullApp gs Ty tys) : PartialApp gs Ty tys arity := fa

def ofPartialApp (pa: PartialApp gs Ty tys arity) : FullApp gs Ty tys := pa

def toTypeIndexVector (fa: FullApp gs Ty tys) : Vector (TypeIndex Ty tys) arity :=
  ⟨⟨PartialApp.toTypeIndexList fa⟩, PartialApp.toTypeIndexList_length fa⟩

abbrev ToType (fa: FullApp gs Ty tys) : Sort _ := gs.ToType fa.toTypeIndexVector


end FullApp


end Generic.Schema




end Nemonuri.TypeLists

end
