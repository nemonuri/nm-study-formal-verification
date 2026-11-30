module

public import Nemonuri.TypeLists.IndexedType.GenericSchema.Basic

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.IndexedType

universe u u2

namespace GenericSchema

/-
inductive Explicit {arity: Nat} (gs: GenericSchema arity) (Ty: Type u) (tys: List (Type u)) : List (IndexedType Ty tys) → Sort _ where
  | init : Explicit gs Ty tys []
  | specialize (its: List (IndexedType Ty tys)) (req: its.length < arity) (it: IndexedType Ty tys)
        : Explicit gs Ty tys its → Explicit gs Ty tys (it::its)
-/
--List (IndexedType Ty tys)

inductive PartialApp {arity: Nat} (gs: GenericSchema arity) (Ty: Type u) (tys: List (Type u)) : Nat → Type _ where
  | init : PartialApp gs Ty tys 0
  | specialize (i: Nat) (req: i < arity) (it: IndexedType Ty tys) : PartialApp gs Ty tys i → PartialApp gs Ty tys (i+1)

namespace PartialApp

def toIndexedTypeList {arity: Nat} {gs: GenericSchema arity} {Ty: Type u} {tys: List (Type u)} {appCount: Nat} : PartialApp gs Ty tys appCount → List (IndexedType Ty tys)
  | .init => []
  | .specialize _ _ it pa => it::(toIndexedTypeList pa)

theorem toIndexedTypeList_length {arity: Nat} {gs: GenericSchema arity} {Ty: Type u} {tys: List (Type u)} {appCount: Nat} (pa: PartialApp gs Ty tys appCount)
  : pa.toIndexedTypeList.length = appCount := by
  rcases pa with _ | ⟨_,_,_,pa⟩
  · dsimp [toIndexedTypeList]
  · simp [toIndexedTypeList]
    exact toIndexedTypeList_length pa

end PartialApp


abbrev FullApp {arity: Nat} (gs: GenericSchema arity) (Ty: Type u) (tys: List (Type u)) : Type _ := PartialApp gs Ty tys arity

variable {arity: Nat} {gs: GenericSchema arity} {Ty: Type u} {tys: List (Type u)}

@[defeq]
theorem fullApp_def : (FullApp gs Ty tys) = (PartialApp gs Ty tys arity) := rfl





namespace FullApp

def partialApp (fa: FullApp gs Ty tys) : PartialApp gs Ty tys arity := fa

def ofPartialApp (pa: PartialApp gs Ty tys arity) : FullApp gs Ty tys := pa

def toIndexedTypeVector (fa: FullApp gs Ty tys) : Vector (IndexedType Ty tys) arity :=
  ⟨⟨PartialApp.toIndexedTypeList fa⟩, PartialApp.toIndexedTypeList_length fa⟩

abbrev ToType (fa: FullApp gs Ty tys) : Sort _ := gs.ToType fa.toIndexedTypeVector


end FullApp


end GenericSchema




end Nemonuri.TypeLists.IndexedType

end
