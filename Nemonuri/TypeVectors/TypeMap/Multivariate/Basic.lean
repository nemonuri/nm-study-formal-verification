module



public import Nemonuri.TypeVectors.Basic
public import Nemonuri.TypeVectors.TypeMap.Univariate.Basic
public import Mathlib.Data.Vector.Basic


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeVectors

inductive MvTypeMap.{u, u2} {n: ℕ} (tyv: TypeVec.{u} n) : ℕ → Type _ where
  | zero : Type u2 → MvTypeMap tyv 0
  | succ {arity: ℕ} (cont: TypeIndex tyv → MvTypeMap tyv arity) : MvTypeMap tyv (arity+1)


/-
structure MvTypeMap.{u, u2} (arity: ℕ) {n: ℕ} (tyv: TypeVec.{u} n) where
  ToType: List.Vector (TypeIndex tyv) arity → Type u2
-/
universe u u2

namespace MvTypeMap

variable {n: ℕ} {tyv: TypeVec.{u} n}

def ToType : MvTypeMap tyv 0 → Type u2
  | .zero α => α

def toTypeMap : (MvTypeMap tyv 1) → TypeMap tyv
  | .succ cont => ⟨fun ti => (cont ti).ToType⟩

def drop {arity: ℕ} (mtm: MvTypeMap tyv (arity+1)) : MvTypeMap tyv arity :=
  match arity, mtm with
  | 0, .succ cont => .zero ((ti: TypeIndex tyv) → (cont ti).ToType)
  | _+1, .succ cont => .succ (fun ti => drop (cont ti))

/-
def last {arity: ℕ} (mtm: MvTypeMap tyv (arity+1)) : TypeMap tyv :=
  match arity, mtm with
  | 0, .succ cont => ⟨fun ti => (cont ti).ToType⟩
-/

/-
def drop : MvTypeMap tyv (n+1) → MvTypeMap tyv n
  | .succ cont =>
-/

end MvTypeMap

end Nemonuri.TypeVectors

end
