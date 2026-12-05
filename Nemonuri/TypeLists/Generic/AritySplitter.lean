module


public import Nemonuri.TypeLists.Generic.Basic

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic

universe u u2

inductive AritySplitter (Ty: Type u) (tys: List (Type u)) : Nat → Type _ where
  | zero (α: Sort u2) : AritySplitter Ty tys 0
  | succ (arity: Nat) (f: TypeIndex Ty tys → AritySplitter Ty tys arity) : AritySplitter Ty tys (arity+1)

namespace AritySplitter


def toGeneric {Ty: Type u} {tys: List (Type u)} {arity: Nat} : AritySplitter Ty tys arity → Generic Ty tys arity
  | .zero α => .zero α
  | .succ arity f => .succ (fun ti => (f ti).toGeneric)

end AritySplitter


def splitArity {Ty: Type u} {tys: List (Type u)} {arity: Nat} (gn: Generic Ty tys arity) : AritySplitter Ty tys arity :=
  gn.recZeroSuccOn (fun α => AritySplitter.zero α)
                   (fun arity _ sp => AritySplitter.succ arity sp)


mutual

variable {Ty1 Ty2: Type u} {tys: List (Type u)}


def tailFun {arity: Nat} (f: TypeIndex Ty1 (Ty2::tys) → Generic Ty1 (Ty2::tys) arity) (arg: TypeIndex Ty2 tys) : Generic Ty2 tys arity :=
  (f (arg.consType Ty1)).tail


def tail {arity: Nat} (gn: Generic Ty1 (Ty2::tys) arity) : Generic Ty2 tys arity :=
  match gn.splitArity with
  | .zero α => .zero α
  | .succ arity f => Generic.succ (tailFun (fun ti => (f ti).toGeneric))

end


/-
mutual

variable {Ty1 Ty2: Type u} {tys: List (Type u)}

def head {arity: Nat} (gn: Generic Ty1 (Ty2::tys) arity) (arg: TypeIndex Ty1 (Ty2::tys)) : Generic Ty2 tys arity :=




end
-/

/-
structure Head (Ty1 Ty2: Type u) (tys: List (Type u)) (arity: Nat) where
  get (idx: Fin arity) : Generic.{u, u2} Ty2 tys arity
-/


end Nemonuri.TypeLists.Generic

end
