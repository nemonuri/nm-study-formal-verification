module

public import Nemonuri.TypeLists.Generic.Constructor.Basic
public import Nemonuri.TypeLists.Generic.AritySplitter


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic.Constructor

universe u u2

--variable {Ty: Type u} {tys: List (Type u)} {arity: Nat}


/-
@[elab_as_elim]
def recZeroSuccOn.{um}
  {motive: (arity: Nat) → (gn: Generic Ty tys arity) → Constructor gn → Sort um}
  {arity: Nat} {gn: Generic Ty tys arity} (t: Constructor gn)
  (zero: (α: Sort u2) → (a: α) → motive 0 (.zero α) (.zero (.zero α) a))
  (succ: (arity: Nat) → (Tf: TypeIndex Ty tys → Generic Ty tys arity) → (f: (ti: TypeIndex Ty tys) → Constructor (Tf ti)) →
         ((ti: TypeIndex Ty tys) → motive arity (Tf ti) (f ti)) → motive (arity+1) (.succ Tf) (.succ Tf f))
  : motive arity gn t :=
  recZeroSucc zero succ arity gn t
-/


inductive AritySplitter (Ty: Type u) (tys: List (Type u)) : (arity: Nat) → (Generic.AritySplitter Ty tys arity) → Type _ where
  | zero (α: Sort u2) (a: α) : AritySplitter Ty tys 0 (.zero α)
  | succ (arity: Nat) (Tf: TypeIndex Ty tys → Generic.AritySplitter Ty tys arity) (f: (ti: TypeIndex Ty tys) → AritySplitter Ty tys arity (Tf ti))
         : AritySplitter Ty tys (arity+1) (.succ arity Tf)

namespace AritySplitter

def toConstructor {Ty: Type u} {tys: List (Type u)} {arity: Nat} {gasp: Generic.AritySplitter Ty tys arity} (asp: AritySplitter Ty tys arity gasp) : Constructor gasp.toGeneric :=
  match gasp, asp with
  | .zero α, .zero _ a => .zero (.zero α) a
  | .succ arity Tf , .succ _ _ f => .succ (fun ti => (Tf ti).toGeneric) (fun ti => (f ti).toConstructor)


end AritySplitter



/-
def splitArity {Ty: Type u} {tys: List (Type u)} {arity: Nat} (gn: Generic Ty tys arity) : AritySplitter Ty tys arity :=
  gn.recZeroSuccOn (fun α => AritySplitter.zero α)
                   (fun arity _ sp => AritySplitter.succ arity sp)
-/

def splitArity {Ty: Type u} {tys: List (Type u)} {arity: Nat} {gn: Generic Ty tys arity} (gnc: Constructor gn) : AritySplitter Ty tys arity gn.splitArity :=
  gnc.recZeroSuccOn (motive := fun arity0 gn0 _ => AritySplitter Ty tys arity0 gn0.splitArity)
                    (fun α a => AritySplitter.zero α a)
                    (fun arity0 _ _ x => AritySplitter.succ arity0 _ x)


mutual

variable {Ty1 Ty2: Type u} {tys: List (Type u)}


def tailFun {arity: Nat} (Tf: TypeIndex Ty1 (Ty2::tys) → Generic Ty1 (Ty2::tys) arity) (f: (ti: TypeIndex Ty1 (Ty2::tys)) → Constructor (Tf ti))
            (arg: TypeIndex Ty2 tys) : Constructor (Generic.tailFun Tf arg) :=
  (f (arg.succ Ty1)).tail |> cast (by unfold Generic.tailFun; rfl)


def tail {arity: Nat} (gn: Generic Ty1 (Ty2::tys) arity) (gnc: Constructor gn) : Constructor gn.tail :=
  match h1: gn.splitArity, gnc.splitArity with
  | .zero α, .zero _ a => Constructor.zero (Generic.zero α: Generic Ty2 tys 0) a |> cast (by rename_i lm1 lm2; subst lm1; simp at lm2 h1; subst lm2; unfold Generic.tail; simp only [h1])
  | .succ arity Tf, .succ _ _ f => Constructor.succ _ (tailFun _ (fun ti => (f ti).toConstructor)) |> cast (by
    rename_i lm1 lm2
    subst lm1
    simp at lm2 h1
    subst lm2
    unfold Generic.tail
    simp only [h1])

end


end Nemonuri.TypeLists.Generic.Constructor

end
