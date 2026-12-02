module


public import Nemonuri.TypeLists.TypeIndex.Basic
public import Mathlib.Data.Vector.Basic
public import Nemonuri.TypeLists.TypeIndex.Splitter


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists

universe u u2


structure Generic (Ty: Type u) (tys: List (Type u)) (arity: Nat) where
  ofType ::
  ToType (args: List.Vector (TypeIndex Ty tys) arity) : Sort u2

namespace Generic

variable {Ty: Type u} {tys: List (Type u)} {arity: Nat}

protected def Nonempty (gn: Generic Ty tys arity) : Prop := ∀(args), Nonempty (gn.ToType args)

@[defeq]
theorem nonempty_def {gn: Generic Ty tys arity} : gn.Nonempty = ((args : List.Vector (TypeIndex Ty tys) arity) → Nonempty (gn.ToType args)) := rfl

def zero (α: Sort u2) : Generic Ty tys 0 := ⟨fun _ => α⟩

theorem zero_eta (gn: Generic Ty tys 0) : zero (gn.ToType (List.Vector.nil)) = gn := by
  dsimp [zero]
  rcases gn
  dsimp
  congr
  apply funext
  rintro ⟨args, lm1⟩
  simp at lm1
  subst lm1
  rfl

def generalize (f: TypeIndex Ty tys → List.Vector (TypeIndex Ty tys) arity → Sort u2) (args: (List.Vector (TypeIndex Ty tys) (arity + 1))) : Sort u2 :=
  f (args.head) (args.tail)

def succ (f: TypeIndex Ty tys → Generic Ty tys arity) : Generic Ty tys (arity + 1) :=
  ⟨generalize (fun arg args2 => (f arg).ToType args2)⟩

def specialize (f: List.Vector (TypeIndex Ty tys) arity → Sort u2) (arg: TypeIndex Ty tys) (args: (List.Vector (TypeIndex Ty tys) (arity - 1))) : Sort u2 :=
  match arity with
  | 0 => f args
  | _+1 => f (arg ::ᵥ args) --⟨⟨arg::args.toList⟩, by simp⟩


def pred (gn: Generic Ty tys arity) (ti: TypeIndex Ty tys) : Generic Ty tys (arity - 1) :=
  ⟨specialize gn.ToType ti⟩

def one (f: TypeIndex Ty tys → Sort u2) : Generic Ty tys 1 := ⟨fun args => f args.head⟩

def two (f: TypeIndex Ty tys → TypeIndex Ty tys → Sort u2) : Generic Ty tys 2 := ⟨fun args => f args.head args.tail.head⟩

theorem specialize_generalize (f: List.Vector (TypeIndex Ty tys) (arity+1) → Sort u2) : generalize (specialize f) = f := by
  simp [funext_iff]
  intro args
  rcases args with ⟨args, lm1⟩
  rcases args with _ | ⟨arg,args⟩
  · simp at lm1
  · revert lm1
    simp
    intro lm1
    dsimp [generalize, specialize]
    congr

theorem specialize_generalize_apply (f: List.Vector (TypeIndex Ty tys) (arity+1) → Sort u2) (args: List.Vector (TypeIndex Ty tys) (arity+1))
  : generalize (specialize f) args = f args := by
  revert args
  simp only [← funext_iff]
  exact specialize_generalize f


theorem pred_succ (gn: Generic Ty tys (arity+1)) : (succ gn.pred) = gn := by
  rcases gn with ⟨f⟩
  dsimp [succ, pred]
  simp
  exact specialize_generalize f

@[elab_as_elim]
def recZeroSucc.{um}
  {motive: (arity: Nat) → Generic Ty tys arity → Sort um}
  (zero: (α: Sort u2) → motive 0 (.zero α))
  (succ: (arity: Nat) → (f: TypeIndex Ty tys → Generic Ty tys arity) → ((ti: TypeIndex Ty tys) → motive arity (f ti)) → motive (arity+1) (.succ f))
  (arity: Nat) (t: Generic Ty tys arity)
  : motive arity t :=
  match arity with
  | 0 => zero (t.ToType (List.Vector.nil)) |> cast (by congr; exact zero_eta _)
  | arity+1 =>
    succ arity t.pred (fun ti => recZeroSucc zero succ arity (t.pred ti)) |> cast (by congr; exact pred_succ _)

@[elab_as_elim]
def recZeroSuccOn.{um}
  {motive: (arity: Nat) → Generic Ty tys arity → Sort um}
  {arity: Nat} (t: Generic Ty tys arity)
  (zero: (α: Sort u2) → motive 0 (.zero α))
  (succ: (arity: Nat) → (f: TypeIndex Ty tys → Generic Ty tys arity) → ((ti: TypeIndex Ty tys) → motive arity (f ti)) → motive (arity+1) (.succ f))
  : motive arity t :=
  recZeroSucc zero succ arity t

/-
def consTypeZero (Ty0: Type u) (gn: Generic Ty tys 0) : Generic Ty0 (Ty::tys) 0 := ⟨fun _ => gn.ToType (.nil)⟩

def consTypeOne (Ty0: Type u) (gn1: Generic Ty0 tys 1) (gn2: Generic Ty tys 1) : Generic Ty0 (Ty::tys) 1 :=
  ⟨fun args =>
    match args with
    | ⟨[arg], _⟩ =>
    match arg.split with
    | .zero _ _ => gn1.ToType (default::ᵥ(.nil))
    | .succ _ _ _ sp => gn2.ToType ((sp.typeIndex)::ᵥ(.nil))⟩
-/

--def consTypeTwo (Ty0: Type u)

/-
def consType (Ty0: Type u) (gn1: Generic Ty0 [] arity) (gn2: Generic Ty tys arity) : Generic Ty0 (Ty::tys) arity :=
  ⟨go arity Ty0 Ty tys (gn1.ToType) (gn2.ToType)⟩
  where
    go (arity: Nat) (Ty0: Type u) (Ty: Type u) (tys: List (Type u)) (f1: List.Vector (TypeIndex Ty0 []) arity → Sort u2)
      (f2: List.Vector (TypeIndex Ty tys) arity → Sort u2) (args : List.Vector (TypeIndex Ty0 (Ty::tys)) arity) : Sort u2 :=
      match arity, args with
      | 0, ⟨[], _⟩ => f1 (.nil)
      | arity+1, ⟨arg::args, lm1⟩ =>
      match arg.split with
      | .zero _ _ => f1 (List.Vector.replicate (arity+1) default)
-/
/-
        arg.recZeroSuccOn (motive := fun Ty tys _ => (List.Vector (TypeIndex Ty tys) arity) → Sort u2)
          (fun _ _ _ => f1 (List.Vector.replicate (arity+1) default))
          (fun _ _ arity )
-/
        --(fun α => )


end Generic

end Nemonuri.TypeLists

end
