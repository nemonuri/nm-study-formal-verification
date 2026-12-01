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

def zero (α: Sort u2) : Generic Ty tys 0 := ⟨fun _ => α⟩

theorem zero_eta (gn: Generic Ty tys 0) : zero (gn.ToType (#v[])) = gn := by
  dsimp [zero]
  rcases gn
  dsimp
  congr
  apply funext
  rintro ⟨⟨args⟩, lm1⟩
  simp at lm1
  subst lm1
  rfl

def generalize (f: TypeIndex Ty tys → Vector (TypeIndex Ty tys) arity → Sort u2) : (Vector (TypeIndex Ty tys) (arity + 1)) → Sort u2
  | ⟨⟨arg::args⟩, lm1⟩ => f arg ⟨⟨args⟩, by simpa using lm1⟩

def succ (f: TypeIndex Ty tys → Generic Ty tys arity) : Generic Ty tys (arity + 1) :=
  ⟨generalize (fun arg args2 => (f arg).ToType args2)⟩

def specialize (f: Vector (TypeIndex Ty tys) arity → Sort u2) (ti: TypeIndex Ty tys) (args: (Vector (TypeIndex Ty tys) (arity - 1))) : Sort u2 :=
  match arity with
  | 0 => f args
  | arity+1 => f ⟨⟨ti::args.toList⟩, by simp⟩

def pred (gn: Generic Ty tys arity) (ti: TypeIndex Ty tys) : Generic Ty tys (arity - 1) :=
  ⟨specialize gn.ToType ti⟩

def one (f: TypeIndex Ty tys → Sort u2) : Generic Ty tys 1 := ⟨fun args => f (args.get 0)⟩

def two (f: TypeIndex Ty tys → TypeIndex Ty tys → Sort u2) : Generic Ty tys 2 := ⟨fun args => f (args.get 0) (args.get 1)⟩

theorem specialize_generalize (f: Vector (TypeIndex Ty tys) (arity+1) → Sort u2) : generalize (specialize f) = f := by
  simp [funext_iff]
  intro args
  rcases args with ⟨⟨args⟩, lm1⟩
  rcases args with _ | ⟨arg,args⟩
  · simp at lm1
  · revert lm1
    simp
    intro lm1
    dsimp [generalize, specialize]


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
  | 0 => zero (t.ToType (#v[])) |> cast (by congr; exact zero_eta _)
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


end Generic

end Nemonuri.TypeLists

end
