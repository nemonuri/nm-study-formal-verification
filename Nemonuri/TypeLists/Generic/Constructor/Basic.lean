module


public import Nemonuri.TypeLists.Generic.Basic
public import Nemonuri.TypeLists.Generic.AritySplitter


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

theorem zero_eta (gn: Generic Ty tys 0) (gnc: Constructor gn) : zero gn (gnc.construct (.nil)) = gnc := by
  rcases gnc with ⟨fc⟩
  simp [zero]
  apply funext
  rintro ⟨l, lm1⟩
  simp at lm1
  subst lm1
  rfl




def generalize (f1: TypeIndex Ty tys → List.Vector (TypeIndex Ty tys) arity → Sort u2)
               (f2: (arg: TypeIndex Ty tys) → (args: List.Vector (TypeIndex Ty tys) arity) → f1 arg args)
               (args: List.Vector (TypeIndex Ty tys) (arity+1)) : Generic.generalize f1 args :=
  f2 (args.head) (args.tail)


def succ (f1: TypeIndex Ty tys → Generic Ty tys arity) (f2: (ti: TypeIndex Ty tys) → Constructor (f1 ti)) : Constructor (Generic.succ f1) :=
  ⟨generalize (fun ti => (f1 ti).ToType) (fun ti => (f2 ti).construct)⟩


def specialize (f1: List.Vector (TypeIndex Ty tys) (arity+1) → Sort u2) (f2: (args: List.Vector (TypeIndex Ty tys) (arity+1)) → f1 args)
               (arg: TypeIndex Ty tys) (args: (List.Vector (TypeIndex Ty tys) (arity)))
               : Generic.specialize f1 arg args :=
  f2 (arg ::ᵥ args)


def pred (gn: Generic Ty tys arity) (ct: Constructor gn) (arg: TypeIndex Ty tys) : Constructor (gn.pred arg) :=
  match arity with
  | 0 => ct
  | _+1 => ⟨specialize gn.ToType ct.construct arg⟩


def one (Tpi: TypeIndex Ty tys → Sort u2) (pi: (ti: TypeIndex Ty tys) → Tpi ti) : Constructor (Generic.one Tpi) :=
  ⟨fun args => pi args.head⟩

def two (Tpi₂: TypeIndex Ty tys → TypeIndex Ty tys → Sort u2) (pi₂: (ti1 ti2: TypeIndex Ty tys) → Tpi₂ ti1 ti2) : Constructor (Generic.two Tpi₂) :=
  ⟨fun args => pi₂ args.head args.tail.head⟩

/-
theorem specialize_generalize_apply (Tf: List.Vector (TypeIndex Ty tys) (arity+1) → Sort u2)
  (f: (args: List.Vector (TypeIndex Ty tys) (arity+1)) → Tf args) (args: List.Vector (TypeIndex Ty tys) (arity+1))
  : generalize _ (specialize Tf f) args = (f args |> cast (Generic.specialize_generalize_apply Tf args |>.symm)) := by
  symm
  simp [cast_eq_iff_heq]
  dsimp [generalize, specialize]
  congr
  symm
  exact List.Vector.cons_head_tail _

theorem pred_succ_apply (gn: Generic Ty tys (arity+1)) (gnc: Constructor gn) (args: List.Vector (TypeIndex Ty tys) (arity+1))
  : (succ _ gnc.pred).construct args = (gnc.construct args |> cast (by congr; exact (Generic.pred_succ gn).symm)) := by
  symm
  simp [cast_eq_iff_heq]
  rcases gnc with ⟨f⟩
  dsimp [succ, pred]
  have lm1 := specialize_generalize_apply gn.ToType f args
  rewrite [Eq.comm] at lm1
  simp [cast_eq_iff_heq] at lm1
  exact lm1
-/

/-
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
-/

@[elab_as_elim]
def recZeroSucc.{um}
  {motive: (arity: Nat) → (gn: Generic Ty tys arity) → Constructor gn → Sort um}
  (zero: (α: Sort u2) → (a: α) → motive 0 (.zero α) (.zero (.zero α) a))
  (succ: (arity: Nat) → (Tf: TypeIndex Ty tys → Generic Ty tys arity) → (f: (ti: TypeIndex Ty tys) → Constructor (Tf ti)) →
         ((ti: TypeIndex Ty tys) → motive arity (Tf ti) (f ti)) → motive (arity+1) (.succ Tf) (.succ Tf f))
  (arity: Nat) (gn: Generic Ty tys arity) (t: Constructor gn)
  : motive arity gn t :=
  match arity with
  | 0 => zero (gn.ToType .nil) (t.construct .nil) |> cast (by
    congr
    · exact Generic.zero_eta _
    · have lm1 := zero_eta gn t
      conv => rhs; rw [← lm1]
      congr
      exact Generic.zero_eta _)
  | arity+1 =>
    succ arity (gn.pred) t.pred (fun ti => recZeroSucc zero succ arity (gn.pred ti) (pred gn t ti)) |> cast (by
      congr
      · exact Generic.pred_succ _
      · dsimp [Constructor.succ, Constructor.pred]
        rcases t with ⟨f⟩
        unfold specialize
        dsimp
        unfold generalize
        dsimp
        congr
        · exact Generic.pred_succ _
        · apply Function.hfunext <;> simp
          intro _
          congr
          exact List.Vector.cons_head_tail _)


@[elab_as_elim]
def recZeroSuccOn.{um}
  {motive: (arity: Nat) → (gn: Generic Ty tys arity) → Constructor gn → Sort um}
  {arity: Nat} {gn: Generic Ty tys arity} (t: Constructor gn)
  (zero: (α: Sort u2) → (a: α) → motive 0 (.zero α) (.zero (.zero α) a))
  (succ: (arity: Nat) → (Tf: TypeIndex Ty tys → Generic Ty tys arity) → (f: (ti: TypeIndex Ty tys) → Constructor (Tf ti)) →
         ((ti: TypeIndex Ty tys) → motive arity (Tf ti) (f ti)) → motive (arity+1) (.succ Tf) (.succ Tf f))
  : motive arity gn t :=
  recZeroSucc zero succ arity gn t


end Constructor



end Nemonuri.TypeLists.Generic

end
