module


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists

universe u




namespace TypeIndex

inductive Explicit (Tye: Type u) : Nat → Type u → List (Type u) → Prop where
  | zero (tail: List (Type u)) : Explicit Tye 0 Tye tail
  | succ (i: Nat) (Head1 Head2: Type u) (tail: List (Type u)) : Explicit Tye i Head2 tail → Explicit Tye (i+1) Head1 (Head2::tail)

namespace Explicit

theorem pred {Tye: Type u} {i: Nat} {Ty0: Type u} {Ty: Type u} {tys: List (Type u)} (expl: Explicit Tye (i+1) Ty0 (Ty::tys)) : Explicit Tye i Ty tys := by
  rcases expl; assumption


end Explicit

end TypeIndex

structure TypeIndex (Ty: Type u) (tys: List (Type u)) where
  ToType: Type u
  index: Nat
  explicit: TypeIndex.Explicit ToType index Ty tys

namespace TypeIndex

variable {Ty: Type u} {tys: List (Type u)}

def ofExplicit {Tye: Type u} {i: Nat} (expl: Explicit Tye i Ty tys) : TypeIndex Ty tys := ⟨Tye, i, expl⟩

theorem index_le_length {Ty tys} (it: TypeIndex Ty tys) : it.index ≤ tys.length := by
  rcases it with ⟨ITy, idx, expl⟩
  dsimp
  rcases expl with _ | ⟨i, _, ITy2, tail, expl⟩
  · exact Nat.zero_le _
  · simp
    exact index_le_length (ofExplicit expl)

theorem index_sub_one_lt_length_of_ne_zero (it: TypeIndex Ty tys) (req: it.index ≠ 0) : (it.index - 1) < tys.length := by
  have lm1 := index_le_length it
  omega

theorem toType_eq_dite {Ty tys} (it: TypeIndex Ty tys) : it.ToType = if h1: it.index = 0 then Ty else tys[it.index - 1]'(it.index_sub_one_lt_length_of_ne_zero h1) := by
  rcases it with ⟨ITy, idx, expl⟩
  dsimp
  rcases expl with _ | ⟨i, _, ITy2, tail, expl⟩
  · dsimp
  · dsimp
    have lm1 := toType_eq_dite (ofExplicit expl)
    dsimp [ofExplicit] at lm1
    rcases i with _ | ⟨i⟩ <;> (
      dsimp at ⊢ lm1
      exact lm1 )

def zero (Ty: Type u) (tys: List (Type u)) : TypeIndex Ty tys := ⟨Ty, 0, .zero tys⟩

def succ (Ty0: Type u) (ti: TypeIndex Ty tys) : TypeIndex Ty0 (Ty::tys) := ⟨ti.ToType, ti.index+1, .succ ti.index Ty0 Ty tys ti.explicit⟩

def pred {Ty0: Type u} (ti: TypeIndex Ty0 (Ty::tys)) (req: ti.index ≠ 0) : TypeIndex Ty tys :=
  match ti with
  | ⟨_, _+1, expl⟩ => ofExplicit expl.pred

theorem succ_index_ne_zero {Ty0: Type u} {ti: TypeIndex Ty tys} : (ti.succ Ty0).index ≠ 0 := by simp [succ]

instance : Inhabited (TypeIndex Ty tys) := ⟨zero Ty tys⟩



theorem pred_succ {Ty0: Type u} (ti: TypeIndex Ty0 (Ty::tys)) (req: ti.index ≠ 0) : (ti.pred req).succ Ty0 = ti := by
  rcases ti with ⟨ITy, idx, expl⟩
  rcases idx with _ | ⟨idx⟩
  · simp at req
  · dsimp [succ, pred, ofExplicit]

@[defeq]
theorem succ_pred (ti: TypeIndex Ty tys) (Ty0: Type u) : (ti.succ Ty0).pred (succ_index_ne_zero) = ti := by
  dsimp [pred, succ, ofExplicit]

@[elab_as_elim]
def recZeroSucc.{um}
  {motive: (Ty: Type u) → (tys: List (Type u)) → (TypeIndex Ty tys) → Sort um}
  (zero: (Ty: Type u) → (tys: List (Type u)) → motive Ty tys (.zero Ty tys))
  (succ: (Ty0: Type u) → (Ty: Type u) → (tys: List (Type u)) → (ti: TypeIndex Ty tys) → motive Ty tys ti → motive Ty0 (Ty::tys) (ti.succ Ty0))
  (Ty: Type u) (tys: List (Type u)) (ti: TypeIndex Ty tys)
  : motive Ty tys ti :=
  match tys, ti with
  | tys, ⟨ITy, 0, expl⟩ =>
    have lm1 : ITy = Ty := by rcases expl; rfl
    zero ITy tys |> cast (by subst lm1; rfl)
  | Ty2::tys, ⟨ITy, i+1, expl⟩ =>
    let ti2 : TypeIndex Ty2 tys := (ofExplicit expl).pred (by simp [ofExplicit])
    succ Ty Ty2 tys ti2 (recZeroSucc zero succ Ty2 tys ti2)

@[elab_as_elim]
def recZeroSuccOn.{um}
  {motive: (Ty: Type u) → (tys: List (Type u)) → (TypeIndex Ty tys) → Sort um}
  {Ty: Type u} {tys: List (Type u)} (ti: TypeIndex Ty tys)
  (zero: (Ty: Type u) → (tys: List (Type u)) → motive Ty tys (.zero Ty tys))
  (succ: (Ty0: Type u) → (Ty: Type u) → (tys: List (Type u)) → (ti: TypeIndex Ty tys) → motive Ty tys ti → motive Ty0 (Ty::tys) (ti.succ Ty0))
  : motive Ty tys ti :=
  recZeroSucc zero succ Ty tys ti

@[ext]
protected theorem ext {Ty tys} {ti1 ti2: TypeIndex Ty tys} (req: ti1.index = ti2.index) : ti1 = ti2 := by
  cases ti1 using recZeroSuccOn
  <;> cases ti2 using recZeroSuccOn
  <;> simp [zero, succ] at req
  · rfl
  · rw [TypeIndex.ext req]

theorem succ_injective {Ty0: Type u} : Function.Injective (succ Ty0: TypeIndex Ty tys → _) := by
  intro ti1 ti2 lm1
  apply TypeIndex.ext
  replace lm1 := congrArg TypeIndex.index lm1
  simp [succ] at lm1
  exact lm1

instance : DecidableEq (TypeIndex Ty tys) := fun ti1 ti2 => decidable_of_iff' (ti1.index = ti2.index) (TypeIndex.ext_iff)

theorem pred_toType {Ty0: Type u} (ti: TypeIndex Ty0 (Ty::tys)) (req: ti.index ≠ 0) : (ti.pred req).ToType = ti.ToType := by
  cases ti using recZeroSuccOn
  · dsimp [zero] at req
    exact False.elim (req rfl)
  · dsimp [succ_pred]
    dsimp [succ]




end TypeIndex


end Nemonuri.TypeLists

end
