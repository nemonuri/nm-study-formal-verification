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


theorem index_le_length {Tye: Type u} {i: Nat} {Ty: Type u} {tys: List (Type u)} (h: Explicit Tye i Ty tys) : i ≤ tys.length := by
  rcases h with _ | ⟨i, _, ITy2, tail, h⟩
  · exact Nat.zero_le _
  · simp
    exact index_le_length h

--
--theorem index_le_length {Ty tys} (it: TypeIndex Ty tys) : it.index ≤ tys.length := by

/-
#check List.foldlRecOn

theorem reverse {Tye: Type u} {i: Nat} {Ty: Type u} {tys: List (Type u)} (expl: Explicit Tye i Ty tys) : Explicit Tye (tys.length - i) (tys.getLast?.getD Ty) tys.dropLast.reverse := by
  rcases lm1: tys.reverse with _ | ⟨TyR, tysR⟩
  · simp at lm1
    subst lm1
    simp
    rcases expl
    exact .zero []
  · simp at lm1
    simp [lm1]
-/
  --rcases expl with _ | ⟨i, _, _, _, expl⟩
  --· simp
/-
  rcases expl with _ | ⟨i, _, _, _, expl⟩
  · simp
    rcases tys with _ | ⟨_,tys⟩
    · dsimp
      exact .zero []
    · simp
-/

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
  exact expl.index_le_length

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

def consType (Ty0: Type u) (ti: TypeIndex Ty tys) : TypeIndex Ty0 (Ty::tys) := ⟨ti.ToType, ti.index+1, .succ ti.index Ty0 Ty tys ti.explicit⟩

def tailType {Ty0: Type u} (ti: TypeIndex Ty0 (Ty::tys)) (req: ti.index ≠ 0) : TypeIndex Ty tys :=
  match ti with
  | ⟨_, _+1, expl⟩ => ofExplicit expl.pred

theorem consType_index_ne_zero {Ty0: Type u} {ti: TypeIndex Ty tys} : (ti.consType Ty0).index ≠ 0 := by simp [consType]

instance : Inhabited (TypeIndex Ty tys) := ⟨zero Ty tys⟩



theorem tailType_consType {Ty0: Type u} (ti: TypeIndex Ty0 (Ty::tys)) (req: ti.index ≠ 0) : (ti.tailType req).consType Ty0 = ti := by
  rcases ti with ⟨ITy, idx, expl⟩
  rcases idx with _ | ⟨idx⟩
  · simp at req
  · dsimp [consType, tailType, ofExplicit]

@[defeq]
theorem consType_tailType (ti: TypeIndex Ty tys) (Ty0: Type u) : (ti.consType Ty0).tailType (consType_index_ne_zero) = ti := by
  dsimp [tailType, consType, ofExplicit]

@[elab_as_elim]
def recConsTailType.{um}
  {motive: (Ty: Type u) → (tys: List (Type u)) → (TypeIndex Ty tys) → Sort um}
  (zero: (Ty: Type u) → (tys: List (Type u)) → motive Ty tys (.zero Ty tys))
  (succ: (Ty0: Type u) → (Ty: Type u) → (tys: List (Type u)) → (ti: TypeIndex Ty tys) → motive Ty tys ti → motive Ty0 (Ty::tys) (ti.consType Ty0))
  (Ty: Type u) (tys: List (Type u)) (ti: TypeIndex Ty tys)
  : motive Ty tys ti :=
  match tys, ti with
  | tys, ⟨ITy, 0, expl⟩ =>
    have lm1 : ITy = Ty := by rcases expl; rfl
    zero ITy tys |> cast (by subst lm1; rfl)
  | Ty2::tys, ⟨ITy, i+1, expl⟩ =>
    let ti2 : TypeIndex Ty2 tys := (ofExplicit expl).tailType (by simp [ofExplicit])
    succ Ty Ty2 tys ti2 (recConsTailType zero succ Ty2 tys ti2)

@[elab_as_elim]
def recConsTailTypeOn.{um}
  {motive: (Ty: Type u) → (tys: List (Type u)) → (TypeIndex Ty tys) → Sort um}
  {Ty: Type u} {tys: List (Type u)} (ti: TypeIndex Ty tys)
  (zero: (Ty: Type u) → (tys: List (Type u)) → motive Ty tys (.zero Ty tys))
  (succ: (Ty0: Type u) → (Ty: Type u) → (tys: List (Type u)) → (ti: TypeIndex Ty tys) → motive Ty tys ti → motive Ty0 (Ty::tys) (ti.consType Ty0))
  : motive Ty tys ti :=
  recConsTailType zero succ Ty tys ti

@[ext]
protected theorem ext {Ty tys} {ti1 ti2: TypeIndex Ty tys} (req: ti1.index = ti2.index) : ti1 = ti2 := by
  cases ti1 using recConsTailTypeOn
  <;> cases ti2 using recConsTailTypeOn
  <;> simp [zero, consType] at req
  · rfl
  · rw [TypeIndex.ext req]

theorem consType_injective {Ty0: Type u} : Function.Injective (consType Ty0: TypeIndex Ty tys → _) := by
  intro ti1 ti2 lm1
  apply TypeIndex.ext
  replace lm1 := congrArg TypeIndex.index lm1
  simp [consType] at lm1
  exact lm1

instance : DecidableEq (TypeIndex Ty tys) := fun ti1 ti2 => decidable_of_iff' (ti1.index = ti2.index) (TypeIndex.ext_iff)

theorem tailType_toType {Ty0: Type u} (ti: TypeIndex Ty0 (Ty::tys)) (req: ti.index ≠ 0) : (ti.tailType req).ToType = ti.ToType := by
  cases ti using recConsTailTypeOn
  · dsimp [zero] at req
    exact False.elim (req rfl)
  · dsimp [consType_tailType]
    dsimp [consType]


def appendTypes (Ty0: Type u) (typ0: List (Type u)) (ti: TypeIndex Ty tys) : TypeIndex Ty0 (typ0 ++ (Ty :: tys)) :=
  match typ0 with
  | [] => ti.consType Ty0
  | Ty0_1::typ0 => (appendTypes Ty0_1 typ0 ti).consType Ty0


--def reverse (ti: TypeIndex Ty tys) : TypeIndex



end TypeIndex


end Nemonuri.TypeLists

end
