module

public import Nemonuri.TypeLists.Generic.Builder.Size
public import Nemonuri.TypeLists.TypeIndex.Splitter


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic.Builder

universe u u2

mutual

def consEmptyToFun (Ty: Type u) {Ty2: Type u} {tys: List (Type u)}
  (f: TypeIndex Ty2 tys → Builder Ty2 tys) (ti: TypeIndex Ty (Ty2::tys)) : Builder Ty (Ty2::tys) :=
  match ti.split with
  | .zero .. => .empty
  | .succ _ _ _ sp => consEmpty Ty (f sp.typeIndex)
  termination_by ((sizeOfFun f), 1)
  decreasing_by
    simp [Prod.lex_def]
    apply Nat.lt_or_eq_of_le
    exact size_apply_le_sizeOfFun _ _
/-
    dsimp [sizeOfFun]
    have tl := TypeList.of Ty2 tys
    have lm1 := one_le_sizeOfImage_of_dom_ne_nil f tl.range (tl.range_ne_nil)
    generalize lm2: (f sp.typeIndex) = bd
    rcases bd with _ | _ | ⟨app2⟩
    · dsimp [size]
      exact lm1
    · dsimp [size]
      exact lm1
    · dsimp [← sizeOfFun_def]
      apply Nat.le_of_lt_add_one
      rw [← size_fn, ← lm2]
      exact size_apply_lt_size_fn f _
-/

def consEmpty (Ty: Type u) {Ty2: Type u} {tys: List (Type u)} : Builder Ty2 tys → Builder Ty (Ty2::tys)
  | .empty => .empty
  | .sort s => .sort s
  | .fn app => .fn (fun ti => consEmptyToFun Ty app ti)
  termination_by bd => (size bd, 0)
  decreasing_by
    simp [Prod.lex_def]
    rw [size_fn]
    exact Nat.lt_add_one _

end


@[simp]
theorem consEmpty_empty (Ty: Type u) {Ty2: Type u} {tys: List (Type u)}
  : consEmpty Ty (.empty: Builder Ty2 tys) = .empty := by
  unfold consEmpty
  rfl

@[simp]
theorem consEmpty_sort (Ty: Type u) {Ty2: Type u} {tys: List (Type u)} {s: Sort u2}
  : consEmpty Ty (.sort s: Builder Ty2 tys) = .sort s := by
  unfold consEmpty
  rfl

@[simp]
theorem consEmpty_fn (Ty: Type u) {Ty2: Type u} {tys: List (Type u)} (app: TypeIndex Ty2 tys → Builder Ty2 tys)
  : consEmpty Ty (.fn app) = .fn (consEmptyToFun Ty app) := by
  unfold consEmpty
  rfl

@[simp]
theorem consEmptyToFun_zero (Ty: Type u) {Ty2: Type u} {tys: List (Type u)} (f: TypeIndex Ty2 tys → Builder Ty2 tys)
  : consEmptyToFun Ty f (TypeIndex.zero Ty (Ty2::tys)) = .empty := by
  unfold consEmptyToFun
  simp

open TypeIndex in
@[simp]
theorem consEmptyToFun_succ (Ty: Type u) {Ty2: Type u} {tys: List (Type u)} (f: TypeIndex Ty2 tys → Builder Ty2 tys) (ti: TypeIndex Ty2 tys)
  : consEmptyToFun Ty f (ti.consType Ty) = consEmpty Ty (f ti) := by
  cases ti using recConsTailTypeOn with
  | zero =>
    unfold consEmptyToFun
    simp
  | consType _ Ty3 tys ti lm_t =>
    clear lm_t
    unfold consEmptyToFun
    simp
    congr
    exact typeIndex_split_leftInverse ti

mutual

variable {Ty: Type u} {tys: List (Type u)}

def hasEmptyAt (f: TypeIndex Ty tys → Builder Ty tys) (ti: TypeIndex Ty tys) : Bool :=
  hasEmpty (f ti)
  termination_by ((sizeOfFun f), 1)
  decreasing_by
    simp [Prod.lex_def]
    apply Nat.lt_or_eq_of_le
    exact size_apply_le_sizeOfFun _ _


def hasEmpty : Builder Ty tys → Bool
  | .empty => .true
  | .sort _ => .false
  | .fn app => (TypeList.of Ty tys).range.any (hasEmptyAt app)
  termination_by bd => (size bd, 0)
  decreasing_by
    simp [Prod.lex_def]
    rw [size_fn]
    exact Nat.lt_add_one _

end

def IsTypeFun {Ty: Type u} {tys: List (Type u)} (bd: Builder Ty tys) : Prop := bd.hasEmpty = .false


--def ofGeneric {Ty: Type u} {tys: List (Type u)} {arity: Nat} (gen: Generic Ty tys arity) : Builder Ty tys :=




end Nemonuri.TypeLists.Generic.Builder

end
