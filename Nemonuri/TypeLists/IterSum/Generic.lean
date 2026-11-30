module


public import Nemonuri.TypeLists.IterSum.TypeTable

@[expose] public section

set_option autoImplicit false


namespace Nemonuri.TypeLists.IterSum


universe u u2 u3


abbrev TypeInfoFun (Cod: Sort*) : Sort _ := ⦃Ty: Type u⦄ → ⦃tys: List (Type u)⦄ → (TypeInfo Ty tys) → Cod

abbrev TypeInfoPi (ToType: TypeInfoFun Sort*) : Sort _ := ⦃Ty: Type u⦄ → ⦃tys: List (Type u)⦄ → (ti: TypeInfo Ty tys) → ToType ti

namespace TypeTable


protected def TypeInfo {Ty: Type u} {tys: List (Type u)} (_: TypeTable Ty tys) : Type _ := TypeInfo Ty tys

/-
abbrev BiGeneric (m₂: ⦃Ty: Type u⦄ → ⦃tys: List (Type u)⦄ → (TypeInfo Ty tys) → (TypeInfo Ty tys) → Sort*) : Sort _ :=
  Generic (fun Ty tys ti => (ti2: TypeInfo Ty tys) → m₂ ti ti2)
-/

namespace GenericType


set_option genSizeOfSpec false in
inductive Builder {Ty: Type u} {tys: List (Type u)} (tt: TypeTable Ty tys) where
  | empty : Builder tt
  | sort : Sort u2 → Builder tt
  | fn : (tt.TypeInfo → Builder tt) → Builder tt


namespace Builder

abbrev HFun ⦃Ty1: Type u⦄ ⦃tys1: List (Type u)⦄ (tt1: TypeTable Ty1 tys1) ⦃Ty2: Type u⦄ ⦃tys2: List (Type u)⦄ (tt2: TypeTable Ty2 tys2) : Type _ :=
  tt1.TypeInfo → Builder tt2


variable {Ty: Type u} {tys: List (Type u)} {tt: TypeTable Ty tys}


variable (tt) in
def PredM (m: tt.TypeInfo → Sort*) (Pred: (ti: tt.TypeInfo) → m ti → Prop) : Builder tt :=
  let apply (ti: tt.TypeInfo) : Builder tt := .sort ((x: m ti) → Pred ti x)
  .fn apply


variable (tt) in
def RelM (m: tt.TypeInfo → Sort*) (Rel: (ti1 ti2: tt.TypeInfo) → m ti1 → m ti2 → Prop) : Builder tt :=
  let apply (ti1: tt.TypeInfo) : Builder tt := PredM tt m (fun ti2 x2 => (x1: m ti1) → Rel ti1 ti2 x1 x2)
  .fn apply


def size : Builder tt → Nat
  | .empty => 1
  | .sort _ => 1
  | .fn app => tt.range.map (fun ti => app ti |> size) |>.foldr Nat.add 1



def sizeOfImage (app: tt.TypeInfo → Builder tt) (dom: List tt.TypeInfo) : Nat := dom.map (fun ti => app ti |> size) |>.foldr Nat.add 0

@[defeq]
theorem sizeOfImage_def (app: tt.TypeInfo → Builder tt) (dom: List tt.TypeInfo)
  : sizeOfImage app dom = (dom.map (fun ti => app ti |> size) |>.foldr Nat.add 0) :=
  rfl


def sizeOfFun (app: tt.TypeInfo → Builder tt) : Nat := sizeOfImage app tt.range

@[defeq]
theorem sizeOfFun_def (app: tt.TypeInfo → Builder tt) : sizeOfFun app = sizeOfImage app tt.range := rfl


theorem sizeOfImage_add_one (app: tt.TypeInfo → Builder tt) (dom: List tt.TypeInfo)
  : (sizeOfImage app dom) + 1 = (dom.map (fun ti => app ti |> size) |>.foldr Nat.add 1) := by
  rcases dom with _ | ⟨ti, dom⟩
  · dsimp [sizeOfImage]
  · dsimp [sizeOfImage]
    conv => lhs; rw [Nat.add_assoc]
    rw [Nat.add_left_cancel_iff]
    have lm1 := sizeOfImage_add_one app dom
    dsimp [sizeOfImage] at lm1
    exact lm1


theorem one_le_sizeOfImage_of_dom_ne_nil (app: tt.TypeInfo → Builder tt) (dom: List tt.TypeInfo) (req: dom ≠ [])
  : 1 ≤ (sizeOfImage app dom) := by
  rcases dom with _ | ⟨ti, dom⟩ <;> simp at req
  clear req
  dsimp [sizeOfImage]
  apply Nat.le_add_right_of_le
  generalize lm1: app ti = bd
  rcases bd with _ | _ | ⟨app2⟩
  <;> dsimp [size]
  <;> try exact Nat.le_refl _
  have lm2 := sizeOfImage_add_one app2 tt.range
  rw [← lm2]
  exact Nat.le_add_left _ _


theorem size_le_sizeOfImage_of_dom_mem (app: tt.TypeInfo → Builder tt) (dom: List tt.TypeInfo) (ti: tt.TypeInfo) (req: ti ∈ dom)
  : size (app ti) ≤ sizeOfImage app dom := by
  rcases dom with _ | ⟨ti2, dom⟩
  · simp only [List.not_mem_nil] at req
  · simp at req
    rcases req with lm1 | lm1
    · subst lm1
      dsimp [sizeOfImage]
      exact Nat.le_add_right _ _
    · dsimp [sizeOfImage]
      apply Nat.le_add_left_of_le
      dsimp [← sizeOfImage_def]
      exact size_le_sizeOfImage_of_dom_mem app dom ti lm1



theorem size_fn (app: tt.TypeInfo → Builder tt) : size (.fn app) = (sizeOfFun app + 1) := by
  dsimp [size, sizeOfFun]
  symm
  exact sizeOfImage_add_one app tt.range


theorem size_apply_lt_size_fn (app: tt.TypeInfo → Builder tt) (ti: tt.TypeInfo)
  : size (app ti) < size (.fn app) := by
  rw [size_fn]
  dsimp [sizeOfFun]
  have lm1 := tt.range_complete ti
  apply Nat.le_iff_lt_add_one.mp
  exact size_le_sizeOfImage_of_dom_mem app tt.range ti lm1


mutual

def consEmptyToFun (Ty: Type u) [Nonempty Ty] {Ty2: Type u} {tys: List (Type u)} {tt: TypeTable Ty2 tys}
  (f: tt.TypeInfo → Builder tt) (ti: TypeInfo Ty (Ty2::tys)) : Builder (tt.consNonempty Ty) :=
  match ti.split with
  | .ofNonempty .. => .empty
  | .cons _ _ _ sp => consEmpty Ty (f sp.typeInfo)
  termination_by ((sizeOfFun f), 1)
  decreasing_by
    simp [Prod.lex_def]
    apply Nat.lt_or_eq_of_le
    dsimp [sizeOfFun]
    have lm1 := one_le_sizeOfImage_of_dom_ne_nil f tt.range (tt.range_ne_nil)
    generalize lm2: (f sp.typeInfo) = bd
    rcases bd with _ | _ | ⟨app2⟩
    · dsimp [size]
      exact lm1
    · dsimp [size]
      exact lm1
    · dsimp [← sizeOfFun_def]
      apply Nat.le_of_lt_add_one
      rw [← size_fn, ← lm2]
      exact size_apply_lt_size_fn f _

def consEmpty (Ty: Type u) [Nonempty Ty] {Ty2: Type u} {tys: List (Type u)} {tt: TypeTable Ty2 tys} : Builder tt → Builder (tt.consNonempty Ty)
  | .empty => .empty
  | .sort s => .sort s
  | .fn app => .fn (fun ti => consEmptyToFun Ty app ti)
  termination_by bd => (size bd, 0)
  decreasing_by
    simp [Prod.lex_def]
    rw [size_fn]
    exact Nat.lt_add_one _

end

open TypeInfo in
theorem consEmptyToFun_cons_eq_consEmpty (Ty: Type u) [Nonempty Ty] {Ty2: Type u} {tys: List (Type u)} (tt: TypeTable Ty2 tys) (f: tt.TypeInfo → Builder tt) (ti: tt.TypeInfo)
  : consEmptyToFun Ty f (ti.cons Ty) = consEmpty Ty (f ti) := by
  cases ti using recOfNonemptyConsOn with
  | ofNonempty =>
    unfold consEmptyToFun
    simp [split_cons, split_ofNonempty]
    congr
  | cons _ Ty3 tys ti lm_t =>
    clear lm_t
    unfold consEmptyToFun
    simp [split_cons]
    dsimp [Splitter.typeInfo]
    congr
    exact typeInfo_split_leftInverse ti





end Builder

end GenericType

variable {Ty: Type u} {tys: List (Type u)} {tt: TypeTable Ty tys} in
def GenericType (bd: GenericType.Builder.{u, u2} tt) (args: List (tt.TypeInfo)) : Sort u2 :=
  match bd, args with
  | .empty, [] | .empty, _::_ => PEmpty
  | .sort S, [] => S
  | .sort _, _::_ => PEmpty
  | .fn app, ti::tis => GenericType (app ti) tis
  | .fn _, [] => PEmpty


structure VectorSchema (arity: Nat) where ofType :: ToType (Ty: Type u) (tys: List (Type u)) (args: Vector (TypeInfo Ty tys) arity) : Sort u2


namespace VectorSchema

variable {arity: Nat}

abbrev TypeOfArgs (vs: VectorSchema.{u, u2} arity) ⦃Ty: Type u⦄ ⦃tys: List (Type u)⦄ (args: Vector (TypeInfo Ty tys) arity) : Sort u2 :=
  vs.ToType Ty tys args

variable {Ty: Type u} {tys: List (Type u)} {tt: TypeTable Ty tys}

open GenericType in
def IsCastable (vs: VectorSchema.{u, u2} arity) (bd: Builder.{u, u2} tt) : Prop := ∀(args: Vector tt.TypeInfo arity), (GenericType bd args.toList) = vs.TypeOfArgs args


end VectorSchema


namespace GenericType

variable {Ty: Type u} {tys: List (Type u)} {tt: TypeTable Ty tys} {bd: GenericType.Builder tt} {args: List (tt.TypeInfo)}

def castTo (gt: GenericType.{u, u2} bd args) (S: Sort u2) (req: GenericType bd args = S) : S := cast req gt

theorem genericType_consEmpty_eq (Ty: Type u) [Nonempty Ty] {tys: List (Type u)} {tt: TypeTable Ty tys} {bd: GenericType.Builder tt} (args: List (tt.TypeInfo)) : GenericType (bd.consEmpty Ty) (args.map (fun ti => ti.cons Ty)) = GenericType bd args := by
  rcases args with _ | ⟨arg, args⟩
  · dsimp
    rcases bd with _ | _ | _
    · unfold Builder.consEmpty
      rfl
    · unfold Builder.consEmpty
      rfl
    · unfold Builder.consEmpty
      dsimp only [GenericType]
  · dsimp
    rcases bd with _ | _ | ⟨app⟩
    · unfold Builder.consEmpty
      dsimp only [GenericType]
    · unfold Builder.consEmpty
      dsimp only [GenericType]
    · unfold Builder.consEmpty
      dsimp [GenericType]
      simp [Builder.consEmptyToFun_cons_eq_consEmpty]
      exact genericType_consEmpty_eq Ty args




namespace Builder


def IsNonemptyArity (bd: Builder tt) (arity: Nat) : Prop := ∀⦃args: List tt.TypeInfo⦄, (args.length = arity) → Nonempty (GenericType bd args)

@[defeq]
theorem isNonemptyArity_def {bd: Builder tt} {arity: Nat} : bd.IsNonemptyArity arity = ((args: List tt.TypeInfo) → (args.length = arity) → Nonempty (GenericType bd args)) := rfl

namespace IsNonemptyArity

variable {bd: Builder tt} {arity: Nat}

theorem vector_nonempty (h: IsNonemptyArity bd arity) (args: Vector tt.TypeInfo arity) : Nonempty (GenericType bd args.toList) := h args.length_toList

variable (bd arity) in
theorem of_vector_nonempty (req: (args: Vector tt.TypeInfo arity) → Nonempty (GenericType bd args.toList)) : IsNonemptyArity bd arity :=
  fun x h => req ⟨x.toArray, h⟩


end IsNonemptyArity

/-
def IsCastableArity (bd: Builder.{u, u2} tt) (arity: Nat) (ToType: (args: Vector tt.TypeInfo arity) → Sort u2) : Prop :=
  ∀(args: Vector tt.TypeInfo arity), (GenericType bd args.toList) = ToType args
-/

end Builder

end GenericType

namespace GenericDef

variable {Ty: Type u} {tys: List (Type u)} {tt: TypeTable Ty tys}

structure BuilderStruct (bd: GenericType.Builder tt) where
  construct? (args: List (tt.TypeInfo)) : (GenericType bd args) ⊕' Unit

structure IsBuilder {bd: GenericType.Builder tt} (s: BuilderStruct bd) : Prop where
  nonempty_left (args: List (tt.TypeInfo)) : (Nonempty (GenericType bd args)) → ∃g, (s.construct? args = .inl g)

structure Builder (bd: GenericType.Builder tt) extends toStruct: BuilderStruct bd where
  valid: IsBuilder toStruct

namespace BuilderStruct

variable {bd: GenericType.Builder tt}

def constructOfNonempty (bs: BuilderStruct bd) (req: IsBuilder bs) (args: List (tt.TypeInfo)) [Nonempty (GenericType bd args)] : GenericType bd args :=
  match h1: bs.construct? args with
  | .inl g => g
  | .inr _ => False.elim (by
    rcases (req.nonempty_left args inferInstance) with ⟨g, lm1⟩
    rewrite [lm1] at h1
    simp only [reduceCtorEq] at h1)


end BuilderStruct



end GenericDef

open GenericDef in
variable {Ty: Type u} {tys: List (Type u)} {tt: TypeTable Ty tys} {bd: GenericType.Builder.{u, u2} tt} in
structure IsGenericDef (s: BuilderStruct bd) (arity: Nat) (vs: VectorSchema arity) : Prop extends toIsBuilder: IsBuilder s where
  isNonemptyArity : bd.IsNonemptyArity arity
  isCastable : vs.IsCastable bd

open GenericDef in
variable {Ty: Type u} {tys: List (Type u)} {tt: TypeTable Ty tys} in
structure GenericDef (bd: GenericType.Builder.{u, u2} tt) (arity: Nat) (vs: VectorSchema arity) extends toStruct: BuilderStruct bd where
  valid: IsGenericDef toStruct arity vs

namespace GenericDef

variable {Ty: Type u} {tys: List (Type u)} {tt: TypeTable Ty tys}
         {bd: GenericType.Builder.{u, u2} tt} {arity: Nat} {vs: VectorSchema arity}

def construct (gd: GenericDef bd arity vs) (args: Vector tt.TypeInfo arity) : vs.TypeOfArgs args :=
  have : Nonempty (GenericType bd args.toList) := gd.valid.isNonemptyArity.vector_nonempty args
  let gt : GenericType bd args.toList := gd.constructOfNonempty gd.valid.toIsBuilder args.toList
  gt.castTo (vs.TypeOfArgs args) (gd.valid.isCastable args)

end GenericDef

namespace VectorSchema


def hom (vs1: VectorSchema 1) : VectorSchema 2 where
  ToType Ty tys arg2 := (vs1.TypeOfArgs ⟨⟨[arg2.get 0]⟩, by simp⟩) → (vs1.TypeOfArgs ⟨⟨[arg2.get 1]⟩, by simp⟩)


structure HomLike (vs1: VectorSchema 1) (vs2: VectorSchema 2) where
  toHom (Ty: Type u) (tys: List (Type u)) (arg2 : Vector (TypeInfo Ty tys) 2) : (vs2.TypeOfArgs arg2) → (vs1.hom.TypeOfArgs arg2)
  toHom_injective (Ty: Type u) (tys: List (Type u)) (arg2 : Vector (TypeInfo Ty tys) 2) : Function.Injective (toHom Ty tys arg2)



--abbrev Mono := VectorSchema 1

--def hom



end VectorSchema


/-
variable {Ty: Type u} {tys: List (Type u)} in
structure GenericHomDef (tt: TypeTable Ty tys)
-/



/-
variable {Ty: Type u} {tys: List (Type u)} {tt: TypeTable Ty tys} in
structure GenericDefStruct (bd: GenericType.Builder tt) where
  construct? (args: List (tt.TypeInfo)) : (GenericType bd args) ⊕' Unit --Option (PLift (GenericType bd args))


variable {Ty: Type u} {tys: List (Type u)} {tt: TypeTable Ty tys} {bd: GenericType.Builder tt} in
structure IsGenericDef (s: GenericDefStruct bd) : Prop where
  nonempty_isLeft (args: List (tt.TypeInfo)) : (Nonempty (GenericType bd args)) → ∃g, (s.construct? args = .inl g)
-/

  --| .fn app, [] => (ti: tt.TypeInfo) → (tis0: List (tt.TypeInfo)) → GenericType (app ti) tis0



/-
abbrev GenericTypeFun {Ty: Type u} {tys: List (Type u)} (tt: TypeTable Ty tys) : Type _ := tt.TypeInfo → GenericDef tt

namespace GenericDef




def maxArity (gd: GenericDef tt) : Nat :=
  match gd with
  | .nil _ => 0
  | .cons apply =>
    let nats : List Nat := tt.range.map (fun ti => apply ti |> maxArity)
    have lm1 : nats ≠ [] := by subst nats; simp; exact tt.range_ne_nil
    (nats.max lm1) + 1


def minArity (gd: GenericDef tt) : Nat :=
  match gd with
  | .nil _ => 0
  | .cons apply =>
    let nats : List Nat := tt.range.map (fun ti => apply ti |> minArity)
    have lm1 : nats ≠ [] := by subst nats; simp; exact tt.range_ne_nil
    (nats.min lm1) + 1


def isNil : GenericDef tt → Bool
  | .nil _ => .true
  | .cons _ => .false


@[defeq]
theorem size_nil (S) : size (.nil S: GenericDef tt) = 1 := rfl

@[defeq]
theorem size_cons (app: GenericTypeFun tt) : size (cons app) = (tt.range.map (fun ti => app ti |> size) |>.foldr (Nat.add) 1) := rfl


theorem size_pos {tt: TypeTable Ty tys} (gd: GenericDef tt) : 0 < gd.size := by
  rcases gd with _ | ⟨apply⟩
  · dsimp [size]; exact Nat.zero_lt_one
  · dsimp [size]
    generalize lm1: tt.range = tis
    rcases tis with _ | ⟨ti,tis⟩
    · exact tt.range_ne_nil lm1 |>.elim
    · dsimp [List.map]
      apply Nat.lt_add_right
      exact size_pos _


def consType (Ty: Type u) [Nonempty Ty] {Ty2: Type u} {tys: List (Type u)} {tt: TypeTable Ty2 tys}
  (head: GenericDef (TypeTable.ofNonempty Ty)) (tail: tt.GenericDef)
  : GenericDef (tt.consNonempty Ty) :=
/-
  .cons (fun (ti: (tt.consNonempty Ty).TypeInfo) =>
    match h1: ti.split with
    | .ofNonempty _ _ _ => head
    | .cons _ _ _ sp =>
    match tail with
    | .nil s => .nil s
    | .cons app => .cons
  )
-/

namespace GenericTypeFun

--example : (GenericTypeFun tt) = (tt.TypeInfo → GenericDef tt) := rfl

def ofFun (f: tt.TypeInfo → GenericDef tt) : GenericTypeFun tt := f

/-
def extendCodomain (Ty0: Type u) [Nonempty Ty0] (f: GenericTypeFun tt) (ti: tt.TypeInfo) : GenericDef (tt.consNonempty Ty0) :=
  match f ti with
  | .nil s => .nil s
  | .cons apply => .cons
-/

variable (tt) in
def constSort (α: Sort u) : GenericTypeFun tt := fun _ => .nil α

def consHead (Ty: Type u) {Ty2: Type u} {tys: List (Type u)} {tt: TypeTable Ty2 tys}
  (f_hh: (ti: TypeInfo Ty []) → GenericDef (@TypeTable.ofNonempty Ty ti.single_nonempty))
  (f_ht: TypeInfo Ty [] → tt.GenericDef)
  (ti: TypeInfo Ty []) : GenericDef (@tt.consNonempty Ty _ ti.single_nonempty) :=


/-
def cons (Ty: Type u) [Nonempty Ty] {Ty2: Type u} {tys: List (Type u)} {tt: TypeTable Ty2 tys}
  (f_hh: GenericTypeFun (TypeTable.ofNonempty Ty))
  (f_ht: TypeInfo Ty [] → tt.GenericDef)
  (f_th: tt.TypeInfo → (TypeTable.ofNonempty Ty).GenericDef)
  (f_tt: GenericTypeFun tt)
  : GenericTypeFun (tt.consNonempty Ty) :=
  let tt2 : TypeTable Ty (Ty2 :: tys) := tt.consNonempty Ty
  fun (ti2: tt2.TypeInfo) =>
    let v : GenericDef tt2 := ti2.recOfNonemptyConsOn (fun d )
    tt2.consPi (fun _ => GenericDef tt2)
-/

/-
  fun (ti2: tt2.TypeInfo) =>
    tt2.recOfSingleConsOn (fun d => )
-/
  --fun (ti: (consNonempty Ty tt).TypeInfo) =>




end GenericTypeFun


def uniformArity? {tt: TypeTable Ty tys} (gd: GenericDef tt) : Option Nat :=
  match gd with
  | .nil _ => .some 0
  | .cons apply =>
  let gds : List (GenericDef tt) := tt.range.map (fun ti => apply ti)
  match h1: gds with
  | [] => False.elim (by subst gds; revert h1; simp; exact tt.range_ne_nil)
  | gd::gds =>
  let isNil0 : Bool := gd.isNil
  let allEq : Bool := gds.all (fun gd0 => gd0.isNil == isNil0)
  if !allEq then .none else
  let ua? : Option Nat := uniformArity? gd
  if isNil0 then ua?.map (Nat.succ) else
  match h2: ua? with
  | .none => .none
  | .some ua =>
  let isUniform : Bool := gds.attach.all (fun gd0 => decide (uniformArity? gd0.val = .some ua))
  if isUniform then .some (ua + 1) else .none
  termination_by gd.size
  decreasing_by
  · rename_i gds0 _
    subst gds0
    have lm2 := tt.range_ne_nil
    dsimp [size]
    generalize tt.range = tis at lm2 h1
    rcases tis with _ | ⟨ti,tis⟩ <;> simp at lm2
    clear lm2
    dsimp [List.map] at h1
    simp at h1
    rcases h1 with ⟨lm2, lm3⟩
    rewrite [Eq.comm] at lm2 lm3
    subst lm2
    dsimp [List.map]
    simp
    rcases tis with _ | _
    · dsimp [List.map]; exact Nat.zero_lt_one
    · dsimp [List.map]
      apply Nat.lt_add_right
      exact size_pos _
  · rename_i inv gds0 lm1 lm2
    revert gd0
    simp
    intro gd0 lm4
    dsimp [size_cons]
    subst gds0 isNil0 allEq ua?
    clear h2
    simp at lm1 lm2
    rewrite [lm2] at lm1
    specialize lm1 gd0 lm4
    clear inv lm1 lm2 ua
    induction tt using TypeTable.recOfSingleConsOn with
    | single =>
      dsimp [TypeTable.ofNonempty, TypeTable.range, TypeTable.length, List.map] at h1
      simp at h1
      rcases h1 with ⟨lm5, lm6⟩
      subst lm6
      exact List.not_mem_nil lm4 |>.elim
    | cons Ty2 _ Ty3 tys2 tt lm1 =>
/-
    cases tt using TypeTable.recOfSingleConsOn
    · dsimp [TypeTable.ofNonempty, TypeTable.range, TypeTable.length, List.map] at h1
      simp at h1
      rcases h1 with ⟨lm5, lm6⟩
      subst lm6
      exact List.not_mem_nil lm4 |>.elim
    · rename_i Ty3 tys tt _ lm_t
      clear lm_t
      have lm3 := tt.consNonempty_range_eq Ty
      rewrite [lm3] at h1
      simp [List.map] at h1
      rcases h1 with ⟨lm5, lm6⟩
      rw [lm3]
      simp [List.map]
      rw [lm5]
      rcases gds with _ | ⟨_,_⟩
      · simp at lm4
      · simp at lm4
-/
/-
      rewrite [tt.consNonempty_range_eq Ty] at ⊢ h1
      simp [List.map] at ⊢ h1
      rcases h1 with ⟨lm3, lm5⟩
      rw [List.map_map] at lm5
-/
/-

    rcases gd0 with ⟨gd0, lm3⟩
    dsimp [size]
    revert h2 lm1 lm2 inv
    simp [InvImage]
    intro inv lm2 lm1 h2
    rcases gd with _ | ⟨apply1⟩
    · dsimp [isNil] at lm2; simp only [Bool.true_eq_false] at lm2
    · generalize lm4: tt.range = tis
      revert h1
      simp [lm4]
      intro h1 h2
      rcases tis with _ | ⟨ti, tis⟩
      · exact tt.range_ne_nil lm4 |>.elim
      · dsimp [List.map] at ⊢ h1
        simp at h1
        rcases h1 with ⟨lm5, lm6⟩
        clear h2 h1
        rewrite [Eq.comm] at lm6
        subst lm6
        simp only [List.mem_map] at lm3
        rcases lm3 with ⟨ti2, lm3, lm6⟩
        rewrite [Eq.comm] at lm6
        subst lm6
        have lm6 := size_cons apply
-/
    --generalize lm4: tt.range = tis
    --clear h2
/-
      dsimp [size]
      generalize lm3: tt.range = tis
      rewrite [lm3] at h1
      rcases tis with _ | _
      · exact tt.range_ne_nil lm3 |>.elim
      · dsimp [List.map] at h1 ⊢
-/
/-
      conv => rhs; arg 2; rw [Nat.add_comm]
      subst lm3 isNil0 allEq
      rename_i lm1
      simp at lm1
      cases tis with
      | nil => dsimp [List.map]; simp
      | cons ti2 tis =>
        dsimp [List.map]
        simp at lm1
-/
/-
    rename_i gds0 lm1
    subst gds0 isNil0 allEq
    simp at lm1
    have lm2 := tt.range_ne_nil
    generalize lm4: tt.range = tis at lm2 h1
    rcases tis with _ | ⟨ti,tis⟩ <;> simp at lm2
    clear lm2
-/
/-

    dsimp [List.map] at h1
    simp at h1
    rcases h1 with ⟨lm2, lm3⟩
    rewrite [Eq.comm] at lm2 lm3
    subst lm2 lm3
    simp at lm1
-/





end GenericDef




namespace GenericTypeFun

--def Constructor


end GenericTypeFun
-/

structure GenericType where
  apply (Ty: Type u) (tys: List (Type u)) : TypeTable Ty tys → TypeInfo Ty tys → Sort u2


structure Generic (gt: GenericType) where
  load (Ty: Type u) (tys: List (Type u)) (tt: TypeTable Ty tys) (ti: TypeInfo Ty tys) : gt.apply Ty tys tt ti





/-
structure GenericDef (gt: GenericType) {Ty: Type u} {tys: List (Type u)} (tt: TypeTable Ty tys) where
  specialize (ti: TypeInfo Ty tys) : gt.apply Ty tys tt ti
-/

namespace GenericType

--def ExplicitRel₂ (Ty: Type u) (tys: List (Type u)) (ti: TypeInfo Ty tys) : GenericType where
--  apply

def ExplicitPred (tif: TypeInfoPi (fun _ _ ti => ti.ExplicitObj → Prop)) : GenericType where
  apply _ _ _ ti := (x: ti.ExplicitObj) → tif ti x

def Rel (m₂: ⦃Ty: Type u⦄ → ⦃tys: List (Type u)⦄ → (tt: TypeTable Ty tys) → (ti1 ti2: TypeInfo Ty tys) → ti1.InnerType → ti2.InnerType → Prop) : GenericType where
  apply Ty tys tt ti1 := (ti2: TypeInfo Ty tys) → (x1: ti1.InnerType) → (x2: ti2.InnerType) → m₂ tt ti1 ti2 x1 x2

end GenericType


/-
structure GenericFunc (fg: GenericType) where
  specialize (Ty: Type u) (tys: List (Type u)) (tt: TypeTable Ty tys) (ti: TypeInfo Ty tys) : fg.apply Ty tys tt ti
-/




/-
structure GenericDef (fg: GenericType) where
  construct (Ty: Type u) (tys: List (Type u)) (tt: TypeTable Ty tys) (ti: TypeInfo Ty tys) : fg.apply Ty tys tt ti
-/
namespace GenericType

def Ap (fg: GenericType) ⦃Ty: Type u⦄ ⦃tys: List (Type u)⦄ (tt: TypeTable Ty tys) (ti: TypeInfo Ty tys) : Sort u2 := fg.apply Ty tys tt ti

def Atom (fg: GenericType) (Ty: Type u) [Nonempty Ty] : Sort u2 := fg.Ap (.ofNonempty Ty) (.ofNonempty Ty [])

def atomToPi (fg: GenericType) (Ty: Type u) [Nonempty Ty] (atom: fg.Atom Ty) (ti: TypeInfo Ty []) : fg.Ap (.ofNonempty Ty) ti :=
  atom |> cast (by
    dsimp [GenericType.Atom]
    congr
    exact Subsingleton.elim _ _ )





structure PiConstructor (fg: GenericType) where
  equivTail (Ty2: Type u) (tys: List (Type u)) (tt: TypeTable Ty2 tys) (ti: TypeInfo Ty2 tys) (Ty: Type u) [Nonempty Ty]
    : (fg.Ap (tt.consNonempty Ty) (ti.cons Ty)) ≃ (fg.Ap tt ti)
  equivHead (Ty: Type u) (tys: List (Type u)) (tt: TypeTable Ty tys) : (fg.Ap tt tt.headTypeInfo) ≃ (@fg.Atom Ty tt.head_nonempty)

namespace PiConstructor

variable {fg: GenericType}

def head (ctor: fg.PiConstructor) {Ty: Type u} {tys: List (Type u)} (tt: TypeTable Ty tys) (pi: (ti: TypeInfo Ty tys) → fg.Ap tt ti) : @fg.Atom Ty tt.head_nonempty :=
  pi tt.headTypeInfo |> ctor.equivHead Ty tys tt

def tail (ctor: fg.PiConstructor) {Ty Ty2: Type u} {tys: List (Type u)} (tt: TypeTable Ty (Ty2::tys)) (pi: (ti: TypeInfo Ty (Ty2::tys)) → fg.Ap tt ti) (ti: TypeInfo Ty2 tys)
  : fg.Ap tt.tail ti :=
  have lm1 := tt.head_nonempty
  ctor.equivTail Ty2 tys tt.tail ti Ty (pi (ti.cons Ty) |> cast (by
    congr
    exact Subsingleton.elim _ _ ))

def single (_: fg.PiConstructor) (Ty: Type u) [Nonempty Ty] (atom: fg.Atom Ty) (ti: TypeInfo Ty []) : fg.Ap (.ofNonempty Ty) ti :=
  fg.atomToPi Ty atom ti

def cons  (ctor: fg.PiConstructor) (Ty: Type u) [Nonempty Ty] (Ty2: Type u) (tys: List (Type u))
          (atom: fg.Atom Ty) (tt: TypeTable Ty2 tys) (pi: (ti: TypeInfo Ty2 tys) → fg.Ap tt ti)
          (ti: TypeInfo Ty (Ty2::tys)) : fg.Ap (tt.consNonempty Ty) ti :=
  let tt2 := tt.consNonempty Ty
  let v := ctor.equivHead Ty (Ty2::tys) tt2 |>.symm atom
  let tif (ti: TypeInfo Ty2 tys) : fg.Ap tt2 (ti.cons Ty) := pi ti |> (ctor.equivTail Ty2 tys tt ti Ty).symm
  tt2.consPi (fun ti => fg.Ap tt2 ti) v tif ti

theorem cons_tail (ctor: fg.PiConstructor) (Ty: Type u) [Nonempty Ty] (Ty2: Type u) (tys: List (Type u)) (atom: fg.Atom Ty) (tt: TypeTable Ty2 tys) (pi: (ti: TypeInfo Ty2 tys) → fg.Ap tt ti)
  : ctor.tail (tt.consNonempty Ty) (ctor.cons Ty Ty2 tys atom tt pi) = cast (by rw [tt.consNonempty_tail]) pi := by
  apply eq_of_heq
  rw [heq_cast_iff_heq]
  unfold tail
  dsimp
  rw [tt.consNonempty_tail]
  apply heq_of_eq
  apply funext
  intro ti
  dsimp
  rw [← Equiv.eq_symm_apply]
  dsimp [cons, TypeTable.consPi, TypeInfo.cons]
  rcases ti with ⟨idx, ITy, lm1⟩
  dsimp [TypeInfo.tail]
  rfl

theorem head_tail_cons (ctor: fg.PiConstructor) {Ty Ty2: Type u} {tys: List (Type u)} (tt: TypeTable Ty (Ty2::tys)) (pi: (ti: TypeInfo Ty (Ty2::tys)) → fg.Ap tt ti)
  : letI := tt.head_nonempty; ctor.cons Ty Ty2 tys (ctor.head tt pi) tt.tail (ctor.tail tt pi) = cast (by rw [tt.tail_consNonempty]) pi := by
  apply eq_of_heq
  rw [heq_cast_iff_heq]
  unfold cons
  dsimp [consPi]
  refine Function.hfunext rfl ?_
  simp only [heq_eq_eq, forall_eq']
  intro ti
  cases tt using TypeTable.recOfHasTypeInfo
  rename_i lm1
  dsimp [TypeTable.consNonempty, equivHasTypeInfo]
  apply heq_of_eq
  cases ti using TypeInfo.recOfNonemptyConsOn with
  | ofNonempty =>
    dsimp [TypeInfo.ofNonempty]
    dsimp [head]
    symm
    apply eq_of_heq
    rw [heq_cast_iff_heq]
    dsimp [headTypeInfo, TypeInfo.ofNonempty]
    apply heq_of_eq
    have lm2 := (ctor.equivHead Ty (Ty2 :: tys) (ofHasTypeInfo lm1)).symm_apply_apply
    dsimp [headTypeInfo, TypeInfo.ofNonempty] at lm2
    symm
    exact lm2 _
  | cons _ _ _ ti lm_t =>
    clear lm_t
    split
    · rename_i lm2; simp [TypeInfo.cons] at lm2
    · simp
      dsimp [tail]
      have lm2 := lm1.head_nonempty
      have lm3 := (ctor.equivTail Ty2 tys (ofHasTypeInfo lm1).tail ti Ty).symm_apply_apply
      dsimp [consNonempty, equivHasTypeInfo] at ⊢ lm3
      exact lm3 _



end PiConstructor


end GenericType

/-
structure BiFreeGeneric where
  specialize (Ty: Type u) (tys: List (Type u)) : TypeTable Ty tys → TypeInfo Ty tys → FreeGeneric.{u, u2}


namespace BiFreeGeneric

def toFreeGeneric (bfg: BiFreeGeneric) : FreeGeneric where
  specialize Ty tys tt ti := (Ty0: Type u) → (tys0: List (Type u)) → (tt0: TypeTable Ty0 tys0) → (ti0: TypeInfo Ty0 tys0) → (bfg.specialize Ty tys tt ti).Ap tt0 ti0


end BiFreeGeneric
-/



structure FreeGenericHom (lg1: FreeGeneric.{u, u2}) (lg2: FreeGeneric.{u, u3}) where
  specialize (Ty: Type u) (tys: List (Type u)) (tt: TypeTable Ty tys) (ti1 ti2: TypeInfo Ty tys) : (lg1.Ap tt ti1) → (lg2.Ap tt ti2)


namespace FreeGenericHom

def Rel1 : FreeGeneric where
  specialize _ _ _ ti := ti.InnerType

def Rel2 : FreeGeneric where
  specialize _ _ _ ti :=

variable {lg1: FreeGeneric.{u, u2}} {lg2: FreeGeneric.{u, u3}}

def Ap₂ (lgh: FreeGenericHom lg1 lg2) ⦃Ty: Type u⦄ ⦃tys: List (Type u)⦄ (tt: TypeTable Ty tys) (ti1 ti2: TypeInfo Ty tys) : (lg1.Ap tt ti1) → (lg2.Ap tt ti2) :=
  lgh.specialize Ty tys tt ti1 ti2

end FreeGenericHom


structure FreeBiGeneric where
  specialize (Ty: Type u) (tys: List (Type u)) : TypeTable Ty tys → TypeInfo Ty tys → TypeInfo Ty tys → Sort u2

namespace FreeBiGeneric

def Ap₂ (lgh: FreeBiGeneric) ⦃Ty: Type u⦄ ⦃tys: List (Type u)⦄ (tt: TypeTable Ty tys) (ti1 ti2: TypeInfo Ty tys) : Sort u2 := lgh.specialize _ _ tt ti1 ti2

def Single (fbg: FreeBiGeneric) (Ty: Type u) [Nonempty Ty] : Sort _ := fbg.Ap₂ (.ofNonempty Ty []) (.ofNonempty Ty [])

def equivSinglePi (fbg: FreeBiGeneric) (Ty: Type u) [Nonempty Ty] : ((ti: TypeInfo Ty []) → fbg.Ap₂ ti ti) ≃ fbg.Single Ty where
  toFun pi := pi (.ofNonempty Ty [])
  invFun x := fun _ => x |> cast (by dsimp [Single]; congr <;> exact Subsingleton.elim _ _)
  left_inv := by
    intro pi1
    apply funext
    intro ti
    simp
    dsimp [TypeInfo.ofNonempty]
    apply eq_of_heq
    symm
    rw [heq_cast_iff_heq]
    congr
    apply TypeInfo.ext
    dsimp
    have lm1 := ti.index_le_length
    simpa using lm1

def cons (hce: FreeBiGeneric) (Ty: Type u) : FreeBiGeneric where
  specialize _ _ ti1 ti2 := hce.Ap₂ (ti1.cons Ty) (ti2.cons Ty)

universe u4

structure HomEquiv extends toFreeBiGeneric: FreeBiGeneric.{u, u2} where
  freeGeneric1: FreeGeneric.{u, u3}
  freeGeneric2: FreeGeneric.{u, u4}
  equiv (Ty: Type u) (tys: List (Type u)) (ti1 ti2: TypeInfo Ty tys) : (toFreeBiGeneric.Ap₂ ti1 ti2) ≃ ((freeGeneric1.Ap ti1) → (freeGeneric2.Ap ti2))

namespace HomEquiv

def Hom (he: HomEquiv) {Ty tys} (ti1 ti2: TypeInfo Ty tys) : Sort _ := he.Ap₂ ti1 ti2

end HomEquiv


structure HomCompEquiv extends toHomEquiv: HomEquiv.{u, u2, u3, u4} where
  compEquiv (Ty Ty2: Type u) (tys: List (Type u)) :
      ((ti1 ti2: TypeInfo Ty (Ty2::tys)) → toHomEquiv.Ap₂ ti1 ti2) ≃ (((ti: TypeInfo Ty []) → toHomEquiv.Ap₂ ti ti) ×' ((ti1 ti2: TypeInfo Ty2 tys) → toHomEquiv.Ap₂ ti1 ti2))
/-
  diagEquiv (Ty Ty2: Type u) (tys: List (Type u)) :
    ((ti: TypeInfo Ty (Ty2::tys)) → toHomEquiv.Ap₂ ti ti) ≃ (((ti: TypeInfo Ty []) → toHomEquiv.Ap₂ ti ti) ×' ((ti: TypeInfo Ty2 tys) → toHomEquiv.Ap₂ ti ti))
  consEquiv (Ty Ty2: Type u) (tys: List (Type u)) :
    ((ti1 ti2: TypeInfo Ty2 tys) → toHomEquiv.Ap₂ ti1 ti2) ≃ ((ti1 ti2: TypeInfo Ty2 tys) → toHomEquiv.Ap₂ (ti1.cons Ty) (ti2.cons Ty))
-/


namespace HomCompEquiv

variable {Ty Ty2: Type u} {tys: List (Type u)}


def head (hce: HomCompEquiv) (homPi: (ti1 ti2: TypeInfo Ty (Ty2::tys)) → hce.Ap₂ ti1 ti2) (ti: TypeInfo Ty []) : hce.Ap₂ ti ti :=
  (hce.compEquiv Ty Ty2 tys homPi).fst ti

def tail (hce: HomCompEquiv) (homPi: (ti1 ti2: TypeInfo Ty (Ty2::tys)) → hce.Ap₂ ti1 ti2) (ti1 ti2: TypeInfo Ty2 tys) : hce.Ap₂ ti1 ti2 :=
  (hce.compEquiv Ty Ty2 tys homPi).snd ti1 ti2

def consPi (hce: HomCompEquiv) (pi: ((ti: TypeInfo Ty []) → hce.Ap₂ ti ti)) (homPi: (ti1 ti2: TypeInfo Ty2 tys) → hce.Ap₂ ti1 ti2) (ti1 ti2: TypeInfo Ty (Ty2::tys)) : hce.Ap₂ ti1 ti2 :=
  (hce.compEquiv Ty Ty2 tys).symm ⟨pi, homPi⟩ ti1 ti2


def embedLeft (hce: HomCompEquiv) (pi: ((ti: TypeInfo Ty []) → hce.Ap₂ ti ti)) (homPi: (ti1 ti2: TypeInfo Ty2 tys) → hce.Ap₂ ti1 ti2) (ti1: TypeInfo Ty2 tys) (ti2: TypeInfo Ty (Ty2::tys)) : hce.Ap₂ (ti1.cons Ty) ti2 :=
  hce.consPi pi homPi (ti1.cons Ty) ti2

def embedRight (hce: HomCompEquiv) (pi: ((ti: TypeInfo Ty []) → hce.Ap₂ ti ti)) (homPi: (ti1 ti2: TypeInfo Ty2 tys) → hce.Ap₂ ti1 ti2) (ti1: TypeInfo Ty (Ty2::tys)) (ti2: TypeInfo Ty2 tys) : hce.Ap₂ ti1 (ti2.cons Ty) :=
  hce.consPi pi homPi ti1 (ti2.cons Ty)

def embed (hce: HomCompEquiv) (pi: ((ti: TypeInfo Ty []) → hce.Ap₂ ti ti)) (homPi: (ti1 ti2: TypeInfo Ty2 tys) → hce.Ap₂ ti1 ti2) (ti1 ti2: TypeInfo Ty2 tys) : hce.Ap₂ (ti1.cons Ty) (ti2.cons Ty) :=
  hce.consPi pi homPi (ti1.cons Ty) (ti2.cons Ty)

def consToFreeBiGeneric (hce: HomCompEquiv) (Ty: Type u) : FreeBiGeneric where
  specialize _ _ ti1 ti2 := hce.Ap₂ (ti1.cons Ty) (ti2.cons Ty)




--def consEmbedded (hce: HomCompEquiv) (pi: ((ti: TypeInfo Ty []) → hce.Ap₂ ti ti)) (homPi: (ti1 ti2: TypeInfo Ty2 tys) → hce.Ap₂ (ti1.cons Ty) (ti2.cons Ty)) (ti1 ti2: TypeInfo Ty (Ty2::tys)) : hce.Ap₂ ti1 ti2 :=


--def liftEmbedded (hce: HomCompEquiv) (Ty: Type u) (homPi: (ti1 ti2: TypeInfo Ty2 tys) → hce.Ap₂ (ti1.cons Ty) (ti2.cons Ty)) (ti1 ti2: TypeInfo Ty2 tys) : hce.Ap₂ ti1 ti2 :=


end HomCompEquiv



end FreeBiGeneric



end TypeTable




end Nemonuri.TypeLists.IterSum

end
