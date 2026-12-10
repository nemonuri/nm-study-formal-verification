module

public import Nemonuri.TypeVectors.Basic
public import Mathlib.Data.Vector3
public import Nemonuri.Data.TypeVec.Pred

@[expose] public section

set_option autoImplicit false


namespace Nemonuri

namespace TypeContext

universe u

structure TypeOp where
  arity: ℕ
  op: TypeVec.{u} arity → Type u

namespace TypeOp

def IsThin (tyop: TypeOp.{u}) : Prop := ∀(argVec: TypeVec tyop.arity), Subsingleton (tyop.op argVec)

--@[ext (flat := false)]

/-
structure ThinConcrete extends toConcrete: Concrete.{u} where
  isThin: IsThin toConcrete.toBasic

namespace ThinConcrete

instance (tyop: ThinConcrete) (argVec: TypeVec tyop.arity) : Subsingleton (tyop.op argVec) := tyop.isThin argVec

end ThinConcrete
-/

end TypeOp


def TypeOpVec (opLen: ℕ) : Type (u+1) := Vector3 TypeOp.{u} opLen


inductive TypeExpr (atomLen: ℕ) (opLen: ℕ) where
  | atom (atomIdx: Fin2 atomLen)
  | app (opIdx: Fin2 opLen) (args: List (TypeExpr atomLen opLen))



namespace TypeExpr

mutual

open scoped Fin2
variable {atomLen: ℕ} {opLen: ℕ}

def areEq : TypeExpr atomLen opLen → TypeExpr atomLen opLen → Bool
  | .atom idx1, .atom idx2 => decide (idx1 = idx2)
  | .app idx1 exprs1, app idx2 exprs2 => (decide (idx1 = idx2)) && (areListEq exprs1 exprs2)
  | _, _ => .false

def areListEq : List (TypeExpr atomLen opLen) → List (TypeExpr atomLen opLen) → Bool
  | [], [] => .true
  | expr1::exprs1, expr2::exprs2 => (areEq expr1 expr2) && (areListEq exprs1 exprs2)
  | _, _ => .false

end

mutual

variable {atomLen: ℕ} {opLen: ℕ}

theorem areEq_eq_true_iff_eq (expr1 expr2: TypeExpr atomLen opLen)
  : (areEq expr1 expr2 = .true) ↔ (expr1 = expr2) := by
  rcases expr1 with ⟨idx1⟩ | ⟨idx1, exprs1⟩
  <;> rcases expr2 with ⟨idx2⟩ | ⟨idx2, exprs2⟩
  <;> (dsimp [areEq]; simp)
  intro _
  exact areListEq_eq_true_iff_eq exprs1 exprs2


theorem areListEq_eq_true_iff_eq (exprs1 exprs2: List (TypeExpr atomLen opLen))
  : (areListEq exprs1 exprs2 = .true) ↔ (exprs1 = exprs2) := by
  rcases exprs1 with _ | ⟨expr1, exprs1⟩
  <;> rcases exprs2 with _ | ⟨expr2, exprs2⟩
  <;> (dsimp [areListEq]; simp)
  refine and_congr ?_ ?_
  · exact areEq_eq_true_iff_eq expr1 expr2
  · exact areListEq_eq_true_iff_eq exprs1 exprs2

end

instance {atomLen: ℕ} {opLen: ℕ} : DecidableEq (TypeExpr atomLen opLen) := fun e1 e2 => decidable_of_iff (e1.areEq e2) (areEq_eq_true_iff_eq _ _)

mutual

variable {atomLen: ℕ} {opLen: ℕ}

def castSuccAtom (expr: TypeExpr atomLen opLen) : TypeExpr (atomLen+1) opLen :=
  match expr with
  | .atom idx => .atom idx.castSucc
  | .app idx exprs => .app idx (castSuccAtomList exprs)

def castSuccAtomList (exprs: List (TypeExpr atomLen opLen)) : List (TypeExpr (atomLen+1) opLen) :=
  match exprs with
  | [] => []
  | expr::exprs => (castSuccAtom expr)::(castSuccAtomList exprs)

end



theorem castSuccAtomList_length {atomLen: ℕ} {opLen: ℕ} (exprs: List (TypeExpr atomLen opLen)) : (castSuccAtomList exprs).length = exprs.length := by
  rcases exprs with _ | ⟨_, exprs⟩
  · dsimp [castSuccAtomList]
  · dsimp [castSuccAtomList]
    simp
    exact castSuccAtomList_length exprs

mutual

variable {atomLen: ℕ} {opLen: ℕ}

def succAtom (expr: TypeExpr atomLen opLen) : TypeExpr (atomLen+1) opLen :=
  match expr with
  | .atom idx => .atom idx.fs
  | .app idx exprs => .app idx (succAtomList exprs)

def succAtomList (exprs: List (TypeExpr atomLen opLen)) : List (TypeExpr (atomLen+1) opLen) :=
  match exprs with
  | [] => []
  | expr::exprs => (succAtom expr)::(succAtomList exprs)

end

theorem succAtomList_length {atomLen: ℕ} {opLen: ℕ} (exprs: List (TypeExpr atomLen opLen)) : (succAtomList exprs).length = exprs.length := by
  rcases exprs with _ | ⟨_, exprs⟩
  <;> dsimp [succAtomList]
  simp
  exact succAtomList_length exprs

inductive ForallAtom {atomLen: ℕ} {opLen: ℕ} (P: Fin2 atomLen → Prop) : TypeExpr atomLen opLen → Prop where
  | atom (atomIdx: Fin2 atomLen) (req: P atomIdx) : ForallAtom P (TypeExpr.atom atomIdx)
  | app (opIdx: Fin2 opLen) (args: List (TypeExpr atomLen opLen)) (req: ∀expr ∈ args, ForallAtom P expr)
        : ForallAtom P (TypeExpr.app opIdx args)

section

variable {atomLen: ℕ} {opLen: ℕ} {P: Fin2 atomLen → Prop}

namespace ForallAtom

theorem dest_atom {atomIdx: Fin2 atomLen} (h: ForallAtom P (.atom atomIdx: TypeExpr atomLen opLen)) : P atomIdx := by rcases h; assumption

theorem dest_app {opIdx: Fin2 opLen} {args: List (TypeExpr atomLen opLen)} (h: ForallAtom P (TypeExpr.app opIdx args)) : args.Forall (ForallAtom P) := by
  rcases h
  rw [List.forall_iff_forall_mem]
  assumption

end ForallAtom

@[simp]
theorem forallAtom_atom_iff {atomIdx: Fin2 atomLen} : (ForallAtom P (.atom atomIdx: TypeExpr atomLen opLen)) ↔ (P atomIdx) := by
  constructor
  · exact ForallAtom.dest_atom
  · intro lm1
    apply ForallAtom.atom
    exact lm1

@[simp]
theorem forallAtom_app_iff {opIdx: Fin2 opLen} {args: List (TypeExpr atomLen opLen)}
  : (ForallAtom P (TypeExpr.app opIdx args)) ↔ (args.Forall (ForallAtom P)) := by
  constructor
  · exact ForallAtom.dest_app
  · intro lm1
    apply ForallAtom.app
    rw [← List.forall_iff_forall_mem]
    exact lm1

end

mutual

variable {atomLen: ℕ} {opLen: ℕ} (P: Fin2 atomLen → Prop) [DecidablePred P]

def allAtom (expr: TypeExpr atomLen opLen) : Bool :=
  match expr with
  | .atom idx => decide (P idx)
  | .app _ args => allAtomList args


def allAtomList (exprs: List (TypeExpr atomLen opLen)) : Bool :=
  match exprs with
  | [] => .true
  | expr::exprs => (allAtom expr) && (allAtomList exprs)

end

mutual

variable {atomLen: ℕ} {opLen: ℕ} {P: Fin2 atomLen → Prop} [DecidablePred P]

theorem allAtom_eq_true_iff_forallAtom (expr: TypeExpr atomLen opLen)
  : (expr.allAtom P = .true) ↔ (expr.ForallAtom P) := by
  rcases expr with _ | _
  · dsimp [allAtom]
    simp
  · dsimp [allAtom]
    simp
    exact allAtomList_eq_true_iff_forallAtom_list_forall _

theorem allAtomList_eq_true_iff_forallAtom_list_forall (exprs: List (TypeExpr atomLen opLen))
  : (allAtomList P exprs = .true) ↔ (List.Forall (ForallAtom P) exprs) := by
  rcases exprs with _ | _
  · dsimp [allAtomList]
    simp
  · dsimp [allAtomList]
    simp
    refine and_congr ?_ ?_
    · exact allAtom_eq_true_iff_forallAtom _
    · exact allAtomList_eq_true_iff_forallAtom_list_forall _

end

instance {atomLen: ℕ} {opLen: ℕ} {P: Fin2 atomLen → Prop} [DecidablePred P] (expr: TypeExpr atomLen opLen) : Decidable (expr.ForallAtom P) :=
  decidable_of_iff (expr.allAtom P = .true) (allAtom_eq_true_iff_forallAtom expr)

instance {atomLen: ℕ} {opLen: ℕ} {P: Fin2 atomLen → Prop} [DecidablePred P] (exprs: List (TypeExpr atomLen opLen)) : Decidable (exprs.Forall (ForallAtom P)) :=
  decidable_of_iff (allAtomList P exprs = .true) (allAtomList_eq_true_iff_forallAtom_list_forall exprs)

mutual

variable {atomLen: ℕ} {opLen: ℕ}

def predAtom (expr: TypeExpr (atomLen+1) opLen) (req: expr.ForallAtom (· ≠ Fin2.fz)) : TypeExpr atomLen opLen :=
  match expr with
  | .atom idx => idx.pred (by simpa using req) |> .atom
  | .app idx args => predAtomList args (by simpa using req) |> .app idx

def predAtomList (exprs: List (TypeExpr (atomLen+1) opLen)) (req: exprs.Forall (ForallAtom (· ≠ Fin2.fz))) : List (TypeExpr atomLen opLen) :=
  match exprs with
  | [] => []
  | expr::exprs =>
    have lm1 : (expr.ForallAtom (· ≠ Fin2.fz)) ∧ (exprs.Forall (ForallAtom (· ≠ Fin2.fz))) := by simpa using req
    (predAtom expr lm1.left)::(predAtomList exprs lm1.right)

end

theorem predAtomList_length {atomLen: ℕ} {opLen: ℕ} (exprs: List (TypeExpr (atomLen+1) opLen)) req : (predAtomList exprs req).length = exprs.length := by
  rcases exprs with _ | ⟨_, exprs⟩
  · dsimp [predAtomList]
  · dsimp [predAtomList]
    simp at ⊢ req
    exact predAtomList_length exprs req.right




inductive IsWellFormed {atomLen: ℕ} {opLen: ℕ} (opVec: TypeOpVec.{u} opLen) : TypeExpr atomLen opLen → Prop where
  | atom (atomIdx: Fin2 atomLen) : IsWellFormed opVec (TypeExpr.atom atomIdx)
  | app (opIdx: Fin2 opLen) (args: List (TypeExpr atomLen opLen))
        (req1: args.length = (opVec.nth opIdx).arity) (req2: ∀expr, (expr ∈ args) → IsWellFormed opVec expr)
        : IsWellFormed opVec (TypeExpr.app opIdx args)


namespace IsWellFormed

mutual

variable {atomLen: ℕ} {opLen: ℕ} {opVec: TypeOpVec opLen}

def reduceToType {expr: TypeExpr atomLen opLen} (h: IsWellFormed.{u} opVec expr) (atomVec: TypeVec.{u} atomLen) : Type u :=
  match expr with
  | .atom atomIdx => atomVec atomIdx
  | .app opIdx args =>
    have lm1 : ∀expr, (expr ∈ args) → IsWellFormed opVec expr := by rcases h; assumption
    let tyop := opVec.nth opIdx
    have lm2 : args.length = tyop.arity := by subst tyop; rcases h; assumption
    tyop.op ((reduceToTypeVec args lm1) atomVec |> cast (by rw [lm2]))


def reduceToTypeVec (args: List (TypeExpr atomLen opLen)) (req: ∀expr ∈ args, IsWellFormed opVec expr) (atomVec: TypeVec.{u} atomLen) : TypeVec.{u} args.length := fun idx =>
  match args with
  | [] => idx.toFin.elim0
  | arg::args =>
  have lm1 : (IsWellFormed opVec arg) ∧ (∀expr ∈ args, IsWellFormed opVec expr) := by simpa using req
  match idx with
  | Fin2.fz => reduceToType lm1.left atomVec
  | Fin2.fs idx => (reduceToTypeVec args lm1.right atomVec) idx

end

mutual

variable {atomLen: ℕ} {opLen: ℕ} {opVec: TypeOpVec opLen}

theorem castSucc_atom {expr: TypeExpr atomLen opLen} (h: IsWellFormed opVec expr) : IsWellFormed opVec expr.castSuccAtom := by
  rcases h with _ | ⟨idx, exprs, lm1, lm2⟩
  · dsimp [TypeExpr.castSuccAtom]
    exact .atom _
  · dsimp [TypeExpr.castSuccAtom]
    refine .app _ _ ?_ ?_
    · refine Eq.trans ?_ lm1
      exact TypeExpr.castSuccAtomList_length _
    · exact castSucc_atom_of_list exprs lm2


theorem castSucc_atom_of_list (exprs: List (TypeExpr atomLen opLen)) (req: ∀expr ∈ exprs, IsWellFormed opVec expr) : ∀expr ∈ (castSuccAtomList exprs), IsWellFormed opVec expr := by
  rcases exprs with _ | ⟨expr, exprs⟩
  · dsimp [castSuccAtomList]
    simp
  · dsimp [castSuccAtomList]
    simp at req ⊢
    rcases req with ⟨lm1, lm2⟩
    refine ⟨?_, ?_⟩
    · exact castSucc_atom lm1
    · exact castSucc_atom_of_list exprs lm2

end

mutual

variable {atomLen: ℕ} {opLen: ℕ} {opVec: TypeOpVec opLen}

theorem succ_atom {expr: TypeExpr atomLen opLen} (h: IsWellFormed opVec expr) : IsWellFormed opVec expr.succAtom := by
  rcases h with _ | ⟨idx, exprs, lm1, lm2⟩
  · dsimp [TypeExpr.succAtom]
    exact .atom _
  · dsimp [TypeExpr.succAtom]
    refine .app _ _ ?_ ?_
    · refine Eq.trans ?_ lm1
      exact TypeExpr.succAtomList_length _
    · exact succ_atom_of_list exprs lm2


theorem succ_atom_of_list (exprs: List (TypeExpr atomLen opLen)) (req: ∀expr ∈ exprs, IsWellFormed opVec expr) : ∀expr ∈ (succAtomList exprs), IsWellFormed opVec expr := by
  rcases exprs with _ | ⟨expr, exprs⟩
  · dsimp [succAtomList]
    simp
  · dsimp [succAtomList]
    simp at req ⊢
    rcases req with ⟨lm1, lm2⟩
    refine ⟨?_, ?_⟩
    · exact succ_atom lm1
    · exact succ_atom_of_list exprs lm2

end


mutual

variable {atomLen: ℕ} {opLen: ℕ} {opVec: TypeOpVec opLen}

theorem succ_atom_reduceToType {expr: TypeExpr atomLen opLen} (h: IsWellFormed opVec expr) (atomVec: TypeVec atomLen) (α: Type u) : h.succ_atom.reduceToType (atomVec ::: α) = h.reduceToType atomVec := by
  unfold reduceToType
  rcases expr with _ | ⟨_, args⟩
  · dsimp [succAtom]
    simp [typevec]
  · dsimp [succAtom]
    apply congrArg _
    rw [cast_eq_iff_heq, heq_cast_iff_heq]
    exact succ_atom_reduceToTypeVec args atomVec α _ _


theorem succ_atom_reduceToTypeVec (args: List (TypeExpr atomLen opLen)) (atomVec: TypeVec atomLen) (α: Type u)
  (req1: ∀expr ∈ (succAtomList args), IsWellFormed opVec expr) (req2: ∀expr ∈ args, IsWellFormed opVec expr)
  : (reduceToTypeVec (succAtomList args) req1 (atomVec ::: α)) ≍ (reduceToTypeVec args req2 atomVec) := by
  refine Function.hfunext ?_ ?_
  · rw [succAtomList_length]
  · intro idx1 idx2 lm4
    rcases args with _ | ⟨arg, args⟩
    · dsimp at idx2
      exact idx2.toFin.elim0
    · simp at idx2 ⊢
      dsimp [succAtomList] at ⊢ idx1
      rcases idx1 with _ | ⟨idx1⟩
      <;> rcases idx2 with _ | ⟨idx2⟩
      · dsimp [reduceToTypeVec]
        simp
        simp at req2
        exact succ_atom_reduceToType req2.left atomVec α
      · have lm5 req := Fin2.not_fz_heq_fs _ _ req idx2 lm4
        false_or_by_contra
        apply lm5
        exact succAtomList_length _
      · have lm5 req := Fin2.not_fz_heq_fs _ _ req idx1 lm4.symm
        false_or_by_contra
        apply lm5
        symm
        exact succAtomList_length _
      · dsimp [reduceToTypeVec]
        revert req1 req2
        simp [succAtomList]
        intro lm1 lm2 lm3 lm5
        refine congr_heq ?_ ?_
        · exact succ_atom_reduceToTypeVec args atomVec α _ _
        · exact Fin2.fs_hcongr _ _ (succAtomList_length _) idx1 idx2 lm4

end


mutual

variable {atomLen: ℕ} {opLen: ℕ} {opVec: TypeOpVec opLen}

theorem pred_atom {expr: TypeExpr (atomLen+1) opLen} (h: IsWellFormed opVec expr) (req: expr.ForallAtom (· ≠ Fin2.fz)) : IsWellFormed opVec (expr.predAtom req) := by
  rcases h with _ | ⟨idx, exprs, lm1, lm2⟩
  · dsimp [TypeExpr.predAtom]
    exact .atom _
  · dsimp [TypeExpr.predAtom]
    refine .app _ _ ?_ ?_
    · refine Eq.trans ?_ lm1
      exact TypeExpr.predAtomList_length _ _
    · revert req
      simp
      intro req
      rw [← List.forall_iff_forall_mem] at ⊢ lm2
      exact pred_atom_of_list exprs lm2 req


theorem pred_atom_of_list (exprs: List (TypeExpr (atomLen+1) opLen)) (req1: exprs.Forall (IsWellFormed opVec)) (req2: exprs.Forall (ForallAtom (· ≠ Fin2.fz))) : (predAtomList exprs req2).Forall ((IsWellFormed opVec)) := by
  rcases exprs with _ | ⟨expr, exprs⟩
  · dsimp [predAtomList]
  · dsimp [predAtomList]
    revert req1 req2
    simp
    intro lm1 lm2 lm3 lm4
    refine ⟨?_, ?_⟩
    · exact pred_atom lm1 lm3
    · exact pred_atom_of_list exprs lm2 lm4


end


mutual

variable {atomLen: ℕ} {opLen: ℕ} {opVec: TypeOpVec opLen} (atomVec: TypeVec atomLen) (α: Type u)

theorem pred_atom_reduceToType {expr: TypeExpr (atomLen+1) opLen} (h: IsWellFormed opVec expr) (req: expr.ForallAtom (· ≠ Fin2.fz))
  : (h.pred_atom req).reduceToType atomVec = h.reduceToType (atomVec ::: α) := by
  unfold reduceToType
  rcases expr with _ | ⟨_, args⟩
  · dsimp [predAtom]
    apply TypeVec.pred_apply
  · dsimp [predAtom]
    apply congrArg _
    rw [cast_eq_iff_heq, heq_cast_iff_heq]
    revert req
    simp
    refine pred_atom_reduceToTypeVec args ?_
    rcases h
    rw [List.forall_iff_forall_mem]
    assumption


theorem pred_atom_reduceToTypeVec (args: List (TypeExpr (atomLen+1) opLen)) (req1: args.Forall (IsWellFormed opVec)) (req2: args.Forall (ForallAtom (· ≠ Fin2.fz)))
  : (reduceToTypeVec (predAtomList args req2) (List.forall_iff_forall_mem.mp (pred_atom_of_list _ req1 req2)) atomVec) ≍ (reduceToTypeVec args (List.forall_iff_forall_mem.mp req1) (atomVec ::: α)) := by
  refine Function.hfunext ?_ ?_
  · rw [predAtomList_length]
  · intro idx1 idx2 lm4
    rcases args with _ | ⟨arg, args⟩
    · dsimp at idx2
      exact idx2.toFin.elim0
    · simp at idx2 ⊢
      dsimp [predAtomList] at ⊢ idx1
      rcases idx1 with _ | ⟨idx1⟩
      <;> rcases idx2 with _ | ⟨idx2⟩
      · dsimp [reduceToTypeVec]
        revert req1 req2
        simp
        intro lm1 lm2 lm3 lm4 lm5
        exact pred_atom_reduceToType _ _
      · have lm5 req := Fin2.not_fz_heq_fs _ _ req idx2 lm4
        false_or_by_contra
        apply lm5
        exact predAtomList_length _ _
      · have lm5 req := Fin2.not_fz_heq_fs _ _ req idx1 lm4.symm
        false_or_by_contra
        apply lm5
        symm
        exact predAtomList_length _ _
      · dsimp [reduceToTypeVec]
        revert req1 req2
        simp [predAtomList]
        intro lm1 lm2 lm3 lm4 idx1 lm5
        refine congr_heq ?_ ?_
        · refine pred_atom_reduceToTypeVec _ ?_ _
          exact lm2
        · exact Fin2.fs_hcongr _ _ (predAtomList_length _ _) idx1 idx2 lm5

end



end IsWellFormed

structure WellFormed {atomLen: ℕ} {opLen: ℕ} (opVec: TypeOpVec.{u} opLen) where
  toTypeExpr: TypeExpr atomLen opLen
  valid: IsWellFormed opVec toTypeExpr



end TypeExpr


namespace TypeOpVec

variable {atomLen: ℕ} {opLen: ℕ}

structure IsWellFormedArgList (opVec: TypeOpVec.{u} opLen) (opIdx: Fin2 opLen) (args: List (TypeExpr atomLen opLen)) : Prop where
  length_eq_arity: args.length = (opVec.nth opIdx).arity
  elem_isWellFormed (expr: TypeExpr atomLen opLen) : (expr ∈ args) → expr.IsWellFormed opVec

theorem isWellFormedArgList_iff {opVec: TypeOpVec.{u} opLen} {opIdx: Fin2 opLen} {args: List (TypeExpr atomLen opLen)}
  : (IsWellFormedArgList opVec opIdx args) ↔ (args.length = (opVec.nth opIdx).arity ∧ args.Forall (TypeExpr.IsWellFormed opVec)) := by
  constructor
  · rintro ⟨lm1, lm2⟩
    refine ⟨lm1, ?_⟩
    exact List.forall_iff_forall_mem.mpr lm2
  · rintro ⟨lm1, lm2⟩
    refine ⟨lm1, ?_⟩
    exact List.forall_iff_forall_mem.mp lm2

namespace IsWellFormedArgList

variable {opVec: TypeOpVec.{u} opLen} {opIdx: Fin2 opLen} {args: List (TypeExpr atomLen opLen)}

--instance : Decidable (IsWellFormedArgList opVec opIdx args) := decidable_of_decidable_of_iff isWellFormedArgList_iff.symm


open TypeExpr in
def reduceToTypeVec (h: IsWellFormedArgList opVec opIdx args) (atomVec: TypeVec.{u} atomLen) : TypeVec.{u} (opVec.nth opIdx).arity :=
  IsWellFormed.reduceToTypeVec args h.elem_isWellFormed atomVec |> cast (by congr; exact h.length_eq_arity)

open TypeExpr in
def reduceToType (h: IsWellFormedArgList opVec opIdx args) (atomVec: TypeVec.{u} atomLen) : Type u :=
  (opVec.nth opIdx).op (reduceToTypeVec h atomVec)


theorem castSucc_atom (h: IsWellFormedArgList opVec opIdx args) : IsWellFormedArgList opVec opIdx (TypeExpr.castSuccAtomList args) := by
  rcases h with ⟨lm1, lm2⟩
  refine .mk ?_ ?_
  · refine Eq.trans ?_ lm1
    exact TypeExpr.castSuccAtomList_length _
  · exact TypeExpr.IsWellFormed.castSucc_atom_of_list _ lm2

theorem succ_atom (h: IsWellFormedArgList opVec opIdx args) : IsWellFormedArgList opVec opIdx (TypeExpr.succAtomList args) := by
  rcases h with ⟨lm1, lm2⟩
  refine .mk ?_ ?_
  · refine Eq.trans ?_ lm1
    exact TypeExpr.succAtomList_length _
  · exact TypeExpr.IsWellFormed.succ_atom_of_list _ lm2

theorem succ_atom_reduceToTypeVec (h: IsWellFormedArgList opVec opIdx args) (atomVec: TypeVec.{u} atomLen) (α: Type u)
  : h.succ_atom.reduceToTypeVec (atomVec ::: α) = h.reduceToTypeVec atomVec := by
  dsimp [reduceToTypeVec]
  rw [cast_eq_iff_heq, heq_cast_iff_heq]
  exact TypeExpr.IsWellFormed.succ_atom_reduceToTypeVec _ _ _ _ _

theorem succ_atom_reduceToType (h: IsWellFormedArgList opVec opIdx args) (atomVec: TypeVec.{u} atomLen) (α: Type u)
  : h.succ_atom.reduceToType (atomVec ::: α) = h.reduceToType atomVec := by
  dsimp [reduceToType]
  apply congrArg _
  exact succ_atom_reduceToTypeVec h atomVec α

section PredSection

variable {args: List (TypeExpr (atomLen+1) opLen)}

theorem pred_atom (h: IsWellFormedArgList opVec opIdx args) (req: args.Forall (TypeExpr.ForallAtom (· ≠ Fin2.fz))) : IsWellFormedArgList opVec opIdx (TypeExpr.predAtomList args req) := by
  rcases h with ⟨lm1, lm2⟩
  refine .mk ?_ ?_
  · refine Eq.trans ?_ lm1
    exact TypeExpr.predAtomList_length _ _
  · rw [← List.forall_iff_forall_mem] at lm2 ⊢
    apply TypeExpr.IsWellFormed.pred_atom_of_list
    exact lm2

theorem pred_atom_reduceToTypeVec (h: IsWellFormedArgList opVec opIdx args) (req: args.Forall (TypeExpr.ForallAtom (· ≠ Fin2.fz))) (atomVec: TypeVec.{u} atomLen) (α: Type u)
  : ((h.pred_atom req).reduceToTypeVec atomVec) = h.reduceToTypeVec (atomVec ::: α) := by
  dsimp [reduceToTypeVec]
  rw [cast_eq_iff_heq, heq_cast_iff_heq]
  refine TypeExpr.IsWellFormed.pred_atom_reduceToTypeVec _ _ _ ?_ _
  rewrite [isWellFormedArgList_iff] at h
  exact h.right

theorem pred_atom_reduceToType (h: IsWellFormedArgList opVec opIdx args) (req: args.Forall (TypeExpr.ForallAtom (· ≠ Fin2.fz))) (atomVec: TypeVec.{u} atomLen) (α: Type u)
  : (h.pred_atom req).reduceToType atomVec = h.reduceToType (atomVec ::: α) := by
  dsimp [reduceToType]
  apply congrArg _
  exact pred_atom_reduceToTypeVec h req atomVec α

end PredSection

end IsWellFormedArgList

variable (atomLen) in
structure WellFormedArgList (opVec: TypeOpVec.{u} opLen) (opIdx: Fin2 opLen) where
  args: List (TypeExpr atomLen opLen)
  valid: IsWellFormedArgList opVec opIdx args

namespace WellFormedArgList

instance (opVec: TypeOpVec.{u} opLen) (opIdx: Fin2 opLen) : DecidableEq (WellFormedArgList atomLen opVec opIdx) :=
  fun x1 x2 => decidable_of_iff (x1.args = x2.args) (by rcases x1; rcases x2; simp)

variable {opVec: TypeOpVec.{u} opLen} {opIdx: Fin2 opLen}

def castSuccAtom (args: WellFormedArgList atomLen opVec opIdx) : WellFormedArgList (atomLen+1) opVec opIdx where
  args := TypeExpr.castSuccAtomList args.args
  valid := args.valid.castSucc_atom

def succAtom (args: WellFormedArgList atomLen opVec opIdx) : WellFormedArgList (atomLen+1) opVec opIdx where
  args := TypeExpr.succAtomList args.args
  valid := args.valid.succ_atom

def predAtom (args: WellFormedArgList (atomLen+1) opVec opIdx) (req: args.args.Forall (TypeExpr.ForallAtom (· ≠ Fin2.fz))) : WellFormedArgList atomLen opVec opIdx where
  args := TypeExpr.predAtomList args.args req
  valid := args.valid.pred_atom _

end WellFormedArgList


structure InstanceMap {opLen: ℕ} (opVec: TypeOpVec.{u} opLen) {atomLen: ℕ} (atomVec: TypeVec atomLen) where
  get? (opIdx: Fin2 opLen) (args: WellFormedArgList atomLen opVec opIdx) : Option (args.valid.reduceToType atomVec)

namespace InstanceMap

variable {atomLen: ℕ} {atomVec: TypeVec atomLen} {opLen: ℕ} {opVec: TypeOpVec.{u} opLen}

open Fin2 in
def update (opIdx: Fin2 opLen) (args: WellFormedArgList atomLen opVec opIdx) (inst: args.valid.reduceToType atomVec) (instMap: InstanceMap opVec atomVec) : InstanceMap opVec atomVec :=
  ⟨fun x => if h1: x = opIdx then (Function.update (instMap.get? opIdx) args (.some inst) |> cast (by subst h1; rfl)) else instMap.get? x⟩

def empty : InstanceMap opVec atomVec := ⟨fun _ _ => .none⟩

open scoped Fin2 in
def appendAtom (α: Type u) (instMap: InstanceMap opVec atomVec) : InstanceMap opVec (atomVec ::: α) where
  get? opIdx wfArgs :=
    if h1: wfArgs.args.Forall (TypeExpr.ForallAtom (· ≠ Fin2.fz)) then
      instMap.get? opIdx (wfArgs.predAtom h1) |> cast (by apply congrArg _; exact IsWellFormedArgList.pred_atom_reduceToType wfArgs.valid h1 atomVec α)
    else
      .none

end InstanceMap

end TypeOpVec


end TypeContext

open TypeContext in
structure TypeContext.{u} where
  atomLength: ℕ
  atomVec: TypeVec.{u} atomLength
  opLength: ℕ
  opVec: TypeOpVec.{u} opLength
  instanceMap: opVec.InstanceMap atomVec


namespace TypeContext

universe u

def empty : TypeContext.{u} where
  atomLength := 0
  atomVec := fun x => x.toFin.elim0
  opLength := 0
  opVec := fun x => x.toFin.elim0
  instanceMap := .empty

def appendAtom (α: Type u) (tctx: TypeContext.{u}) : TypeContext.{u} where
  atomLength := tctx.atomLength + 1
  atomVec := tctx.atomVec ::: α
  opLength := tctx.opLength
  opVec := tctx.opVec
  instanceMap := tctx.instanceMap.appendAtom α


end TypeContext


end Nemonuri

end
