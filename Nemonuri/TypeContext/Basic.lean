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

@[defeq]
theorem typeOpVec_def {opLen: ℕ} : TypeOpVec opLen = Vector3 TypeOp.{u} opLen := rfl

namespace TypeOpVec

protected def nil : TypeOpVec 0 := Vector3.nil

def consOp (tyop: TypeOp.{u}) {opLen: ℕ} (tyopv: TypeOpVec.{u} opLen) : TypeOpVec (opLen + 1) := tyopv.cons tyop

def tailOp {opLen: ℕ} (tyopv: TypeOpVec.{u} (opLen+1)) : TypeOpVec opLen := tyopv.tail

def headOp {opLen: ℕ} (tyopv: TypeOpVec.{u} (opLen+1)) : TypeOp := tyopv.head

@[simp]
theorem consOp_headOp_tailOp {opLen: ℕ} (tyopv: TypeOpVec.{u} (opLen+1)) : (tyopv.tailOp.consOp tyopv.headOp) = tyopv := Vector3.cons_head_tail _

@[simp]
theorem pred_tailOp_nth {opLen: ℕ} (tyopv: TypeOpVec.{u} (opLen+1)) (idx: Fin2 (opLen+1)) (req: idx ≠ Fin2.fz) : tyopv.tailOp.nth (idx.pred req) = tyopv.nth idx := by
  rcases idx
  · simp at req
  · dsimp [Fin2.pred]
    simp
    dsimp [tailOp, Vector3.nth]
    unfold Vector3.tail
    rfl

end TypeOpVec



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





inductive ForallTypeOp {atomLen: ℕ} {opLen: ℕ} (P: Fin2 opLen → Prop) : TypeExpr atomLen opLen → Prop where
  | atom (atomIdx: Fin2 atomLen) : ForallTypeOp P (TypeExpr.atom atomIdx)
  | app (opIdx: Fin2 opLen) (args: List (TypeExpr atomLen opLen)) (req1: P opIdx) (req2: ∀expr ∈ args, ForallTypeOp P expr)
        : ForallTypeOp P (TypeExpr.app opIdx args)


section

variable {atomLen: ℕ} {opLen: ℕ} {P: Fin2 opLen → Prop}

namespace ForallTypeOp

@[simp]
theorem dest_atom {atomIdx: Fin2 atomLen} : ForallTypeOp P (.atom atomIdx: TypeExpr atomLen opLen) := by apply atom

theorem dest_app {opIdx: Fin2 opLen} {args: List (TypeExpr atomLen opLen)} (h: ForallTypeOp P (TypeExpr.app opIdx args)) : (P opIdx) ∧ (args.Forall (ForallTypeOp P)) := by
  rcases h
  rw [List.forall_iff_forall_mem]
  refine ⟨?_, ?_⟩ <;> assumption

end ForallTypeOp

@[simp]
theorem forallTypeOp_app_iff {opIdx: Fin2 opLen} {args: List (TypeExpr atomLen opLen)}
  : (ForallTypeOp P (TypeExpr.app opIdx args)) ↔ ((P opIdx) ∧ (args.Forall (ForallTypeOp P))) := by
  constructor
  · exact ForallTypeOp.dest_app
  · rintro ⟨lm1, lm2⟩
    refine ForallTypeOp.app _ _ ?_ ?_
    · exact lm1
    · rw [← List.forall_iff_forall_mem]
      exact lm2

end

mutual

variable {atomLen: ℕ} {opLen: ℕ} (P: Fin2 opLen → Prop) [DecidablePred P]

def allTypeOp (expr: TypeExpr atomLen opLen) : Bool :=
  match expr with
  | .atom _ => .true
  | .app opIdx exprs => (decide (P opIdx)) && allTypeOpList exprs


def allTypeOpList (exprs: List (TypeExpr atomLen opLen)) : Bool :=
  match exprs with
  | [] => .true
  | expr::exprs => (allTypeOp expr) && (allTypeOpList exprs)

end

mutual

variable {atomLen: ℕ} {opLen: ℕ} {P: Fin2 opLen → Prop} [DecidablePred P]

theorem allTypeOp_eq_true_iff_forallTypeOp (expr: TypeExpr atomLen opLen)
  : (expr.allTypeOp P = .true) ↔ (expr.ForallTypeOp P) := by
  rcases expr with _ | _
  · dsimp [allTypeOp]
    simp
  · dsimp [allTypeOp]
    simp
    intro _
    exact allTypeOpList_eq_true_iff_allTypeOpList_list_forall _

theorem allTypeOpList_eq_true_iff_allTypeOpList_list_forall (exprs: List (TypeExpr atomLen opLen))
  : (allTypeOpList P exprs = .true) ↔ (exprs.Forall (ForallTypeOp P)) := by
  rcases exprs with _ | _
  · dsimp [allTypeOpList]
    simp
  · dsimp [allTypeOpList]
    simp
    refine and_congr ?_ ?_
    · exact allTypeOp_eq_true_iff_forallTypeOp _
    · exact allTypeOpList_eq_true_iff_allTypeOpList_list_forall _

end

instance {atomLen: ℕ} {opLen: ℕ} {P: Fin2 opLen → Prop} [DecidablePred P] (expr: TypeExpr atomLen opLen) : Decidable (expr.ForallTypeOp P) :=
  decidable_of_iff (expr.allTypeOp P = .true) (allTypeOp_eq_true_iff_forallTypeOp expr)

instance {atomLen: ℕ} {opLen: ℕ} {P: Fin2 opLen → Prop} [DecidablePred P] (exprs: List (TypeExpr atomLen opLen)) : Decidable (exprs.Forall (ForallTypeOp P)) :=
  decidable_of_iff (allTypeOpList P exprs = .true) (allTypeOpList_eq_true_iff_allTypeOpList_list_forall exprs)



mutual

variable {atomLen: ℕ} {opLen: ℕ}

def predTypeOp (expr: TypeExpr atomLen (opLen+1)) (req: expr.ForallTypeOp (· ≠ Fin2.fz)) : TypeExpr atomLen opLen :=
  match expr with
  | .atom idx => .atom idx
  | .app idx args =>
    have lm1 : (idx ≠ Fin2.fz) ∧ (args.Forall (ForallTypeOp (· ≠ Fin2.fz))) := by simpa using req
    predTypeOpList args (lm1.right) |> .app (idx.pred (lm1.left))

def predTypeOpList (exprs: List (TypeExpr atomLen (opLen+1))) (req: exprs.Forall (ForallTypeOp (· ≠ Fin2.fz))) : List (TypeExpr atomLen opLen) :=
  match exprs with
  | [] => []
  | expr::exprs =>
    have lm1 : (expr.ForallTypeOp (· ≠ Fin2.fz)) ∧ (exprs.Forall (ForallTypeOp (· ≠ Fin2.fz))) := by simpa using req
    (predTypeOp expr lm1.left)::(predTypeOpList exprs lm1.right)

end

theorem predTypeOpList_length {atomLen: ℕ} {opLen: ℕ} (exprs: List (TypeExpr atomLen (opLen+1))) req : (predTypeOpList exprs req).length = exprs.length := by
  rcases exprs with _ | ⟨_, exprs⟩
  · dsimp [predTypeOpList]
  · dsimp [predTypeOpList]
    simp at ⊢ req
    exact predTypeOpList_length exprs req.right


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
    have lm1 : args.Forall (IsWellFormed opVec) := by rcases h; rw [List.forall_iff_forall_mem]; assumption
    let tyop := opVec.nth opIdx
    have lm2 : args.length = tyop.arity := by subst tyop; rcases h; assumption
    tyop.op ((reduceToTypeVec args lm1) atomVec |> cast (by rw [lm2]))

--∀expr ∈ args, IsWellFormed opVec expr
def reduceToTypeVec (args: List (TypeExpr atomLen opLen)) (req: args.Forall (IsWellFormed opVec)) (atomVec: TypeVec.{u} atomLen) : TypeVec.{u} args.length := fun idx =>
  match args with
  | [] => idx.toFin.elim0
  | arg::args =>
  have lm1 : (IsWellFormed opVec arg) ∧ (args.Forall (IsWellFormed opVec)) := by simpa using req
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
    · rewrite [← List.forall_iff_forall_mem] at ⊢ lm2
      exact castSucc_atom_of_list exprs lm2


theorem castSucc_atom_of_list (exprs: List (TypeExpr atomLen opLen)) (req: exprs.Forall (IsWellFormed opVec)) : (castSuccAtomList exprs).Forall (IsWellFormed opVec) := by
  rcases exprs with _ | ⟨expr, exprs⟩
  · dsimp [castSuccAtomList]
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
    · rewrite [← List.forall_iff_forall_mem] at ⊢ lm2
      exact succ_atom_of_list exprs lm2


theorem succ_atom_of_list (exprs: List (TypeExpr atomLen opLen)) (req: exprs.Forall (IsWellFormed opVec)) : (succAtomList exprs).Forall (IsWellFormed opVec) := by
  rcases exprs with _ | ⟨expr, exprs⟩
  · dsimp [succAtomList]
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
    exact succ_atom_reduceToTypeVec args atomVec α _


theorem succ_atom_reduceToTypeVec (args: List (TypeExpr atomLen opLen)) (atomVec: TypeVec atomLen) (α: Type u)
  (req: args.Forall (IsWellFormed opVec))
  : (reduceToTypeVec (succAtomList args) (succ_atom_of_list args req) (atomVec ::: α)) ≍ (reduceToTypeVec args req atomVec) := by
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
        simp at req
        exact succ_atom_reduceToType req.left atomVec α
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
        revert req
        simp
        intro lm1 lm2
        refine congr_heq ?_ ?_
        · exact succ_atom_reduceToTypeVec args atomVec α _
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

variable {atomLen: ℕ} {opLen: ℕ} {opVec: TypeOpVec (opLen+1)}

theorem tailOp_typeOp {expr: TypeExpr atomLen (opLen+1)} (h: IsWellFormed opVec expr) (req: expr.ForallTypeOp (· ≠ Fin2.fz)) : IsWellFormed opVec.tailOp (expr.predTypeOp req) := by
  rcases h with _ | ⟨idx, exprs, lm1, lm2⟩
  · dsimp [TypeExpr.predTypeOp]
    exact .atom _
  · dsimp [TypeExpr.predTypeOp]
    refine .app _ _ ?_ ?_
    · revert req
      simp
      intro lm3 lm4
      refine Eq.trans ?_ lm1
      exact TypeExpr.predTypeOpList_length _ _
    · revert req
      simp
      intro lm3 lm4
      rw [← List.forall_iff_forall_mem] at ⊢ lm2
      exact tailOp_typeOp_of_list exprs lm2 lm4


theorem tailOp_typeOp_of_list (exprs: List (TypeExpr atomLen (opLen+1))) (req1: exprs.Forall (IsWellFormed opVec)) (req2: exprs.Forall (ForallTypeOp (· ≠ Fin2.fz)))
  : (predTypeOpList exprs req2).Forall (IsWellFormed opVec.tailOp) := by
  rcases exprs with _ | ⟨expr, exprs⟩
  · dsimp [predTypeOpList]
  · dsimp [predTypeOpList]
    revert req1 req2
    simp
    intro lm1 lm2 lm3 lm4
    refine ⟨?_, ?_⟩
    · exact tailOp_typeOp lm1 lm3
    · exact tailOp_typeOp_of_list exprs lm2 lm4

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
    exact pred_atom_reduceToTypeVec args _


theorem pred_atom_reduceToTypeVec (args: List (TypeExpr (atomLen+1) opLen)) (req1: args.Forall (IsWellFormed opVec)) (req2: args.Forall (ForallAtom (· ≠ Fin2.fz)))
  : (reduceToTypeVec (predAtomList args req2) ((pred_atom_of_list _ req1 req2)) atomVec) ≍ (reduceToTypeVec args (req1) (atomVec ::: α)) := by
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
        · exact pred_atom_reduceToTypeVec _ _ _
        · exact Fin2.fs_hcongr _ _ (predAtomList_length _ _) idx1 idx2 lm5

end

mutual

variable {atomLen: ℕ} {opLen: ℕ} {opVec: TypeOpVec (opLen+1)} (atomVec: TypeVec atomLen)

theorem tailOp_typeOp_reduceToType {expr: TypeExpr atomLen (opLen+1)} (h: IsWellFormed opVec expr) (req: expr.ForallTypeOp (· ≠ Fin2.fz))
  : (h.tailOp_typeOp req).reduceToType atomVec = h.reduceToType atomVec := by
  unfold reduceToType
  rcases expr with _ | ⟨opIdx, args⟩
  · dsimp [predTypeOp]
  · dsimp [predTypeOp]
    rcases req with _ | ⟨_,_, lm1, lm2⟩
    refine congr_heq ?_ ?_
    · rw [TypeOpVec.pred_tailOp_nth opVec opIdx lm1]
    · simp only [heq_cast_iff_heq, cast_heq_iff_heq]
      exact tailOp_typeOp_reduceToTypeVec args _ _


theorem tailOp_typeOp_reduceToTypeVec (args: List (TypeExpr atomLen (opLen+1))) (req1: args.Forall (IsWellFormed opVec)) (req2: args.Forall (ForallTypeOp (· ≠ Fin2.fz)))
  : (reduceToTypeVec (predTypeOpList args req2) ((tailOp_typeOp_of_list _ req1 req2)) atomVec) ≍ (reduceToTypeVec args (req1) atomVec) := by
  refine Function.hfunext ?_ ?_
  · rw [predTypeOpList_length]
  · intro idx1 idx2 lm4
    rcases args with _ | ⟨arg, args⟩
    · dsimp at idx2
      exact idx2.toFin.elim0
    · simp at idx2 ⊢
      dsimp [predTypeOpList] at ⊢ idx1
      rcases idx1 with _ | ⟨idx1⟩
      <;> rcases idx2 with _ | ⟨idx2⟩
      · dsimp [reduceToTypeVec]
        revert req1 req2
        simp
        intro lm1 lm2 lm3 lm4 lm5
        exact tailOp_typeOp_reduceToType _ _
      · have lm5 req := Fin2.not_fz_heq_fs _ _ req idx2 lm4
        false_or_by_contra
        apply lm5
        exact predTypeOpList_length _ _
      · have lm5 req := Fin2.not_fz_heq_fs _ _ req idx1 lm4.symm
        false_or_by_contra
        apply lm5
        symm
        exact predTypeOpList_length _ _
      · dsimp [reduceToTypeVec]
        revert req1 req2
        simp [predTypeOpList]
        intro lm1 lm2 lm3 lm4 idx1 lm5
        refine congr_heq ?_ ?_
        · exact tailOp_typeOp_reduceToTypeVec _ _ _
        · exact Fin2.fs_hcongr _ _ (predTypeOpList_length _ _) idx1 idx2 lm5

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
  elem_isWellFormed : args.Forall (TypeExpr.IsWellFormed opVec)

theorem isWellFormedArgList_iff {opVec: TypeOpVec.{u} opLen} {opIdx: Fin2 opLen} {args: List (TypeExpr atomLen opLen)}
  : (IsWellFormedArgList opVec opIdx args) ↔ (args.length = (opVec.nth opIdx).arity ∧ args.Forall (TypeExpr.IsWellFormed opVec)) := by
  constructor
  · rintro ⟨lm1, lm2⟩
    exact ⟨lm1, lm2⟩
  · rintro ⟨lm1, lm2⟩
    exact ⟨lm1, lm2⟩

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
  exact TypeExpr.IsWellFormed.succ_atom_reduceToTypeVec _ _ _ _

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
  · apply TypeExpr.IsWellFormed.pred_atom_of_list
    exact lm2

theorem pred_atom_reduceToTypeVec (h: IsWellFormedArgList opVec opIdx args) (req: args.Forall (TypeExpr.ForallAtom (· ≠ Fin2.fz))) (atomVec: TypeVec.{u} atomLen) (α: Type u)
  : ((h.pred_atom req).reduceToTypeVec atomVec) = h.reduceToTypeVec (atomVec ::: α) := by
  dsimp [reduceToTypeVec]
  rw [cast_eq_iff_heq, heq_cast_iff_heq]
  exact TypeExpr.IsWellFormed.pred_atom_reduceToTypeVec _ _ _ _ _

theorem pred_atom_reduceToType (h: IsWellFormedArgList opVec opIdx args) (req: args.Forall (TypeExpr.ForallAtom (· ≠ Fin2.fz))) (atomVec: TypeVec.{u} atomLen) (α: Type u)
  : (h.pred_atom req).reduceToType atomVec = h.reduceToType (atomVec ::: α) := by
  dsimp [reduceToType]
  apply congrArg _
  exact pred_atom_reduceToTypeVec h req atomVec α

end PredSection

section TailOpSection

variable {opVec: TypeOpVec.{u} (opLen+1)} {opIdx: Fin2 (opLen+1)} {args: List (TypeExpr atomLen (opLen+1))}

theorem tailOp_typeOp (h: IsWellFormedArgList opVec opIdx args) (req1: opIdx ≠ Fin2.fz) (req2: args.Forall (TypeExpr.ForallTypeOp (· ≠ Fin2.fz)))
  : IsWellFormedArgList opVec.tailOp (opIdx.pred req1) (TypeExpr.predTypeOpList args req2) := by
  rcases h with ⟨lm1, lm2⟩
  refine .mk ?_ ?_
  · simp
    refine Eq.trans ?_ lm1
    exact TypeExpr.predTypeOpList_length _ _
  · apply TypeExpr.IsWellFormed.tailOp_typeOp_of_list
    exact lm2

variable (h: IsWellFormedArgList opVec opIdx args) (req1: opIdx ≠ Fin2.fz) (req2: args.Forall (TypeExpr.ForallTypeOp (· ≠ Fin2.fz))) (atomVec: TypeVec.{u} atomLen)

theorem tailOp_typeOp_reduceToType : (h.tailOp_typeOp req1 req2).reduceToType atomVec = h.reduceToType atomVec := by
  dsimp [reduceToType]
  refine congr_heq ?_ ?_
  · rw [TypeOpVec.pred_tailOp_nth opVec opIdx req1]
  · dsimp [reduceToTypeVec]
    simp
    apply TypeExpr.IsWellFormed.tailOp_typeOp_reduceToTypeVec


end TailOpSection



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

def tailOpTypeOp {opVec: TypeOpVec.{u} (opLen+1)} {opIdx: Fin2 (opLen+1)} (wfArgs: WellFormedArgList atomLen opVec opIdx)
                 (req1: opIdx ≠ Fin2.fz) (req2: wfArgs.args.Forall (TypeExpr.ForallTypeOp (· ≠ Fin2.fz))) : WellFormedArgList atomLen opVec.tailOp (opIdx.pred req1) where
  args := TypeExpr.predTypeOpList wfArgs.args req2
  valid := wfArgs.valid.tailOp_typeOp _ _

end WellFormedArgList

structure InstanceMap.Indicator {opLen: ℕ} (opVec: TypeOpVec.{u} opLen) {atomLen: ℕ} (atomVec: TypeVec atomLen) where
  isSome (opIdx: Fin2 opLen) (args: WellFormedArgList atomLen opVec opIdx) : Bool

open InstanceMap in
structure InstanceMap {opLen: ℕ} (opVec: TypeOpVec.{u} opLen) {atomLen: ℕ} (atomVec: TypeVec atomLen) (indi: Indicator opVec atomVec) where
  get? (opIdx: Fin2 opLen) (args: WellFormedArgList atomLen opVec opIdx) : Option (args.valid.reduceToType atomVec)
  valid (opIdx: Fin2 opLen) (args: WellFormedArgList atomLen opVec opIdx) : (indi.isSome opIdx args = (get? opIdx args).isSome)

namespace InstanceMap

variable {atomLen: ℕ} {atomVec: TypeVec atomLen} {opLen: ℕ} {opVec: TypeOpVec.{u} opLen}

namespace Indicator

def empty : Indicator opVec atomVec where
  isSome _ _ := .false

open scoped Fin2 in
def update (opIdx: Fin2 opLen) (args: WellFormedArgList atomLen opVec opIdx) (indi: Indicator opVec atomVec) : Indicator opVec atomVec where
  isSome x1 :=
    if h1: x1 = opIdx then
      (Function.update (indi.isSome opIdx) args .true) |> cast (by subst h1; rfl)
    else
      indi.isSome x1

open scoped Fin2 in
def appendAtom (α: Type u) (indi: Indicator opVec atomVec) : Indicator opVec (atomVec ::: α) where
  isSome opIdx wfArgs :=
    if h1: wfArgs.args.Forall (TypeExpr.ForallAtom (· ≠ Fin2.fz)) then
      (indi.isSome opIdx (wfArgs.predAtom h1))
    else
      .false

end Indicator


def empty : InstanceMap opVec atomVec .empty where
  get? _ _ := .none
  valid _ _ := by dsimp [Indicator.empty]


open Fin2 in
def update (opIdx: Fin2 opLen) (args: WellFormedArgList atomLen opVec opIdx) (inst: args.valid.reduceToType atomVec) {indi: Indicator opVec atomVec} (instMap: InstanceMap opVec atomVec indi)
  : InstanceMap opVec atomVec (indi.update opIdx args) where
  get? x := if h1: x = opIdx then (Function.update (instMap.get? opIdx) args (.some inst) |> cast (by subst h1; rfl)) else instMap.get? x
  valid x wfArgs := by
    dsimp [Indicator.update]
    have lm2 := instMap.valid x
    split
    · rename_i lm1
      subst lm1
      simp
      dsimp [Function.update]
      split
      · rename_i lm1
        subst lm1
        simp
      · exact lm2 wfArgs
    · exact lm2 wfArgs


open scoped Fin2 in
def appendAtom (α: Type u) {indi: Indicator opVec atomVec} (instMap: InstanceMap opVec atomVec indi) : InstanceMap opVec (atomVec ::: α) (indi.appendAtom α) where
  get? opIdx wfArgs :=
    if h1: wfArgs.args.Forall (TypeExpr.ForallAtom (· ≠ Fin2.fz)) then
      instMap.get? opIdx (wfArgs.predAtom h1) |> cast (by apply congrArg _; exact IsWellFormedArgList.pred_atom_reduceToType wfArgs.valid h1 atomVec α)
    else
      .none
  valid opIdx wfArgs := by
    dsimp [Indicator.appendAtom]
    split
    · rename_i lm1
      have lm2 := wfArgs.valid.pred_atom_reduceToType lm1 atomVec α
      rw [instMap.valid opIdx (wfArgs.predAtom lm1)]
      refine congr_heq ?_ ?_
      · refine Function.hfunext ?_ ?_
        · rw [← lm2]; rfl
        · intro x1 x2 lm3
          revert x2
          rw [← lm2]
          revert x1
          dsimp [WellFormedArgList.predAtom]
          simp
      · simp
    · simp


open scoped Fin2 in
def consOp (tyop: TypeOp) (instMap: InstanceMap opVec atomVec) : InstanceMap (opVec.consOp tyop) atomVec where
  get? opIdx wfArgs :=
    match opIdx with
    | Fin2.fz => .none
    | Fin2.fs opIdx =>
      if h1: wfArgs.args.Forall (TypeExpr.ForallTypeOp (· ≠ Fin2.fz)) then
        instMap.get? opIdx (wfArgs.tailOpTypeOp (by simp) h1)
        |> cast (by apply congrArg _; exact IsWellFormedArgList.tailOp_typeOp_reduceToType wfArgs.valid (by simp) h1 atomVec)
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
  opVec := .nil
  instanceMap := .empty

def appendAtom (α: Type u) (tctx: TypeContext.{u}) : TypeContext.{u} where
  atomLength := tctx.atomLength + 1
  atomVec := tctx.atomVec ::: α
  opLength := tctx.opLength
  opVec := tctx.opVec
  instanceMap := tctx.instanceMap.appendAtom α

def consOp (tyop: TypeOp) (tctx: TypeContext.{u}) : TypeContext.{u} where
  atomLength := tctx.atomLength
  atomVec := tctx.atomVec
  opLength := tctx.opLength+1
  opVec := tctx.opVec.consOp tyop
  instanceMap := tctx.instanceMap.consOp tyop

end TypeContext


end Nemonuri

end
