module

public import Nemonuri.TypeVectors.Basic
public import Mathlib.Data.Vector3
public import Nemonuri.Data.TypeVec.Pred
public import Std.Data.ExtDHashMap.Basic
public import Nemonuri.Data.List.GetElem


@[expose] public section

set_option autoImplicit false


namespace Nemonuri

namespace TypeContext

universe u

structure Shape : Type where
  atomLength: ℕ
  opArities: List ℕ

namespace Shape

def succAtomLength (sh: Shape) : Shape := { sh with atomLength := sh.atomLength + 1 }

def consOpArities (arity: ℕ) (sh: Shape) : Shape := { sh with opArities := arity :: sh.opArities }

end Shape

mutual

set_option genSizeOfSpec false

inductive TypeExpr (sh: Shape) where
  | atom (idx: Fin2 sh.atomLength)
  | app (opIdx: Fin sh.opArities.length) (len: ℕ) (req: len = sh.opArities[opIdx.rev]) (exprs: TypeExprVec sh len)


inductive TypeExprVec (sh: Shape) : ℕ → Type _ where
  | nil : TypeExprVec sh 0
  | cons (len: ℕ) (expr: TypeExpr sh) : TypeExprVec sh len → TypeExprVec sh (len+1)

end

mutual

variable {sh: Shape}

def TypeExpr.areEq (expr1 expr2: TypeExpr sh) : Bool :=
  match expr1, expr2 with
  | .atom idx1, .atom idx2 => decide (idx1 = idx2)
  | .app opIdx1 len1 _ exprs1, .app opIdx2 len2 _ exprs2 =>
    (decide (opIdx1 = opIdx2)) && (if h1: len1 = len2 then exprs1.areEq (h1 ▸ exprs2) else .false)
  | _, _ => .false

def TypeExprVec.areEq {len: ℕ} (exprs1 exprs2: TypeExprVec sh len) : Bool :=
  match exprs1, exprs2 with
  | .nil, .nil => .true
  | .cons _ expr1 exprs1, .cons _ expr2 exprs2 => (expr1.areEq expr2) && (exprs1.areEq exprs2)
  | _, _ => .false

end



mutual

variable {sh: Shape}

theorem TypeExpr.areEq_eq_true_iff_eq (expr1 expr2: TypeExpr sh) : (expr1.areEq expr2 = .true) ↔ (expr1 = expr2) := by
  rcases expr1 with ⟨idx1⟩ | ⟨idx1, len1, lm1, exprs1⟩
  <;> rcases expr2 with ⟨idx2⟩ | ⟨idx2, len2, lm2, exprs2⟩
  <;> simp [TypeExpr.areEq]
  have lm_t1 (req: len1 = len2) := TypeExprVec.areEq_eq_true_iff_eq exprs1 (req ▸ exprs2)
  intro lm3
  subst lm1 lm2 lm3
  simp at ⊢ lm_t1
  exact lm_t1

theorem TypeExprVec.areEq_eq_true_iff_eq {len: ℕ} (exprs1 exprs2: TypeExprVec sh len) : (exprs1.areEq exprs2 = .true) ↔ (exprs1 = exprs2) := by
  rcases exprs1 with _ | ⟨_, expr1, exprs1⟩
  <;> rcases exprs2 with _ | ⟨_, expr2, exprs2⟩
  <;> simp [TypeExprVec.areEq]
  refine and_congr ?_ ?_
  · exact TypeExpr.areEq_eq_true_iff_eq _ _
  · exact TypeExprVec.areEq_eq_true_iff_eq _ _

end

instance {sh: Shape} : DecidableEq (TypeExpr sh) := fun e1 e2 => decidable_of_decidable_of_iff (TypeExpr.areEq_eq_true_iff_eq e1 e2)

instance {sh: Shape} {len: ℕ} : DecidableEq (TypeExprVec sh len) := fun e1 e2 => decidable_of_decidable_of_iff (TypeExprVec.areEq_eq_true_iff_eq e1 e2)


mutual

variable {sh: Shape}

def TypeExpr.toHash : TypeExpr sh → UInt64
  | .atom idx => idx.toHash
  | .app opIdx _ _ exprs => mixHash (Hashable.hash opIdx) exprs.toHash

def TypeExprVec.toHash {len: ℕ} : TypeExprVec sh len → UInt64
  | .nil => 0
  | .cons _ expr exprs => mixHash expr.toHash exprs.toHash

end

instance {sh: Shape} : Hashable (TypeExpr sh) := ⟨TypeExpr.toHash⟩

instance {sh: Shape} {len: ℕ} : Hashable (TypeExprVec sh len) := ⟨TypeExprVec.toHash⟩


inductive PreTypeOp : (appN: ℕ) → (TypeVec.{u} appN) → (remN: ℕ) → Type (u+1) where
  | fix (appN: ℕ) (tyv: TypeVec.{u} appN) (α: Type u) : PreTypeOp appN tyv 0
  | abs (appN: ℕ) (tyv: TypeVec.{u} appN) (remN: ℕ) (req: remN ≠ 0) (cont: (α: Type u) → PreTypeOp (appN+1) (tyv ::: α) (remN - 1))
        : PreTypeOp appN tyv remN



structure TypeOp (arity: ℕ) : Type (u+1) where
  appLength: ℕ
  appTypeVec: TypeVec.{u} appLength
  pre: PreTypeOp appLength appTypeVec arity

namespace TypeOp

def FixType : TypeOp.{u} 0 → Type u
  | ⟨_, _, .fix _ _ α⟩ => α

def app (α: Type u) {arity: ℕ} (tyop: TypeOp arity) : TypeOp (arity-1) :=
  match arity, tyop with
  | 0, tyop => tyop
  | arity+1, ⟨_, _, .abs _ _ _ _ cont⟩ => ⟨_, _, cont α⟩

def appVec {arity: ℕ} (tyv: TypeVec.{u} arity) (tyop: TypeOp.{u} arity) : TypeOp 0 :=
  match arity with
  | 0 => tyop
  | _+1 => appVec tyv.drop (tyop.app tyv.last)

def mvTypeFun {arity: ℕ} (tyop: TypeOp.{u} arity) (tyv: TypeVec.{u} arity) : Type u := (tyop.appVec tyv).FixType

end TypeOp


inductive TypeOpMap : (List ℕ) → Type (u+1) where
  | nil: TypeOpMap []
  | cons (arity: ℕ) (tyop: TypeOp.{u} arity) {arities: List ℕ} : TypeOpMap arities → TypeOpMap (arity :: arities)


namespace TypeOpMap


def get {arities: List ℕ} (tom: TypeOpMap.{u} arities) (idx: Fin arities.length) : TypeOp.{u} arities[idx] :=
  match arities, tom with
  | arity::arities, .cons _ tyop tom =>
  match idx with
  | ⟨0, _⟩ => tyop
  | ⟨idx+1, lm1⟩ => get tom ⟨idx, by simpa using lm1⟩

def getCast {arities: List ℕ} (tom: TypeOpMap.{u} arities) (idx: Fin arities.length) (arity: ℕ) (req: arity = arities[idx]) : TypeOp.{u} arity :=
  (tom.get idx) |> cast (by subst req; rfl)

@[defeq, simp]
theorem getCast_get {arities: List ℕ} (tom: TypeOpMap.{u} arities) (idx: Fin arities.length)
  : tom.getCast idx arities[idx] rfl = tom.get idx := by
  dsimp [getCast]


theorem cons_getCast (arity: ℕ) (tyop: TypeOp.{u} arity) {arities: List ℕ} (tom: TypeOpMap.{u} arities) (idx: Fin arities.length) (arity2: ℕ) (req: arity2 = arities[idx.rev])
  : (tom.cons arity tyop).getCast idx.castSucc.rev arity2 (req.trans (List.getElem_cons_castSucc_rev _ _ idx).symm) = tom.getCast idx.rev arity2 req := by
  simp [Fin.rev_castSucc]
  have (eq := lm1) idxRev := idx.rev
  simp only [← lm1]
  subst req
  dsimp [getCast]
  rw [cast_inj]
  rcases idxRev with ⟨idxRev, lm2⟩
  conv => lhs; unfold get; simp


end TypeOpMap



mutual

inductive PreIType (sh: Shape) (atomVec: TypeVec.{u} sh.atomLength) (opMap: TypeOpMap.{u} sh.opArities) : TypeExpr sh → Type u → Type (u+1) where
  | atom (idx: Fin2 sh.atomLength) (α: Type u) (req: α = atomVec idx.rev) : PreIType sh atomVec opMap (.atom idx) α
  | app (opIdx: Fin sh.opArities.length) (len: ℕ) (req1: len = sh.opArities[opIdx.rev])
        (exprs: TypeExprVec sh len) (tyv: TypeVec.{u} len)
        (ptyv: PreITypeVec sh atomVec opMap len exprs tyv)
        (α: Type u) (req2: α = ((opMap.getCast opIdx.rev len req1).appVec tyv).FixType)
        : PreIType sh atomVec opMap (.app opIdx len req1 exprs) α


inductive PreITypeVec (sh: Shape) (atomVec: TypeVec.{u} sh.atomLength) (opMap: TypeOpMap.{u} sh.opArities) : (len: ℕ) → TypeExprVec sh len → TypeVec.{u} len → Type (u+1) where
  | nil : PreITypeVec sh atomVec opMap 0 .nil .nil
  | cons (expr: TypeExpr sh) (α: Type u) (pty: PreIType sh atomVec opMap expr α)
         (len: ℕ) (exprs: TypeExprVec sh len) (tyv: TypeVec.{u} len)
        : PreITypeVec sh atomVec opMap len exprs tyv → PreITypeVec sh atomVec opMap (len+1) (exprs.cons len expr) (tyv ::: α)

end

--namespace TypeExpr

mutual

variable (sh: Shape) (atomVec: TypeVec.{u} sh.atomLength) (opMap: TypeOpMap.{u} sh.opArities)

def TypeExpr.type : TypeExpr sh → Type u
  | .atom idx => atomVec idx.rev
  | .app opIdx len req exprs => ((opMap.getCast opIdx.rev len req).appVec (exprs.typeVec)).FixType


def TypeExprVec.typeVec : {len: ℕ} → TypeExprVec sh len → TypeVec.{u} len
  | 0, .nil => .nil
  | _+1, .cons _ expr exprs => (exprs.typeVec) ::: (expr.type)

end


--end TypeExpr

--namespace




/-
inductive SnocVector (α: Type u) : ℕ → Type u where
  | nil : SnocVector α 0
  | snoc (idx: ℕ) (x: α) : SnocVector α idx → SnocVector α (idx+1)

namespace SnocVector

inductive IRow {α: Type u} : {len: ℕ} → (vec: SnocVector α len) → (idx: ℕ) → Type u where
  | index (idx: ℕ) (x: α) (vec: SnocVector α idx) : IRow (vec.snoc idx x) idx
  | snoc (idx len: ℕ) (x: α) (vec: SnocVector α len) : IRow vec idx → IRow (vec.snoc len x) idx

namespace IRow

variable {α: Type u}

def eval {len: ℕ} {vec: SnocVector α len} {idx: ℕ} (irow: vec.IRow idx) : α :=
  match irow with
  | .index _ x _ => x
  | .snoc _ _ _ _ irow => irow.eval

--def lengthCast {len: ℕ} {vec: SnocVector α len} {idx: ℕ} (irow: vec.IRow idx)

end IRow

--def lengthCast {α: Type u} {len1 len2: ℕ} (vec: SnocVector α len1) (req: len1 = len2) : SnocVector α len2 := req ▸ vec


def getIRow {α: Type u} {len: ℕ} (vec: SnocVector α len) (idx: Fin len) : vec.IRow idx.val :=
  match vec, idx with
  | .snoc idx2 x vec, ⟨idx, lm1⟩ =>
    if h1: idx2 = idx then
      IRow.index idx2 x vec |> cast (by congr)
    else
      (vec.getIRow ⟨idx, by omega⟩ |>.snoc _ _ x)

end SnocVector

abbrev AtomTypeVec (len: ℕ) : Type (u+1) := SnocVector (Type u) len

abbrev AtomTypeVec.IType {len: ℕ} (vec: AtomTypeVec.{u} len) (idx: Fin len) : Type u := (SnocVector.getIRow vec idx).eval

-/

/-
structure IType (sh: Shape) (atomVec: TypeVec.{u} sh.atomLength) (opMap: TypeOpMap.{u} sh.opArities) (expr: TypeExpr sh) where
  ToType: Type u
  pre: PreIType sh atomVec opMap expr ToType
-/

end TypeContext

open TypeContext in
structure TypeContext.{u} extends toShape: Shape where
  atomVec: TypeVec.{u} atomLength
  opMap: TypeOpMap.{u} opArities

namespace TypeContext

universe u

def IsExprTypeEq (tctx: TypeContext.{u}) (expr: TypeExpr tctx.toShape) (α: Type u) : Prop := α = expr.type tctx.toShape tctx.atomVec tctx.opMap

@[defeq]
theorem isExprTypeEq_def {tctx: TypeContext.{u}} {expr: TypeExpr tctx.toShape} {α: Type u} : tctx.IsExprTypeEq expr α = (α = expr.type tctx.toShape tctx.atomVec tctx.opMap) := rfl


namespace IsExprTypeEq

variable {tctx: TypeContext.{u}} {expr: TypeExpr tctx.toShape} {α: Type u}

theorem type_eq (h: tctx.IsExprTypeEq expr α) : α = expr.type tctx.toShape tctx.atomVec tctx.opMap := h

theorem of_type_eq (req: α = expr.type tctx.toShape tctx.atomVec tctx.opMap) : tctx.IsExprTypeEq expr α := req

end IsExprTypeEq


/-- Explicit type -/
structure IType.Explicit (tctx: TypeContext.{u}) (expr: TypeExpr tctx.toShape) (α: Type u) : Type (u+1) where
  val: α
  type_eq: IsExprTypeEq tctx expr α

/-- Indexed type -/
structure IType (tctx: TypeContext.{u}) (expr: TypeExpr tctx.toShape) : Type (u+1) where
  ToType: Type u
  explicit: IType.Explicit tctx expr ToType

namespace IType

variable {tctx: TypeContext.{u}} {expr: TypeExpr tctx.toShape}

def val (ity: tctx.IType expr) : ity.ToType := ity.explicit.val

theorem type_eq (ity: tctx.IType expr) : ity.ToType = expr.type tctx.toShape tctx.atomVec tctx.opMap := ity.explicit.type_eq

theorem toType_eq (tctx: TypeContext.{u}) (expr: TypeExpr tctx.toShape) (ity1 ity2: tctx.IType expr) : ity1.ToType = ity2.ToType := by
  rw [ity1.type_eq, ity2.type_eq]

end IType




namespace TypeExpr

def isAtom {sh: Shape} : TypeExpr sh → Bool
  | .atom _ => .true
  | .app .. => .false

def isApp {sh: Shape} : TypeExpr sh → Bool
  | .atom _ => .false
  | .app .. => .true

def isOpIndexEq {sh: Shape} (expr: TypeExpr sh) (opIdx: Fin sh.opArities.length) : Bool :=
  match expr with
  | .atom _ => .false
  | .app x _ _ _ => decide (x = opIdx)

end TypeExpr

mutual

variable {sh: Shape}

def TypeExpr.succAtomLength : TypeExpr sh → TypeExpr sh.succAtomLength
  | .atom idx => .atom idx.castSucc
  | .app idx len lm1 exprs => .app idx len lm1 exprs.succAtomLength

def TypeExprVec.succAtomLength {len: ℕ} : TypeExprVec sh len → TypeExprVec sh.succAtomLength len
  | .nil => .nil
  | .cons _ expr exprs => exprs.succAtomLength.cons _ expr.succAtomLength

end

mutual

variable {sh: Shape} (arity: ℕ)

def TypeExpr.consOpArities : TypeExpr sh → TypeExpr (sh.consOpArities arity)
  | .atom idx => .atom idx
  | .app idx len lm1 exprs =>
    let aux req := .app idx.castSucc len req (exprs.consOpArities)
    aux (by
      subst aux lm1
      unfold Shape.consOpArities
      simp
      rcases sh with ⟨_, opArities⟩
      rcases opArities with _ | ⟨a, as⟩
      · dsimp at idx
        exact idx.elim0
      · simp at idx ⊢
        rcases idx with ⟨idx, lm1⟩
        simp
        have lm2 : as.length + 1 - idx = as.length - idx + 1 := by omega
        simp [lm2])


def TypeExprVec.consOpArities {len: ℕ} : TypeExprVec sh len → TypeExprVec (sh.consOpArities arity) len
  | .nil => .nil
  | .cons _ expr exprs => exprs.consOpArities.cons _ expr.consOpArities

end


mutual

variable (sh: Shape) (atomVec: TypeVec.{u} sh.atomLength) (opMap: TypeOpMap.{u} sh.opArities) (α: Type u)

theorem TypeExpr.succAtomLength_type (expr: TypeExpr sh) : expr.succAtomLength.type sh.succAtomLength (atomVec ::: α) opMap = expr.type sh atomVec opMap := by
  rcases expr with ⟨idx⟩ | ⟨idx, len, lm1, exprs⟩
  · dsimp [TypeExpr.succAtomLength, TypeExpr.type, Shape.succAtomLength]
    simp [typevec]
  · have lm2 := TypeExprVec.succAtomLength_typeVec exprs
    unfold TypeExpr.type
    unfold TypeOp.appVec
    rcases len with _ | ⟨len⟩
    · dsimp [TypeExpr.succAtomLength]
      rfl
    · simp
      conv => lhs; arg 2; dsimp [TypeExpr.succAtomLength]
      simp
      rw [lm2]
      rfl

theorem TypeExprVec.succAtomLength_typeVec {len: ℕ} (exprs: TypeExprVec sh len)
  : exprs.succAtomLength.typeVec sh.succAtomLength (atomVec ::: α) opMap = exprs.typeVec sh atomVec opMap := by
  rcases exprs with _ | ⟨len, expr, exprs⟩
  · dsimp [TypeExprVec.typeVec, TypeExprVec.succAtomLength]
  · dsimp [TypeExprVec.succAtomLength]
    unfold TypeExprVec.typeVec
    simp [typevec]
    refine ⟨?_, ?_⟩
    · exact TypeExpr.succAtomLength_type expr
    · exact TypeExprVec.succAtomLength_typeVec exprs

end

mutual

variable (sh: Shape) (atomVec: TypeVec.{u} sh.atomLength) (opMap: TypeOpMap.{u} sh.opArities) (arity: ℕ) (tyop: TypeOp arity)

theorem TypeExpr.consOpArities_type (expr: TypeExpr sh)
  : (expr.consOpArities arity).type (sh.consOpArities arity) atomVec (opMap.cons arity tyop) = expr.type sh atomVec opMap := by
  rcases expr with ⟨idx⟩ | ⟨idx, len, lm1, exprs⟩
  · dsimp [TypeExpr.consOpArities, TypeExpr.type]
    rfl
  · dsimp [TypeExpr.consOpArities, TypeExpr.type]
    have lm2 := TypeExprVec.consOpArities_typeVec exprs
    rw [lm2]
    dsimp [Shape.consOpArities]
    rw [TypeOpMap.cons_getCast arity tyop opMap idx len lm1]


theorem TypeExprVec.consOpArities_typeVec {len: ℕ} (exprs: TypeExprVec sh len)
  : (exprs.consOpArities arity).typeVec (sh.consOpArities arity) atomVec (opMap.cons arity tyop) = exprs.typeVec sh atomVec opMap := by
  rcases exprs with _ | ⟨len, expr, exprs⟩
  · dsimp [TypeExprVec.consOpArities, TypeExprVec.typeVec]
  · dsimp [TypeExprVec.consOpArities]
    unfold TypeExprVec.typeVec
    simp [typevec]
    refine ⟨?_, ?_⟩
    · exact TypeExpr.consOpArities_type expr
    · exact TypeExprVec.consOpArities_typeVec exprs

end




def empty : TypeContext.{u} where
  atomLength := 0
  opArities := []
  atomVec := .nil
  opMap := .nil

def consAtom (α: Type u) (tctx: TypeContext.{u}) : TypeContext := { tctx with atomLength := tctx.atomLength + 1, atomVec := tctx.atomVec ::: α }

def consOp {arity: ℕ} (tyop: TypeOp.{u} arity) (tctx: TypeContext.{u}) : TypeContext :=
  { tctx with opArities := arity::tctx.opArities, opMap := tctx.opMap.cons arity tyop }



namespace IType

namespace Explicit


def consAtom (α: Type u) {tctx: TypeContext.{u}} {expr: TypeExpr tctx.toShape} {β: Type u} (ety: IType.Explicit tctx expr β) : IType.Explicit (tctx.consAtom α) expr.succAtomLength β where
  val := ety.val
  type_eq := by
    dsimp [isExprTypeEq_def]
    rcases ety with ⟨val, lm1⟩
    subst lm1
    dsimp [TypeContext.consAtom]
    symm
    exact TypeExpr.succAtomLength_type _ _ _ _ expr


def lastAtom (α: Type u) (x: α) {tctx: TypeContext.{u}} : IType.Explicit (tctx.consAtom α) (.atom Fin2.last) α where
  val := x
  type_eq := by
    dsimp [isExprTypeEq_def]
    dsimp [TypeContext.consAtom]
    unfold TypeExpr.type
    simp [typevec]


def consOp {arity: ℕ} (tyop: TypeOp.{u} arity) {tctx: TypeContext.{u}} {expr: TypeExpr tctx.toShape} {β: Type u} (ety: IType.Explicit tctx expr β) : IType.Explicit (tctx.consOp tyop) (expr.consOpArities arity) β where
  val := ety.val
  type_eq := by
    dsimp [isExprTypeEq_def]
    rcases ety with ⟨val, lm1⟩
    subst lm1
    dsimp [TypeContext.consOp]
    symm
    exact TypeExpr.consOpArities_type _ _ _ _ tyop expr

end Explicit


def consAtom (α: Type u) {tctx: TypeContext.{u}} {expr: TypeExpr tctx.toShape} (ity: tctx.IType expr) : (tctx.consAtom α).IType expr.succAtomLength where
  ToType := ity.ToType
  explicit := ity.explicit.consAtom α

def lastAtom (α: Type u) (x: α) {tctx: TypeContext.{u}} : IType (tctx.consAtom α) (.atom Fin2.last) where
  ToType := α
  explicit := Explicit.lastAtom α x

def consOp {arity: ℕ} (tyop: TypeOp.{u} arity) {tctx: TypeContext.{u}} {expr: TypeExpr tctx.toShape} (ity: tctx.IType expr) : (tctx.consOp tyop).IType (expr.consOpArities arity) where
  ToType := ity.ToType
  explicit := ity.explicit.consOp tyop

end IType

structure IsOpTypeFunEq (tctx: TypeContext.{u}) (opIdx: Fin tctx.opArities.length) {arity: ℕ} (typeFun: TypeVec.{u} arity → Type u) : Prop where
  arity_eq: arity = tctx.opArities[opIdx]
  typefun_heq: (tctx.opMap.get opIdx).mvTypeFun ≍ typeFun
/-
  typeFun_eq (tyv1: TypeVec arity) (tyv2: TypeVec tctx.opArities[opIdx]) (req: ∀(idx: Fin arity), tyv1 (Fin2.ofFin idx) = tyv2 (Fin2.ofFin (idx.cast arity_eq)))
    : (tctx.opMap.get opIdx).mvTypeFun tyv2 = typeFun tyv1
-/
namespace IOpInstanceMap

structure Explicit (tctx: TypeContext.{u}) (opIdx: Fin tctx.opArities.length) {arity: ℕ} (typeFun: TypeVec.{u} arity → Type u) (filter: TypeExprVec tctx.toShape arity → Bool) where
  val: Std.ExtDHashMap { exprs: TypeExprVec tctx.toShape arity // filter exprs = .true } (fun x => typeFun (x.val.typeVec tctx.toShape tctx.atomVec tctx.opMap))
  typefun_eq: IsOpTypeFunEq tctx opIdx typeFun

end IOpInstanceMap

structure IOpInstanceMap (tctx: TypeContext.{u}) (opIdx: Fin tctx.opArities.length) {arity: ℕ} (filter: TypeExprVec tctx.toShape arity → Bool) where
  ToTypeFun: TypeVec.{u} arity → Type u
  explicit: IOpInstanceMap.Explicit tctx opIdx ToTypeFun filter


/-
def IsOpTypeFunEq (tctx: TypeContext.{u}) (opIdx: Fin tctx.opArities.length) (typeFun: TypeVec.{u} tctx.opArities[opIdx] → Type u) : Prop :=
  (tctx.opMap.get opIdx).mvTypeFun = typeFun
-/

/-
structure InstanceMap (tctx: TypeContext.{u}) (indi: TypeExpr tctx.toShape → Bool) where
  dmap: Std.ExtDHashMap { expr: TypeExpr tctx.toShape // indi expr = .true } (fun expr => tctx.IType expr.val)
-/




end TypeContext

end Nemonuri

end
