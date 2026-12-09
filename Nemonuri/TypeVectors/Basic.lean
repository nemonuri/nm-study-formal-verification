module


public import Nemonuri.Data.Fin2.Lemma
public import Nemonuri.Data.TypeVec.TypeList


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeVectors

universe u u2


inductive IsTypeAtList (T: Type u) : ℕ → List (Type u) → Prop where
  | zero (tail: List (Type u)) : IsTypeAtList T 0 (T::tail)
  | succ (i: ℕ) (Head: Type u) (tail: List (Type u)) : IsTypeAtList T i tail → IsTypeAtList T (i+1) (Head::tail)


def IsTypeAt {n: ℕ} (tyv: TypeVec.{u} n) (idx: Fin2 n) (T: Type u) : Prop := IsTypeAtList T idx.toNat tyv.toTypeList

@[defeq]
theorem isTypeAt_def {n: ℕ} (tyv: TypeVec.{u} n) (idx: Fin2 n) (T: Type u) : IsTypeAt tyv idx T = IsTypeAtList T idx.toNat tyv.toTypeList := rfl

namespace IsTypeAt

open TypeVec

theorem append1_fz {n: ℕ} {tyv: TypeVec.{u} n} {T1 T2: Type u} (h: IsTypeAt (tyv ::: T1) Fin2.fz T2) : T1 = T2 := by
  dsimp [isTypeAt_def] at h
  simp [typevec] at h
  rcases h
  rfl

theorem append1_fs {n: ℕ} {tyv: TypeVec.{u} n} {T1 T2: Type u} {idx: Fin2 n} (h: IsTypeAt (tyv ::: T1) idx.fs T2) : IsTypeAt tyv idx T2 := by
  dsimp [isTypeAt_def] at h ⊢
  simp [typevec] at h
  rcases h
  assumption



theorem type_eq {n: ℕ} {tyv: TypeVec.{u} n} {idx: Fin2 n} {T: Type u} (h: IsTypeAt tyv idx T) : tyv idx = T := by
  rcases lm1:n with _ | ⟨n⟩
  · subst lm1
    rcases idx
  · subst lm1
    cases tyv using append1Cases
    rcases idx with _ | ⟨idx⟩
    · exact h.append1_fz
    · simp [typevec]
      exact h.append1_fs.type_eq



theorem zero {n: ℕ} (tyv: TypeVec.{u} n) (T: Type u) : IsTypeAt (tyv ::: T) (Fin2.fz) T := by
  dsimp [isTypeAt_def]
  simp [typevec]
  exact .zero tyv.toTypeList

theorem succ {n: ℕ} {tyv: TypeVec.{u} n} {idx: Fin2 n} {T1: Type u} (h: IsTypeAt tyv idx T1) (T2: Type u) : IsTypeAt (tyv:::T2) (idx.fs) T1 := by
  dsimp [isTypeAt_def] at h ⊢
  simp [typevec]
  exact h.succ idx.toNat T2

theorem apply_idx {n: ℕ} (tyv: TypeVec.{u} n) (idx: Fin2 n) : IsTypeAt tyv idx (tyv idx) := by
  rcases idx with _ | ⟨idx⟩
  · dsimp [isTypeAt_def]
    cases tyv using append1Cases
    simp [typevec]
    exact .zero _
  · cases tyv using append1Cases
    rename_i tyv _
    simp [typevec]
    apply succ
    exact apply_idx tyv _



@[elab_as_elim]
def recZeroSucc.{um}
  {motive: (n: ℕ) → (tyv: TypeVec n) → (idx: Fin2 n) → (T: Type u) → (IsTypeAt tyv idx T) → Sort um}
  (zero: (n: ℕ) → (tyv: TypeVec.{u} n) → (T: Type u) → motive (n+1) (tyv:::T) (Fin2.fz) T (.zero tyv T))
  (succ: (n: ℕ) → (tyv: TypeVec.{u} n) → (idx: Fin2 n) → (T1: Type u) → (req: IsTypeAt tyv idx T1) → (T2: Type u) →
         (motive n tyv idx T1 req) → (motive (n+1) (tyv:::T2) idx.fs T1 (req.succ T2)))
  (n: ℕ) (tyv: TypeVec n) (idx: Fin2 n) (T: Type u) (t: IsTypeAt tyv idx T)
  : motive n tyv idx T t :=
  match n, idx with
  | n+1, .fz => zero n tyv.drop tyv.last |> cast (by
    cases tyv using append1Cases
    simp [typevec]
    congr
    exact t.append1_fz)
  | n+1, .fs idx =>
    succ n tyv.drop idx (tyv.drop idx) (apply_idx _ idx) tyv.last (recZeroSucc zero succ n tyv.drop idx (tyv.drop idx) (apply_idx _ idx)) |> cast (by
      simp [typevec]
      congr
      exact t.type_eq)

@[elab_as_elim]
def recZeroSuccOn.{um}
  {motive: (n: ℕ) → (tyv: TypeVec n) → (idx: Fin2 n) → (T: Type u) → (IsTypeAt tyv idx T) → Sort um}
  {n: ℕ} {tyv: TypeVec n} {idx: Fin2 n} {T: Type u} (t: IsTypeAt tyv idx T)
  (zero: (n: ℕ) → (tyv: TypeVec.{u} n) → (T: Type u) → motive (n+1) (tyv:::T) (Fin2.fz) T (.zero tyv T))
  (succ: (n: ℕ) → (tyv: TypeVec.{u} n) → (idx: Fin2 n) → (T1: Type u) → (req: IsTypeAt tyv idx T1) → (T2: Type u) →
         (motive n tyv idx T1 req) → (motive (n+1) (tyv:::T2) idx.fs T1 (req.succ T2)))
  : motive n tyv idx T t :=
  recZeroSucc zero succ n tyv idx T t


theorem type_eq_of_index_eq {n: ℕ} {tyv: TypeVec.{u} n} {idx1 idx2: Fin2 n} {T1 T2: Type u}
  (h1: IsTypeAt tyv idx1 T1) (h2: IsTypeAt tyv idx2 T2) (req: idx1 = idx2) : T1 = T2 := --by
  Eq.trans h1.type_eq.symm (req ▸ h2).type_eq



def intersect1 {T: Type u}
  {n1: ℕ} {tyv1: TypeVec n1} {idx1: Fin2 n1} (_: IsTypeAt tyv1 idx1 T)
  {n2: ℕ} {tyv2: TypeVec n2} {idx2: Fin2 n2} (h2: IsTypeAt tyv2 idx2 T)
  : TypeVec.{u} (n1+n2-1) := fun idx => --(idx : Fin2 (n1 + n2 - 1))
  let idxFin : Fin (n1+n2-1) := idx.toFin
  if h3: idxFin.val < n1 then tyv1 (.ofFin ⟨idxFin.val, h3⟩) else
  let idxFin2 : Fin (n2-1) := (idxFin.cast (by rcases idx2 <;> (simp; exact Nat.add_comm _ _)) |>.subNat n1 (by simpa using h3))
  tyv2.eraseIdx idx2 (.ofFin idxFin2)


end IsTypeAt

structure TypeIndex {n: ℕ} (tyv: TypeVec n) where
  ToType: Type u
  index: Fin2 n
  valid: IsTypeAt tyv index ToType




namespace TypeIndex

variable {n: ℕ} {tyv: TypeVec n}

def toNat (ti: TypeIndex tyv) : ℕ := ti.index.toNat

def toFin (ti: TypeIndex tyv) : Fin n := ti.index.toFin

def ofIsTypeAt {idx: Fin2 n} {T1: Type u} (req: IsTypeAt tyv idx T1) : TypeIndex tyv := ⟨T1, idx, req⟩

@[ext]
protected theorem ext {ti1 ti2: TypeIndex tyv} (req: ti1.index = ti2.index) : ti1 = ti2 := by
  have lm1 := ti1.valid.type_eq_of_index_eq ti2.valid req
  rcases ti1
  rcases ti2
  congr

@[ext]
protected theorem ext_toNat {ti1 ti2: TypeIndex tyv} (req: ti1.toNat = ti2.toNat) : ti1 = ti2 := by
  apply TypeIndex.ext
  apply Fin2.ext_toNat
  dsimp [toNat] at req
  exact req


instance : DecidableEq (TypeIndex tyv) := fun ti1 ti2 => decidable_of_iff' (ti1.toNat = ti2.toNat) (TypeIndex.ext_toNat_iff)

def ofFin2 (x: Fin2 n) : TypeIndex tyv := ⟨tyv x, x, IsTypeAt.apply_idx tyv x⟩

def ofFin (x: Fin n) : TypeIndex tyv := ofFin2 (.ofFin x)


def intersectTypeVec1 {n2: ℕ} {tyv2: TypeVec n2} (ti1: TypeIndex tyv) (ti2: TypeIndex tyv2) (req: ti1.ToType = ti2.ToType) : TypeVec (n+n2-1) :=
 ti1.valid.intersect1 (req ▸ ti2.valid)


protected def default (tyv: TypeVec (n+1)) : TypeIndex tyv := ⟨tyv.last, Fin2.fz, .zero tyv.drop tyv.last⟩

instance (tyv: TypeVec (n+1)) : Inhabited (TypeIndex tyv) := ⟨TypeIndex.default tyv⟩

end TypeIndex


end Nemonuri.TypeVectors

end
