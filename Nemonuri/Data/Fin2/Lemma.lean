module

public meta import Mathlib.Tactic.Attr.Register
public import Mathlib.Data.Fin.Fin2

@[expose] public section

set_option autoImplicit false

universe u

namespace Fin2


@[defeq, typevec]
theorem toNat_fz {n: ℕ} : (Fin2.fz: Fin2 (n+1)).toNat = 0 := rfl

@[defeq, typevec]
theorem toNat_fs {n: ℕ} (x: Fin2 n) : x.fs.toNat = x.toNat + 1 := rfl

@[ext]
protected theorem ext_toNat {n: ℕ} {x1 x2: Fin2 n} (req: x1.toNat = x2.toNat) : x1 = x2 := by
  rcases x1 <;> rcases x2
  <;> simp [typevec] at req
  · rfl
  · simp
    exact Fin2.ext_toNat req

--scoped instance {n: ℕ} : DecidableEq (Fin2 n) := fun x1 x2 => decidable_of_iff' (x1.toNat = x2.toNat) (Fin2.ext_toNat_iff)

theorem not_fz_heq_fs (n1 n2: ℕ) (req: n1 = n2) (idx: Fin2 n2) : ¬((Fin2.fz : Fin2 (n1+1)) ≍ idx.fs) := by
  subst req
  simp

theorem fs_hcongr (n1 n2: ℕ) (req1: n1 = n2) (idx1: Fin2 n1) (idx2: Fin2 n2) (req2: idx1.fs ≍ idx2.fs) : idx1 ≍ idx2 := by
  subst req1
  simpa using req2

def pred {n: ℕ} (x: Fin2 (n+1)) (req: x ≠ Fin2.fz) : Fin2 n :=
  match x with
  | Fin2.fs idx => idx


def areEq {n: ℕ} (x1 x2: Fin2 n) : Bool :=
  match x1, x2 with
  | Fin2.fz, Fin2.fz => .true
  | Fin2.fs x1, Fin2.fs x2 => areEq x1 x2
  | _, _ => .false

theorem areEq_eq_true_iff_eq {n: ℕ} (x1 x2: Fin2 n) : ((areEq x1 x2) = .true) ↔ (x1 = x2) := by
  rcases x1 <;> rcases x2 <;> (simp [areEq])
  exact areEq_eq_true_iff_eq _ _

instance {n: ℕ} : DecidableEq (Fin2 n) := fun x1 x2 => decidable_of_decidable_of_iff (areEq_eq_true_iff_eq x1 x2)

def toHash {n: ℕ} : Fin2 n → UInt64
  | Fin2.fz => 0
  | Fin2.fs idx => idx.toHash + 1

instance {n: ℕ} : Hashable (Fin2 n) where
  hash := toHash


instance : Subsingleton (Fin2 1) where
  allEq a b := by
    rcases a with _ | ⟨a⟩
    <;> rcases b with _ | ⟨b⟩
    · rfl
    · exact b.toFin.elim0
    · exact a.toFin.elim0
    · exact a.toFin.elim0


inductive IsLessThan : {n: ℕ} → (Fin2 n) → (Fin2 n) → Prop where
  | zero_succ {n: ℕ} (idx: Fin2 n) : IsLessThan Fin2.fz idx.fs
  | succ_succ {n: ℕ} (idx1 idx2: Fin2 n) : IsLessThan idx1 idx2 → IsLessThan idx1.fs idx2.fs


def isLt {n: ℕ} (x1 x2: Fin2 n) : Bool :=
  match x1, x2 with
  | Fin2.fz, Fin2.fz => .false
  | Fin2.fs _, Fin2.fz => .false
  | Fin2.fz, Fin2.fs _ => .true
  | Fin2.fs x1, Fin2.fs x2 => isLt x1 x2

instance {n: ℕ} : LT (Fin2 n) := ⟨IsLessThan⟩

--attribute [simp] IsLessThan.zero_succ

@[simp]
theorem zero_lt_succ {n: ℕ} (x: Fin2 n) : Fin2.fz < x.fs := by
  exact IsLessThan.zero_succ _

@[simp]
theorem not_lt_zero {n: ℕ} (x: Fin2 (n+1)) : ¬(x < Fin2.fz) := by
  intro lm1
  rcases lm1

@[simp]
theorem fs_lt_iff_lt {n: ℕ} (x1 x2: Fin2 n) : (x1.fs < x2.fs) ↔ (x1 < x2) := by
  constructor
  · intro lm1
    rcases lm1 with _ | ⟨_,_,lm1⟩
    exact lm1
  · intro lm1
    apply IsLessThan.succ_succ
    exact lm1

@[simp]
theorem castSucc_lt_iff_lt {n: ℕ} (x1 x2: Fin2 n) : (x1.castSucc < x2.castSucc) ↔ (x1 < x2) := by
  rcases x1 with _ | ⟨x1⟩
  <;> rcases x2 with _ | ⟨x2⟩
  <;> (dsimp [castSucc]; simp)
  · exact castSucc_lt_iff_lt _ _

theorem toNat_lt_iff_lt {n: ℕ} (x1 x2: Fin2 n) : (x1.toNat < x2.toNat) ↔ (x1 < x2) := by
  rcases x1 with _ | ⟨x1⟩
  <;> rcases x2 with _ | ⟨x2⟩
  <;> (dsimp [typevec]; simp)
  · exact toNat_lt_iff_lt _ _

@[simp]
theorem castSucc_lt_succ {n: ℕ} (x: Fin2 n) : x.castSucc < x.fs := by
  rcases x with _ | ⟨x⟩
  <;> (dsimp [castSucc]; simp)
  · exact castSucc_lt_succ x

theorem lt_asymm {n: ℕ} (x1 x2: Fin2 n) (req: x1 < x2) : ¬(x2 < x1) := by
  rcases x1 with _ | ⟨x1⟩
  <;> rcases x2 with _ | ⟨x2⟩
  <;> simp at req ⊢
  · exact lt_asymm x1 x2 req

instance {n: ℕ} : @Std.Asymm (Fin2 n) (· < ·) where
  asymm := lt_asymm


instance {n: ℕ} : LE (Fin2 n) := LE.ofLT (Fin2 n)

theorem le_trans {n: ℕ} (x1 x2 x3: Fin2 n) (req1: x1 ≤ x2) (req2: x2 ≤ x3) : x1 ≤ x3 := by
  revert req1 req2
  dsimp [LE.le]
  rcases x1 with _ | ⟨x1⟩
  <;> rcases x2 with _ | ⟨x2⟩
  <;> rcases x3 with _ | ⟨x3⟩
  <;> simp
  · exact le_trans x1 x2 x3

theorem le_antisymm {n: ℕ} (x1 x2: Fin2 n) (req1: x1 ≤ x2) (req2: x2 ≤ x1) : x1 = x2 := by
  revert req1 req2
  dsimp [LE.le]
  rcases x1 with _ | ⟨x1⟩
  <;> rcases x2 with _ | ⟨x2⟩
  <;> simp
  · exact le_antisymm x1 x2

instance {n: ℕ} : @Std.Antisymm (Fin2 n) (· ≤ ·) where
  antisymm := le_antisymm

instance {n: ℕ} : @Std.Refl (Fin2 n) (· ≤ ·) where
  refl := by
    dsimp [LE.le]
    intro a
    exact Std.Irrefl.irrefl _

theorem isLt_eq_true_iff_isLessThan {n: ℕ} (x1 x2: Fin2 n)
  : (x1.isLt x2 = .true) ↔ (x1 < x2) := by
  have (eq := lm2) nProxy := n
  rcases n with _ | ⟨n⟩
  · exact x1.toFin.elim0
  · rcases x1 with _ | ⟨x1⟩
    <;> rcases x2 with _ | ⟨x2⟩
    <;> (unfold isLt; simp)
    · exact isLt_eq_true_iff_isLessThan x1 x2

instance {n: ℕ} : DecidableLT (Fin2 n) := fun x1 x2 => decidable_of_decidable_of_iff (isLt_eq_true_iff_isLessThan x1 x2)

instance {n: ℕ} : DecidableLE (Fin2 n) := fun x1 x2 => inferInstanceAs (Decidable (¬(x2 < x1)))


instance {n: ℕ} : Std.LinearOrderPackage (Fin2 n) := .ofLE (Fin2 n) {
    beq_iff_le_and_ge := by
      simp
      intro _ _
      constructor
      · intro lm1
        subst lm1
        simp only [Std.le_refl, and_self]
      · simp
        exact Std.Antisymm.antisymm _ _
    le_trans := Fin2.le_trans
    le_total a b := by
      dsimp [LE.le]
      exact Std.Asymm.total_not.total b a
    isLE_compare a b := by
      dsimp [compare, Ordering.isLE]
      split <;> (rename_i lm1; simp at lm1)
      · simp
        intro lm2
        specialize lm1 lm2
        split at lm1 <;> simp at lm1
      · simp
        exact lm1.left
    isGE_compare a b := by
      dsimp [compare, Ordering.isGE]
      split <;> (rename_i lm1; split at lm1 <;> simp at lm1)
      · simpa using lm1
      · simpa using lm1
      · simp
        clear lm1
        rename_i lm1
        dsimp [LE.le] at lm1 ⊢
        simp at lm1
        exact Std.Asymm.asymm _ _ lm1 }



theorem accessible_zero {n: ℕ} : Acc (· < ·) (Fin2.fz: Fin2 (n+1)) := by
  refine Acc.intro _ ?_
  intro _ lm1
  rcases lm1


instance : IsEmpty (Fin2 0) where
  false x := nomatch x


/-
theorem accessible_of_castSucc {n: ℕ} (x: Fin2 n) (req: Acc (· < ·) x.castSucc) : Acc (· < ·) x := by
  rcases req with ⟨_, req⟩
  refine Acc.intro _ ?_
  intro y lm1
  induction lm1
-/
  --have (eq := lm_p) nProxy := n

/-
  rcases lm1 with _ | ⟨x,y,lm1⟩
  · exact accessible_zero
  · specialize req x.fs.castSucc
    simp [castSucc_lt_iff_lt, fs_lt_iff_lt] at req
    specialize req lm1
    exact accessible_of_castSucc _ req
  termination_by n
  decreasing_by
-/


/-
theorem accessible_pred {n: ℕ} (x: Fin2 n) (req: Acc (· < ·) x.fs) : Acc (· < ·) x := by
  rcases n with _ | ⟨n⟩
  · exact x.toFin.elim0
  · rcases x with _ | ⟨x⟩
    · exact accessible_zero
    · rcases req
      rename_i lm1
      specialize lm1 x.fs.castSucc
-/
      --intro y lm2
/-
      rcases y with _ | ⟨y⟩
      · exact accessible_zero
      · spe
-/

/-
theorem accessible_succ {n: ℕ} (x: Fin2 n) (req: Acc (· < ·) x) : Acc (· < ·) x.fs := by
  rcases n with _ | ⟨n⟩
  · exact x.toFin.elim0
  · rcases x with _ | ⟨x⟩
    · refine Acc.intro _ ?_
      intro y lm1
      rcases lm1 with _ | _
      · exact accessible_zero
      · rename_i lm1
        rcases lm1
    · refine Acc.intro _ ?_
      rcases req
      rename_i lm1
      intro y lm2
      rcases y with _ | ⟨y⟩
      · exact accessible_zero
      · simp [fs_lt_iff_lt] at lm2
        specialize lm1 y lm2
        exact accessible_succ y lm1
-/
        --specialize lm1 (y.fs.pred (by simp))

/-
mutual


theorem accessible_rel {n: ℕ} (x1 x2: Fin2 n) (req1: x1 < x2) (req2: Acc (· < ·) x2) : Acc (· < ·) x1 := by
  rcases n with _ | ⟨n⟩
  · exact x1.toFin.elim0
  · rcases req1
    · exact accessible_zero
    · rename_i x1 x2 req1
      have lm1 := accessible_rel x1 x2 req1
      specialize lm1 (accessible_pred x2 req2)
      exact accessible_succ x1 lm1

theorem accessible_pred {n: ℕ} (x: Fin2 n) (req: Acc (· < ·) x.fs) : Acc (· < ·) x := by


theorem accessible_succ {n: ℕ} (x: Fin2 n) (req: Acc (· < ·) x) : Acc (· < ·) x.fs := by
  rcases n with _ | ⟨n⟩
  · exact x.toFin.elim0
  · rcases x with _ | ⟨x⟩
    · refine Acc.intro _ ?_
      intro y lm1
      rcases lm1 with _ | _
      · exact accessible_zero
      · rename_i lm1
        rcases lm1
    · refine Acc.intro _ ?_
      rcases req
      rename_i lm1
      intro y lm2
      rcases y with _ | ⟨y⟩
      · exact accessible_zero
      · rcases lm2
        rename_i lm2
        have lm3 := accessible_rel y x.fs lm2
/-
        specialize lm1 y lm2
        have lm3 := accessible_rel y x.fs lm2
-/
        --exact accessible_succ y lm1

end
-/
/-
  refine Acc.intro _ ?_
  intro y lm1
  have (eq := lm2) nProxy := n
  rcases n with _ | ⟨n⟩
  · exact x.toFin.elim0
  · rcases x with _ | ⟨x⟩
    <;> rcases y with _ | ⟨y⟩
    · rcases lm1
    · rcases lm1
    · refine Acc.intro _ ?_
      intro _ lm3
      rcases lm3
    · have lm3 := accessible x
      induction lm3 with
      | intro x2 lm3 lm4 =>
        specialize lm4 x
-/
      --induction lm3 with
      --| intro x2 lm3 lm4 =>
--#check Acc

end Fin2

end
