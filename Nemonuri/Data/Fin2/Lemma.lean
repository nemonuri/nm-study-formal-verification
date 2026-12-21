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


@[simp]
theorem succ_pred {n: ℕ} (idx: Fin2 n) : idx.fs.pred (by simp) = idx := by
  dsimp [Fin2.pred]
  simp

@[simp]
theorem pred_succ {n: ℕ} (idx: Fin2 (n+1)) (req: idx ≠ Fin2.fz) : (idx.pred req).fs = idx := by
  rcases idx
  · contradiction
  · simp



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

@[simp]
theorem le_last {n: ℕ} (idx: Fin2 (n+1)) : idx ≤ Fin2.last := by
  have (eq := lm_fix) nProxy := n
  rcases n with _ | ⟨n⟩
  · refine Std.le_of_eq ?_
    dsimp at idx ⊢
    subsingleton
  · dsimp [Fin2.last]
    rcases idx with _ | ⟨idx⟩
    · refine Std.le_of_lt ?_
      simp
    · have lm1 := le_last idx
      revert lm1
      simp [Std.le_iff_lt_or_eq]
  termination_by n
  decreasing_by
    subst lm_fix; simp [← lm_fix]

@[simp]
theorem zero_le {n: ℕ} (idx: Fin2 (n+1)) : Fin2.fz ≤ idx := by
  rcases idx with _ | ⟨idx⟩
  · simp
  · apply Std.le_of_lt
    simp

@[simp]
theorem succ_le_succ_iff {n: ℕ} (idx1 idx2: Fin2 n) : (idx1.fs ≤ idx2.fs) ↔ (idx1 ≤ idx2) := by
  simp [Std.le_iff_lt_or_eq]


instance {n: ℕ} : BoundedOrder (Fin2 (n+1)) where
  top := Fin2.last
  le_top := by simp
  bot := Fin2.fz
  bot_le := by simp



theorem castSucc_injective {n: ℕ} : Function.Injective (Fin2.castSucc: Fin2 n → _) := by
  intro i1 i2 lm1
  rcases i1 with _ | ⟨i1⟩
  <;> rcases i2 with _ | ⟨i2⟩
  <;> simp [Fin2.castSucc] at lm1
  · rfl
  · simp
    exact castSucc_injective lm1

@[simp]
theorem castSucc_le_iff_le {n: ℕ} (idx1 idx2: Fin2 n) : (idx1.castSucc ≤ idx2.castSucc) ↔ (idx1 ≤ idx2) := by
  simp [Std.le_iff_lt_or_eq]
  apply or_congr_right
  exact castSucc_injective.eq_iff

theorem succ_le_iff_castSucc_lt {n: ℕ} (idx1: Fin2 n) (idx2: Fin2 (n+1)) : (idx1.fs ≤ idx2) ↔ (idx1.castSucc < idx2) := by
  rcases idx2 with _ | ⟨i⟩
  · simp
    rw [Std.not_le]
    simp
  · simp
    rcases idx1 with _ | ⟨p⟩
    · simp [castSucc]
    · simp [castSucc]
      exact succ_le_iff_castSucc_lt p i


theorem not_lt_succ_of_gt_castSucc {n: ℕ} (idx1: Fin2 (n+1)) (idx2: Fin2 n) (req: idx1 < idx2.fs) : ¬(idx2.castSucc < idx1) := by
  intro lm1
  rcases idx1 with _ | ⟨idx1⟩
  · simp at lm1
  · simp at req
    conv at lm1 => rw [← succ_le_iff_castSucc_lt]; simp
    have lm2 := Std.lt_of_le_of_lt lm1 req
    simp [Std.lt_irrefl] at lm2




theorem accessible_zero {n: ℕ} : Acc (· < ·) (Fin2.fz: Fin2 (n+1)) := by
  refine Acc.intro _ ?_
  intro _ lm1
  rcases lm1


instance : IsEmpty (Fin2 0) where
  false x := nomatch x


/-
def foldr {α: Sort*} (n: ℕ) (f: Fin2 n → α → α) (init: α) : α :=
  match n with
  | 0 => init
  | n+1 => loop n f Fin2.last init
  where
  loop : (n: ℕ) → (Fin2 (n+1) → α → α) → (Fin2 (n+1)) → α → α
    | 0, f, Fin2.fz, a => f Fin2.fz a
    | n+1, f, Fin2.fz, a => f Fin2.fz a
    | n+1, f, Fin2.fs idx, a => loop n (fun idx0 => f idx0.castSucc) idx (f idx.fs a)
-/

def foldr {α: Sort*} (n: ℕ) (f: Fin2 n → α → α) (init: α) : α :=
  match n with
  | 0 => init
  | n+1 => foldr n (fun idx => f idx.castSucc) (f Fin2.last init)



section FoldRSection

variable {α: Sort*}


@[defeq, simp]
theorem foldr_zero (f: Fin2 0 → α → α) (init: α) : foldr 0 f init = init := rfl

@[defeq, simp]
theorem foldr_succ {α: Sort*} (n: ℕ) (f: Fin2 (n+1) → α → α) (init: α)
  : foldr (n+1) f init = foldr n (fun idx => f idx.castSucc) (f Fin2.last init) :=
  rfl




/-
@[defeq, simp]
theorem foldr_one (f: Fin2 1 → α → α) (init: α) : foldr 1 f init = (f Fin2.fz init) := by
  dsimp [foldr, Fin2.last]
  unfold foldr.loop
  simp
-/

/-
theorem foldr_succ {n: ℕ} (f: Fin2 (n+1) → α → α) (init: α)
  : foldr (n+1) f init = f Fin2.fz (foldr n (fun (i: Fin2 n) => f i.fs) init) := by
  dsimp [foldr]
  rcases n with _ | n
  · dsimp
    rfl
  · simp [Fin2.last]
    conv => lhs; unfold foldr.loop
    simp
    induction n with
    | zero =>
      simp [Fin2.last]
      unfold foldr.loop
      simp
      rfl
    | succ n lm1 =>
      simp [Fin2.last]
      unfold foldr.loop
      simp
      specialize lm1 (fun idx0 => f idx0.castSucc)
      --simp [Fin2.last] at lm1
-/

/-
    rcases n with _ | n
    · simp [Fin2.last]
      unfold foldr.loop
      simp
      rfl
    · simp [Fin2.last]
      unfold foldr.loop
      simp
-/



end FoldRSection


def appendFunToList {n: ℕ} {α: Type*} (f: (idx: Fin2 n) → α) (xs: List α) : List α := foldr n (fun idx ls => (f idx)::ls) xs

def funToList {n: ℕ} {α: Type*} (f: (idx: Fin2 n) → α) : List α := appendFunToList f []


section FunToListSection

variable {n: ℕ} {α: Type*}

theorem appendFunToList_length {n: ℕ} (f: (idx: Fin2 n) → α) (xs: List α) : (appendFunToList f xs).length = n + xs.length := by
  have (eq := lm2) nProxy := n
  dsimp [appendFunToList]
  rcases n with _ | n
  · simp
  · simp
    have lm1 := appendFunToList_length (fun (idx: Fin2 n) => f idx.castSucc) (f last :: xs)
    refine Eq.trans lm1 ?_
    dsimp
    ac_nf


theorem funToList_length (f: (idx: Fin2 n) → α) : (funToList f).length = n := by
  dsimp [funToList]
  exact appendFunToList_length f []

@[defeq, simp]
theorem appendFunToList_zero {f: (idx: Fin2 0) → α} (xs: List α) : (appendFunToList f xs) = xs := by
  dsimp [appendFunToList]

theorem appendFunToList_succ (f: (idx: Fin2 (n+1)) → α) (xs: List α)
  : (appendFunToList f xs) = (appendFunToList ((fun (idx: Fin2 n) => f idx.castSucc))) ((f Fin2.last)::xs) := by
  dsimp [appendFunToList]


@[defeq, simp]
theorem funToList_zero {f: (idx: Fin2 0) → α} : (funToList f) = [] := by dsimp [funToList]


theorem appendFunToList_funToList {n: ℕ} (f: (idx: Fin2 n) → α) (xs: List α)
  : (appendFunToList f xs) = (funToList f) ++ xs := by
  have (eq := lm_fix) nProxy := n
  rcases n with _ | n
  · simp
  · simp [appendFunToList_succ, funToList]
    have lm2 := appendFunToList_funToList (fun (idx: Fin2 n) => f idx.castSucc) [f last]
    rw [lm2]
    simp
    exact appendFunToList_funToList _ _
  termination_by n
  decreasing_by all_goals (subst lm_fix; simp [← lm_fix])


theorem funToList_succ_eq_append {f: (idx: Fin2 (n+1)) → α}
  : (funToList f) = (funToList ((fun (idx: Fin2 n) => f idx.castSucc))) ++ [f Fin2.last] := by
  conv => lhs; dsimp [funToList]; simp [appendFunToList_succ, appendFunToList_funToList]


theorem appendFunToList_succ_eq_cons {n: ℕ} (f: (idx: Fin2 (n+1)) → α) (xs: List α)
  : (appendFunToList f xs) = (f Fin2.fz)::(appendFunToList (fun (idx: Fin2 n) => f idx.fs) xs) := by
  have (eq := lm_fix) nProxy := n
  rcases n with _ | n
  · dsimp [appendFunToList, Fin2.last]
  · conv =>
      conv => lhs; rw [appendFunToList_succ]
      conv => rhs; rw [appendFunToList_succ]
    exact appendFunToList_succ_eq_cons (fun (idx: Fin2 (n+1)) => f idx.castSucc) (f Fin2.last :: xs)
  termination_by n
  decreasing_by (subst lm_fix; simp [← lm_fix])


theorem funToList_succ_eq_cons {f: (idx: Fin2 (n+1)) → α}
  : (funToList f) = (f Fin2.fz)::(funToList (fun (idx: Fin2 n) => f idx.fs)) := by
  dsimp [funToList]
  exact appendFunToList_succ_eq_cons _ []




end FunToListSection

/-


def funToList {n: ℕ} {α: Type*} (f: (idx: Fin2 n) → α) :
-/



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



def succAbove {n: ℕ} (p: Fin2 (n+1)) (i: Fin2 n) : Fin2 (n+1) := if i.castSucc < p then i.castSucc else i.fs

@[simp]
theorem succAbove_ne {n: ℕ} (p: Fin2 (n+1)) (i: Fin2 n) : p.succAbove i ≠ p := by
  intro lm1
  dsimp [succAbove] at lm1
  split_ifs at lm1 with lm2
  · simp [lm1, Std.lt_irrefl] at lm2
  · simp [← lm1] at lm2



theorem succAbove_right_injective {n: ℕ} (p: Fin2 (n+1)) : Function.Injective (p.succAbove) := by
  intro idx1 idx2 lm1
  simp [succAbove] at lm1
  split_ifs at lm1 with lm2 lm3 lm3
  · exact castSucc_injective.eq_iff.mp lm1
  · simp [lm1] at lm2
    rewrite [Std.not_lt] at lm3
    have lm4 := Std.lt_of_lt_of_le lm2 lm3
    replace lm4 := Std.Asymm.asymm _ _ lm4
    simp at lm4
  · simp [← lm1] at lm3
    rewrite [Std.not_lt] at lm2
    have lm4 := Std.lt_of_lt_of_le lm3 lm2
    replace lm4 := Std.Asymm.asymm _ _ lm4
    simp at lm4
  · simpa using lm1


def castPred {n: ℕ} (idx: Fin2 (n+1)) (req: idx ≠ Fin2.last) : Fin2 n :=
  match n, idx with
  | 0, idx => absurd req (by simp; subsingleton)
  | n+1, Fin2.fz => Fin2.fz
  | n+1, Fin2.fs idx => (idx.castPred (by dsimp [Fin2.last] at req; simpa using req)).fs

/-
theorem castSucc_ne_last_iff_ne_last {n: ℕ} (idx: Fin2 (n+1)) : (idx.castSucc ≠ Fin2.last) ↔ (idx ≠ Fin2.last) := by
  · rcases n with _ | ⟨n⟩
    · dsimp [castSucc, Fin2.last]
-/


theorem castSucc_castPred {n: ℕ} (idx: Fin2 n) (req: idx.castSucc ≠ Fin2.last) : idx.castSucc.castPred req = idx := by
  have (eq := lm_fix) nProxy := n
  rcases n with _ | ⟨n⟩
  · contradiction
  · rcases idx with _ | ⟨idx⟩
    · revert req
      dsimp [castSucc]
      unfold castPred
      simp
    · dsimp [castSucc, castPred] at ⊢ req
      unfold castPred
      simp
      exact castSucc_castPred _ _
  termination_by n
  decreasing_by (subst lm_fix; simp [← lm_fix])

theorem castPred_castSucc {n: ℕ} (idx: Fin2 (n+1)) (req: idx ≠ Fin2.last) : (idx.castPred req).castSucc = idx := by
  rcases idx with _ | ⟨idx⟩
  · rcases n with _ | ⟨n⟩
    · dsimp [Fin2.last] at req
      contradiction
    · unfold castPred
      simp
      rfl
  · have (eq := lm_fix) nProxy := n
    rcases n with _ | ⟨n⟩
    · contradiction
    · unfold castPred
      simp [castSucc]
      exact castPred_castSucc idx _

theorem castPred_succ {n: ℕ} (idx: Fin2 (n+1)) (req: idx ≠ Fin2.last) : (idx.castPred req).fs = idx.fs.castPred (by simpa [Fin2.last] using req) := by
  conv => rhs; unfold castPred; simp


@[simp]
theorem castSucc_lt_last {n: ℕ} (p: Fin2 n) : p.castSucc < Fin2.last := by
  rcases p
  · simp [Fin2.last, Fin2.castSucc]
  · simp [Fin2.last, Fin2.castSucc]
    exact castSucc_lt_last _



theorem le_castSucc {n: ℕ} (idx1: Fin2 (n+1)) (idx2: Fin2 n) : (idx1 ≤ idx2.castSucc) ↔ (idx1 < idx2.fs) := by
  rcases idx1 with _ | ⟨idx1⟩
  · simp
  · simp
    rcases idx2 with _ | ⟨idx2⟩
    · simp [castSucc]
      rw [Std.not_le]
      simp
    · simp [castSucc]
      exact le_castSucc idx1 idx2


def predAbove {n: ℕ} (p: Fin2 n) (i: Fin2 (n+1)) : Fin2 n :=
  if h: p.castSucc < i then
    i.pred (by {intro lm1; subst lm1; simp at h})
  else
    i.castPred (by {intro lm1; subst lm1; revert h; simp})



theorem predAbove_of_le_castSucc {n: ℕ} (p: Fin2 n) (i: Fin2 (n+1)) (req: i ≤ p.castSucc)
  : p.predAbove i = i.castPred (by intro lm1; subst lm1; simp [← Std.not_lt] at req) := by
  unfold predAbove
  have lm1 := Std.not_lt.mpr req
  simp [lm1]

theorem predAbove_of_lt_succ {n: ℕ} (p: Fin2 n) (i: Fin2 (n+1)) (req: i < p.fs)
  : p.predAbove i = i.castPred (by intro lm1; subst lm1; simp [← Std.not_le] at req) := by
  refine predAbove_of_le_castSucc p i ?_
  exact (le_castSucc i p).mpr req



theorem castSucc_self_predAbove {n: ℕ} (p: Fin2 n) : p.predAbove p.castSucc = p := by
  simp [predAbove, Std.lt_irrefl]
  exact castSucc_castPred _ _

theorem succ_self_predAbove {n: ℕ} (p: Fin2 n) : p.predAbove p.fs = p := by
  simp [predAbove, Fin2.pred]


theorem succ_succ_predAbove {n: ℕ} (p: Fin2 n) (i: Fin2 (n+1)) : (p.fs.predAbove i.fs) = (p.predAbove i).fs := by
  conv => lhs; unfold predAbove
  split_ifs with lm1 <;> (simp [castSucc] at lm1)
  · simp
    unfold predAbove
    simp [lm1]
  · unfold predAbove
    simp [lm1, castPred_succ]


theorem predAbove_surjective {n: ℕ} (p: Fin2 n) : Function.Surjective (p.predAbove) := by
  intro y
  rcases p with _ | ⟨p⟩
  <;> rcases y with _ | ⟨y⟩
  · exists Fin2.fz.castSucc
  · exists y.fs.fs
  · exists Fin2.fz.castSucc
  · have lm1 := predAbove_surjective p y
    rcases lm1 with ⟨i, lm1⟩
    exists i.fs
    simpa [succ_succ_predAbove] using lm1


def predAboveOfNe {n: ℕ} (p: Fin2 (n+1)) (i: Fin2 (n+1)) (req: p ≠ i) : Fin2 n :=
  match p with
  | Fin2.fz => i.pred req.symm
  | Fin2.fs p => p.predAbove i

theorem succ_succ_predAboveOfNe {n: ℕ} (p: Fin2 (n+1)) (i: Fin2 (n+1)) (req: p ≠ i)
  : predAboveOfNe p.fs i.fs (by simpa using req) = (predAboveOfNe p i req).fs := by
  rcases p with _ | ⟨p⟩
  <;> rcases i with _ | ⟨i⟩
  · contradiction
  · simp [predAboveOfNe, predAbove, castSucc]
  · simp [predAboveOfNe, predAbove, castSucc, castPred_succ]
  · simp [predAboveOfNe, succ_succ_predAbove]

theorem predAboveOfNe_injective {n: ℕ} (p: Fin2 (n+1)) : Function.Injective (fun (x: { i: Fin2 (n+1) // p ≠ i }) => predAboveOfNe p x.val x.property) := by
  rintro ⟨i1, lm1⟩ ⟨i2, lm2⟩
  simp
  intro lm3
  rcases p with _ | ⟨p⟩
  <;> rcases i1 with _ | ⟨i1⟩
  <;> rcases i2 with _ | ⟨i2⟩
  <;> (try contradiction)
  · simp [predAboveOfNe] at lm3
    rw [lm3]
  · rfl
  · simp [predAboveOfNe, predAbove, ← succ_le_iff_castSucc_lt] at lm3
    rcases n with _ | ⟨n⟩
    · contradiction
    · conv at lm3 => rw [Eq.comm]; unfold castPred; simp
      split_ifs at lm3 with lm4
      · subst lm3
        simp at lm2
        have lm5 := Std.lt_of_le_of_ne lm4 lm2
        simp at lm5
  · simp [predAboveOfNe, predAbove, ← succ_le_iff_castSucc_lt] at lm3
    rcases n with _ | ⟨n⟩
    · contradiction
    · conv at lm3 => unfold castPred; simp
      split_ifs at lm3 with lm4
      · subst lm3
        simp at lm1
        have lm5 := Std.lt_of_le_of_ne lm4 lm1
        simp at lm5
  · have (eq := lm_fix) nProxy := n
    rcases n with _ | ⟨n⟩
    · contradiction
    · revert lm1 lm2
      simp
      intro lm1 lm2 lm3
      conv at lm3 =>
        conv => lhs; rw [succ_succ_predAboveOfNe _ _ lm1]
        conv => rhs; rw [succ_succ_predAboveOfNe _ _ lm2]
      simp at lm3
      have lm4 := @(predAboveOfNe_injective p).eq_iff
      simp at lm4
      specialize lm4 i1 lm1 i2 lm2
      exact lm4.mp lm3
  termination_by n
  decreasing_by subst lm_fix; simp [← lm_fix]




def insertToHom {n: ℕ} (dom cod: Fin2 (n+1)) (f: (Fin2 n) → (Fin2 n)) (dom2: Fin2 (n+1)) : Fin2 (n+1) :=
  if h: dom = dom2 then cod else cod.succAbove (f (dom.predAboveOfNe dom2 h))

theorem insertToHom_dom {n: ℕ} (dom cod: Fin2 (n+1)) (f: (Fin2 n) → (Fin2 n)) : (insertToHom dom cod f dom) = cod := by
  simp [insertToHom]


theorem insertToHom_eq_cod_iff_eq_dom {n: ℕ} (dom cod: Fin2 (n+1)) (f: (Fin2 n) → (Fin2 n)) (dom2: Fin2 (n+1))
  : (insertToHom dom cod f dom2 = cod) ↔ (dom2 = dom) := by
  constructor
  · simp [insertToHom]
    exact Eq.comm.mp
  · intro lm1
    subst lm1
    exact insertToHom_dom _ _ f


theorem insertToHom_injective_of_injective {n: ℕ} (dom cod: Fin2 (n+1)) (f: (Fin2 n) → (Fin2 n)) (req: Function.Injective f)
  : Function.Injective (insertToHom dom cod f) := by
  intro idx1 idx2 lm1
  dsimp [insertToHom] at lm1
  split_ifs at lm1 with lm2 lm3 lm3
  · subst_eqs
    rfl
  · conv at lm1 => rw [Eq.comm]; simp
    solve_by_elim
  · simp at lm1
  · conv at lm1 => rw [(succAbove_right_injective cod).eq_iff, req.eq_iff]
    have lm4 := @dom.predAboveOfNe_injective.eq_iff
    simp at lm4
    specialize lm4 _ lm2 _ lm3
    exact lm4.mp lm1

theorem insertToHom_surjective_of_surjective {n: ℕ} (dom cod: Fin2 (n+1)) (f: (Fin2 n) → (Fin2 n)) (req: Function.Surjective f)
  : Function.Surjective (insertToHom dom cod f) := by
  intro cod2
  rcases cod2 with _ | ⟨cod2⟩
  · dsimp [insertToHom]
    rcases cod with _ | ⟨cod⟩
    · exists dom
      simp
    · rcases n with _ | ⟨n⟩
      · contradiction
      · rcases (req Fin2.fz) with ⟨dom2, lm1⟩
        rcases dom with _ | ⟨dom⟩
        · simp [predAboveOfNe]
          exists dom2.fs
          simp [lm1, succAbove, castSucc]
        · simp [predAboveOfNe]
          by_cases lm2: dom < dom2
          · exists dom2.fs
            simp [(Std.ne_of_lt lm2)]
            generalize lm3: dom.predAbove dom2.fs = dom3
            conv at lm3 =>
              simp [predAbove]
              rw [dite_eq_left ?hc]
              case hc => tactic => as_aux_lemma =>
                calc
                  dom.castSucc < dom2.castSucc := by simpa using lm2
                  _ < dom2.fs := by simp
            subst lm3
            simp [lm1, succAbove, castSucc]
          · simp [Std.not_lt] at lm2
            exists dom2.castSucc
            rw [ite_eq_right ?hnc]
            case hnc => as_aux_lemma =>
              intro lm3
              conv at lm2 =>
                rw [← castSucc_le_iff_le, ← lm3, ← Std.not_lt]
                simp
              assumption
            have lm3 := Std.not_lt.mpr lm2
            simp [predAbove, lm3, castSucc_castPred, lm1, succAbove, castSucc]
  · dsimp [insertToHom]
    rcases Std.lt_trichotomy cod cod2.fs with lm1 | lm1 | lm1
    · rcases (req cod2) with ⟨dom2, lm2⟩
      by_cases lm3: dom < dom2.fs
      · exists dom2.fs
        rw [dite_eq_right ?hnc]
        case hnc => as_aux_lemma =>
          intro lm4
          subst lm4
          simp [Std.lt_irrefl] at lm3
        rcases dom with _ | ⟨dom⟩
        · simp [predAboveOfNe, lm2, succAbove, not_lt_succ_of_gt_castSucc, lm1]
        · simp [predAboveOfNe, predAbove]
          rw [dite_eq_left ?hc]
          case hc => as_aux_lemma =>
            calc
              dom.castSucc < dom.fs := by simp
              _ < _ := lm3
          simp [lm2, succAbove, not_lt_succ_of_gt_castSucc, lm1]
      · exists dom2.castSucc
        rw [dite_eq_right ?hnc]
        case hnc => as_aux_lemma => intro lm4; subst lm4; simp at lm3
        rcases dom with _ | ⟨dom⟩
        · simp at lm3
        · simp at lm3
          simp [predAboveOfNe, predAbove, lm3, castSucc_castPred, lm2, succAbove,
                not_lt_succ_of_gt_castSucc, lm1]
    · subst lm1
      exists dom
      simp
    · by_cases lm2: cod2.fs = Fin2.last
      · simp [lm2, ← Std.not_le] at lm1
      · let cod3 := cod2.fs.castPred lm2
        rcases req cod3 with ⟨dom2, lm3⟩
        by_cases lm4: dom < dom2.fs
        · exists dom2.fs
          rw [dite_eq_right ?hnc]
          case hnc => as_aux_lemma =>
            intro lm5
            subst lm5
            simp [Std.lt_irrefl] at lm4
          rcases dom with _ | ⟨dom⟩
          · simp [predAboveOfNe, lm3, succAbove]
            subst cod3
            simp [castPred_castSucc, lm1]
          · simp [predAboveOfNe, predAbove]
            rw [dite_eq_left ?hc]
            case hc => as_aux_lemma =>
              calc
                dom.castSucc < dom.fs := by simp
                _ < _ := lm4
            simp [succAbove, lm3]
            subst cod3
            simp [castPred_castSucc, lm1]
        · exists dom2.castSucc
          rw [dite_eq_right ?hnc]
          case hnc => as_aux_lemma => intro lm5; subst lm5; simp at lm4
          rcases dom with _ | ⟨dom⟩
          · simp at lm4
          · simp at lm4
            simp [predAboveOfNe, predAbove, lm4, castSucc_castPred, lm3, succAbove]
            subst cod3
            simp [castPred_castSucc, lm1]




/-
            simp [predAboveOfNe, predAbove, lm3, castSucc_castPred, lm2, succAbove,
                  not_lt_succ_of_gt_castSucc, lm1]
-/
/-
    rcases Std.lt_trichotomy cod cod2.castSucc with lm1 | lm1 | lm1
    · rcases (req cod2) with ⟨dom2, lm2⟩
      rcases dom with _ | ⟨dom⟩
      · simp [predAboveOfNe]
        exists dom2.fs
        simp [lm2, succAbove]
        intro lm3
        have lm4 := Std.Asymm.asymm _ _ lm1
        contradiction
      · simp [predAboveOfNe]
        by_cases lm3: dom < dom2
        · exists dom2.fs
          rw [ite_eq_right ?hnc]
          case hnc => as_aux_lemma =>
            simp
            exact Std.ne_of_lt lm3
          generalize lm4: dom.predAbove dom2.fs = dom3
          conv at lm4 =>
            simp [predAbove]
            rw [dite_eq_left ?hc]
            case hc => tactic => as_aux_lemma =>
              calc
                dom.castSucc < dom2.castSucc := by simpa using lm3
                _ < dom2.fs := by simp
          subst lm4
          simp [lm2, succAbove]
          intro lm3
          have lm4 := Std.Asymm.asymm _ _ lm1
          contradiction
        · simp [Std.not_lt] at lm3
          exists dom2.castSucc
          rw [ite_eq_right ?hnc]
          case hnc => as_aux_lemma =>
            intro lm4
            conv at lm3 =>
              rw [← castSucc_le_iff_le, ← lm4, ← Std.not_lt]
              simp
            assumption
          have lm4 := Std.not_lt.mpr lm3
          simp [predAbove, lm4, castSucc_castPred, lm2, succAbove]
          intro lm5
          have lm6 := Std.Asymm.asymm _ _ lm5
          contradiction
    ·
-/



/-
          rcases Std.lt_trichotomy dom dom2 with lm2 | lm2 | lm2
          · exists dom2.fs
            simp [(Std.ne_of_lt lm2)]
            generalize lm3: dom.predAbove dom2.fs = dom3
            conv at lm3 =>
              simp [predAbove]
              rw [dite_eq_left ?hc]
              case hc => tactic => as_aux_lemma =>
                calc
                  dom.castSucc < dom2.castSucc := by simpa using lm2
                  _ < dom2.fs := by simp
            subst lm3
            simp [lm1, succAbove, castSucc]
          · subst lm2
-/
/-
    · rcases dom with _ | ⟨dom⟩
      · simp [predAboveOfNe]
        rcases n with _ | ⟨n⟩
        · contradiction
        · rcases (req Fin2.fz) with ⟨dom2, lm1⟩
          exists dom2.fs
          simp [lm1, succAbove, castSucc]
      · simp [predAboveOfNe]
        rcases n with _ | ⟨n⟩
        · contradiction
        · rcases (req Fin2.fz) with ⟨dom2, lm1⟩
-/
/-
      rcases n with _ | ⟨n⟩
      · contradiction
      · have lm1 := req Fin2.fz
        rcases lm1 with ⟨dom2, lm1⟩
        rcases dom with _ | ⟨dom⟩
        · simp [predAboveOfNe]
-/
  --dsimp [insertToHom]


/-
    rcases dom with _ | ⟨dom⟩
    <;> rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    <;> (try contradiction)
    · simp [predAboveOfNe] at lm1
      rw [lm1]
    · rfl
    · simp [predAboveOfNe, predAbove, ← succ_le_iff_castSucc_lt] at lm1
      rcases n with _ | ⟨n⟩
      · contradiction
      · conv at lm1 => rw [Eq.comm]; unfold castPred; simp
        split_ifs at lm1 with lm4
        · subst lm1
          simp at lm3
          have lm5 := Std.lt_of_le_of_ne lm4 lm3
          simp at lm5
    · simp [predAboveOfNe, predAbove, ← succ_le_iff_castSucc_lt] at lm1
      rcases n with _ | ⟨n⟩
      · contradiction
      · conv at lm1 => unfold castPred; simp
        split_ifs at lm1 with lm4
        · subst lm1
          simp at lm2
          have lm5 := Std.lt_of_le_of_ne lm4 lm2
          simp at lm5
    · rcases n with _ | ⟨n⟩
      · contradiction
      · revert lm2 lm3
        simp
        intro lm2 lm3 lm1
        conv at lm1 =>
          conv => lhs; rw [succ_succ_predAboveOfNe _ _ lm2]
          conv => rhs; rw [succ_succ_predAboveOfNe _ _ lm3]
        simp at lm1
        --rw [succ_succ_predAboveOfNe] at lm1
        --simp at lm2 lm3
        --conv at lm1 =>
        --rw [succ_succ_predAboveOfNe] at lm1
-/

/-
      split_ifs at lm1 with lm4
      · rcases n with _ | ⟨n⟩
        · contradiction
        · conv at lm1 => rw [Eq.comm]; unfold castPred; simp
          subst lm1
          simp at lm3
          have lm5 := Std.lt_of_le_of_ne lm4 lm3
          simp at lm5
      · rcases n with _ | ⟨n⟩
        · contradiction
        · conv at lm1 => rw [Eq.comm]; unfold castPred; simp
          solve_by_elim
-/
    --· simp [predAboveOfNe, predAbove, ← succ_le_iff_castSucc_lt] at lm1
        --
        --replace lm1 := lm1.symm
        --subst lm1
        --simp at lm3
      --simp at lm3

/-
  rcases idx1 with _ | ⟨idx1⟩
  <;> rcases idx2 with _ | ⟨idx2⟩
  · rfl
  · unfold insertToHom at lm1
    rcases dom with _ | ⟨dom⟩
    · conv at lm1 => simp [predAboveOfNe, Fin2.pred]; rewrite [Eq.comm]; simp
      solve_by_elim
    · simp [predAboveOfNe] at lm1
      split_ifs at lm1 with lm2
      · simp at lm1
      · rcases n with _ | ⟨n⟩
        · contradiction
        · conv at lm1 =>
            rw [cod.succAbove_right_injective.eq_iff, req.eq_iff]
            simp [predAbove]
            unfold castPred
            simp
          split_ifs at lm1 with lm3
          · replace lm1 := lm1.symm
            subst lm1
            rcases dom with _ | dom
            · contradiction
            · simp [castSucc] at lm3
  · unfold insertToHom at lm1
    rcases dom with _ | ⟨dom⟩
    · simp at lm1
    · simp [predAboveOfNe] at lm1
      rcases n with _ | ⟨n⟩
      · contradiction
      · split_ifs at lm1 with lm2
        · conv at lm1 => rw [Eq.comm]; simp
          solve_by_elim
        · conv at lm1 =>
            rw [cod.succAbove_right_injective.eq_iff, req.eq_iff]
            simp [predAbove]
            unfold castPred
            simp
          split_ifs at lm1 with lm3
          · subst lm1
            rcases dom with _ | dom
            · contradiction
            · simp [castSucc] at lm3
  · unfold insertToHom at lm1
    rcases dom with _ | ⟨dom⟩
    · simp at lm1
      conv at lm1 =>
        rw [cod.succAbove_right_injective.eq_iff, req.eq_iff]
        simp [predAboveOfNe]
      rw [lm1]
    · simp [predAboveOfNe] at lm1
      split_ifs at lm1 with lm2 lm3 lm3
      · subst_eqs
        rfl
      · conv at lm1 => rw [Eq.comm]; simp
        solve_by_elim
      · simp at lm1
      · rw [cod.succAbove_right_injective.eq_iff, req.eq_iff] at lm1
        rcases n with _ | ⟨n⟩
        · contradiction
        · conv at lm1 =>
            simp [predAbove]
            unfold castPred
            simp
          split_ifs at lm1 with lm4 lm5 lm5
          · rw [lm1]
          · subst lm1
            simp
            rw [Std.not_lt] at lm5
            have lm6 := Std.lt_of_le_of_lt lm5 lm4
            simp at lm6
-/





/-
          rw [cod.succAbove_right_injective.eq_iff, req.eq_iff] at lm1
          simp [predAbove] at lm1
          unfold castPred at lm1
          simp at lm1
-/




/-
def insertToHom {n: ℕ} (dom cod: Fin2 (n+1)) (f: (Fin2 n) → (Fin2 n)) (dom2: Fin2 (n+1)) : Fin2 (n+1) :=
  match h: compare dom dom2 with
  | .lt => (f (dom2.pred (by {rw [Std.compare_eq_lt] at h; intro lm1; subst lm1; simp at h}))).fs
  | .eq => cod
  | .gt => (f (dom2.castPred (by {
      rw [Std.compare_eq_gt] at h; intro lm1; subst lm1
      revert h
      apply Std.not_lt_of_ge
      simp
    }))).castSucc
-/

/-
def insertToHomInv {n: ℕ} (dom cod: Fin2 (n+1)) (f: (Fin2 n) → (Fin2 n)) (dom2: Fin2 (n+1)) : Fin2 (n+1) :=
  match h: compare dom dom2 with
  | .lt =>
    let dom_1 : Fin2 n := dom.castPred (by {
      rw [Std.compare_eq_lt] at h; intro lm1; subst lm1
      revert h
      apply Std.not_lt_of_ge
      simp
    })
    (f (predAbove dom_1 dom2))
-/

  --(dom.castPred (by intro lm1; subst lm1; rw [Std.compare_eq_lt] at h))
/-
  match n with
  | 0 => Fin2.fz
  | n+1 =>
  match dom, dom2 with
  | Fin2.fz, Fin2.fz => cod
  | Fin2.fz, Fin2.fs dom2 => cod.succAbove (f dom2)
  | Fin2.fs dom, Fin2.fz => cod.succAbove (f dom)
  | Fin2.fs dom, Fin2.fs dom2 =>
    insertToHom dom (f dom) (fun idx => idx.predAbove (f (dom.succAbove idx))) dom2
-/



end Fin2

end
