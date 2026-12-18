module


public import Nemonuri.ListIndex.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Monoidal.Category


@[expose] public section

set_option autoImplicit false

universe u

namespace Nemonuri.ListIndex

variable {α: Type u} {ls: List α}

def IsEqFinset (lis: Finset (ListIndex ls)) : Prop := ∀(idx1 idx2: lis), idx1.val.AreElemEq idx2.val

structure EqFinset (ls: List α) where
  toFinset: Finset (ListIndex ls)
  valid: IsEqFinset toFinset

namespace EqFinset

variable (ls) in
def empty : EqFinset ls := ⟨∅, by dsimp [IsEqFinset]; simp⟩

instance : Inhabited (EqFinset ls) := ⟨empty ls⟩


def ofListIndex (idx: ListIndex ls) : EqFinset (ls: List α) where
  toFinset := {idx}
  valid := by dsimp [IsEqFinset, AreElemEq]; simp


structure AllEqBundle (efs: EqFinset ls) : Type u where
  val: α
  val_eq_exists : ∃(idx: efs.toFinset), val = ls.get2 idx.val.val


def ofEqBundle {idx: ListIndex ls} (eb: idx.EqBundle) : AllEqBundle (ofListIndex idx) where
  val := eb.val
  val_eq_exists := by simp [ofListIndex]; exact eb.val_eq

inductive FirstEmptyOrNotDisjoint (efs1 efs2: EqFinset ls) : Prop where
  | first_empty (req: efs1 = empty ls)
  | not_disjoint (req: ¬(Disjoint efs1.toFinset efs2.toFinset))

--def AreDisjoint (efs1 efs2: EqFinset ls) : Prop := Disjoint efs1.toFinset efs2.toFinset
namespace FirstEmptyOrNotDisjoint

variable {efs1 efs2: EqFinset ls}

theorem eq_empty_or_exists_mem_and_mem (h: efs1.FirstEmptyOrNotDisjoint efs2) : (efs1.toFinset = ∅) ∨ (∃(idx: ListIndex ls), idx ∈ efs1.toFinset ∧ idx ∈ efs2.toFinset) := by
  rcases h with lm1 | lm1
  · subst lm1
    left
    rfl
  · right
    simpa [Finset.not_disjoint_iff] using lm1

variable (efs1) in
protected theorem refl : FirstEmptyOrNotDisjoint efs1 efs1 := by
  classical
  rcases efs1 with ⟨fs, lm1⟩
  cases fs using Finset.induction_on
  · refine .first_empty ?_
    rfl
  · refine .not_disjoint ?_
    simp

/-
protected theorem trans {efs3: EqFinset ls} (h1: FirstEmptyOrNotDisjoint efs1 efs2) (h2: FirstEmptyOrNotDisjoint efs2 efs3) : FirstEmptyOrNotDisjoint efs1 efs3 := by
  rcases h1 with h1 | h1
  <;> rcases h2 with h2 | h2
  · exact .first_empty h1
  · exact .first_empty h1
  · refine .not_disjoint ?_
    simp [Finset.not_disjoint_iff] at h1
    subst h2
    simp [empty] at h1
  · refine .not_disjoint ?_
    have lm1 := efs1.valid
    have lm2 := efs2.valid
    have lm3 := efs3.valid
    simp [IsEqFinset, AreElemEq] at lm1 lm2 lm3
    revert h1 h2
    simp [Finset.not_disjoint_iff]
    intro idx1 lm4 lm5 idx2 lm6 lm7
    have lm2_1 := lm2 idx1 lm5 idx2 lm6
    conv => arg 1; ext; rw [and_comm]
    by_contra lm8
    simp at lm8
    specialize lm8 idx2 lm7
    have lm3_1 := lm3 idx2 lm7
    have lm1_1 := lm1 idx1 lm4
    --specialize lm3 idx2 lm7
-/
    --simp [Finset.not_disjoint_iff] at h1 h2 ⊢

end FirstEmptyOrNotDisjoint


end EqFinset


structure EqFinsetHom (efs1 efs2: EqFinset ls) : Type where ofProof :: toProof : efs1.FirstEmptyOrNotDisjoint efs2

namespace EqFinsetHom

variable {efs1 efs2: EqFinset ls}

instance : Subsingleton (EqFinsetHom efs1 efs2) where
  allEq := by rintro ⟨lm1⟩ ⟨lm2⟩; rfl

/-
theorem exists_mem_and_mem (hom: EqFinsetHom efs1 efs2) : ∃(idx: ListIndex ls), idx ∈ efs1.toFinset ∧ idx ∈ efs2.toFinset := by
  rcases hom with ⟨lm1⟩
  dsimp [EqFinset.AreDisjoint] at lm1
  rewrite [Finset.not_disjoint_iff] at lm1
  exact lm1
-/

def toFun (hom: EqFinsetHom efs1 efs2) (x: efs1.AllEqBundle) : efs2.AllEqBundle where
  val := x.val
  val_eq_exists := by
    rcases x with ⟨x, idx, lm1⟩
    subst lm1
    simp
    rcases hom.toProof.eq_empty_or_exists_mem_and_mem with lm1 | ⟨idx2, lm2, lm3⟩
    · rcases idx with ⟨idx1, lm2⟩
      rewrite [lm1] at lm2
      simp only [Finset.notMem_empty] at lm2
    · exists idx2
      refine ⟨lm3, ?_⟩
      revert idx
      simp
      intro idx1 lm1
      have lm4 := efs1.valid
      simp [IsEqFinset, AreElemEq] at lm4
      exact lm4 idx1 lm1 idx2 lm2


theorem toFun_injective : Function.Injective (toFun: EqFinsetHom efs1 efs2 → _) := by
  intro _ _ _
  subsingleton


instance : FunLike (EqFinsetHom efs1 efs2) (efs1.AllEqBundle) (efs2.AllEqBundle) where
  coe := toFun
  coe_injective := toFun_injective

variable (efs1) in
protected def id : EqFinsetHom efs1 efs1 where
  toProof := by
    classical
    rcases efs1 with ⟨fs, lm1⟩
    cases fs using Finset.induction_on
    · refine .first_empty ?_
      rfl
    · refine .not_disjoint ?_
      simp

/-
protected def comp {efs3: EqFinset ls} : (EqFinsetHom efs1 efs2) → (EqFinsetHom efs2 efs3) → (EqFinsetHom efs1 efs3)
  | ⟨lm1⟩, ⟨lm2⟩ => ⟨by simp⟩
-/



/-
variable (efs1) in
protected def id : EqFinsetHom efs1 efs1 where
  toProof := by
    dsimp [EqFinset.AreDisjoint]
-/



end EqFinsetHom



end Nemonuri.ListIndex


end
