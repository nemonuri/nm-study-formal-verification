module


public import Nemonuri.TypeLists.TypeIndex.Basic
public import Mathlib.Data.List.Induction

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.TypeIndex

universe u

namespace Explicit

/-
Reversed Tye 0 Tye [Ty1, Ty2]
Explicit Tye 0 Tye [Ty2, Ty1]

Reversed Tye 1 Ty1 [Tye, Ty2]
Explicit Tye 2 Ty1 [Ty2, Tye]

Reversed

-/

def Reversed (Tye: Type u) (revIdx: ℕ) (TyL: Type u) (revTys: List (Type u)) : Prop :=
  Explicit Tye (revTys.length - revIdx) ((TyL::revTys).getLast (by simp)) (TyL::revTys).dropLast.reverse

/-
structure Reversed (Tye: Type u) (revIdx: ℕ) (TyL: Type u) (revTys: List (Type u)) : Prop where
  le_length : revIdx ≤ revTys.length
  explicit : Explicit Tye (revTys.length - revIdx) TyL revTys.reverse
-/

/-
def Reversed (Tye: Type u) (revIdx: ℕ) (revTys: List (Type u)) (TyL: Type u) : Prop := Explicit Tye (revTys.length - revIdx) TyL revTys.reverse
-/


@[defeq]
theorem reversed_def {Tye: Type u} {revIdx: ℕ}  {TyL: Type u} {revTys: List (Type u)}
  : (Reversed Tye revIdx TyL revTys) = Explicit Tye (revTys.length - revIdx) ((TyL::revTys).getLast (by simp)) (TyL::revTys).dropLast.reverse :=
  rfl


namespace Reversed

theorem zero_nil_refl (Tye: Type u) : Reversed Tye 0 Tye [] := by
  dsimp [reversed_def]
  exact .zero []

theorem length_refl (Tye: Type u) (revTys: List (Type u)) : Reversed Tye 0 Tye revTys := by
  dsimp [reversed_def]
  induction revTys using List.reverseRecOn with
  | nil =>
    simp
    exact .zero []
  | append_singleton revTys TyL lm1 =>
    have lm2 : [TyL] ≠ [] := by simp
    simp only [← List.cons_append]
    rw [List.getLast_append_right lm2, List.dropLast_append_of_ne_nil lm2]
    simp
    cases revTys using List.reverseRecOn with
    | nil =>
      simp
      apply Explicit.succ
      exact .zero []
    | append_singleton revTys TyL2 lm_t =>
      clear lm_t
      simp at lm1 ⊢
      have lm3 : [TyL2] ≠ [] := by simp
      simp only [← List.cons_append] at lm1
      rw [List.getLast_append_right lm3, List.dropLast_append_of_ne_nil lm3] at lm1
      simp at lm1
      exact lm1.succ (revTys.length + 1) TyL

#print length_refl

/-
    rcases revTys with _ | ⟨TyH, revTys⟩
    · simp
      apply Explicit.succ
      exact .zero []
    · simp at lm1 ⊢
-/
    --simp [List.getLast_append_right lm1]


/-
theorem zero_nil_refl (Tye: Type u) : Reversed Tye 0 Tye [] := by
  refine .mk ?_ ?_
  · exact Nat.zero_le _
  · dsimp
    exact .zero []

theorem length_refl (Tye: Type u) (revTys: List (Type u)) : Reversed Tye revTys.length Tye revTys := by
  refine .mk ?_ ?_
  · apply Nat.le_of_eq
    rfl
  · simp only [Nat.sub_self]
    exact .zero _

theorem snocType {Tye: Type u} {revIdx: ℕ} {revTys: List (Type u)} {TyL1: Type u} (h: Reversed Tye revIdx TyL1 revTys) (TyL2: Type u)
  : Reversed Tye (revIdx+1) TyL2 (TyL1::revTys) := by
  rcases h with ⟨lm1, lm2⟩
  refine .mk ?_ ?_
  · simpa using lm1
  · simp
-/
/-
    induction revTys using List.reverseRecOn with
    | nil => simp at lm1
    | append_singleton revTys TyL3 lm3 =>
      simp at lm1 lm2 ⊢
-/
/-
  rcases h with ⟨lm1, lm2⟩
  refine .mk ?_ ?_
  · refine Nat.le_trans lm1 ?_
    simp
  · simp
    induction revTys using List.reverseRecOn with
    | nil =>
      simp at lm2 ⊢
      rcases lm2
      simp at lm1
      subst lm1
      apply Explicit.succ
      exact .zero []
    | append_singleton revTys TyL3 lm_t =>
-/
--conv => arg 2; rw [Nat.sub_add_comm lm1]
--    generalize lm3: revTys.length - revIdx = idx at ⊢ lm2
      --simp at lm1 lm2 ⊢
/-
      rcases lm2
      · simp
-/
/-
    rcases revTys with _ | ⟨Ty3, revTys⟩
    · simp at lm2 lm3 ⊢
      rewrite [Eq.comm] at lm3
      subst lm3
      rcases lm2
      apply Explicit.succ
      exact .zero []
    · simp at lm1 lm2 lm3 ⊢
-/
/-

-/

    --have := Nat.sub_add_comm

/-
theorem pred {Tye: Type u} {revIdx: ℕ} {revTys: List (Type u)} {TyL1 TyL2: Type u} (h: Reversed Tye (revIdx) (TyL1::revTys) TyL2) --(req: revIdx ≠ 0)
  : Reversed Tye revIdx revTys TyL2 := by
  dsimp [reversed_def] at h ⊢
  simp at h
  cases revTys using List.reverseRecOn with
  | nil =>
    simp at h ⊢
    have lm1 := h.index_le_length
-/

/-
theorem succ {Tye: Type u} {revIdx: ℕ} {revTys: List (Type u)} {TyL1: Type u} (h: Reversed Tye revIdx revTys TyL1) (TyL2: Type u)
  : Reversed Tye (revIdx) (TyL1::revTys) TyL2 := by
  dsimp [reversed_def] at h ⊢
  simp
  --generalize lm1: (revTys.length - revIdx) = idx at h
  cases revTys using List.reverseRecOn with
  | nil =>
-/

/-
  dsimp [reversed_def] at h ⊢
  simp
  generalize lm1: (revTys.length - revIdx) = idx at h
  have lm2 := h.index_le_length
  simp at lm2
  cases revTys using List.reverseRecOn with
  | nil =>
    simp at h ⊢ lm2 lm1
-/
/-
  cases revTys using List.reverseRecOn with
  | nil =>
    simp at h ⊢
    rcases h
    simp at lm1
-/

/-
theorem zero (Tye: Type u) (revTys: List (Type u)) : Reversed Tye 0 revTys Tye := by
  dsimp [reversed_def]
  exact .zero _
-/

--theorem cons


/-

-/

/-
theorem append_singleton {Tye: Type u} {revIdx: ℕ} {revTys: List (Type u)} {TyL: Type u} (h: Reversed Tye revIdx revTys TyL) (TyL2: Type u)
  : Reversed Tye (revIdx + 1) (revTys ++ [TyL]) TyL2 := by
  dsimp [reversed_def] at h ⊢
  simp
-/

/-
theorem of_explicit {Tye: Type u} {idx: ℕ} {Ty: Type u} {tys: List (Type u)} (req: Explicit Tye idx Ty tys)
  : Reversed Tye (tys.length - idx) ((tys.reverse ++ [Ty]).tail) ((Ty :: tys).getLast (by simp)) := by
-/
/-
  rcases tys with _ | ⟨Ty1, tys⟩
  · rcases req
    dsimp [reversed_def]
    exact .zero []
  · dsimp [reversed_def]
    simp
    rcases req
    · simp
-/
/-
  cases tys using List.reverseRec
  · dsimp [reversed_def]
    simp
    rcases req
    exact .zero []
  · rename_i tys Ty1 lm_t
    clear lm_t
    simp
-/
/-
  rcases tys with _ | ⟨Ty1, tys⟩
  · simp
    dsimp [reversed_def]
    rcases req
    exact .zero []
  · simp
    dsimp [reversed_def]
    simp
-/
  --simp



end Reversed


/-
@[defeq]
theorem reversed_def {Tye: Type u} {revIdx: ℕ} {tys: List (Type u)} {TyL: Type u}
  : (Reversed Tye revIdx tys TyL) = Explicit Tye (tys.length - revIdx) ((tys ++ [TyL]).head (by simp)) ((tys ++ [TyL]).tail) :=
  rfl
-/



end Explicit

end Nemonuri.TypeLists.TypeIndex
