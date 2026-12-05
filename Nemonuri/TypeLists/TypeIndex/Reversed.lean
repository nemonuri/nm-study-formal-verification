module


public import Nemonuri.TypeLists.TypeIndex.Basic
public import Mathlib.Data.List.Induction
public import Nemonuri.Data.List.AppendLast

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.TypeIndex

universe u

namespace Explicit


def Reversed (Tye: Type u) (revIdx: ℕ) (TyL: Type u) (revTys: List (Type u)) : Prop :=
  Explicit Tye (revTys.length - revIdx) ((TyL::revTys).getLast (List.cons_ne_nil _ _)) (TyL::revTys).dropLast.reverse



@[defeq]
theorem reversed_def {Tye: Type u} {revIdx: ℕ} {TyL: Type u} {revTys: List (Type u)}
  : (Reversed Tye revIdx TyL revTys) = Explicit Tye (revTys.length - revIdx) ((TyL::revTys).getLast (List.cons_ne_nil _ _)) (TyL::revTys).dropLast.reverse :=
  rfl

section Defs

variable {Tye: Type u} {idx: ℕ} {Ty: Type u} {tys: List (Type u)}

def LastType (_: Explicit Tye idx Ty tys) : Type u := (Ty::tys).getLast (List.cons_ne_nil _ _)

def reversedTailTypes (_: Explicit Tye idx Ty tys) : List (Type u) := (Ty::tys).dropLast.reverse

def reversedIndex (_: Explicit Tye idx Ty tys) : ℕ := (tys.length - idx)

end Defs

namespace Reversed

attribute [local simp] List.append_singleton_cons_getLast List.append_singleton_cons_dropLast

def HeadType {Tye: Type u} {revIdx: ℕ} {TyL: Type u} {revTys: List (Type u)} (_: Reversed Tye revIdx TyL revTys) : Type u := ((TyL::revTys).getLast (List.cons_ne_nil _ _))

def tailTypes {Tye: Type u} {revIdx: ℕ} {TyL: Type u} {revTys: List (Type u)} (_: Reversed Tye revIdx TyL revTys) : List (Type u) := (TyL::revTys).dropLast.reverse

def index {Tye: Type u} {revIdx: ℕ} {TyL: Type u} {revTys: List (Type u)} (_: Reversed Tye revIdx TyL revTys) : ℕ := revTys.length - revIdx

theorem explicit {Tye: Type u} {revIdx: ℕ} {TyL: Type u} {revTys: List (Type u)} (h: Reversed Tye revIdx TyL revTys) : Explicit Tye h.index h.HeadType h.tailTypes := h

section Index

variable {Tye: Type u} {revIdx: ℕ} {TyL: Type u} {revTys: List (Type u)}

theorem index_eq_zero_iff (h: Reversed Tye revIdx TyL revTys) : (h.index = 0) ↔ (revTys.length ≤ revIdx) := by
  dsimp [index]
  exact Nat.sub_eq_zero_iff_le

theorem index_ne_zero_iff (h: Reversed Tye revIdx TyL revTys) : (h.index ≠ 0) ↔ (revIdx < revTys.length) := by
  have lm1 := not_iff_not.mpr h.index_eq_zero_iff
  simpa using lm1


end Index

theorem zero_nil_refl (Tye: Type u) : Reversed Tye 0 Tye [] := by
  dsimp [reversed_def]
  exact .zero []

theorem zero (Tye: Type u) (revTys: List (Type u)) : Reversed Tye 0 Tye revTys := by
  dsimp [reversed_def]
  induction revTys using List.reverseRecOn with
  | nil =>
    simp
    exact .zero []
  | append_singleton revTys TyL lm1 =>
    simp
    cases revTys using List.reverseRecOn with
    | nil =>
      simp
      apply Explicit.succ
      exact .zero []
    | append_singleton revTys TyL2 lm_t =>
      clear lm_t
      simp at lm1 ⊢
      exact lm1.succ (revTys.length + 1) TyL

theorem type_eq_of_zero {Tye: Type u} {TyL: Type u} {revTys: List (Type u)} (h: Reversed Tye 0 TyL revTys) : Tye = TyL := by
  dsimp [reversed_def] at h
  induction revTys using List.reverseRecOn with
  | nil =>
    simp at h
    rcases h
    rfl
  | append_singleton revTys TyL2 lm1 =>
    simp at h
    cases revTys using List.reverseRecOn with
    | nil =>
      simp at h
      rcases h
      rename_i lm1
      rcases lm1
      rfl
    | append_singleton revTys TyL3 lm_t =>
      clear lm_t
      simp at lm1 h
      rcases h
      apply lm1
      assumption


theorem of_explicit_zero {Tye: Type u} {tys: List (Type u)} (req: Explicit Tye 0 Tye tys) : Reversed Tye req.reversedIndex req.LastType req.reversedTailTypes := by
  dsimp [Explicit.reversedIndex, Explicit.LastType, Explicit.reversedTailTypes, reversed_def]
  simp
  cases tys using List.reverseRecOn <;> simpa using req


theorem of_explicit {Tye: Type u} {i: ℕ} {Ty: Type u} {tys: List (Type u)} (req: Explicit Tye i Ty tys) : Reversed Tye req.reversedIndex req.LastType req.reversedTailTypes := by
  rcases req with _ | ⟨i, _, Ty2, tys, req⟩
  · exact of_explicit_zero (.zero tys)
  · have lm1 := of_explicit req
    dsimp [Explicit.reversedIndex, Explicit.LastType, Explicit.reversedTailTypes, reversed_def] at ⊢ lm1
    simp at ⊢ lm1
    cases tys using List.reverseRecOn with
    | nil =>
      simp at lm1 ⊢
      exact lm1.succ _ _
    | append_singleton tys TyL lm_t =>
      clear lm_t
      simp at ⊢ lm1
      refine Eq.mp ?_ (lm1.succ _ Ty)
      congr
      omega


theorem succ (Tye: Type u) (revIdx: ℕ) (TyL1 TyL2: Type u) (revTys: List (Type u)) (h: Reversed Tye revIdx TyL2 revTys) : Reversed Tye (revIdx+1) TyL1 (TyL2::revTys) := by
  dsimp [reversed_def] at ⊢ h
  simp
  cases revTys using List.reverseRecOn with
  | nil =>
    simp at h ⊢
    rcases h
    exact .zero _
  | append_singleton revTys TyL3 lm_t =>
    clear lm_t
    simp at ⊢ h
    have lm1 := h.appendRight [TyL1]
    simpa using lm1

theorem length_of_le {Tye: Type u} {revIdx: ℕ} {TyL: Type u} {revTys: List (Type u)} (h: Reversed Tye revIdx TyL revTys) (req: revTys.length ≤ revIdx) : Reversed Tye revTys.length TyL revTys := by
  rewrite [← h.index_eq_zero_iff] at req
  dsimp [index] at req
  dsimp [reversed_def] at h ⊢
  simp [req] at h
  simpa using h

-- revIdx ≤ revTys.length

/-
def recZeroSucc.{um} (Tye: Type u)
  {motive: (revIdx: ℕ) → (TyL: Type u) → (revTys: List (Type u)) → (Reversed Tye revIdx TyL revTys) → Sort um}
  (zero: (revTys: List (Type u)) → motive 0 Tye revTys (.zero Tye revTys))
  (succ: (revIdx: ℕ) → (TyL1 TyL2: Type u) → (revTys: List (Type u)) → (req: Reversed Tye revIdx TyL2 revTys)
         → (motive revIdx TyL2 revTys req) → (motive (revIdx+1) TyL1 (TyL2::revTys) (.succ Tye revIdx TyL1 TyL2 revTys req)))
  (revIdx: ℕ) (TyL: Type u) (revTys: List (Type u)) (t: Reversed Tye revIdx TyL revTys)
  : motive revIdx TyL revTys t :=
  match revIdx with
  | 0 => zero revTys |> cast (by congr; exact t.type_eq_of_zero)
  | revIdx+1 =>
  match revTys with
  | [] => zero revTys |> cast (by)
-/

end Reversed

end Explicit


structure Reversed (TyL: Type u) (revTys: List (Type u)) where
  ToType: Type u
  index: Nat
  explicit: TypeIndex.Explicit.Reversed ToType index TyL revTys

end Nemonuri.TypeLists.TypeIndex
