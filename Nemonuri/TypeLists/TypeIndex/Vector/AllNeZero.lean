module

public import Nemonuri.TypeLists.TypeIndex.Vector.Basic


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.TypeIndex.Vector

universe u

variable {Ty: Type u} {tys: List (Type u)} {arity: Nat}


def AllNeZero (tiv: Vector Ty tys arity) : Prop := ∀⦃ti: TypeIndex Ty tys⦄, (ti ∈ List.Vector.toList tiv) → (ti.index ≠ 0)

@[defeq]
theorem allNeZero_def {tiv: Vector Ty tys arity} : tiv.AllNeZero = (∀ti ∈ List.Vector.toList tiv, ti.index ≠ 0) := rfl


namespace AllNeZero

theorem tail {tiv: Vector Ty tys (arity+1)} (h: AllNeZero tiv) : AllNeZero tiv.tail := by
  cases tiv using List.Vector.casesOn
  rename_i ti tiv
  simp
  dsimp [allNeZero_def] at ⊢ h
  intro ti2 lm1
  specialize h ti2
  simp at h
  apply h
  right
  exact lm1

theorem head {tiv: Vector Ty tys (arity+1)} (h: AllNeZero tiv) : tiv.head.index ≠ 0 := by
  cases tiv using List.Vector.casesOn
  rename_i ti tiv
  dsimp [allNeZero_def] at ⊢ h
  specialize h ti
  simpa using h

theorem minIndex_ne_zero {arity} {tiv: Vector Ty tys (arity+1)} (h: AllNeZero tiv) : tiv.minIndex ≠ 0 := by
  cases tiv using List.Vector.casesOn
  rename_i ti tiv
  cases tiv using List.Vector.casesOn with
  | nil =>
    dsimp [allNeZero_def] at h
    dsimp [minIndex]
    simp at ⊢ h
    exact h
  | @cons arity ti2 tiv =>
    intro lm1
    replace lm1 := cons_minIndex_eq_zero_iff ti (ti2 ::ᵥ tiv) |>.mp lm1
    rcases lm1 with lm1 | lm1
    · have lm2 := h.head
      simp at lm2
      contradiction
    · have lm2 := h.tail.minIndex_ne_zero
      simp at lm2
      contradiction

variable (Ty tys) in
theorem nil : AllNeZero (List.Vector.nil: Vector Ty tys 0) := by
  dsimp [allNeZero_def]
  intro _ lm1
  exact False.elim (List.not_mem_nil lm1)

theorem cons (ti: TypeIndex Ty tys) (req: ti.index ≠ 0) {tiv: Vector Ty tys arity} (h: AllNeZero tiv) : AllNeZero (ti ::ᵥ tiv) := by
  simp [allNeZero_def]
  refine ⟨?_, ?_⟩
  · exact req
  · simp [← allNeZero_def]
    exact h


theorem of_minIndex_ne_zero {arity} (tiv: Vector Ty tys (arity+1)) (req: tiv.minIndex ≠ 0) : AllNeZero tiv := by
  cases tiv using List.Vector.casesOn
  rename_i ti tiv
  cases tiv using List.Vector.casesOn with
  | nil =>
    simp [allNeZero_def]
    simp [minIndex] at req
    exact req
  | cons ti2 tiv =>
    simp [cons_minIndex_eq_zero_iff] at req
    rcases req with ⟨lm1, lm2⟩
    refine cons ti lm1 ?_
    exact of_minIndex_ne_zero _ lm2


end AllNeZero

open AllNeZero in
theorem minIndex_ne_zero_iff_allNeZero (tiv: Vector Ty tys (arity+1)) : (tiv.minIndex ≠ 0) ↔ (AllNeZero tiv) :=
  ⟨of_minIndex_ne_zero tiv, minIndex_ne_zero⟩


namespace AllNeZero

@[elab_as_elim]
def recNilCons.{um}
  {motive: (arity: ℕ) → (tiv: Vector Ty tys arity) → (AllNeZero tiv) → Sort um}
  (nil: motive 0 (.nil) (nil Ty tys))
  (cons: (arity: ℕ) → (tiv: Vector Ty tys arity) → (ti: TypeIndex Ty tys) → (req1: ti.index ≠ 0) → (req2: AllNeZero tiv) → (motive arity tiv req2) → motive (arity+1) (ti ::ᵥ tiv) (.cons ti req1 req2))
  (arity: ℕ) (tiv: Vector Ty tys arity) (t: AllNeZero tiv)
  : motive arity tiv t :=
  match arity, tiv with
  | 0, ⟨[],_⟩ => nil
  | arity+1, ⟨ti::tis, lm1⟩ =>
    let tiv2 : Vector Ty tys arity := ⟨tis, by simpa using lm1⟩
    cons arity tiv2 ti t.head t.tail (recNilCons nil cons arity tiv2 t.tail)

@[elab_as_elim]
def recNilConsOn.{um}
  {motive: (arity: ℕ) → (tiv: Vector Ty tys arity) → (AllNeZero tiv) → Sort um}
  {arity: ℕ} {tiv: Vector Ty tys arity} (t: AllNeZero tiv)
  (nil: motive 0 (.nil) (nil Ty tys))
  (cons: (arity: ℕ) → (tiv: Vector Ty tys arity) → (ti: TypeIndex Ty tys) → (req1: ti.index ≠ 0) → (req2: AllNeZero tiv) → (motive arity tiv req2) → motive (arity+1) (ti ::ᵥ tiv) (.cons ti req1 req2))
  : motive arity tiv t :=
  recNilCons nil cons arity tiv t

def tailType {Ty1 Ty2: Type u} {tys : List (Type u)} {tiv: Vector Ty1 (Ty2::tys) arity} (h: AllNeZero tiv) : Vector Ty2 tys arity :=
  match arity with
  | 0 => List.Vector.nil
  | _+1 => tiv.tailType (h.minIndex_ne_zero)


theorem tailType_get_consType_eq_get {Ty1 Ty2: Type u} {tys : List (Type u)} {tiv: Vector Ty1 (Ty2::tys) arity} (h: AllNeZero tiv) (idx: Fin arity)
  : (h.tailType.get idx).consType Ty1 = tiv.get idx := by
  induction h using recNilConsOn with
  | nil => exact idx.elim0
  | cons arity tiv ti lm1 lm2 lm3 =>
    dsimp [tailType]
    rcases arity with _ | ⟨arity⟩
    · dsimp [Vector.tailType]
      revert idx
      simp
      dsimp [one]
      simp
      exact ti.tailType_consType lm1
    · dsimp [Vector.tailType]
      simp
      cases idx using Fin.inductionOn with
      | zero =>
        simp
        exact ti.tailType_consType lm1
      | succ idx _ =>
        simp
        dsimp [tailType] at lm3
        exact lm3 idx

theorem tailType_vector_consType {Ty1 Ty2: Type u} {tys : List (Type u)} {tiv: Vector Ty1 (Ty2::tys) arity} (h: AllNeZero tiv)
  : h.tailType.consType Ty1 = tiv := by
  apply List.Vector.ext
  intro idx
  have lm1 := h.tailType_get_consType_eq_get idx
  refine Eq.trans ?_ lm1
  generalize h.tailType = tis
  dsimp [consType]
  simp only [List.Vector.get_map]


end AllNeZero




end Nemonuri.TypeLists.TypeIndex.Vector

end
