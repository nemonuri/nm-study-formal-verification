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
    have lm1 := h.tail.minIndex_ne_zero
    simp at lm1
    intro lm2
    revert lm1
    simp
    dsimp [minIndex] at lm2
    simp at lm2
/-
  dsimp [allNeZero_def] at h
  have lm1 := h ti
  simp at lm1
-/
  --simp [minIndex]



end AllNeZero



end Nemonuri.TypeLists.TypeIndex.Vector

end
