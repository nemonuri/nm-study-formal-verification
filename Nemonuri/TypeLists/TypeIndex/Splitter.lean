module

public import Nemonuri.TypeLists.TypeIndex.Basic


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.TypeIndex

universe u


inductive Splitter : Type u → List (Type u) → Type _ where
  | zero (Ty: Type u) (tys: List (Type u)) : Splitter Ty tys
  | succ (Ty1 Ty2: Type u) (tys: List (Type u)) : Splitter Ty2 tys → Splitter Ty1 (Ty2::tys)

variable {Ty: Type u} {tys: List (Type u)}


namespace Splitter

def typeIndex {Ty tys} : Splitter Ty tys → TypeIndex Ty tys
  | .zero _ _ => .zero Ty tys
  | .succ _ _ _ sp => sp.typeIndex.consType _

@[defeq, simp]
theorem typeIndex_zero : typeIndex (.zero Ty tys) = (.zero Ty tys) := rfl

@[defeq, simp]
theorem typeIndex_succ {Ty0: Type u} {sp: Splitter Ty tys} : typeIndex (sp.succ Ty0 Ty tys) = sp.typeIndex.consType Ty0 := rfl

end Splitter

def split (ti: TypeIndex Ty tys) : TypeIndex.Splitter Ty tys :=
  ti.recConsTailTypeOn (motive := fun Ty0 tys0 _ => Splitter Ty0 tys0)
    (fun Ty0 tys0 => Splitter.zero Ty0 tys0)
    (fun Ty1 Ty2 tys0 _ sp => Splitter.succ Ty1 Ty2 tys0 sp)

@[simp]
theorem split_zero : split (.zero Ty tys) = Splitter.zero Ty tys := by
  dsimp [split, recConsTailTypeOn, zero]
  unfold recConsTailType
  dsimp

@[defeq, simp]
theorem split_succ {Ty0: Type u} {ti: TypeIndex Ty tys} : split (ti.consType Ty0) = Splitter.succ Ty0 Ty tys (ti.split) := by
  conv =>
    lhs
    dsimp [consType, split, recConsTailTypeOn]
  rfl

theorem typeIndex_split_leftInverse {Ty tys} : Function.LeftInverse (@Splitter.typeIndex Ty tys) (split) := by
  intro ti
  cases ti using recConsTailTypeOn
  · simp
  · rename_i ti _
    simp
    congr
    exact typeIndex_split_leftInverse ti


theorem typeIndex_split_rightInverse {Ty tys} : Function.RightInverse (@Splitter.typeIndex Ty tys) (split) := by
  intro sp
  rcases sp with _ | ⟨_,_,_,sp⟩
  · simp
  · simp
    exact typeIndex_split_rightInverse sp


end Nemonuri.TypeLists.TypeIndex

end
