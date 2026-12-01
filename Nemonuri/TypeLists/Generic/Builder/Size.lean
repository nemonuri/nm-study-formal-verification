module

public import Nemonuri.TypeLists.Generic.Builder.Defs
public import Nemonuri.TypeLists.TypeList.TypeIndex

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic.Builder

universe u u2

variable {Ty: Type u} {tys: List (Type u)}

def size {Ty tys} : Builder Ty tys → Nat
  | .empty => 1
  | .sort _ => 1
  | .fn app => (.mk: TypeList Ty tys).range.map (fun ti => app ti |> size) |>.foldr Nat.add 1

def sizeOfImage (app: TypeIndex Ty tys → Builder Ty tys) (dom: List (TypeIndex Ty tys)) : Nat := dom.map (fun ti => app ti |> size) |>.foldr Nat.add 0

@[defeq]
theorem sizeOfImage_def (app: TypeIndex Ty tys → Builder Ty tys) (dom: List (TypeIndex Ty tys))
  : sizeOfImage app dom = (dom.map (fun ti => app ti |> size) |>.foldr Nat.add 0) :=
  rfl



def sizeOfFun (app: TypeIndex Ty tys → Builder Ty tys) : Nat := sizeOfImage app (TypeList.of Ty tys).range

@[defeq]
theorem sizeOfFun_def (app: TypeIndex Ty tys → Builder Ty tys) : sizeOfFun app = sizeOfImage app (TypeList.of Ty tys).range := rfl


theorem sizeOfImage_add_one (app: TypeIndex Ty tys → Builder Ty tys) (dom: List (TypeIndex Ty tys))
  : (sizeOfImage app dom) + 1 = (dom.map (fun ti => app ti |> size) |>.foldr Nat.add 1) := by
  rcases dom with _ | ⟨ti, dom⟩
  · dsimp [sizeOfImage]
  · dsimp [sizeOfImage]
    conv => lhs; rw [Nat.add_assoc]
    rw [Nat.add_left_cancel_iff]
    have lm1 := sizeOfImage_add_one app dom
    dsimp [sizeOfImage] at lm1
    exact lm1


theorem one_le_sizeOfImage_of_dom_ne_nil (app: TypeIndex Ty tys → Builder Ty tys) (dom: List (TypeIndex Ty tys)) (req: dom ≠ [])
  : 1 ≤ (sizeOfImage app dom) := by
  rcases dom with _ | ⟨ti, dom⟩ <;> simp at req
  clear req
  dsimp [sizeOfImage]
  apply Nat.le_add_right_of_le
  generalize lm1: app ti = bd
  rcases bd with _ | _ | ⟨app2⟩
  <;> dsimp [size]
  <;> try exact Nat.le_refl _
  have lm2 := sizeOfImage_add_one app2 (TypeList.of Ty tys).range
  rw [← lm2]
  exact Nat.le_add_left _ _


theorem size_le_sizeOfImage_of_dom_mem (app: TypeIndex Ty tys → Builder Ty tys) (dom: List (TypeIndex Ty tys)) (ti: TypeIndex Ty tys) (req: ti ∈ dom)
  : size (app ti) ≤ sizeOfImage app dom := by
  rcases dom with _ | ⟨ti2, dom⟩
  · simp only [List.not_mem_nil] at req
  · simp at req
    rcases req with lm1 | lm1
    · subst lm1
      dsimp [sizeOfImage]
      exact Nat.le_add_right _ _
    · dsimp [sizeOfImage]
      apply Nat.le_add_left_of_le
      dsimp [← sizeOfImage_def]
      exact size_le_sizeOfImage_of_dom_mem app dom ti lm1



theorem size_fn (app: TypeIndex Ty tys → Builder Ty tys) : size (.fn app) = (sizeOfFun app + 1) := by
  dsimp [size, sizeOfFun]
  symm
  exact sizeOfImage_add_one app (TypeList.of Ty tys).range


theorem size_apply_lt_size_fn (app: TypeIndex Ty tys → Builder Ty tys) (ti: TypeIndex Ty tys)
  : size (app ti) < size (.fn app) := by
  rw [size_fn]
  dsimp [sizeOfFun]
  have lm1 := (TypeList.of Ty tys).range_complete ti
  apply Nat.le_iff_lt_add_one.mp
  exact size_le_sizeOfImage_of_dom_mem app (TypeList.of Ty tys).range ti lm1


theorem size_apply_le_sizeOfFun (app: TypeIndex Ty tys → Builder Ty tys) (ti: TypeIndex Ty tys)
  : size (app ti) ≤ sizeOfFun app := by
  have lm1 := size_apply_lt_size_fn app ti
  rewrite [size_fn] at lm1
  exact Nat.le_of_lt_add_one lm1


end Nemonuri.TypeLists.Generic.Builder

end
