module

public import Nemonuri.Data.List.Get2
public import Nemonuri.Data.Fin2.Lemma
public import Mathlib.CategoryTheory.ConcreteCategory.Basic



@[expose] public section

set_option autoImplicit false

universe u

namespace Nemonuri

variable {α: Type u}

@[ext]
structure ListIndex (ls: List α) : Type where
  val: Fin2 ls.length

namespace ListIndex

instance : IsEmpty (ListIndex ([]: List α)) := ⟨fun x => nomatch x⟩

instance (a: α) (as: List α) : Inhabited (ListIndex (a::as)) where
  default := ⟨Fin2.fz⟩

instance (a: α) : Subsingleton (ListIndex [a]) where
  allEq := by
    rintro ⟨x1⟩ ⟨x2⟩
    rcases x1 <;> rcases x2 <;> (try contradiction)
    · rfl

instance (a1 a2: α) (as: List α) : Nontrivial (ListIndex (a1::a2::as)) where
  exists_pair_ne := by
    let x1 : ListIndex (a1::a2::as) := ⟨Fin2.fz⟩
    exists x1
    let x2 : ListIndex (a1::a2::as) := ⟨x1.val.rev⟩
    exists x2
    subst x1 x2
    simp
    dsimp [Fin2.rev, Fin2.last]
    simp

instance (ls: List α) : DecidableEq (ListIndex ls) := fun _ _ => decidable_of_decidable_of_iff (ListIndex.ext_iff.symm)


structure EqBundle {ls: List α} (idx: ListIndex ls) : Type u where
  val: α
  val_eq: val = ls.get2 idx.val

section

variable {ls1 ls2: List α}

def AreElemEq (idx1: ListIndex ls1) (idx2: ListIndex ls2) : Prop := ls1.get2 idx1.val = ls2.get2 idx2.val


structure ElemEqHom (idx1: ListIndex ls1) (idx2: ListIndex ls2) : Type where ofProof :: toProof : idx1.AreElemEq idx2


instance (idx1: ListIndex ls1) (idx2: ListIndex ls2) : Subsingleton (ElemEqHom idx1 idx2) where
  allEq := by rintro ⟨_⟩ ⟨_⟩; rfl


namespace ElemEqHom

variable {idx1: ListIndex ls1} {idx2: ListIndex ls2}

def toFun (hom: ElemEqHom idx1 idx2) (eb: EqBundle idx1) : EqBundle idx2 where
  val := eb.val
  val_eq := eb.val_eq.trans hom.toProof

theorem toFun_injective : Function.Injective (toFun: ElemEqHom idx1 idx2 → _) := by
  intro _ _ _
  subsingleton

instance : FunLike (ElemEqHom idx1 idx2) (EqBundle idx1) (EqBundle idx2) where
  coe := toFun
  coe_injective := toFun_injective

variable (idx1) in
protected def id : ElemEqHom idx1 idx1 := ⟨by dsimp [AreElemEq]⟩

protected def comp {ls3: List α} {idx3: ListIndex ls3} : (ElemEqHom idx1 idx2) → (ElemEqHom idx2 idx3) → ElemEqHom idx1 idx3
  | ⟨lm1⟩, ⟨lm2⟩ => ⟨Eq.trans lm1 lm2⟩


end ElemEqHom

end


section CatSection

open CategoryTheory

instance (ls: List α) : Category (ListIndex ls) where
  Hom := ElemEqHom
  id := ElemEqHom.id
  comp := ElemEqHom.comp

instance (ls: List α) : ConcreteCategory (ListIndex ls) ElemEqHom where
  hom := id
  ofHom := id

end CatSection

/-
structure MaybeEqHom {ls1 ls2: List α} (idx1: ListIndex ls1) (idx2: ListIndex ls2) : Type where
  ofOption :: toOption : Option (PLift (ls1.get2 idx1.val = ls2.get2 idx2.val))
-/

/-
namespace MaybeEqHom

variable {ls1 ls2: List α}

@[match_pattern]
def none (idx1: ListIndex ls1) (idx2: ListIndex ls2) : MaybeEqHom idx1 idx2 := .ofOption .none

@[match_pattern]
def some (idx1: ListIndex ls1) (idx2: ListIndex ls2) (req: ls1.get2 idx1.val = ls2.get2 idx2.val) : MaybeEqHom idx1 idx2 :=
  .ofOption (PLift.up req)


variable {idx1: ListIndex ls1} {idx2: ListIndex ls2}

def mapEqBundle? (eh?: MaybeEqHom idx1 idx2) (eb: idx1.EqBundle) : Option idx2.EqBundle :=
  match eh? with
  | .none _ _ => .none
  | .some _ _ lm1 => .some ⟨eb.val, eb.val_eq.trans lm1⟩

def toFun (eh?: MaybeEqHom idx1 idx2) (x: Option idx1.EqBundle) : Option idx2.EqBundle := x >>= eh?.mapEqBundle?

theorem toFun_injective : Function.Injective (toFun: MaybeEqHom idx1 idx2 → _) := by
  rintro ⟨hom1?⟩ ⟨hom2?⟩
  rw [funext_iff]
  dsimp [toFun]
  simp
  rcases hom1? with _ | ⟨⟨hom1⟩⟩
  <;> rcases hom2? with _ | ⟨⟨hom2⟩⟩
  <;> (simp [mapEqBundle?])
  · exists .some ⟨ls1.get2 idx1.val, rfl⟩
    simp
  · exact ⟨⟨ls1.get2 idx1.val, rfl⟩⟩


instance (idx1: ListIndex ls1) (idx2: ListIndex ls2) : FunLike (idx1.MaybeEqHom idx2) (Option idx1.EqBundle) (Option idx2.EqBundle) where
  coe hom := hom.toFun
  coe_injective := toFun_injective


protected def id (idx1: ListIndex ls1) : MaybeEqHom idx1 idx1 := ⟨.some ⟨rfl⟩⟩

protected def comp {ls3: List α} {idx1: ListIndex ls1} {idx2: ListIndex ls2} {idx3: ListIndex ls3} : (idx1.MaybeEqHom idx2) → (idx2.MaybeEqHom idx3) → (idx1.MaybeEqHom idx3)
  | .some _ _ lm1, .some _ _ lm2 => .some idx1 idx3 (lm1.trans lm2)
  | _, _ => .none idx1 idx3




end MaybeEqHom
-/

end ListIndex

end Nemonuri

end
