module

public import Nemonuri.Data.List.BuildStep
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

instance (ls: List α) : WellFoundedRelation (ListIndex ls) := invImage (fun x => x.val) inferInstance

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

def elem {ls: List α} (idx: ListIndex ls) : α := ls.get2 idx.val


def succCons {ls: List α} (l: α) (idx: ListIndex ls) : ListIndex (l::ls) where
  val := idx.val.fs

theorem succCons_elem {ls: List α} (l: α) (idx: ListIndex ls) : (idx.succCons l).elem = idx.elem := by
  dsimp [elem, succCons]


def shuffle {ls: List α} (perm: Equiv.Perm (Fin2 ls.length)) (idx: ListIndex ls) : ListIndex (ls.shuffleOfPerm perm) where
  val := (perm.symm idx.val).cast (List.shuffleOfPerm_length.symm)

theorem shuffle_elem {ls: List α} (perm: Equiv.Perm (Fin2 ls.length)) (idx: ListIndex ls) : (idx.shuffle perm).elem = idx.elem := by
  dsimp [elem, shuffle]
  simp [List.shuffleOfPerm_get2]


def followPath {ls1 ls2: List α} (path: List.BuildPath ls1 ls2) (idx: ListIndex ls1) : ListIndex ls2 :=
  let ⟨qpath⟩ := path
  match qpath with
  | .nil => idx
  | .cons qpath (.cons x) => followPath ⟨qpath⟩ idx |> succCons x
  | .cons qpath (.shuffle perm _ lm1) => followPath ⟨qpath⟩ idx |> shuffle perm |> cast (congrArg _ lm1.symm)

theorem followPath_elem {ls1 ls2: List α} (path: List.BuildPath ls1 ls2) (idx: ListIndex ls1) : (followPath path idx).elem = idx.elem := by
  rcases path with ⟨qpath⟩
  rcases qpath with _ | ⟨qpath, step⟩
  · simp [followPath]
  · rcases step with _ | ⟨_,_,lm1⟩
    · simp [followPath, succCons_elem]
      exact followPath_elem ⟨qpath⟩ _
    · simp at lm1
      subst lm1
      unfold followPath
      simp [shuffle_elem]
      exact followPath_elem ⟨qpath⟩ _


theorem followPath_elem_eq {ls1 ls2: List α} (path1 path2: List.BuildPath ls1 ls2) (idx: ListIndex ls1)
  : (followPath path1 idx).elem = (followPath path2 idx).elem := by
  simp [followPath_elem]



structure EqBundle {ls: List α} (idx: ListIndex ls) : Type u where
  val: α
  val_eq: val = ls.get2 idx.val

section

variable {ls1 ls2: List α}

def AreElemEq (idx1: ListIndex ls1) (idx2: ListIndex ls2) : Prop := idx1.elem = idx2.elem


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


def functorOfFollowPath {ls1 ls2: List α} (path: List.BuildPath ls1 ls2) : (ListIndex ls1) ⥤ (ListIndex ls2) where
  obj := followPath path
  map elemEq := ⟨by {
    rcases elemEq with ⟨lm1⟩
    dsimp [AreElemEq] at lm1 ⊢
    simpa [followPath_elem] using lm1}⟩

structure BuildPathCat (α: Type u) where ofList :: toList: List α

instance (α: Type u) : Category (BuildPathCat α) where
  Hom x1 x2 := List.BuildPath x1.toList x2.toList
  id _ := ⟨.nil⟩
  comp bp1 bp2 := ⟨bp1.toPath.comp bp2.toPath⟩


end CatSection






/-
structure ListAndIndex (α : Type u) where
  list: List α
  index: ListIndex list

namespace ListAndIndex

structure BuildPathHom (li1 li2: ListAndIndex α) where
  buildPath: List.BuildPath li1.list li2.list



section CatSection

open CategoryTheory

instance {α : Type u} : Category (ListAndIndex α) where
  Hom := BuildPathHom
  id _ := ⟨⟨.nil⟩⟩
  comp bp1 bp2 := ⟨⟨bp1.buildPath.toPath.comp bp2.buildPath.toPath⟩⟩

end CatSection


end ListAndIndex
-/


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
