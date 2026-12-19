module

public import Nemonuri.ListIndex.Basic
public import Mathlib.CategoryTheory.Monoidal.Category
--public import Batteries.Data.List.Basic
--public import Mathlib.CategoryTheory.Pi.Basic
--public import Mathlib.CategoryTheory.Sigma.Basic

@[expose] public section

set_option autoImplicit false

universe u

namespace Nemonuri.ListIndex

variable {α: Type u}

structure ListCat (ls: List α) : Type where ofList :: toList : List (ListIndex ls)


namespace ListCat

variable {ls: List α}

def elemList (lcat: ListCat ls) : List α := lcat.toList.map (fun idx => ls.get2 idx.val)

structure EqListBundle (ndl: ListCat ls) where
  toList: List α
  valid: toList = (ndl.elemList)

section HomSection

variable {ls2: List α}

def AreElemListEq (ndl1: ListCat ls) (ndl2: ListCat ls2) : Prop := ndl1.elemList = ndl2.elemList

structure ElemListEqHom (ndl1: ListCat ls) (ndl2: ListCat ls2) : Type where ofProof :: toProof : ndl1.AreElemListEq ndl2

namespace ElemListEqHom

variable {ndl1: ListCat ls} {ndl2: ListCat ls2}

instance : Subsingleton (ElemListEqHom ndl1 ndl2) := ⟨by rintro ⟨_⟩ ⟨_⟩; rfl⟩


def toFun (hom: ElemListEqHom ndl1 ndl2) (x: EqListBundle ndl1) : EqListBundle ndl2 where
  toList := x.toList
  valid := x.valid.trans hom.toProof

theorem toFun_injective : Function.Injective (toFun: ElemListEqHom ndl1 ndl2 → _) := by
  intro _ _ _
  subsingleton

instance : FunLike (ElemListEqHom ndl1 ndl2) (EqListBundle ndl1) (EqListBundle ndl2) where
  coe hom := hom.toFun
  coe_injective := toFun_injective

variable (ndl1) in
protected def id : ElemListEqHom ndl1 ndl1 := ⟨rfl⟩

protected def comp {ls3: List α} {ndl3: ListCat ls3} : ElemListEqHom ndl1 ndl2 → ElemListEqHom ndl2 ndl3 → ElemListEqHom ndl1 ndl3
  | ⟨lm1⟩, ⟨lm2⟩ => ⟨Eq.trans lm1 lm2⟩


end ElemListEqHom

end HomSection



section CatSection

open CategoryTheory

instance : Category (ListCat ls) where
  Hom := ElemListEqHom
  id := ElemListEqHom.id
  comp := ElemListEqHom.comp


instance : ConcreteCategory (ListCat ls) ElemListEqHom where
  hom := id
  ofHom := id

end CatSection


def append (lcat1 lcat2: ListCat ls) : ListCat ls := ⟨lcat1.toList ++ lcat2.toList⟩

theorem append_assoc (lcat1 lcat2 lcat3: ListCat ls) : (lcat1.append lcat2).append lcat3 = lcat1.append (lcat2.append lcat3) := by
  dsimp [append]
  simp only [List.append_assoc]

def empty : ListCat ls := ⟨[]⟩

namespace ElemListEqHom

def appendLeft (lcatL: ListCat ls) (lcatR1 lcatR2: ListCat ls) (hom: ElemListEqHom lcatR1 lcatR2) : ElemListEqHom (lcatL.append lcatR1) (lcatL.append lcatR2) :=
  ⟨by {
    rcases hom with ⟨lm1⟩
    dsimp [AreElemListEq] at ⊢ lm1
    rcases lcatL with ⟨lcatL⟩
    rcases lcatR1 with ⟨lcatR1⟩
    rcases lcatR2 with ⟨lcatR2⟩
    dsimp [elemList] at ⊢ lm1
    dsimp [append]
    simpa using lm1}⟩

def appendRight (lcatL1 lcatL2: ListCat ls) (hom: ElemListEqHom lcatL1 lcatL2) (lcatR: ListCat ls) : ElemListEqHom (lcatL1.append lcatR) (lcatL2.append lcatR) :=
  ⟨by {
    rcases hom with ⟨lm1⟩
    dsimp [AreElemListEq] at ⊢ lm1
    rcases lcatL1 with ⟨lcatL1⟩
    rcases lcatL2 with ⟨lcatL2⟩
    rcases lcatR with ⟨lcatR⟩
    dsimp [elemList] at ⊢ lm1
    dsimp [append]
    simpa using lm1}⟩


end ElemListEqHom


section CatSection

open CategoryTheory


def assocIso (lcat1 lcat2 lcat3: ListCat ls) : ((lcat1.append lcat2).append lcat3) ≅ (lcat1.append (lcat2.append lcat3)) where
  hom := ⟨by {rw [append_assoc]; rfl}⟩
  inv := ⟨by {rw [append_assoc]; rfl}⟩


instance : MonoidalCategory (ListCat ls) where
  tensorObj := append
  whiskerLeft := ElemListEqHom.appendLeft
  whiskerRight := ElemListEqHom.appendRight _ _
  tensorUnit := empty
  associator := assocIso
  leftUnitor lcat := {
    hom := ⟨by {dsimp [AreElemListEq, empty, append]}⟩
    inv := ⟨by {dsimp [AreElemListEq, empty, append]}⟩ }
  rightUnitor lcat := {
    hom := ⟨by {dsimp [AreElemListEq, empty, append]; simp}⟩
    inv := ⟨by {dsimp [AreElemListEq, empty, append]; simp}⟩}


end CatSection


end ListCat


structure NodupListCat (ls: List α) : Type extends toListCat: ListCat ls where
  valid: toList.Nodup

namespace NodupListCat

section CatSection

open CategoryTheory

instance (ls: List α) : Category (NodupListCat ls) := inferInstanceAs (Category (InducedCategory (ListCat ls) (fun (x: NodupListCat ls) => x.toListCat)))

end CatSection

end NodupListCat
/-
def mapListToElemList {ls: List α} (idxs: List (ListIndex ls)) : List α := idxs.map (fun idx => ls.get2 idx.val)

/-
structure IsNodupVec {ls: List α} (idxs: List (ListIndex ls)) (n: ℕ) : Prop where
  length_eq : idxs.length = n
  nodup: idxs.Nodup
-/

structure NodupList (ls: List α) : Type where
  toList: List (ListIndex ls)
  valid: toList.Nodup

namespace NodupList

variable {ls: List α}

def deref (ndl: NodupList ls) (ref: ListIndex ndl.toList) : ListIndex ls := ndl.toList.get2 ref.val

section CatSection

open CategoryTheory

/-
instance : Category (NodupList ls) :=
  let RefListCat (ls : List α) : Type := (refs: List (ListIndex ls)) × ( ListIndex refs → ListIndex ls )
  inferInstanceAs (Category (InducedCategory (RefListCat ls) (fun (ndl: NodupList ls) => ⟨ndl.toList, ndl.deref⟩)))
-/

end CatSection

def elemList (ndl: NodupList ls) : List α := mapListToElemList ndl.toList

structure EqListBundle (ndl: NodupList ls) where
  toList: List α
  valid: toList = (ndl.elemList)


section HomSection

variable {ls2: List α}

def AreElemListEq (ndl1: NodupList ls) (ndl2: NodupList ls2) : Prop := ndl1.elemList = ndl2.elemList


/-
protected theorem ext_elemList {ndl1 ndl2: NodupList ls} (req: ndl1.AreElemListEq ndl2) : ndl1 = ndl2 := by
  rcases ndl1 with ⟨ndl1, lm1⟩
  rcases ndl2 with ⟨ndl2, lm2⟩
  dsimp [AreElemListEq, elemList, mapListToElemList] at req
  simp
  revert req
  refine (Function.Injective.eq_iff ?_).mp
  simp
  intro idx1 idx2
  simp
-/

structure ElemListEqHom (ndl1: NodupList ls) (ndl2: NodupList ls2) : Type where ofProof :: toProof : ndl1.AreElemListEq ndl2

namespace ElemListEqHom

variable {ndl1: NodupList ls} {ndl2: NodupList ls2}

instance : Subsingleton (ElemListEqHom ndl1 ndl2) := ⟨by rintro ⟨_⟩ ⟨_⟩; rfl⟩


def toFun (hom: ElemListEqHom ndl1 ndl2) (x: EqListBundle ndl1) : EqListBundle ndl2 where
  toList := x.toList
  valid := x.valid.trans hom.toProof

theorem toFun_injective : Function.Injective (toFun: ElemListEqHom ndl1 ndl2 → _) := by
  intro _ _ _
  subsingleton

instance : FunLike (ElemListEqHom ndl1 ndl2) (EqListBundle ndl1) (EqListBundle ndl2) where
  coe hom := hom.toFun
  coe_injective := toFun_injective

variable (ndl1) in
protected def id : ElemListEqHom ndl1 ndl1 := ⟨rfl⟩

protected def comp {ls3: List α} {ndl3: NodupList ls3} : ElemListEqHom ndl1 ndl2 → ElemListEqHom ndl2 ndl3 → ElemListEqHom ndl1 ndl3
  | ⟨lm1⟩, ⟨lm2⟩ => ⟨Eq.trans lm1 lm2⟩


end ElemListEqHom

end HomSection



section CatSection

open CategoryTheory

instance : Category (NodupList ls) where
  Hom := ElemListEqHom
  id := ElemListEqHom.id
  comp := ElemListEqHom.comp


instance : ConcreteCategory (NodupList ls) ElemListEqHom where
  hom := id
  ofHom := id


/-

instance : ConcreteCategory (NodupList ls) ElemListEqHom where
  hom hom1 := { toProof := by {
    dsimp [AreElemListEq]
    cbv at hom1
    rcases hom1 with ⟨hom1⟩
    cbv at hom1
    rename_i ndl1 ndl2
    rcases ndl1 with ⟨ndl1, lm1⟩
    rcases ndl2 with ⟨ndl2, lm2⟩
    dsimp at hom1 ⊢
    rcases hom1 with ⟨hom1⟩
    rfl }}
  ofHom hom2 := by
    cbv
    refine .mk ?_
    cbv
    rcases hom2 with ⟨lm1⟩
    dsimp [AreElemListEq] at lm1

-/


end CatSection


protected def union (ndl1 ndl2: NodupList ls) : NodupList ls where
  toList := if (ndl1.toList ∩ ndl2.toList) = [] then ndl1.toList else (ndl1.toList ∪ ndl2.toList)
  valid := by
    rcases ndl1 with ⟨ndl1, lm1⟩
    rcases ndl2 with ⟨ndl2, lm2⟩
    dsimp [List.union]
    split_ifs with lm3
    · assumption
    · clear lm3
      induction ndl1 with
      | nil => dsimp [List.union_def]; assumption
      | cons idx1 ndl1 lm3 =>
        simp at ⊢ lm1
        rcases lm1 with ⟨lm1, lm4⟩
        specialize lm3 lm4
        exact lm3.insert



/-
theorem union_toList_left (ndl1 ndl2: NodupList ls) : (ndl1.union ndl2).toList = (ndl1.toList ++ (ndl2.toList.removeAll ndl1.toList)) := by
  dsimp [NodupList.union]
  rcases ndl1 with ⟨idxs1, lm1⟩
  rcases ndl2 with ⟨idxs2, lm2⟩
  simp
  induction idxs1 with
  | nil => simp
  | cons idx1 idxs1 lm3 =>
    simp at lm1
    rcases lm1 with ⟨lm1, lm4⟩
    specialize lm3 lm4
    simp
    rw [List.insert_eq]
    simp [lm1]
    split_ifs with lm5
    · simp [List.removeAll_cons]
      dsimp [BEq.beq]
      have := List.filter
-/
/-
  rcases idxs1 with _ | ⟨idx1, idxs1⟩
  · simp [List.union]
  · simp [List.union]
    dsimp [← List.union_def]
-/
/-
  generalize lm1: ndl1.toList = idxs1
  generalize lm2: ndl2.toList = idxs2
  rcases idxs1 with _ | ⟨idx1, idxs1⟩
  · simp [List.union]
  · simp [List.union]
-/

namespace ElemListEqHom

/-
def whiskerLeftUnion (ndlL: NodupList ls) {ndlR1 ndlR2: NodupList ls} (hom: ElemListEqHom ndlR1 ndlR2) : ElemListEqHom (ndlL.union ndlR1) (ndlL.union ndlR2) :=
  ⟨by
    rcases hom with ⟨lm1⟩
    dsimp [AreElemListEq] at lm1 ⊢
    dsimp [NodupList.union, elemList]
    dsimp [elemList] at lm1
    rcases ndlL with ⟨ndlL, lm2⟩
    rcases ndlR1 with ⟨ndlR1, lm3⟩
    rcases ndlR2 with ⟨ndlR2, lm4⟩
    dsimp at lm1 ⊢
    split_ifs with lm5 lm6
    · rfl
    ·
  ⟩
-/


end ElemListEqHom


section CatSection

open CategoryTheory


end CatSection



end NodupList
-/

end Nemonuri.ListIndex

end
