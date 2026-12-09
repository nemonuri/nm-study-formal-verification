module


public import Nemonuri.TypeVectors.Basic
public import Mathlib.CategoryTheory.Functor.Basic


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeVectors


structure TypeMap.{u, u2} {n: ℕ} (tyv: TypeVec.{u} n) where
  ToType: (TypeIndex tyv) → Type u2

universe u u2

namespace TypeMap

variable {n: ℕ} {tyv: TypeVec n}


structure Obj (tm: TypeMap tyv) (ti: TypeIndex tyv) where
  val: tm.ToType ti

namespace Obj

variable {tm: TypeMap tyv} {ti: TypeIndex tyv}

def index (_: tm.Obj ti) : TypeIndex tyv := ti

end Obj

@[ext]
structure Arrow (tm: TypeMap tyv) (ti1 ti2: TypeIndex tyv) where
  toFun: tm.Obj ti1 → tm.Obj ti2

namespace Arrow

variable {tm: TypeMap tyv}

protected def id (ti: TypeIndex tyv) : Arrow tm ti ti := ⟨id⟩

protected def comp {ti1 ti2 ti3: TypeIndex tyv} (arr1: Arrow tm ti1 ti2) (arr2: Arrow tm ti2 ti3) : Arrow tm ti1 ti3 := ⟨arr2.toFun ∘ arr1.toFun⟩

instance (ti1 ti2: TypeIndex tyv) : FunLike (tm.Arrow ti1 ti2) (tm.Obj ti1) (tm.Obj ti2) where
  coe arr := arr.toFun
  coe_injective := by rintro ⟨arr1⟩ ⟨arr2⟩; simp



end Arrow

protected def TypeIndex (_: TypeMap tyv) : Type _ := TypeIndex tyv

@[defeq]
theorem typeIndx_def (tm: TypeMap tyv) : tm.TypeIndex = TypeIndex tyv := rfl

open CategoryTheory in
instance category (tm: TypeMap tyv) : Category (tm.TypeIndex) where
  Hom := tm.Arrow
  id := Arrow.id
  comp := Arrow.comp


def cons (tm: TypeMap.{u, u2} tyv) (TDom: Type u) (TCod: Type u2) : TypeMap (tyv ::: TDom) :=
  let aux : Fin2 (n+1) → Type u2
    | Fin2.fz => TCod
    | Fin2.fs idx => tm.ToType (.ofFin2 idx)
  ⟨fun d => aux d.index⟩


def consDom (TDom: Type u) (tm: TypeMap.{u, u2} tyv) : TypeMap (tyv ::: TDom) := tm.cons TDom PUnit


namespace TypeIndex

variable {tm: TypeMap.{u, u2} tyv} {TDom: Type u}

def toConsDom (ti: tm.TypeIndex) : (tm.consDom TDom).TypeIndex := .ofFin2 (ti.index.fs)

theorem consDom_toConsDom {ti: tm.TypeIndex} : (tm.consDom TDom).ToType ti.toConsDom = tm.ToType ti := by
  dsimp [consDom, toConsDom, TypeIndex.ofFin2, cons]
  simp
  congr
  exact ti.valid.type_eq

/-
def mapToConsDom {ti1 ti2: tm.TypeIndex} (arr: tm.Arrow ti1 ti2) : (tm.consDom TDom).Arrow ti1.toConsDom ti2.toConsDom :=
  ⟨fun ⟨x⟩ =>
    let x2 : tm.ToType ti1 := cast (consDom_toConsDom) x
    ⟨cast (consDom_toConsDom.symm) (arr.toFun ⟨x2⟩).val⟩ ⟩
-/

end TypeIndex


namespace Obj

variable {tm: TypeMap.{u, u2} tyv} {TDom: Type u}

def toConsDom {ti: tm.TypeIndex} : (tm.Obj ti) → (tm.consDom TDom).Obj (ti.toConsDom)
  | ⟨obj⟩ => ⟨cast (TypeIndex.consDom_toConsDom.symm) obj⟩

def ofConsDom {ti: tm.TypeIndex} : (tm.consDom TDom).Obj (ti.toConsDom) → (tm.Obj ti)
  | ⟨obj⟩ => ⟨cast (TypeIndex.consDom_toConsDom) obj⟩

end Obj

namespace TypeIndex

variable {tm: TypeMap.{u, u2} tyv} {TDom: Type u}

def equivConsDomObj (ti: tm.TypeIndex) : (tm.consDom TDom).Obj (ti.toConsDom) ≃ (tm.Obj ti) where
  toFun := Obj.ofConsDom
  invFun := Obj.toConsDom
  left_inv := by intro _; dsimp [Obj.toConsDom, Obj.ofConsDom]; simp
  right_inv := by intro _; dsimp [Obj.toConsDom, Obj.ofConsDom]; simp

def mapToConsDom {ti1 ti2: tm.TypeIndex} (arr: tm.Arrow ti1 ti2) : (tm.consDom TDom).Arrow ti1.toConsDom ti2.toConsDom :=
  ⟨ti2.equivConsDomObj.symm ∘ arr.toFun ∘ ti1.equivConsDomObj⟩

end TypeIndex

open CategoryTheory in
def consDomFunctor (tm: TypeMap.{u, u2} tyv) (TDom: Type u) : CategoryTheory.Functor tm.TypeIndex (tm.consDom TDom).TypeIndex where
  obj := TypeIndex.toConsDom
  map := TypeIndex.mapToConsDom
  map_id := by
    intro ti
    dsimp [CategoryStruct.id, Arrow.id]
    dsimp [TypeIndex.mapToConsDom]
    simp
  map_comp := by
    rintro ti1 ti2 ti3 ⟨arr1⟩ ⟨arr2⟩
    apply Arrow.ext
    apply funext
    dsimp [TypeIndex.mapToConsDom]
    dsimp [CategoryStruct.comp, Arrow.comp]
    simp



/-
structure Abstract (n: ℕ) where
  ToTypeMap (tyv: TypeVec n) : TypeMap tyv
-/


/-
structure Arrow (tm: TypeMap tyv) (ti1 ti2: TypeIndex tyv) where
  toFun: tm.ToType ti1 → tm.ToType ti2
-/

structure F (tm: TypeMap tyv) (α: Type*) where
  typeIndex: TypeIndex tyv
  toFun: tm.Obj typeIndex → α

structure Idx (tm: TypeMap tyv) where
  typeIndex: TypeIndex tyv
  obj: tm.Obj typeIndex


end TypeMap


end Nemonuri.TypeVectors

end
