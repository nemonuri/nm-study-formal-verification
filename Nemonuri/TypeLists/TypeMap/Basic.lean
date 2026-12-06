module

public import Nemonuri.TypeLists.TypeIndex.Basic


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists

universe u u2

structure TypeMap (Ty: Type u) (tys: List (Type u)) where
  ToType : TypeIndex Ty tys → Sort u2



namespace TypeMap

variable {Ty: Type u} {tys: List (Type u)}

@[ext]
protected theorem ext {tm1 tm2: TypeMap Ty tys} (req: ∀ti, tm1.ToType ti = tm2.ToType ti) : tm1 = tm2 := by
  rcases tm1 with ⟨f1⟩
  rcases tm2 with ⟨f2⟩
  simp at ⊢ req
  apply funext
  exact req

def const (tm: TypeMap Ty tys) (α: Sort u2) (ti: TypeIndex Ty tys) (x: α) : (tm.ToType ti) → α := fun _ => x

abbrev monomial (Ty: Type u) (tys: List (Type u)) (α: Sort u2) : TypeMap Ty tys := ⟨fun _ => α⟩

@[defeq]
theorem monomial_toType (α: Sort u2) (ti: TypeIndex Ty tys) : (monomial Ty tys α).ToType ti = α := rfl


instance : Zero (TypeMap Ty tys) := ⟨monomial Ty tys PEmpty⟩



structure ValueMap {Ty: Type u} {tys: List (Type u)} (tm: TypeMap Ty tys) where
  toValue (ti: TypeIndex Ty tys) : tm.ToType ti

structure ValueRow {Ty: Type u} {tys: List (Type u)} (tm: TypeMap Ty tys) where
  index: TypeIndex Ty tys
  value: tm.ToType index

namespace ValueMap

variable {Ty: Type u} {tys: List (Type u)} {tm: TypeMap Ty tys}

def getRow (vm: ValueMap tm) (ti: TypeIndex Ty tys) : ValueRow tm := ⟨ti, vm.toValue ti⟩

end ValueMap


structure FunMap {Ty: Type u} {tys: List (Type u)} (tm1 tm2: TypeMap Ty tys) where
  toFun (ti1 ti2: TypeIndex Ty tys) : tm1.ToType ti1 → tm2.ToType ti2


namespace FunMap

variable {Ty: Type u} {tys: List (Type u)} {tm1 tm2: TypeMap Ty tys}

def rowToMap (fm: FunMap tm1 tm2) : tm1.ValueRow → tm2.ValueMap
  | ⟨ti1, val1⟩ => ⟨fun ti2 => fm.toFun ti1 ti2 val1⟩

end FunMap

structure HomMap.{u3} (Ty: Type u) (tys: List (Type u)) (tm: TypeMap.{u, u2} Ty tys) where
  toTypeMap : (TypeIndex Ty tys) → (TypeMap.{u, u3} Ty tys)
  toHom (ti1 ti2: TypeIndex Ty tys) (c: (toTypeMap ti1).ToType ti2) : tm.ToType ti1 → tm.ToType ti2



structure CatStruct {Ty: Type u} {tys: List (Type u)} (tm: TypeMap Ty tys) extends toHomMap: HomMap Ty tys tm where
  id (ti: TypeIndex Ty tys) : (toTypeMap ti).ToType ti
  comp (ti1 ti2 ti3: TypeIndex Ty tys) : (toTypeMap ti1).ToType ti2 → (toTypeMap ti2).ToType ti3 → (toTypeMap ti1).ToType ti3

namespace CatStruct

variable {Ty: Type u} {tys: List (Type u)} {tm: TypeMap Ty tys}

abbrev Hom (s: CatStruct tm) (ti1 ti2: TypeIndex Ty tys) : Sort _ := (s.toTypeMap ti1).ToType ti2

end CatStruct

structure IsCat {Ty: Type u} {tys: List (Type u)} {tm: TypeMap Ty tys} (s: CatStruct tm) : Prop where
  id_comp (ti1 ti2: TypeIndex Ty tys) (f: s.Hom ti1 ti2) : s.comp ti1 ti1 ti2 (s.id ti1) f = f
  comp_id (ti1 ti2: TypeIndex Ty tys) (f: s.Hom ti1 ti2) : s.comp ti1 ti2 ti2 f (s.id ti2) = f
  assoc (ti1 ti2 ti3 ti4: TypeIndex Ty tys) (f: s.Hom ti1 ti2) (g: s.Hom ti2 ti3) (h: s.Hom ti3 ti4) :
    s.comp _ _ _ (s.comp _ _ _ f g) h = s.comp _ _ _ f (s.comp _ _ _ g h)


structure Cat {Ty: Type u} {tys: List (Type u)} (tm: TypeMap Ty tys) extends toStruct: CatStruct tm where
  valid: IsCat toStruct


class HasConcreteCat.{u3} {Ty: Type u} {tys: List (Type u)} (tm: TypeMap.{u, u2} Ty tys) where
  cat: tm.Cat.{u, u2, u3}
  toHom_injective (ti1 ti2: TypeIndex Ty tys) : Function.Injective (cat.toHom ti1 ti2)


namespace Cat



end Cat


end TypeMap


end Nemonuri.TypeLists

end
