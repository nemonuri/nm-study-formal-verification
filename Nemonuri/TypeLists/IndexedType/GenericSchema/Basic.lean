module


public import Nemonuri.TypeLists.IndexedType.Basic


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.IndexedType

universe u u2


structure GenericSchema (arity: Nat) where
  ofTypeFun :: ToTypeFun (Ty: Type u) (tys: List (Type u)) (args: Vector (IndexedType Ty tys) arity) : Sort u2

namespace GenericSchema



variable {arity: Nat}

abbrev ToType (vs: GenericSchema.{u, u2} arity) ⦃Ty: Type u⦄ ⦃tys: List (Type u)⦄ (args: Vector (IndexedType Ty tys) arity) : Sort u2 :=
  vs.ToTypeFun Ty tys args

abbrev Mono : Type _ := GenericSchema.{u, u2} 1

theorem mono_def : Mono.{u, u2} = (GenericSchema.{u, u2} 1) := rfl

namespace Mono

def ofMonoTypeFun (f: (Ty: Type u) → (tys: List (Type u)) → IndexedType Ty tys → Sort u2) : Mono :=
  GenericSchema.ofTypeFun (fun Ty tys args => f Ty tys (args.get 0))

def ToMonoTypeFun (mono: Mono) (Ty: Type u) (tys: List (Type u)) (it: IndexedType Ty tys) : Sort u2 :=
  GenericSchema.ToTypeFun mono Ty tys (#v[it])

abbrev ToType₁ (mono: Mono) ⦃Ty: Type u⦄ ⦃tys: List (Type u)⦄ (it: IndexedType Ty tys) : Sort u2 := mono.ToMonoTypeFun Ty tys it

end Mono


abbrev Bi : Type _ := GenericSchema.{u, u2} 2

theorem bi_def : Bi.{u, u2} = (GenericSchema.{u, u2} 2) := rfl


namespace Bi

def ofBiTypeFun (f: (Ty: Type u) → (tys: List (Type u)) → (it1 it2: IndexedType Ty tys) → Sort u2) : Bi :=
  GenericSchema.ofTypeFun (fun Ty tys args => f Ty tys (args.get 0) (args.get 1))

def ToBiTypeFun (bi: Bi) (Ty: Type u) (tys: List (Type u)) (it1 it2: IndexedType Ty tys) : Sort u2 :=
  GenericSchema.ToTypeFun bi Ty tys (#v[it1, it2])

abbrev ToType₂ (bi: Bi) ⦃Ty: Type u⦄ ⦃tys: List (Type u)⦄ (it1 it2: IndexedType Ty tys) : Sort u2 := bi.ToBiTypeFun Ty tys it1 it2

end Bi



namespace Mono

def toHom (mono: Mono) : Bi := .ofBiTypeFun (fun _ _ it1 it2 => mono.ToType₁ it1 → mono.ToType₁ it2)

/-
structure HomLike (vs1: VectorSchema 1) (vs2: VectorSchema 2) where
  toHom (Ty: Type u) (tys: List (Type u)) (arg2 : Vector (TypeInfo Ty tys) 2) : (vs2.TypeOfArgs arg2) → (vs1.hom.TypeOfArgs arg2)
  toHom_injective (Ty: Type u) (tys: List (Type u)) (arg2 : Vector (TypeInfo Ty tys) 2) : Function.Injective (toHom Ty tys arg2)
-/

@[defeq]
theorem toHom_ToType₂ {Ty: Type u} {tys: List (Type u)} {it1 it2: IndexedType Ty tys} {mono: Mono}
  : (mono.toHom.ToType₂ it1 it2) = (mono.ToType₁ it1 → mono.ToType₁ it2) :=
  rfl


end Mono

class HomLike (mono: outParam Mono) (bi: Bi) where
  toHom (Ty: Type u) (tys: List (Type u)) (it1 it2: IndexedType Ty tys) : bi.ToType₂ it1 it2 → mono.toHom.ToType₂ it1 it2
  toHom_injective (Ty: Type u) (tys: List (Type u)) (it1 it2: IndexedType Ty tys) : Function.Injective (toHom Ty tys it1 it2)

namespace HomLike

variable {mono: Mono} {bi: Bi} [HomLike mono bi]
         {Ty: Type u} {tys: List (Type u)} {it1 it2: IndexedType Ty tys}



def coeToHom (homC: bi.ToType₂ it1 it2) : (mono.ToType₁ it1) → (mono.ToType₁ it2) := HomLike.toHom _ _ _ _ homC

theorem coeToHom_injective : Function.Injective (coeToHom: bi.ToType₂ it1 it2 → _) := by
  intro bi1 bi2
  dsimp [coeToHom]
  let inst : HomLike mono bi := inferInstance
  have lm1 := inst.toHom_injective _ _ it1 it2
  dsimp [Function.Injective] at lm1
  specialize @lm1 bi1 bi2
  exact lm1


end HomLike


abbrev ToType₀ (gs: GenericSchema.{u, u2} 0) (Ty: Type u) (tys: List (Type u)) : Sort u2 := gs.ToTypeFun Ty tys (#v[])



def constSort (α: Sort u2) : GenericSchema 0 where
  ToTypeFun _ _ _ := α


--def TypeOfList {arity: Nat} (gs: GenericSchema arity) ⦃Ty: Type u⦄ ⦃tys: List (Type u)⦄ (its: List (IndexedType Ty tys)) : Sort u2 :=


/-
def zeroOfSort (α: Sort u2) : GenericSchema 0 where
  ToTypeFun _ _ _ := α

theorem zero_eq_zeroOfSort_exists (gsZero: GenericSchema 0) : ∃(α: Sort u2), zeroOfSort α = gsZero := by
  rcases gsZero with ⟨f⟩
  dsimp [zeroOfSort]
  simp
  let α := f default [] (Vector.mk ⟨[]⟩ (by simp only [List.size_toArray, List.length_nil]))
  exists α
  subst α
  simp [funext_iff]
  intro Ty tys vs
-/

end GenericSchema

--structure VectorSchema (arity: Nat) where ofType :: ToType (Ty: Type u) (tys: List (Type u)) (args: Vector (TypeInfo Ty tys) arity) : Sort u2


end Nemonuri.TypeLists.IndexedType

end
