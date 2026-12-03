module


public import Nemonuri.TypeLists.TypeIndex.Basic
public import Mathlib.Data.Vector.Basic


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists

universe u u2

namespace Generic

structure Schema (arity: Nat) where
  ofTypeFun :: ToTypeFun (Ty: Type u) (tys: List (Type u)) (args: List.Vector (TypeIndex Ty tys) arity) : Sort u2

namespace Schema



variable {arity: Nat}

abbrev ToType (vs: Generic.Schema.{u, u2} arity) ⦃Ty: Type u⦄ ⦃tys: List (Type u)⦄ (args: List.Vector (TypeIndex Ty tys) arity) : Sort u2 :=
  vs.ToTypeFun Ty tys args

abbrev Mono : Type _ := Generic.Schema.{u, u2} 1

theorem mono_def : Mono.{u, u2} = (Generic.Schema.{u, u2} 1) := rfl

namespace Mono

def ofMonoTypeFun (f: (Ty: Type u) → (tys: List (Type u)) → TypeIndex Ty tys → Sort u2) : Mono :=
  Generic.Schema.ofTypeFun (fun Ty tys args => f Ty tys (args.get 0))

def ToMonoTypeFun (mono: Mono) (Ty: Type u) (tys: List (Type u)) (it: TypeIndex Ty tys) : Sort u2 :=
  Generic.Schema.ToTypeFun mono Ty tys (it::ᵥ(.nil))

abbrev ToType₁ (mono: Mono) ⦃Ty: Type u⦄ ⦃tys: List (Type u)⦄ (it: TypeIndex Ty tys) : Sort u2 := mono.ToMonoTypeFun Ty tys it

protected def default : Mono := .ofMonoTypeFun (fun _ _ ti => ti.ToType)

instance : Inhabited Mono := ⟨Mono.default⟩

def mapTypeFun.{u3} (mono: Mono) (m: Sort u2 → Sort u3) : Mono := .ofMonoTypeFun (fun _ _ it => m (mono.ToType₁ it))


end Mono


abbrev Bi : Type _ := Generic.Schema.{u, u2} 2

theorem bi_def : Bi.{u, u2} = (Generic.Schema.{u, u2} 2) := rfl


namespace Bi

def ofBiTypeFun (f: (Ty: Type u) → (tys: List (Type u)) → (it1 it2: TypeIndex Ty tys) → Sort u2) : Bi :=
  Generic.Schema.ofTypeFun (fun Ty tys args => f Ty tys (args.get 0) (args.get 1))

def ToBiTypeFun (bi: Bi) (Ty: Type u) (tys: List (Type u)) (it1 it2: TypeIndex Ty tys) : Sort u2 :=
  Generic.Schema.ToTypeFun bi Ty tys (it1::ᵥit2::ᵥ(.nil))

abbrev ToType₂ (bi: Bi) ⦃Ty: Type u⦄ ⦃tys: List (Type u)⦄ (it1 it2: TypeIndex Ty tys) : Sort u2 := bi.ToBiTypeFun Ty tys it1 it2

end Bi



namespace Mono

def toHom (mono: Mono) : Bi := .ofBiTypeFun (fun _ _ it1 it2 => mono.ToType₁ it1 → mono.ToType₁ it2)

/-
structure HomLike (vs1: List.VectorSchema 1) (vs2: List.VectorSchema 2) where
  toHom (Ty: Type u) (tys: List (Type u)) (arg2 : List.Vector (TypeInfo Ty tys) 2) : (vs2.TypeOfArgs arg2) → (vs1.hom.TypeOfArgs arg2)
  toHom_injective (Ty: Type u) (tys: List (Type u)) (arg2 : List.Vector (TypeInfo Ty tys) 2) : Function.Injective (toHom Ty tys arg2)
-/

@[defeq]
theorem toHom_ToType₂ {Ty: Type u} {tys: List (Type u)} {it1 it2: TypeIndex Ty tys} {mono: Mono}
  : (mono.toHom.ToType₂ it1 it2) = (mono.ToType₁ it1 → mono.ToType₁ it2) :=
  rfl


end Mono

class HomLike (mono: outParam Mono) (bi: Bi) where
  toHom (Ty: Type u) (tys: List (Type u)) (it1 it2: TypeIndex Ty tys) : bi.ToType₂ it1 it2 → mono.toHom.ToType₂ it1 it2
  toHom_injective (Ty: Type u) (tys: List (Type u)) (it1 it2: TypeIndex Ty tys) : Function.Injective (toHom Ty tys it1 it2)

namespace HomLike

variable {mono: Mono} {bi: Bi} [HomLike mono bi]
         {Ty: Type u} {tys: List (Type u)} {it1 it2: TypeIndex Ty tys}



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


abbrev ToType₀ (gs: Generic.Schema.{u, u2} 0) (Ty: Type u) (tys: List (Type u)) : Sort u2 := gs.ToTypeFun Ty tys (.nil)



def constSort (α: Sort u2) : Generic.Schema 0 where
  ToTypeFun _ _ _ := α


--def TypeOfList {arity: Nat} (gs: Generic.Schema arity) ⦃Ty: Type u⦄ ⦃tys: List (Type u)⦄ (its: List (TypeIndex Ty tys)) : Sort u2 :=


/-
def zeroOfSort (α: Sort u2) : Generic.Schema 0 where
  ToTypeFun _ _ _ := α

theorem zero_eq_zeroOfSort_exists (gsZero: Generic.Schema 0) : ∃(α: Sort u2), zeroOfSort α = gsZero := by
  rcases gsZero with ⟨f⟩
  dsimp [zeroOfSort]
  simp
  let α := f default [] (List.Vector.mk ⟨[]⟩ (by simp only [List.size_toArray, List.length_nil]))
  exists α
  subst α
  simp [funext_iff]
  intro Ty tys vs
-/

def NonemptyPi {arity: Nat} (gs: Generic.Schema arity) (Ty: Type u) (tys: List (Type u)) : Prop := ∀(args), Nonempty (gs.ToTypeFun Ty tys args)



end Schema

end Generic

--structure List.VectorSchema (arity: Nat) where ofType :: ToType (Ty: Type u) (tys: List (Type u)) (args: List.Vector (TypeInfo Ty tys) arity) : Sort u2


end Nemonuri.TypeLists

end
