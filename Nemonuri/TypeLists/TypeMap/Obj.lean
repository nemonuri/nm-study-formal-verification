module

public import Nemonuri.TypeLists.TypeMap.Basic
public import Mathlib.Data.PFunctor.Univariate.Basic

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.TypeMap


universe u u2

variable {Ty: Type u} {tys: List (Type u)}


def pfunctor (tm: TypeMap Ty tys) : PFunctor where
  A := TypeIndex Ty tys
  B := tm.ToType



/-- reference: https://api.cslib.io/docs/Mathlib/Data/PFunctor/Univariate/Basic.html -/
@[coe, implicit_reducible]
def Obj.{uv} (tm: TypeMap.{u,u2+1} Ty tys) (α: Type uv) : Type _ := (ti: TypeIndex Ty tys) × (tm.ToType ti → α)

namespace Obj

universe uv

scoped instance : CoeFun (TypeMap.{u,u2+1} Ty tys) (fun _ => (Type uv) → (Type (max (u+1) u2 uv))) where
  coe tm := tm.Obj


variable {tm: TypeMap.{u,u2+1} Ty tys} {α: Type uv}

@[implicit_reducible, match_pattern]
def mk (ti: TypeIndex Ty tys) (f: tm.ToType ti → α) : tm α := ⟨ti, f⟩

@[implicit_reducible, elab_as_elim, induction_eliminator, cases_eliminator]
def rec {motive: tm α → Sort*} (mk: (ti: TypeIndex Ty tys) → (f: tm.ToType ti → α) → motive (.mk ti f)) (t: tm α) : motive t :=
  match t with
  | Obj.mk ti f => mk ti f

@[simp, defeq]
theorem rec_mk
  {motive: tm α → Sort*}
  {mk: (ti: TypeIndex Ty tys) → (f: tm.ToType ti → α) → motive (.mk ti f)}
  (ti: TypeIndex Ty tys) (f: tm.ToType ti → α)
  : Obj.rec mk (Obj.mk ti f) = mk ti f := by
  dsimp [Obj.rec]

@[implicit_reducible]
def fst (x: tm α) : TypeIndex Ty tys := Sigma.fst x

@[implicit_reducible]
def snd (x : tm α) : tm.ToType x.fst → α := Sigma.snd x

@[defeq, simp]
theorem fst_mk (ti: TypeIndex Ty tys) (f: tm.ToType ti → α) : (mk ti f).fst = ti := rfl

@[defeq, simp]
theorem snd_mk (ti: TypeIndex Ty tys) (f: tm.ToType ti → α) : (mk ti f).snd = f := rfl

@[defeq, simp]
theorem eta (x: tm α) : mk x.fst x.snd = x := rfl

end Obj


variable {tm: TypeMap.{u,u2+1} Ty tys}

open Obj in
protected def map {α β: Type*} (f: α → β) : tm α → tm β
  | Obj.mk ti f1 => Obj.mk ti (fun x => f (f1 x))


open Obj in
instance {α: Type*} [Inhabited α] : Inhabited (tm α) := ⟨Obj.mk default default⟩


instance : Functor (tm.Obj) where
  map := tm.map

open Obj in
@[simp]
theorem id_map {α: Type*} (x: tm α) : tm.map id x = x := by
  cases x
  dsimp [TypeMap.map]

open Obj in
@[simp]
theorem map_map {α β γ: Type*} (f : α → β) (g : β → γ) (x: tm α)
  : tm.map g (tm.map f x) = tm.map (g ∘ f) x := by
  cases x
  dsimp [TypeMap.map]


instance : LawfulFunctor (tm.Obj) where
  map_const {_ _} := rfl
  id_map := id_map
  comp_map f g x := map_map f g x


variable (tm) in
def W : Type _ := WType (tm.ToType)


end Nemonuri.TypeLists.TypeMap

end
