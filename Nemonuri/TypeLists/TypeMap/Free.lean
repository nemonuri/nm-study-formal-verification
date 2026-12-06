module

public import Nemonuri.TypeLists.TypeMap.Obj

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.TypeMap

universe u u2

variable {Ty: Type u} {tys: List (Type u)}

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- reference: https://api.cslib.io/docs/Cslib/Foundations/Data/PFunctor/Free.html -/
inductive FreeM.{v} (tm: TypeMap.{u, u2+1} Ty tys) : Type v → Type _ where
  | protected pure (α: Type v) (a: α) : FreeM tm α
  | liftBind (ti: TypeIndex Ty tys) (α: Type v) (cont: tm.ToType ti → FreeM tm α) : FreeM tm α


namespace FreeM

universe uv

variable {tm: TypeMap Ty tys}

instance (α: Type uv) [Inhabited α] : Inhabited (FreeM tm α) := ⟨.pure α default⟩

instance : Pure (FreeM tm) where
  pure a := .pure _ a

@[defeq, simp]
theorem pure_eq_pure {α: Type uv} : FreeM.pure α = (pure: α → FreeM tm α) := rfl

def lift (ti: TypeIndex Ty tys) : tm.FreeM (tm.ToType ti) :=
  liftBind ti (tm.ToType ti) (fun x => .pure _ x)

@[simp]
theorem lift_ne_pure (ti: TypeIndex Ty tys) (y: tm.ToType ti) : lift ti ≠ pure y := by
  dsimp [lift]
  simp

@[simp]
theorem pure_ne_lift (ti: TypeIndex Ty tys) (y: tm.ToType ti) : pure y ≠ lift ti := by
  symm
  simp

protected def bind {α β: Type*} : tm.FreeM α → (α → tm.FreeM β) → tm.FreeM β
  | .pure _ a, f => f a
  | .liftBind ti _ cont, f => .liftBind ti β (fun x => .bind (cont x) f)

instance : Bind (FreeM tm) where
  bind := FreeM.bind

@[defeq, simp]
theorem bind_eq_bind {α β: Type uv} : (FreeM.bind: tm.FreeM α → _ → tm.FreeM β) = bind := rfl


protected def map {α β: Type*} (f: α → β) : tm.FreeM α → tm.FreeM β --:= fun x => (x.bind (fun x2 => pure (f x2)))
 | .pure _ a => .pure _ (f a)
 | .liftBind ti _ cont => .liftBind ti β (fun x => FreeM.map f (cont x))


instance : Functor (FreeM tm) where
  map := FreeM.map

@[defeq, simp]
theorem map_eq_map {α β: Type uv} : (FreeM.map: (α → β) → tm.FreeM α → tm.FreeM β) = Functor.map := rfl

@[defeq]
theorem liftBind_eq (ti: TypeIndex Ty tys) (α: Type*) (cont: tm.ToType ti → tm.FreeM α)
  : liftBind ti α cont = (lift ti).bind cont := by
  dsimp [lift]
  dsimp only [Pure.pure]
  dsimp only [FreeM.bind]

open scoped Obj


abbrev liftObj {α: Type*} (x: tm α) : tm.FreeM α := FreeM.map x.snd (FreeM.lift x.fst)


instance : MonadLift ↑tm tm.FreeM where
  monadLift := liftObj


@[simp]
theorem liftObj_ne_pure {α: Type*} (x: tm α) (y: α) : liftObj x ≠ pure y := by
  dsimp [liftObj, lift, FreeM.map]
  simp


@[simp]
theorem pure_ne_liftObj {α: Type*} (x: tm α) (y: α) : pure y ≠ liftObj x := by
  symm
  simp


theorem monadLift_eq_liftObj {α: Type*} (x: tm α) : liftM x = liftObj x := rfl


protected def liftM {m: Type uv → Type*} [Monad m] (interp: (ti: TypeIndex Ty tys) → m (tm.ToType ti)) {α: Type uv} : tm.FreeM α → m α
  | .pure _ a => pure a
  | .liftBind ti _ cont => (interp ti) >>= (fun x => FreeM.liftM interp (cont x))

def interprete {m: Type uv → Type*} [Monad m] (vm: tm.ValueMap) {α: Type uv} (fm: tm.FreeM α) : m α :=
  fm.liftM (fun ti => pure (vm.toValue ti))

end FreeM

end Nemonuri.TypeLists.TypeMap

end
