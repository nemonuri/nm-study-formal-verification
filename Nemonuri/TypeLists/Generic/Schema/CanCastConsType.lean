module

public import Nemonuri.TypeLists.Generic.Schema.Basic
public import Nemonuri.TypeLists.TypeIndex.Vector.AllNeZero

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic.Schema

universe u


def CanCastConsType {arity: ℕ} (gs: Schema arity) : Prop :=
  ∀⦃Ty: Type u⦄ ⦃tys: List (Type u)⦄ (args: TypeIndex.Vector Ty tys arity) (Ty0: Type u), gs.ToType (args.consType Ty0) = gs.ToType args

@[defeq]
theorem canCastConsType_def {arity: ℕ} {gs: Schema arity}
  : CanCastConsType gs = (∀(Ty: Type u) (tys: List (Type u)) (args: TypeIndex.Vector Ty tys arity) (Ty0: Type u), gs.ToType (args.consType Ty0) = gs.ToType args) :=
  rfl

namespace CanCastConsType

variable {arity: ℕ} {gs: Schema arity}

def castToConsType (h: CanCastConsType gs) {Ty: Type u} {tys: List (Type u)} (args: TypeIndex.Vector Ty tys arity) (x: gs.ToType args) (Ty0: Type u) : gs.ToType (args.consType Ty0) :=
  x |> cast (h args Ty0 |>.symm)

def castConsType (h: CanCastConsType gs) {Ty1 Ty2: Type u} {tys: List (Type u)} (args: TypeIndex.Vector Ty2 tys arity) (x: gs.ToType (args.consType Ty1)) : gs.ToType args :=
  x |> cast (h args Ty1)


theorem tailType_eq (h: CanCastConsType gs) {Ty1 Ty2: Type u} {tys: List (Type u)} {args: TypeIndex.Vector Ty1 (Ty2::tys) arity} (req: args.AllNeZero)
  : gs.ToType (req.tailType) = gs.ToType args := by
  dsimp [canCastConsType_def] at h
  specialize h Ty2 tys req.tailType Ty1
  refine Eq.trans h.symm ?_
  congr
  exact req.tailType_vector_consType


def castToTailType (h: CanCastConsType gs) {Ty1 Ty2: Type u} {tys: List (Type u)} {args: TypeIndex.Vector Ty1 (Ty2::tys) arity}
  (req: args.AllNeZero) (x: gs.ToType args) : gs.ToType (req.tailType) :=
  x |> cast (h.tailType_eq req |>.symm)

def castTaliType (h: CanCastConsType gs) {Ty1 Ty2: Type u} {tys: List (Type u)} {args: TypeIndex.Vector Ty1 (Ty2::tys) arity}
  (req: args.AllNeZero) (x: gs.ToType (req.tailType)) : gs.ToType args :=
  x |> cast (h.tailType_eq req)


theorem mono_consType_eq {mono: Mono} (h: CanCastConsType mono) {Ty1 Ty2: Type u} {tys: List (Type u)} (ti: TypeIndex Ty2 tys)
  : mono.ToType₁ (ti.consType Ty1) = mono.ToType₁ ti := by
  dsimp [Mono.ToType₁]
  have lm1 := h (.one ti) Ty1
  dsimp [ToType] at lm1
  dsimp [Mono.ToMonoTypeFun]
  refine Eq.trans ?_ lm1
  dsimp [TypeIndex.Vector.one]

theorem mono_tailType_eq {mono: Mono} (h: CanCastConsType mono) {Ty1 Ty2: Type u} {tys: List (Type u)} (ti: TypeIndex Ty1 (Ty2::tys)) (req: ti.index ≠ 0)
  : mono.ToType₁ (ti.tailType req) = mono.ToType₁ ti := by
  cases ti using TypeIndex.recConsTailTypeOn
  · dsimp [TypeIndex.zero] at req
    exact False.elim (req rfl)
  · simp [TypeIndex.consType_tailType]
    symm
    exact h.mono_consType_eq _



end CanCastConsType


structure Castable (arity: ℕ) extends toSchema: Schema arity where
  valid: CanCastConsType toSchema

namespace Castable

universe u2

theorem zero_dep_last (gsc: Castable 0) (Ty1 Ty2: Type u) (tys: List (Type u)) : gsc.ToTypeFun Ty2 (tys ++ [Ty1]) (.nil) = gsc.ToTypeFun Ty1 [] (.nil) := by
  have lm1 := gsc.valid
  dsimp [canCastConsType_def, Schema.ToType] at lm1
  rcases tys with _ | ⟨Ty3, tys⟩
  · simp
    specialize lm1 Ty1 [] .nil Ty2
    simpa using lm1
  · have lm2 := zero_dep_last gsc Ty1 Ty3 tys
    refine Eq.trans ?_ lm2
    specialize lm1 Ty3 (tys ++ [Ty1]) .nil Ty2
    simpa using lm1

--#print zero_nil_last._f

/-
theorem zero_dep_head (gsc: Castable 0) (Ty: Type u) (tys1 tys2: List (Type u)) : gsc.ToTypeFun Ty tys1 (.nil) = gsc.ToTypeFun Ty tys2 (.nil) := by
  have lm1 := gsc.valid
  dsimp [canCastConsType_def, Schema.ToType] at lm1
-/
/-
  have lm1 := gsc.valid
  dsimp [canCastConsType_def, Schema.ToType] at lm1
  rcases tys1 with _ | ⟨Ty1_1, tys1⟩
  <;> rcases tys2 with _ | ⟨Ty2_1, tys2⟩
  · have lm2 Ty1 Ty2 := lm1 Ty1 [] .nil Ty2
-/


--def constM (Ty: Type u) (m: Type u → Sort u2) : Castable 0



end Castable

/-
def IsPredEq {arity: ℕ} (gs: Schema (arity+1)) : Prop :=
  ∀⦃Ty1 Ty2: Type u⦄ ⦃tys: List (Type u)⦄ ⦃args: TypeIndex.Vector Ty1 (Ty2::tys) (arity+1)⦄,
  (req: args.minIndex ≠ 0) → (gs.ToType (args.pred req) = gs.ToType args)

@[defeq]
theorem isPredEq_def {arity: ℕ} {gs: Schema (arity+1)}
  : IsPredEq gs = (∀(Ty1 Ty2: Type u) (tys: List (Type u)) (args: TypeIndex.Vector Ty1 (Ty2::tys) (arity+1)) (req: args.minIndex ≠ 0), (gs.ToType (args.pred req) = gs.ToType args)) :=
  rfl


namespace IsPredEq

open TypeIndex.Vector in
theorem mono_pred_eq {mono: Schema.Mono} (h: IsPredEq mono) {Ty1 Ty2: Type u} {tys: List (Type u)}
  (ti: TypeIndex Ty1 (Ty2::tys)) (req: ti.index ≠ 0) : (mono.ToType₁ (ti.tailType req)) = (mono.ToType₁ ti) := by
  dsimp [isPredEq_def] at h
  specialize h Ty1 Ty2 tys (.one ti) ?h1
  case h1 =>
    intro lm1
    revert req
    simp
    dsimp [minIndex, one] at lm1
    simpa using lm1
  dsimp [Mono.ToType₁, Mono.ToMonoTypeFun]
  dsimp [ToType] at h
  refine Eq.trans h ?_
  rfl
-/



end Nemonuri.TypeLists.Generic.Schema

end
