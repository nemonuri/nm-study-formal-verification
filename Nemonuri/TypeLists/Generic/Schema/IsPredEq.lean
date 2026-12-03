module

public import Nemonuri.TypeLists.Generic.Schema.Basic


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic.Schema

universe u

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
  (ti: TypeIndex Ty1 (Ty2::tys)) (req: ti.index ≠ 0) : (mono.ToType₁ (ti.pred req)) = (mono.ToType₁ ti) := by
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






end IsPredEq



end Nemonuri.TypeLists.Generic.Schema

end
