module

public import Nemonuri.TypeLists.Generic.Schema.IsPredEq


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic.Schema


def InnerType : Mono := .ofMonoTypeFun (fun _ _ ti => ti.ToType)

theorem innerType_isPredEq : IsPredEq InnerType := by
  dsimp [isPredEq_def]
  intro Ty1 Ty2 tys args lm1
  dsimp [ToType, InnerType, Mono.ofMonoTypeFun]
  cases args using List.Vector.casesOn
  rename_i ti tis
  simp
  dsimp [TypeIndex.Vector.pred, TypeIndex.Vector.one]
  simp
  exact ti.pred_toType _

#print innerType_isPredEq

end Nemonuri.TypeLists.Generic.Schema

end
