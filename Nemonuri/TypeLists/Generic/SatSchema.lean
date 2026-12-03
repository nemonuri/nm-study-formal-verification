module


public import Nemonuri.TypeLists.Generic.Cons
public import Nemonuri.TypeLists.Generic.Schema.IsPredEq

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic

universe u u2

variable {Ty: Type u} {tys: List (Type u)} {arity: Nat}

def IsSatSchema (gn: Generic Ty tys arity) (gns: Generic.Schema arity) : Prop := gns.ToTypeFun Ty tys = gn.ToType

theorem isSatSchema_def {gn: Generic Ty tys arity} {gns: Generic.Schema arity}
  : IsSatSchema gn gns = (gns.ToTypeFun Ty tys = gn.ToType) :=
  rfl

namespace IsSatSchema

variable {mono: Schema.Mono}

theorem of_ofMono : (ofMono mono Ty tys).IsSatSchema mono := by
  dsimp [ofMono, isSatSchema_def]

theorem consMono_isSatSchema {gn: Generic Ty tys 1} (h: gn.IsSatSchema mono) (req: Schema.IsPredEq mono) (Ty0: Type u) : (consMono mono Ty0 gn).IsSatSchema mono := by
  dsimp [isSatSchema_def] at ⊢ h
  dsimp [consMono]
  apply funext
  intro lv
  rcases lv with ⟨ls, lm1⟩
  rcases ls with _ | ⟨arg, _⟩
  · simp at lm1
  · revert lm1
    simp
    intro lm1
    subst lm1
    dsimp [List.Vector.head, Schema.Mono.ToType₁, Schema.Mono.ToMonoTypeFun]
    cases arg using TypeIndex.recZeroSuccOn
    · dsimp [TypeIndex.zero]
      rfl
    · rename_i arg lm_t
      clear lm_t
      have lm1 := req.mono_pred_eq (arg.succ Ty0)
      have lm2 : (arg.succ Ty0).index ≠ 0 := by dsimp [TypeIndex.succ]; simp
      specialize lm1 lm2
      simp [lm2, TypeIndex.succ_pred, ← h]
      simp [Schema.Mono.ToType₁, Schema.Mono.ToMonoTypeFun, TypeIndex.succ_pred] at lm1
      refine Eq.trans ?_ lm1.symm
      rfl


end IsSatSchema



end Nemonuri.TypeLists.Generic

end
