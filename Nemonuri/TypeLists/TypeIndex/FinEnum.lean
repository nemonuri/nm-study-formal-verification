module

public import Nemonuri.TypeLists.TypeList.TypeIndex
public import Mathlib.Data.FinEnum

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists

universe u u2

namespace TypeList

theorem range_nodup {Ty tys} (tl: TypeList Ty tys) : tl.range.Nodup := by
  rcases tys with _ | ⟨Ty2, tys⟩
  · simp [range_single]
  · have tl2 := TypeList.of Ty2 tys
    rw [tl2.cons_range_eq]
    simp
    refine ⟨?_, ?_⟩
    · intro _ _ lm1
      simp [TypeIndex.ext_iff] at lm1
      dsimp [TypeIndex.succ, TypeIndex.zero] at lm1
      simp only [reduceCtorEq] at lm1
    · refine List.Nodup.map ?_ ?_
      · exact TypeIndex.succ_injective
      · exact range_nodup tl2

end TypeList

namespace TypeIndex

variable {Ty: Type u} {tys: List (Type u)}

instance instFinEnum : FinEnum (TypeIndex Ty tys) :=
  have tl := TypeList.of Ty tys
  FinEnum.ofNodupList tl.range tl.range_complete tl.range_nodup


end TypeIndex




end Nemonuri.TypeLists

end
