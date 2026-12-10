module


public import Mathlib.Data.TypeVec
public import Nemonuri.Data.Fin2.Lemma


@[expose] public section

set_option autoImplicit false

universe u

namespace TypeVec


theorem pred_apply {n: ℕ} (x: Fin2 (n+1)) (req: x ≠ Fin2.fz) (tyv: TypeVec n) (T: Type u) : tyv (x.pred req) = (tyv ::: T) x := by
  rcases x
  · simp at req
  · dsimp [Fin2.pred]
    simp
    dsimp [TypeVec.append1]
    simp


end TypeVec

end
