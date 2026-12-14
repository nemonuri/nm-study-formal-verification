module

public import Nemonuri.Interleaver.Multivariate.Box
public import Nemonuri.Interleaver.Interleaved


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.MvInterleaver

universe u

variable {cats: List (Interleaver.Cat.{u})}

inductive BoxRelGen (mvil: MvInterleaver cats) (box1 box2: Box cats) : Prop
  | rel (idx1 idx2: Fin2 cats.length) (x1: cats.get2 idx1) (x2: cats.get2 idx2) (req1: (mvil.get idx1 idx2).areShare x1 x2 = .true)
        (req2: box1 = .ofDepth cats idx1 x1) (req3: box2 = .ofDepth cats idx2 x2)


namespace BoxRelGen

variable {mvil: MvInterleaver cats} --{box1 box2: Box cats}

variable (mvil) in
protected theorem refl (box: Box cats) : mvil.BoxRelGen box box := by
  refine .rel box.fixedDepth box.fixedDepth box.getFixed box.getFixed ?_ box.ofDepth_eta.symm box.ofDepth_eta.symm
  · rw [mvil.get_refl_eq_id box.fixedDepth]
    dsimp [Interleaver.id]
    simp


variable {box1 box2: Box cats}

/-
protected theorem symm (h: BoxRelGen mvil box1 box2) : mvil.BoxRelGen box2 box1 := by
  rcases h with ⟨idx1, idx2, x1, x2, lm1, lm2, lm3⟩
-/

--




end BoxRelGen


end Nemonuri.MvInterleaver

end
