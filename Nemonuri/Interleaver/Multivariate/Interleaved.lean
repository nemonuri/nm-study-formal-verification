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


protected theorem symm (h: BoxRelGen mvil box1 box2) : mvil.BoxRelGen box2 box1 := by
  rcases h with ⟨idx1, idx2, x1, x2, lm1, lm2, lm3⟩
  refine .rel idx2 idx1 x2 x1 ?_ lm3 lm2
  · rw [← mvil.get_symm idx1 idx2]
    dsimp [Interleaver.symm, flip]
    exact lm1


protected theorem trans {box3: Box cats} (h1: BoxRelGen mvil box1 box2) (h2: BoxRelGen mvil box2 box3) : BoxRelGen mvil box1 box3 := by
  cases box1 using Box.recOfDepthOn
  cases box2 using Box.recOfDepthOn
  cases box3 using Box.recOfDepthOn
  rename_i idx1 x1 idx2 x2 idx3 x3
  rcases h1 with ⟨_,_,_,_,lm1_1,lm2,lm3⟩
  rewrite [Box.ofDepth_eq_iff] at lm2 lm3
  rcases lm2 with ⟨lm2_1, lm2_2⟩
  rcases lm3 with ⟨lm3_1, lm3_2⟩
  subst lm2_1 lm3_1
  simp only [heq_eq_eq] at lm2_2 lm3_2
  subst lm2_2 lm3_2
  rcases h2 with ⟨_,_,_,_,lm1_2,lm2,lm3⟩
  rewrite [Box.ofDepth_eq_iff] at lm2 lm3
  rcases lm2 with ⟨lm2_1, lm2_2⟩
  rcases lm3 with ⟨lm3_1, lm3_2⟩
  subst lm2_1 lm3_1
  simp only [heq_eq_eq] at lm2_2 lm3_2
  subst lm2_2 lm3_2
  refine .rel idx1 idx3 x1 x3 ?_ rfl rfl
  exact mvil.get_trans_areShare_eq_true idx1 idx2 idx3 x1 x2 x3 lm1_1 lm1_2




end BoxRelGen


end Nemonuri.MvInterleaver

end
