module

public import Nemonuri.Interleaver.Multivariate.Box
public import Nemonuri.Interleaver.Multivariate.PreMvInterleaver


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.PreMvInterleaver

universe u

variable {cats: List (Interleaver.Cat.{u})}

inductive BoxRelGen (pmvil: PreMvInterleaver cats) (box1 box2: Box cats) : Prop
  | rel (idx1 idx2: Fin2 cats.length) (x1: cats.get2 idx1) (x2: cats.get2 idx2) (req1: (pmvil.getInterleaver idx1 idx2).areShare x1 x2 = .true)
        (req2: box1 = .ofDepth cats idx1 x1) (req3: box2 = .ofDepth cats idx2 x2)


namespace BoxRelGen

variable {pmvil: PreMvInterleaver cats}

variable (pmvil) in
protected theorem refl (box: Box cats) : pmvil.BoxRelGen box box := by
  cases box using Box.recOfDepthOn
  rename_i idx x
  refine .rel idx idx x x ?_ rfl rfl
  rw [pmvil.getInterleaver_refl_eq_id]
  dsimp [Interleaver.id]
  simp

instance : Std.Refl (pmvil.BoxRelGen) := ⟨BoxRelGen.refl pmvil⟩

protected theorem symm {box1 box2: Box cats} (h: pmvil.BoxRelGen box1 box2) : pmvil.BoxRelGen box2 box1 := by
  cases box1 using Box.recOfDepthOn
  cases box2 using Box.recOfDepthOn
  rename_i idx1 x1 idx2 x2
  rcases h with ⟨_,_,_,_,lm1,lm2,lm3⟩
  rcases Box.ofDepth_eq_iff.mp lm2 with ⟨lm2_1, lm2_2⟩
  rcases Box.ofDepth_eq_iff.mp lm3 with ⟨lm3_1, lm3_2⟩
  subst lm2_1 lm3_1
  simp at lm2_2 lm3_2
  subst lm2_2 lm3_2
  clear lm2 lm3
  refine .rel idx2 idx1 x2 x1 ?_ rfl rfl
  rw [← pmvil.getInterleaver_symm_eq_symm]
  dsimp [Interleaver.symm_areShare_eq_areShare]
  exact lm1

instance : Std.Symm (pmvil.BoxRelGen) where
  symm _ _ h := h.symm


end BoxRelGen

def ArePreInterleaving (pmvil: PreMvInterleaver cats) : (Box cats) → (Box cats) → Prop := Relation.TransGen pmvil.BoxRelGen

@[defeq]
theorem arePreInterleaving_def {pmvil: PreMvInterleaver cats} : pmvil.ArePreInterleaving = Relation.TransGen pmvil.BoxRelGen := rfl

namespace ArePreInterleaving

variable {pmvil: PreMvInterleaver cats}


instance : Std.Symm (pmvil.ArePreInterleaving) := inferInstanceAs (Std.Symm (Relation.TransGen pmvil.BoxRelGen))

instance : Std.Refl (pmvil.ArePreInterleaving) := inferInstanceAs (Std.Refl (Relation.TransGen pmvil.BoxRelGen))

variable (pmvil) in
theorem equivalence_of : Equivalence (pmvil.ArePreInterleaving) where
  refl := Std.Refl.refl
  symm := Std.Symm.symm _ _
  trans := Relation.TransGen.trans

variable (pmvil) in
def setoidOf : Setoid (Box cats) where
  r := pmvil.ArePreInterleaving
  iseqv := equivalence_of pmvil

end ArePreInterleaving


def PreInterleaved (pmvil: PreMvInterleaver cats) : Type _ := Quotient (ArePreInterleaving.setoidOf pmvil)

@[defeq]
theorem preInterleaved_def {pmvil: PreMvInterleaver cats} : pmvil.PreInterleaved = Quotient (ArePreInterleaving.setoidOf pmvil) := rfl


end Nemonuri.PreMvInterleaver

end
