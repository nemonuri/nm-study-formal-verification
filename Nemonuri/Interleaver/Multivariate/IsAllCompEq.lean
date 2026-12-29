module


public import Nemonuri.Interleaver.Multivariate.IsAllConnected
public import Nemonuri.Interleaver.AreCompEq


@[expose] public section

set_option autoImplicit false


namespace Nemonuri.PreMvInterleaver


universe u

variable {cats: List (Interleaver.Cat.{u})}

def AreCompEqTriple (pmvil: PreMvInterleaver cats) (idx1 idx2 idx3: Fin2 cats.length) : Prop :=
  (pmvil.getInterleaver idx1 idx2).AreCompEq (pmvil.getInterleaver idx2 idx3) (pmvil.getInterleaver idx1 idx3)

def IsAllCompEq (pmvil: PreMvInterleaver cats) : Prop := ∀(idx1 idx2 idx3: Fin2 cats.length), pmvil.AreCompEqTriple idx1 idx2 idx3


namespace AreCompEqTriple

theorem one_one_one (pmvil: PreMvInterleaver cats) (idx: Fin2 cats.length) : pmvil.AreCompEqTriple idx idx idx := by
  dsimp [AreCompEqTriple, Interleaver.areCompEq_def]
  refine Interleaver.IsSubId.comp_left_eq_left_of_areConnected ?_ _ ?_
  · exact pmvil.getInterleaver_isSubId _
  · exact (pmvil.getInterleaver_isSubId _).areConnected


end AreCompEqTriple


namespace IsAllCompEq

variable {pmvil: PreMvInterleaver cats}

theorem isAllConnected (h: pmvil.IsAllCompEq) : pmvil.IsAllConnected := by
  intro idx1 idx2 idx3
  dsimp [AreConnectedTriple]
  conv =>
    arg 2
    rw [← pmvil.getInterleaver_symm]
  refine' Interleaver.AreCompEq.areConnected ?_ ?_
  · exact (pmvil.getInterleaver idx3 idx1)
  · specialize h idx3 idx1 idx2
    dsimp [AreCompEqTriple] at h
    exact h
  · rw [pmvil.getInterleaver_symm]
    specialize h idx1 idx3 idx2
    dsimp [AreCompEqTriple] at h
    exact h

theorem comp_eq (h: pmvil.IsAllCompEq) (idx1 idx2 idx3: Fin2 cats.length)
  : (pmvil.getInterleaver idx1 idx2).comp (pmvil.getInterleaver idx2 idx3) = (pmvil.getInterleaver idx1 idx3) := by
  have lm1 := h idx1 idx2 idx3
  dsimp [AreCompEqTriple] at lm1
  exact lm1.comp_eq


theorem of_nil (pmvil: PreMvInterleaver []) : pmvil.IsAllCompEq := by
  simp [IsAllCompEq]


open Interleaver in
theorem of_singleton {cat: Interleaver.Cat} (pmvil: PreMvInterleaver [cat]) : pmvil.IsAllCompEq := by
  simp [IsAllCompEq]
  intro _
  exact AreCompEqTriple.one_one_one _ _


theorem of_cons {pmvil: PreMvInterleaver cats} {cat: Interleaver.Cat} {ind: cat → Bool} {ilMap: (idx: Fin2 cats.length) → Interleaver cat (cats.get2 idx)}
  (req: (pmvil.cons cat ind cats ilMap).IsAllCompEq) : pmvil.IsAllCompEq := by
  dsimp [IsAllCompEq, AreCompEqTriple] at req ⊢
  intro idx1 idx2 idx3
  specialize req idx1.fs idx2.fs idx3.fs
  simpa [getInterleaver] using req



open Interleaver in
theorem of_ofInterleaver {cat cat2: Interleaver.Cat} (il: Interleaver cat cat2) : (PreMvInterleaver.ofInterleaver il).IsAllCompEq := by
  dsimp [IsAllCompEq]
  intro idx1 idx2 idx3
  have lm1 := IsAllConnected.of_ofInterleaver il idx1 idx2 idx3
  dsimp [AreConnectedTriple] at lm1
  rcases idx1 with _ | ⟨idx1⟩
  <;> rcases idx2 with _ | ⟨idx2⟩
  <;> rcases idx3 with _ | ⟨idx3⟩
  · exact AreCompEqTriple.one_one_one _ _
  · simp [AreCompEqTriple, AreCompEq]
    refine IsSubId.comp_right_eq_right_of_areConnected ?_ _ ?_
    · exact PreMvInterleaver.getInterleaver_isSubId _ _
    · exact lm1
  · simp [AreCompEqTriple, AreCompEq]
    simp [ofInterleaver, getInterleaver]
    rcases idx2 with _ | ⟨idx2⟩
    · conv =>
        lhs
        conv =>
          arg 1
          cbv
        conv =>
          arg 2
          arg 1
          cbv
      exact il.comp_symm_eq_ofIndicator_isSharableLeft
    · contradiction
  · revert idx2 idx3
    simp [AreCompEqTriple, AreCompEq]
    intro _ lm1
    refine IsSubId.comp_left_eq_left_of_areConnected ?_ _ ?_
    · exact PreMvInterleaver.getInterleaver_isSubId _ _
    · exact lm1
  · simp [AreCompEqTriple, AreCompEq]
    refine IsSubId.comp_left_eq_left_of_areConnected ?_ _ ?_
    · exact PreMvInterleaver.getInterleaver_isSubId _ _
    · exact lm1
  · revert idx1 idx3
    simp [AreCompEqTriple, AreCompEq]
    intro idx lm1
    rcases idx with _ | ⟨idx⟩
    · simp [ofInterleaver, getInterleaver]
      conv =>
        lhs
        conv =>
          arg 1
          arg 1
          cbv
        conv =>
          arg 2
          cbv
      exact il.symm_comp_eq_ofIndicator_isSharableRight
    · contradiction
  · revert idx1 idx2
    simp
    intro _ lm1
    simp [AreCompEqTriple, AreCompEq]
    refine IsSubId.comp_right_eq_right_of_areConnected ?_ _ ?_
    · exact PreMvInterleaver.getInterleaver_isSubId _ _
    · exact lm1
  · revert idx1 idx2 idx3
    simp
    intro _ _
    exact AreCompEqTriple.one_one_one _ _


open Interleaver in
theorem extend {cats: List Interleaver.Cat} {pmvil: PreMvInterleaver cats} (h: pmvil.IsAllCompEq) (cat: Interleaver.Cat) (idx: Fin2 cats.length)
  (il: Interleaver cat.carrier (cats.get2 idx).carrier) (req: il.AreConnected (pmvil.getInterleaver idx idx))
  : (pmvil.extend cat idx il).IsAllCompEq := by
  generalize lm1: pmvil.extend cat idx il = pmvil2
  replace lm1 := lm1.symm
  dsimp [IsAllCompEq] --, AreCompEqTriple, AreCompEq
  intro idx1 idx2 idx3
  have lm2 := h.isAllConnected.extend cat idx il req
  rw [← lm1] at lm2
  specialize lm2 idx1 idx2 idx3
  dsimp [AreConnectedTriple] at lm2
  rcases idx1 with _ | ⟨idx1⟩
  <;> rcases idx2 with _ | ⟨idx2⟩
  <;> rcases idx3 with _ | ⟨idx3⟩
  · exact AreCompEqTriple.one_one_one _ _
  · simp [AreCompEqTriple, AreCompEq]
    refine IsSubId.comp_right_eq_right_of_areConnected ?_ _ ?_
    · exact PreMvInterleaver.getInterleaver_isSubId _ _
    · exact lm2
  · simp [AreCompEqTriple, AreCompEq]
    subst lm1
    simp [PreMvInterleaver.extend, getInterleaver, Interleaver.symm_symm] at ⊢ lm2
    conv =>
      lhs
      conv =>
        arg 1
        rw [Interleaver.comp_symm, Interleaver.symm_symm]
      rw [Interleaver.assoc]
      conv =>
        arg 2
        rw [← Interleaver.assoc]
        rw [IsSubId.comp_right_eq_right_of_areConnected ?h1 il.symm ?h2]
        case h1 => tactic => exact IsSubId.of_comp_left_symm _
        case h2 => tactic =>
          rw [pmvil.getInterleaver_symm, h.comp_eq idx idx2 idx]
          apply AreConnected.of_symm_symm
          simp [Interleaver.symm_symm, pmvil.getInterleaver_symm]
          exact req
    exact il.comp_symm_eq_ofIndicator_isSharableLeft
  · simp [AreCompEqTriple, AreCompEq]
    subst lm1
    simp [PreMvInterleaver.extend, getInterleaver, Interleaver.comp_symm, Interleaver.symm_symm] --at ⊢ lm2
    conv =>
      lhs
      rw [Interleaver.assoc]
      arg 2
      rw [PreMvInterleaver.getInterleaver_symm, h.comp_eq idx idx2 idx3]
    simp [PreMvInterleaver.getInterleaver_symm]
  · simp [AreCompEqTriple, AreCompEq]
    subst lm1
    simp [PreMvInterleaver.extend, getInterleaver, Interleaver.symm_symm] at ⊢ lm2
    refine IsSubId.comp_left_eq_left_of_areConnected ?_ _ ?_
    · exact IsSubId.of_ofIndicator _
    · exact lm2
  · simp [AreCompEqTriple, AreCompEq]
    subst lm1
    simp [PreMvInterleaver.extend, getInterleaver, Interleaver.symm_symm, Interleaver.comp_symm]-- at ⊢ lm2
    simp [pmvil.getInterleaver_symm]-- at ⊢ lm2
    conv =>
      lhs
      rw [Interleaver.assoc]
      conv =>
        arg 2
        rw [← Interleaver.assoc]
        rw [IsSubId.comp_right_eq_right_of_areConnected ?h1 _ ?h2]
        case h1 => tactic => exact IsSubId.of_comp_left_symm _
        case h2 => tactic =>
          refine AreConnected.comp_left ?_ ?_
          · exact AreConnected.symm_self _
          · exact h.isAllConnected.areConnected_of_areConnected idx _ _ _ req idx3
      rw [h.comp_eq idx1 idx idx3]
  · simp [AreCompEqTriple, AreCompEq]
    subst lm1
    simp [PreMvInterleaver.extend, getInterleaver, Interleaver.symm_symm]
    conv =>
      lhs
      rw [← Interleaver.assoc, h.comp_eq idx1 idx2 idx]
  · simp [AreCompEqTriple, AreCompEq]
    subst lm1
    simp [PreMvInterleaver.extend, getInterleaver]
    rw [h.comp_eq idx1 idx2 idx3]



    --exact il.ofIndicator_isLeftShare_eq_comp_symm




end IsAllCompEq


/-
namespace AreCompEqTriple

variable {pmvil: PreMvInterleaver cats} {idx1 idx2 idx3: Fin2 cats.length}

theorem areConnectedTriple (h: pmvil.AreCompEqTriple idx1 idx2 idx3) : pmvil.AreConnectedTriple idx1 idx2 idx3 := by
  dsimp [AreCompEqTriple] at h
  dsimp [AreConnectedTriple]

end AreCompEqTriple
-/



end Nemonuri.PreMvInterleaver

end
