module


public import Nemonuri.Interleaver.AreConnected



@[expose] public section

set_option autoImplicit false


namespace Nemonuri.Interleaver

universe u

variable {T1 T2 T3: Type*} [DecidableEq T2]


def AreCompEq (il1: Interleaver T1 T2) (il2: Interleaver T2 T3) (il3: Interleaver T1 T3) : Prop := il1.comp il2 = il3

@[defeq]
theorem areCompEq_def {il1: Interleaver T1 T2} {il2: Interleaver T2 T3} {il3: Interleaver T1 T3}
  : il1.AreCompEq il2 il3 = (il1.comp il2 = il3) := rfl

namespace AreCompEq

variable {il1: Interleaver T1 T2} {il2: Interleaver T2 T3} {il3: Interleaver T1 T3}

theorem comp_eq (h: il1.AreCompEq il2 il3) : (il1.comp il2 = il3) := h

theorem areShare_iff (h: il1.AreCompEq il2 il3) (x1: T1) (x3: T3) : (∃(x2: T2), (il1.areShare x1 x2 = .true) ∧ (il2.areShare x2 x3 = .true)) ↔ (il3.areShare x1 x3 = .true) := by
  conv at h =>
    dsimp [areCompEq_def]
    rw [Interleaver.ext_iff]
    ext
    ext
    rw [Bool.eq_iff_iff, Interleaver.comp_areShare_eq_true_iff_exists]
    simp
  exact h x1 x3

theorem symm_symm_symm (h: il1.AreCompEq il2 il3) : il2.symm.AreCompEq il1.symm il3.symm := by
  dsimp [areCompEq_def] at h ⊢
  have lm1 := congrArg Interleaver.symm h
  rw [Interleaver.comp_symm] at lm1
  exact lm1

theorem of_symm_symm_symm (h: il2.symm.AreCompEq il1.symm il3.symm) : il1.AreCompEq il2 il3 := by
  dsimp [areCompEq_def] at h ⊢
  rw [← Interleaver.symm_injective.eq_iff, Interleaver.comp_symm]
  exact h


theorem areConnected [DecidableEq T1] (h1: il1.AreCompEq il2 il3) (h2: il1.symm.AreCompEq il3 il2) : il2.AreConnected il3.symm := by
  have lm1 := h1.areShare_iff
  have lm2 := h2.areShare_iff
  constructor
  · intro x3 x2 lm3
    specialize lm2 x2 x3
    simp [lm3, Interleaver.symm_areShare_eq_areShare] at lm2
    rcases lm2 with ⟨x1, lm2_1, lm2_2⟩
    dsimp [Interleaver.symm_areShare_eq_areShare]
    exists x1
  · intro x3 x1 lm3
    specialize lm1 x1 x3
    dsimp [Interleaver.symm_areShare_eq_areShare] at lm3
    simp [lm3] at lm1
    rcases lm1 with ⟨x2, lm1_1, lm1_2⟩
    exists x2

theorem areConnected_triple [DecidableEq T1] [DecidableEq T3] (h1: il1.AreCompEq il2 il3) (h2: il2.AreCompEq il3.symm il1.symm) (h3: il3.symm.AreCompEq il1 il2.symm)
  : (il2.AreConnected il3.symm) ∧ (il3.symm.AreConnected il1) ∧ (il1.AreConnected il2) := by
  refine ⟨?_, ?_, ?_⟩
  · have lm1 := h3.symm_symm_symm
    simp [Interleaver.symm_symm] at lm1
    exact h1.areConnected lm1
  · have lm1 := h1.symm_symm_symm
    have lm2 := h2.areConnected lm1
    simpa [Interleaver.symm_symm] using lm2
  · have lm1 := h2.symm_symm_symm
    simp [Interleaver.symm_symm] at lm1
    have lm2 := lm1.areConnected h3
    exact lm2.symm_symm




end AreCompEq



end Nemonuri.Interleaver
