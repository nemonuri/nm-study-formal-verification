module

public import Nemonuri.Interleaver.Basic



@[expose] public section

set_option autoImplicit false


namespace Nemonuri.Interleaver

universe u

variable {T1 T2 T3: Type*}


structure AreConnected (il1: Interleaver T1 T2) (il2: Interleaver T2 T3) : Prop where
  right_exists (x2: T2) (x1: T1) : il1.areShare x1 x2 = .true → (∃x3, il2.areShare x2 x3 = .true)
  left_exists (x2: T2) (x3: T3) : il2.areShare x2 x3 = .true → (∃x1, il1.areShare x1 x2 = .true)


variable {il1: Interleaver T1 T2} {il2: Interleaver T2 T3}

namespace AreConnected


theorem forall_iff (h: il1.AreConnected il2) (x2: T2) : (∃(x1: T1), il1.areShare x1 x2 = .true) ↔ (∃(x3: T3), il2.areShare x2 x3 = .true) := by
  constructor
  · simp
    exact h.right_exists x2
  · simp
    exact h.left_exists x2

variable (il1 il2) in
theorem of_forall_iff (req: ∀(x2: T2), (∃(x1: T1), il1.areShare x1 x2 = .true) ↔ (∃(x3: T3), il2.areShare x2 x3 = .true)) : il1.AreConnected il2 := by
  refine .mk ?_ ?_
  · intro x2
    specialize req x2
    have lm1 := req.mp
    simpa using lm1
  · intro x2
    specialize req x2
    have lm1 := req.mpr
    simpa using lm1

end AreConnected

variable (il1 il2) in
theorem areConnected_iff : (il1.AreConnected il2) ↔ (∀(x2: T2), (∃(x1: T1), il1.areShare x1 x2 = .true) ↔ (∃(x3: T3), il2.areShare x2 x3 = .true)) := by
  constructor
  · exact AreConnected.forall_iff
  · exact AreConnected.of_forall_iff il1 il2


namespace AreConnected


theorem symm_symm (h: il1.AreConnected il2) : il2.symm.AreConnected il1.symm := by
  rw [areConnected_iff]
  dsimp [Interleaver.symm_areShare_eq_areShare]
  intro x2
  symm
  exact h.forall_iff x2

theorem of_symm_symm (h: il2.symm.AreConnected il1.symm) : il1.AreConnected il2 := by
  have lm1 := h.symm_symm
  simpa [Interleaver.symm_symm] using lm1


theorem comp_symm [DecidableEq T2] (h: il1.AreConnected il2) : (il1.comp il2).AreConnected il2.symm := by
  rw [areConnected_iff]
  dsimp [Interleaver.symm_areShare_eq_areShare]
  intro x3
  simp [Interleaver.comp_areShare_eq_true_iff_exists]
  constructor
  · simp
    intro x1 x2 lm1 lm2
    exists x2
  · simp
    intro x2 lm1
    rcases h.left_exists x2 x3 lm1 with ⟨x1, lm2⟩
    exists x1
    exists x2

theorem symm_comp_left_comp_right_eq_right [DecidableEq T1] [DecidableEq T2] (h: il1.AreConnected il2) : (il1.symm.comp il1).comp il2 = il2 := by
  apply Interleaver.ext
  intro x2 x3
  rw [Bool.eq_iff_iff]
  simp [Interleaver.comp_areShare_eq_true_iff_exists]
  dsimp [Interleaver.symm_areShare_eq_areShare]
  constructor
  · simp
    intro x2_1 x1 lm1 lm2 lm3
    have lm4 := il1.valid.areShare_rightUnique lm1 lm2
    subst lm4
    exact lm3
  · intro lm1
    exists x2
    rcases h.left_exists _ _ lm1 with ⟨x1, lm2⟩
    refine ⟨?_, lm1⟩
    exists x1

theorem self_symm (il: Interleaver T1 T1) : il.AreConnected il.symm := by
  refine .mk ?_ ?_ <;> (dsimp [Interleaver.symm_areShare_eq_areShare])
  · intro x2 x1 lm1
    exists x1
  · intro x2 x1 lm1
    exists x1

theorem id_id [DecidableEq T1] : (Interleaver.id: Interleaver T1 T1).AreConnected Interleaver.id := by
  rw [areConnected_iff]
  dsimp [Interleaver.id]
  simp

/-
theorem symm_symm_eq_self (il: Interleaver T1 T1) (h: il.AreConnected il) : il.symm = il := by
  apply Interleaver.ext
  intro x1 x2
  dsimp [Interleaver.symm_areShare_eq_areShare]
  rw [Bool.eq_iff_iff]
  rewrite [areConnected_iff] at h
  rcases h x1 with ⟨lm1, lm2⟩
  rcases h x2 with ⟨lm3, lm4⟩
  simp at lm1 lm2 lm3 lm4
  constructor
  · intro lm5
-/
--theorem symm_comp_left_comp_right_eq_right [DecidableEq T1] [DecidableEq T2] (h: il1.AreConnected il2) : (il1.symm.comp il1).comp il2 = il2 := by



/-
theorem of_comp_symm [DecidableEq T2] (h: (il1.comp il2).AreConnected il2.symm) : il1.AreConnected il2 := by
  classical
  have lm1 := h.comp_symm
-/

end AreConnected
--def AreConnected (il1: Interleaver T1 T2) (il2: Interleaver T2 T3) : Prop := ∀(x2: T2), (∃(x1: T1), il1.areShare x1 x2 = .true) ↔ (∃())






end Nemonuri.Interleaver

end
