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


theorem comp_left [DecidableEq T2] {T4: Type*} {il3: Interleaver T3 T4} (h1: il1.AreConnected il2) (h2: il2.AreConnected il3) : (il1.comp il2).AreConnected il3 := by
  simp [areConnected_iff] at h1 h2 ⊢
  intro x3
  specialize h2 x3
  rcases h2 with ⟨lm1, lm2⟩
  simp at lm1 lm2
  constructor
  · simp
    intro x1 lm3
    simp [Interleaver.comp_areShare_eq_true_iff_exists] at lm3
    rcases lm3 with ⟨x2, lm3, lm4⟩
    exact lm1 x2 lm4
  · simp
    intro x4 lm3
    simp [Interleaver.comp_areShare_eq_true_iff_exists]
    specialize lm2 x4 lm3
    rcases lm2 with ⟨x2, lm2⟩
    specialize h1 x2
    have lm4 := h1.mpr ⟨x3, lm2⟩
    rcases lm4 with ⟨x1, lm4⟩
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

theorem self_symm (il: Interleaver T1 T2) : il.AreConnected il.symm := by
  refine .mk ?_ ?_ <;> (dsimp [Interleaver.symm_areShare_eq_areShare])
  · intro x2 x1 lm1
    exists x1
  · intro x2 x1 lm1
    exists x1


theorem symm_self (il: Interleaver T1 T2) : il.symm.AreConnected il := by
  have lm1 := self_symm il.symm
  simpa [Interleaver.symm_symm] using lm1


theorem id_id [DecidableEq T1] : (Interleaver.id: Interleaver T1 T1).AreConnected Interleaver.id := by
  rw [areConnected_iff]
  dsimp [Interleaver.id]
  simp

/-
protected theorem trans {T4: Type*} {il1: Interleaver T1 T2} {il2: Interleaver T2 T3} {il3: Interleaver T3 T4}
  (h1: il1.AreConnected il2) (h2: il2.AreConnected il3) : il1.AreConnected il3 := by
-/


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


def IsSubId {T: Type*} (il: Interleaver T T) : Prop := ∀⦃x1 x2: T⦄, (il.areShare x1 x2 = .true) → (x1 = x2)

@[defeq]
theorem isSubId_def {T: Type*} (il: Interleaver T T)
  : il.IsSubId = (∀(x1 x2: T), (il.areShare x1 x2 = .true) → (x1 = x2)) :=
  rfl


namespace IsSubId

variable {T: Type*}

theorem areConnected {il: Interleaver T T} (req: il.IsSubId) : il.AreConnected il := by
  refine ⟨?_, ?_⟩ <;> intro x1 x2 lm1
  · specialize req lm1
    subst req
    exists x2
  · specialize req lm1
    subst req
    exists x1

theorem of_id [DecidableEq T] : (Interleaver.id: Interleaver T T).IsSubId := by
  intro x1 x2 lm1
  simp [Interleaver.id] at lm1
  exact lm1

theorem of_symm_comp [DecidableEq T] (il: Interleaver T T) : (il.comp il.symm).IsSubId := by
  generalize lm1: (il.comp il.symm) = il2
  conv at lm1 =>
    rw [Interleaver.ext_iff]
    conv => ext; ext; rw [Bool.eq_iff_iff, Interleaver.comp_areShare_eq_true_iff_exists]; simp
  intro x1 x2 lm2
  specialize lm1 x1 x2
  simp [lm2] at lm1
  rcases lm1 with ⟨x3, lm1, lm3⟩
  simp [Interleaver.symm_areShare_eq_areShare] at lm3
  exact il.valid.areShare_leftUnique lm1 lm3

variable {il: Interleaver T T}

theorem symm_eq_self (h: il.IsSubId) : il.symm = il := by
  apply Interleaver.ext
  intro x1 x2
  dsimp [il.symm_areShare_eq_areShare]
  rw [Bool.eq_iff_iff]
  constructor
  <;> (
    intro lm1
    specialize h lm1
    subst h
    exact lm1)

theorem areShare_eq_flip (h: il.IsSubId) {x1 x2: T} : il.areShare x1 x2 = il.areShare x2 x1 := by
  conv => lhs; rw [← h.symm_eq_self]; dsimp [Interleaver.symm_areShare_eq_areShare]


theorem of_ofIndicator [DecidableEq T] (ind: T → Bool) : (Interleaver.ofIndicator ind).IsSubId := by
  intro x1 x2 lm1
  dsimp [Interleaver.ofIndicator] at lm1
  simp at lm1
  rcases lm1
  assumption



end IsSubId


/-
def IsSelfConnected {T: Type*} (il: Interleaver T T) : Prop := AreConnected il il

@[defeq]
theorem isSelfConnected_def {T: Type*} {il: Interleaver T T} : il.IsSelfConnected = il.AreConnected il := rfl

namespace IsSelfConnected

variable {T: Type*}

theorem of_id [DecidableEq T] : (Interleaver.id: Interleaver T T).IsSelfConnected := AreConnected.id_id



theorem of_comp_symm [DecidableEq T] (il: Interleaver T T) : (il.comp il.symm).IsSelfConnected := by
  dsimp [IsSelfConnected]



end IsSelfConnected
-/





end Nemonuri.Interleaver

end
