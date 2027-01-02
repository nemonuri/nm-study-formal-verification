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

theorem comp_right [DecidableEq T3] {T4: Type*} {il3: Interleaver T3 T4} (h1: il1.AreConnected il2) (h2: il2.AreConnected il3) : il1.AreConnected (il2.comp il3) := by
  apply of_symm_symm
  simp [Interleaver.comp_symm]
  exact comp_left h2.symm_symm h1.symm_symm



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


theorem comp_injective [DecidableEq T2] (il: Interleaver T1 T2) (T3: Type*) : Function.Injective (fun x: { il2: Interleaver T2 T3 // il.AreConnected il2 } => il.comp x.val ) := by
  rintro ⟨il2, lm2⟩ ⟨il3, lm3⟩
  simp
  intro lm1
  simp [Interleaver.ext_iff] at ⊢ lm1
  conv at lm1 =>
    ext; ext
    rw [Bool.eq_iff_iff]
    simp [Interleaver.comp_areShare_eq_true_iff_exists]
  intro x2 x3
  rcases lm2 with ⟨lm2_1, lm2_2⟩
  rcases lm3 with ⟨lm3_1, lm3_2⟩
  rw [Bool.eq_iff_iff]
  constructor
  · intro lm4
    specialize lm2_2 x2 x3 lm4
    rcases lm2_2 with ⟨x1, lm2_2⟩
    specialize lm1 x1 x3
    replace lm1 := lm1.mp ⟨x2, lm2_2, lm4⟩
    rcases lm1 with ⟨x2_1, lm1_1, lm1_2⟩
    have lm5 := il.valid.areShare_rightUnique lm2_2 lm1_1
    subst lm5
    exact lm1_2
  · intro lm4
    specialize lm3_2 x2 x3 lm4
    rcases lm3_2 with ⟨x1, lm3_2⟩
    specialize lm1 x1 x3
    replace lm1 := lm1.mpr ⟨x2, lm3_2, lm4⟩
    rcases lm1 with ⟨x2_1, lm1_1, lm1_2⟩
    have lm5 := il.valid.areShare_rightUnique lm3_2 lm1_1
    subst lm5
    exact lm1_2

theorem comp_right_inj [DecidableEq T2] (il1: Interleaver T1 T2) {T3: Type*} (il2 il3: Interleaver T2 T3) (req1: il1.AreConnected il2) (req2: il1.AreConnected il3)
  : (il1.comp il2 = il1.comp il3) ↔ (il2 = il3) := by
  have lm1 := @(comp_injective il1 T3).eq_iff
  simp at lm1
  exact lm1 il2 req1 il3 req2

theorem comp_left_inj [DecidableEq T1] (il1: Interleaver T1 T2) {T3: Type*} (il2 il3: Interleaver T3 T1) (req1: il2.AreConnected il1) (req2: il3.AreConnected il1)
  : (il2.comp il1 = il3.comp il1) ↔ (il2 = il3) := by
  conv =>
    conv =>
      lhs
      rw [← Interleaver.symm_injective.eq_iff]
      simp [Interleaver.comp_symm]
    conv =>
      rhs
      rw [← Interleaver.symm_injective.eq_iff]
  replace req1 := req1.symm_symm
  replace req2 := req2.symm_symm
  exact comp_right_inj il1.symm il2.symm il3.symm req1 req2


/-
  rcases h1 with ⟨lm1, lm2⟩
  rcases h2 with ⟨lm3, lm4⟩
  constructor
  · intro x2 x1 lm5
    specialize lm1 x2 x1 lm5
    rcases lm1 with ⟨x2_2, lm1⟩
    specialize lm3 x2_2 x2 lm1
-/
    --exact lm3 x2_2 x2 lm1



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

theorem of_comp_right_symm {T2: Type*} [DecidableEq T2] (il: Interleaver T T2) : (il.comp il.symm).IsSubId := by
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


theorem of_comp_left_symm {T2: Type*} [DecidableEq T] (il: Interleaver T T2) : (il.symm.comp il).IsSubId := by
  have lm1 := of_comp_right_symm il.symm
  simpa [Interleaver.symm_symm] using lm1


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

theorem comp_self [DecidableEq T] {il: Interleaver T T} (h: il.IsSubId) : (il.comp il).IsSubId := by
  have lm1 := of_comp_right_symm il
  rw [h.symm_eq_self] at lm1
  exact lm1


theorem areShare_eq_flip (h: il.IsSubId) {x1 x2: T} : il.areShare x1 x2 = il.areShare x2 x1 := by
  conv => lhs; rw [← h.symm_eq_self]; dsimp [Interleaver.symm_areShare_eq_areShare]


theorem of_ofIndicator [DecidableEq T] (ind: T → Bool) : (Interleaver.ofIndicator ind).IsSubId := by
  intro x1 x2 lm1
  dsimp [Interleaver.ofIndicator] at lm1
  simp at lm1
  rcases lm1
  assumption

theorem comp_right_eq_right_of_areConnected [DecidableEq T] (h: il.IsSubId) {T2: Type*} (il2: Interleaver T T2) (req: il.AreConnected il2)
  : il.comp il2 = il2 := by
  apply Interleaver.ext
  intro x1 x2
  rw [Bool.eq_iff_iff, Interleaver.comp_areShare_eq_true_iff_exists]
  constructor
  · simp
    intro x1_1 lm1 lm2
    specialize h lm1
    subst h
    exact lm2
  · simp
    intro lm1
    rcases req with ⟨lm2, lm3⟩
    specialize lm3 x1 x2 lm1
    rcases lm3 with ⟨x1_1, lm3⟩
    specialize h lm3
    subst h
    exists x1_1

theorem comp_self_self_eq_self [DecidableEq T] (h: il.IsSubId) : il.comp il = il := by
  refine h.comp_right_eq_right_of_areConnected il ?_
  exact h.areConnected

theorem comp_left_eq_left_of_areConnected [DecidableEq T] (h: il.IsSubId) {T2: Type*} (il2: Interleaver T2 T) (req: il2.AreConnected il)
  : il2.comp il = il2 := by
  rw [← Interleaver.symm_injective.eq_iff, Interleaver.comp_symm]
  have lm1 := h.symm_eq_self
  have lm2 := req.symm_symm
  simp [lm1] at lm2 ⊢
  exact h.comp_right_eq_right_of_areConnected il2.symm lm2


theorem eq_of_areConnected {il2: Interleaver T T} (h1: il.IsSubId) (h2: il2.IsSubId) (req: il.AreConnected il2) : il = il2 := by
  rcases req with ⟨lm1, lm2⟩
  apply Interleaver.ext
  intro x1 x2
  rw [Bool.eq_iff_iff]
  constructor
  · intro lm3
    specialize h1 lm3
    subst h1
    specialize lm1 x1 x1 lm3
    rcases lm1 with ⟨x2, lm1⟩
    specialize h2 lm1
    subst h2
    exact lm1
  · intro lm3
    specialize h2 lm3
    subst h2
    specialize lm2 x1 x1 lm3
    rcases lm2 with ⟨x2, lm2⟩
    specialize h1 lm2
    subst h1
    exact lm2


end IsSubId



namespace AreConnected



variable {T T2: Type*}

theorem of_ofIndicator [DecidableEq T] (ind: T → Bool) : (ofIndicator ind).AreConnected (ofIndicator ind) := (IsSubId.of_ofIndicator ind).areConnected

theorem of_isSharableLeft_ofIndicator [DecidableEq T] (il: Interleaver T T2) : (ofIndicator il.isSharableLeft).AreConnected il := by
  constructor
  <;> simp [ofIndicator]
  · intro _ lm1
    dsimp [Sharer.isSharableLeft] at lm1
    simp [← il.valid.shareLeft?_areShare]
    rw [Option.isSome_iff_exists] at lm1
    exact lm1
  · intro _ x3 lm1
    dsimp [Sharer.isSharableLeft]
    rw [Option.isSome_iff_exists]
    exists x3
    simp [il.valid.shareLeft?_areShare]
    exact lm1

theorem of_isSharableRight_ofIndicator [DecidableEq T2] (il: Interleaver T T2) : il.AreConnected (ofIndicator il.isSharableRight) := by
  constructor
  <;> (
    simp [ofIndicator]
    dsimp [Sharer.isSharableRight]
    simp [Option.isSome_iff_exists] )
  · intro x1 x2 lm1
    simp [il.valid.shareRight?_areShare]
    exists x2
  · intro x1 x2 lm1
    simp [il.valid.shareRight?_areShare] at lm1
    exists x2



end AreConnected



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
