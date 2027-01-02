module

public import Mathlib.Logic.Relator

@[expose] public section

set_option autoImplicit false


namespace Nemonuri

universe u

structure Sharer (α β: Type*) where
  shareLeft?: α → Option β
  shareRight?: β → Option α

namespace Sharer

variable {α β: Type*}

def defaultAreShare [DecidableEq α] [DecidableEq β] (sh: Sharer α β) (a: α) (b: β) : Bool :=
  match sh.shareLeft? a, sh.shareRight? b with
  | .some b2, .some a2 => (decide (a = a2)) && (decide (b = b2))
  | _, _ => .false

def isSharableLeft (sh: Sharer α β) (x: α) : Bool := (sh.shareLeft? x).isSome

def isSharableRight (sh: Sharer α β) (x: β) : Bool := (sh.shareRight? x).isSome

def shareLeft (sh: Sharer α β) (x: α) (req: sh.isSharableLeft x = .true) : β := (sh.shareLeft? x).get req

def shareRight (sh: Sharer α β) (x: β) (req: sh.isSharableRight x = .true) : α := (sh.shareRight? x).get req

end Sharer


structure InterleaverStruct (α β: Type*) extends toSharer: Sharer α β where
  areShare: α → β → Bool

structure IsInterleaver {α β: Type*} (s: InterleaverStruct α β) : Prop where
  shareLeft?_areShare (a: α) (b: β) : (s.shareLeft? a = .some b) ↔ (s.areShare a b = .true)
  shareRight?_areShare (a: α) (b: β) : (s.shareRight? b = .some a) ↔ (s.areShare a b = .true)

namespace IsInterleaver

variable {α β: Type*} {s: InterleaverStruct α β}

theorem areShare_leftUnique (h: IsInterleaver s) : Relator.LeftUnique (s.areShare · · = .true) := by
  dsimp [Relator.LeftUnique]
  intro a1 a2 b lm1 lm2
  rewrite [← h.shareRight?_areShare] at lm1 lm2
  simp [lm2] at lm1
  exact lm1.symm

theorem areShare_rightUnique (h: IsInterleaver s) : Relator.RightUnique (s.areShare · · = .true) := by
  dsimp [Relator.RightUnique]
  intro a b1 b2 lm1 lm2
  rewrite [← h.shareLeft?_areShare] at lm1 lm2
  simp [lm2] at lm1
  exact lm1.symm


theorem areShare_biUnique (h: IsInterleaver s) : Relator.BiUnique (s.areShare · · = .true) := by
  dsimp [Relator.BiUnique]
  exact ⟨h.areShare_leftUnique, h.areShare_rightUnique⟩

theorem shareLeft?_eq_some_iff_shareRight?_eq_some (h: IsInterleaver s) {a: α} {b: β} : (s.shareLeft? a = .some b) ↔ (s.shareRight? b = .some a) := by
  rw [h.shareLeft?_areShare a b, h.shareRight?_areShare a b]


open Classical in
theorem areShare_eq_defaultAreShare (h: IsInterleaver s) : s.areShare = s.defaultAreShare := by
  simp [funext_iff]
  intro a b
  rw [Bool.eq_iff_iff]
  dsimp [Sharer.defaultAreShare]
  rcases lm1: s.shareLeft? a with _ | ⟨b2⟩
  · simp
    have lm2 := h.shareLeft?_areShare a b
    simpa [lm1] using lm2
  · rcases lm2: s.shareRight? b with _ | ⟨a2⟩
    · simp
      have lm3 := h.shareRight?_areShare a b
      simpa [lm2] using lm3
    · simp
      rewrite [h.shareLeft?_areShare _ _] at lm1
      rewrite [h.shareRight?_areShare _ _] at lm2
      constructor
      · intro lm3
        refine ⟨?_, ?_⟩
        · exact h.areShare_leftUnique lm3 lm2
        · exact h.areShare_rightUnique lm3 lm1
      · rintro ⟨lm3, lm4⟩
        subst lm3 lm4
        exact lm1


theorem areShare_eq_false_of_shareRight?_eq_none (h: IsInterleaver s) (a: α) {b: β} (req: s.shareRight? b = .none) : s.areShare a b = .false := by
  have lm1 := h.shareRight?_areShare a b
  simpa [req] using lm1

theorem areShare_eq_false_of_shareLeft?_eq_none (h: IsInterleaver s) {a: α} (b: β) (req: s.shareLeft? a = .none) : s.areShare a b = .false := by
  have lm1 := h.shareLeft?_areShare a b
  simpa [req] using lm1

end IsInterleaver

structure Interleaver (α β: Type*) extends toStruct: InterleaverStruct α β where
  valid: IsInterleaver toStruct

namespace Interleaver

variable {α β: Type*}

@[ext]
protected theorem ext {α β: Type*} {il1 il2: Interleaver α β} (req: ∀a b, il1.areShare a b = il2.areShare a b) : il1 = il2 := by
  rcases il1 with ⟨⟨⟨sl1, sr1⟩, rel1⟩, lm1⟩
  rcases il2 with ⟨⟨⟨sl2, sr2⟩, rel2⟩, lm2⟩
  simp at ⊢ req
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply funext
    intro a
    specialize req a
    conv at req => ext; rewrite [Bool.eq_iff_iff, ← lm1.shareLeft?_areShare a _, ← lm2.shareLeft?_areShare a _]; simp
    rcases lm3: sl1 a with _ | ⟨b⟩
    · simp [lm3, ← Option.eq_none_iff_forall_ne_some] at req
      exact req.symm
    · specialize req b
      exact (req.mp lm3).symm
  · apply funext
    intro b
    replace req a := req a b
    conv at req => ext; rewrite [Bool.eq_iff_iff, ← lm1.shareRight?_areShare _ b, ← lm2.shareRight?_areShare _ b]; simp
    rcases lm3: sr1 b with _ | ⟨a⟩
    · simp [lm3, ← Option.eq_none_iff_forall_ne_some] at req
      exact req.symm
    · specialize req a
      exact (req.mp lm3).symm
  · simpa [funext_iff] using req

@[ext]
protected theorem ext_left {α β: Type*} {il1 il2: Interleaver α β} (req: ∀a, il1.shareLeft? a = il2.shareLeft? a) : il1 = il2 := by
  apply Interleaver.ext
  intro x1 x2
  rw [Bool.eq_iff_iff]
  rw [← il1.valid.shareLeft?_areShare, ← il2.valid.shareLeft?_areShare]
  specialize req x1
  simp [req]

@[ext]
protected theorem ext_right {α β: Type*} {il1 il2: Interleaver α β} (req: ∀a, il1.shareRight? a = il2.shareRight? a) : il1 = il2 := by
  apply Interleaver.ext
  intro x1 x2
  rw [Bool.eq_iff_iff]
  rw [← il1.valid.shareRight?_areShare, ← il2.valid.shareRight?_areShare]
  specialize req x2
  simp [req]

/-
  constructor
  · intro lm1
     at lm1
-/

def share? (il: Interleaver α β) (x: Option α) : Option β := x.bind il.shareLeft?


theorem share?_injective : Function.Injective (share?: Interleaver α β → _) := by
  intro il1 il2 lm1
  apply Interleaver.ext
  intro a b
  rewrite [funext_iff] at lm1
  rewrite [Bool.eq_iff_iff, ← il1.valid.shareLeft?_areShare a b, ← il2.valid.shareLeft?_areShare a b]
  specialize lm1 (.some a)
  simp [share?] at lm1
  rw [lm1]


protected def id [DecidableEq α] : Interleaver α α where
  areShare x1 x2 := decide (x1 = x2)
  shareLeft? x := .some x
  shareRight? x := .some x
  valid := by
    refine .mk ?_ ?_
    · simp
    · simp [Eq.comm]

protected def symm (il: Interleaver α β) : Interleaver β α where
  areShare := flip il.areShare
  shareLeft? := il.shareRight?
  shareRight? := il.shareLeft?
  valid := by
    refine .mk ?_ ?_
    · intro a b
      simp [flip]
      exact il.valid.shareRight?_areShare b a
    · intro a b
      simp [flip]
      exact il.valid.shareLeft?_areShare b a


protected def comp [DecidableEq β] {γ: Type*} (il1: Interleaver α β) (il2: Interleaver β γ) : Interleaver α γ where
  areShare a c :=
    match il1.shareLeft? a, il2.shareRight? c with
    | .some b1, .some b2 => decide (b1 = b2)
    | _,  _ => false
  shareLeft? a := il1.shareLeft? a |> il2.share?
  shareRight? c := il2.shareRight? c |> il1.symm.share?
  valid := by
    refine .mk ?_ ?_
    · intro a c
      simp
      rcases lm1: il1.shareLeft? a with _ | ⟨b1⟩
      · simp [share?]
      · rcases lm2: il2.shareRight? c with _ | ⟨b2⟩
        · simp [share?]
          have lm3 b := @il2.valid.shareLeft?_eq_some_iff_shareRight?_eq_some _ _ _ b c
          simp [lm2] at lm3
          exact lm3 b1
        · simp [share?]
          rewrite [← il2.valid.shareLeft?_eq_some_iff_shareRight?_eq_some] at lm2
          simp only [il2.valid.shareLeft?_areShare] at lm2 ⊢
          constructor
          · intro lm3
            exact il2.valid.areShare_leftUnique lm3 lm2
          · intro lm3
            subst lm3
            exact lm2
    · simp [share?, Interleaver.symm]
      intro a c
      rcases lm1: il2.shareRight? c with _ | ⟨b1⟩
      · simp
      · simp
        rcases lm2: il1.shareLeft? a with _ | ⟨b2⟩
        · simp
          rw [← il1.valid.shareLeft?_eq_some_iff_shareRight?_eq_some]
          simp [lm2]
        · simp
          rw [← il1.valid.shareLeft?_eq_some_iff_shareRight?_eq_some]
          simp [lm2]

theorem id_comp [DecidableEq α] (il: Interleaver α β) : Interleaver.id.comp il = il := by
  apply Interleaver.ext
  intro a b
  dsimp [Interleaver.comp, Interleaver.id]
  rcases lm2: il.shareRight? b with _ | ⟨a2⟩
  · simp
    exact il.valid.areShare_eq_false_of_shareRight?_eq_none a lm2
  · simp
    rw [Bool.eq_iff_iff]
    simp
    rw [← il.valid.shareRight?_areShare]
    simp [lm2]
    exact Eq.comm

theorem comp_id [DecidableEq β] (il: Interleaver α β) : il.comp Interleaver.id = il := by
  apply Interleaver.ext
  intro a b
  dsimp [Interleaver.comp, Interleaver.id]
  rcases lm1: il.shareLeft? a with _ | ⟨b2⟩
  · simp
    exact il.valid.areShare_eq_false_of_shareLeft?_eq_none b lm1
  · simp
    rw [Bool.eq_iff_iff]
    simp
    rw [← il.valid.shareLeft?_areShare]
    simp [lm1]

theorem assoc {T1 T2 T3 T4: Type*} [DecidableEq T2] [DecidableEq T3] (il1: Interleaver T1 T2) (il2: Interleaver T2 T3) (il3: Interleaver T3 T4)
  : (il1.comp il2).comp il3 = il1.comp (il2.comp il3) := by
  symm
  apply Interleaver.ext
  intro t1 t4
  dsimp [Interleaver.comp]
  rcases lm1: il1.shareLeft? t1 with _ | ⟨t2⟩
  · simp [share?]
  · rcases lm2: il3.shareRight? t4 with _ | ⟨t3⟩
    · simp [share?]
    · dsimp [share?, Interleaver.symm]
      rcases lm3: il2.shareLeft? t2 with _ | ⟨t3_2⟩
      · simp
        rcases lm4: il2.shareRight? t3 with _ | ⟨t2_2⟩
        · simp only
        · simp
          intro lm5
          subst lm5
          rewrite [← il2.valid.shareLeft?_eq_some_iff_shareRight?_eq_some] at lm4
          simp [lm4] at lm3
      · rewrite [il2.valid.shareLeft?_eq_some_iff_shareRight?_eq_some] at lm3
        simp
        rw [Bool.eq_iff_iff]
        simp
        rcases lm4: il2.shareRight? t3 with _ | ⟨t2_2⟩
        · simp
          intro lm5
          subst lm5
          simp [lm4] at lm3
        · simp
          rewrite [il2.valid.shareRight?_areShare] at lm3 lm4
          constructor
          · intro lm5
            subst lm5
            exact il2.valid.areShare_rightUnique lm3 lm4
          · intro lm5
            subst lm5
            exact il2.valid.areShare_leftUnique lm3 lm4


theorem id_symm [DecidableEq α] : (Interleaver.id: Interleaver α α).symm = Interleaver.id := by
  apply Interleaver.ext
  intro x1 x2
  dsimp [Interleaver.symm, Interleaver.id, flip]
  simp
  exact Eq.comm

theorem comp_symm [DecidableEq β] {γ: Type*} (il1: Interleaver α β) (il2: Interleaver β γ) : (il1.comp il2).symm = (il2.symm.comp il1.symm) := by
  apply Interleaver.ext
  intro c a
  dsimp [Interleaver.symm, flip, Interleaver.comp]
  rcases lm1: il1.shareLeft? a with _ | ⟨b1⟩
  · simp
  · rcases lm2: il2.shareRight? c with _ | ⟨b2⟩
    · simp
    · simp
      exact Eq.comm

theorem symm_symm (il: Interleaver α β) : il.symm.symm = il := by
  apply Interleaver.ext
  intro _ _
  dsimp [Interleaver.symm]
  simp only [flip_flip]

theorem symm_symm_leftInverse : Function.LeftInverse (Interleaver.symm: Interleaver α β → Interleaver β α) (Interleaver.symm) := by
  intro _
  exact symm_symm _

theorem symm_injective : Function.Injective (Interleaver.symm: Interleaver α β → Interleaver β α) := symm_symm_leftInverse.injective


theorem id_areShare_eq_true_iff_eq [DecidableEq α] {x1 x2: α} : ((Interleaver.id: Interleaver α α).areShare x1 x2 = .true) ↔ (x1 = x2) := by
  dsimp [Interleaver.id]
  simp

@[defeq]
theorem symm_areShare_eq_areShare (il: Interleaver α β) (x1: α) (x2: β) : il.symm.areShare x2 x1 = il.areShare x1 x2 := by
  dsimp [Interleaver.symm, flip]


theorem comp_areShare_eq_true_iff_exists [DecidableEq β] {γ: Type*} (il1: Interleaver α β) (il2: Interleaver β γ) (a: α) (c: γ)
  : ((il1.comp il2).areShare a c = .true) ↔ ∃(b: β), ((il1.areShare a b && il2.areShare b c) = .true) := by
  dsimp [Interleaver.comp]
  rcases lm1: il1.shareLeft? a with _ | ⟨b1⟩
  · simp
    intro b lm2
    have lm3 := il1.valid.areShare_eq_false_of_shareLeft?_eq_none b lm1
    simp [lm3] at lm2
  · rcases lm2: il2.shareRight? c with _ | ⟨b2⟩
    · simp
      intro b lm3
      exact il2.valid.areShare_eq_false_of_shareRight?_eq_none b lm2
    · simp
      constructor
      · intro lm3
        subst lm3
        exists b1
        refine ⟨?_, ?_⟩
        · simpa [il1.valid.shareLeft?_areShare] using lm1
        · simpa [il2.valid.shareRight?_areShare] using lm2
      · rintro ⟨b3, lm3, lm4⟩
        rewrite [il1.valid.shareLeft?_areShare] at lm1
        rewrite [il2.valid.shareRight?_areShare] at lm2
        have lm5 := il1.valid.areShare_rightUnique lm1 lm3
        subst lm5
        have lm5 := il2.valid.areShare_leftUnique lm2 lm4
        subst lm5
        rfl



set_option linter.unusedTactic false in
def ofIndicator [DecidableEq α] (ind: α → Bool) : Interleaver α α :=
  let share (a: α) : Option α := bif ind a then .some a else .none
  {
    shareLeft? := share
    shareRight? := share
    areShare a1 a2 := (decide (a1 = a2)) && ind a1
    valid := by
      constructor <;> (
        subst share
        simp
        intro _ _
        constructor <;> (
          rintro ⟨lm1, lm2⟩
          (try (subst lm2; simp [lm1]))
          <;> (subst lm1; simp [lm2])
        )
      )}

theorem ofIndicator_symm [DecidableEq α] (ind: α → Bool) : (ofIndicator ind).symm = (ofIndicator ind) := by
  apply Interleaver.ext
  intro _ _
  dsimp [Interleaver.symm_areShare_eq_areShare, ofIndicator]
  rw [Bool.eq_iff_iff]
  simp
  constructor
  · rintro ⟨lm1, lm2⟩
    subst lm1
    simp [lm2]
  · rintro ⟨lm1, lm2⟩
    subst lm1
    simp [lm2]

theorem ofIndicator_injective [DecidableEq α] : Function.Injective (ofIndicator: (α → Bool) → _) := by
  intro ind1 ind2 lm1
  apply funext
  intro x
  conv at lm1 =>
    rw [Interleaver.ext_iff]
    ext; ext
    dsimp [ofIndicator]
    rw [Bool.eq_iff_iff]
    simp
  exact lm1 x x rfl

theorem comp_symm_eq_ofIndicator_isSharableLeft [DecidableEq α] [DecidableEq β] (il: Interleaver α β) : il.comp il.symm = (ofIndicator il.isSharableLeft) := by
  apply Interleaver.ext_left
  intro x
  dsimp [ofIndicator, Interleaver.comp, share?, Interleaver.symm]
  generalize lm1: il.shareLeft? x = x2
  rcases x2 with _ | ⟨x2⟩
  · simp [Sharer.isSharableLeft]
    exact lm1
  · have lm2 := il.valid.shareLeft?_eq_some_iff_shareRight?_eq_some.mp lm1
    simp [lm2, Sharer.isSharableLeft, lm1]

theorem symm_comp_eq_ofIndicator_isSharableRight [DecidableEq α] [DecidableEq β] (il: Interleaver α β) : il.symm.comp il = (ofIndicator il.isSharableRight) := by
  have lm1 := comp_symm_eq_ofIndicator_isSharableLeft il.symm
  conv at lm1 =>
    simp [Interleaver.symm_symm]
    rhs
    unfold Sharer.isSharableLeft
    dsimp [Interleaver.symm]
  rw [lm1, ofIndicator_injective.eq_iff]
  unfold Sharer.isSharableRight
  rfl


/-
def prod {α1 β1 α2 β2: Type*} (il1: Interleaver α1 β1) (il2: Interleaver α2 β2) : Interleaver (α1 × α2) (β1 × β2) where
  shareLeft?
    | ⟨a1, a2⟩ =>
      match il1.shareLeft? a1, il2.shareLeft? a2 with
      | .some b1, .some b2 => .some ⟨b1, b2⟩
      | _,  _ => .none
  shareRight?
    | ⟨b1, b2⟩ =>
      match il1.shareRight? b1, il2.shareRight? b2 with
      | .some a1, .some a2 => .some ⟨a1, a2⟩
      | _, _ => .none
  areShare
    | ⟨a1, a2⟩, ⟨b1, b2⟩ => (il1.areShare a1 b1) && (il2.areShare a2 b2)
  valid := by
    constructor
    <;> (simp; intro a1 a2 b1 b2)
    · have lm1 := il1.valid.shareLeft?_areShare a1
      have lm2 := il2.valid.shareLeft?_areShare a2
      rcases lm3: il1.shareLeft? a1 with _ | ⟨b1_1⟩
      · simp
        have lm4 := il1.valid.areShare_eq_false_of_shareLeft?_eq_none b1 lm3
        simp [lm4]
      · rcases lm4: il2.shareLeft? a2 with _ | ⟨b2_1⟩
        · simp
          have lm5 := il2.valid.areShare_eq_false_of_shareLeft?_eq_none b2 lm4
          simp [lm5]
        · simp
          refine and_congr ?_ ?_
          · constructor
            · intro lm5
              subst lm5
              exact (lm1 b1_1).mp lm3
            · intro lm5
-/
/-
      by_cases lm3: il1.areShare a1 b1 = true
      · simp [lm3] at lm1 ⊢
        simp [lm1]
        by_cases lm4: il2.areShare a2 b2 = true
        · simp [lm4] at lm2 ⊢
          simp [lm2]
        · simp [lm4] at lm2 ⊢
-/




/-
theorem symm_comp_self_comp [DecidableEq α] [DecidableEq β] {γ: Type*} (il1: Interleaver α β) (il2: Interleaver β γ) : (il1.symm.comp il1).comp il2 = il2 := by
  apply Interleaver.ext
  intro b c
  rw [Bool.eq_iff_iff]
  simp [comp_areShare_eq_true_iff_exists]
  dsimp [symm_areShare_eq_areShare]
  constructor
  · rintro ⟨b1, ⟨a1, lm1, lm2⟩, lm3⟩
    have lm4 := il1.valid.areShare_rightUnique lm1 lm2
    subst lm4
    exact lm3
  · intro lm1
    exists b
    refine ⟨?_, lm1⟩
    simp
-/
    --exists a
    --simp
/-
  dsimp [Interleaver.id]
  rw [Bool.eq_iff_iff]
  simp
  rw [comp_areShare_eq_true_iff_exists]
  dsimp [symm_areShare_eq_areShare]
  simp
-/
/-
  constructor
  · rintro ⟨a, lm1, lm2⟩
    exact il.valid.areShare_rightUnique lm1 lm2
  · intro lm1
    subst lm1
    simp
-/

end Interleaver


end Nemonuri

end
