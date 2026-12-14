module


public import Nemonuri.Interleaver.Basic
public import Mathlib.Logic.Relation


@[expose] public section

set_option autoImplicit false


namespace Nemonuri.Interleaver

variable {α β: Type*}

inductive SumRelGen (il: Interleaver α β) : (α ⊕ β) → (α ⊕ β) → Prop where
  | rel (a: α) (b: β) : (il.areShare a b = .true) → SumRelGen il (.inl a) (.inr b)

def AreInterleaving (il: Interleaver α β) : (α ⊕ β) → (α ⊕ β) → Prop := Relation.EqvGen il.SumRelGen

@[defeq]
theorem areInterleaving_def {il: Interleaver α β} : il.AreInterleaving = Relation.EqvGen il.SumRelGen := rfl

namespace AreInterleaving

theorem equivalence (il: Interleaver α β) : Equivalence (il.AreInterleaving) := Relation.EqvGen.is_equivalence _

theorem eq_or_rel_exists {s1 s2: (α ⊕ β)} {il: Interleaver α β} (h: il.AreInterleaving s1 s2) : (s1 = s2) ∨ (∃l r, (il.areShare l r = .true) ∧ ((s1 = .inl l ∧ s2 = .inr r) ∨ (s1 = .inr r ∧ s2 = .inl l))) := by
  dsimp [areInterleaving_def] at h
  induction h with
  | rel x y lm1 =>
    rcases lm1 with ⟨l, r, lm1⟩
    right
    exists l
    exists r
    simpa using lm1
  | refl x =>
    left
    rfl
  | symm s1 s2 _ lm1 =>
    rcases lm1 with lm1 | lm1
    · left
      exact lm1.symm
    · cases s1 <;> cases s2
      <;> (simp at ⊢ lm1)
      <;> (rename_i l r _)
      · exists l
        exists r
      · revert lm1
        simp
        intro l1 r1 lm1 lm2 lm3
        subst lm2 lm3
        exact lm1
  | trans s1 s2 s3 _ _ lm1 lm2 =>
    rcases s1 with l1 | r1
    <;> rcases s2 with l2 | r2
    <;> rcases s3 with l3 | r3
    <;> (simp at ⊢ lm1 lm2)
    <;> try subst lm1
    <;> try subst lm2
    · rfl
    · assumption
    · revert lm2
      simp
      intro _ _ lm4 lm2 lm3
      subst lm2 lm3
      exact il.valid.areShare_leftUnique lm1 lm4
    · subst lm2
      assumption
    · subst lm2
      assumption
    · revert lm1
      simp
      intro _ _ lm1 lm3 lm4
      subst lm3 lm4
      exact il.valid.areShare_rightUnique lm1 lm2
    · assumption
    · rfl


@[reducible]
def setoidOf (il: Interleaver α β) : Setoid (α ⊕ β) where
  r := il.AreInterleaving
  iseqv := equivalence il


end AreInterleaving


def Interleaved (il: Interleaver α β) : Type _ := Quotient (AreInterleaving.setoidOf il)

@[defeq]
theorem interleaved_def {il: Interleaver α β} : il.Interleaved = Quotient (AreInterleaving.setoidOf il) := rfl

namespace Interleaved

variable {il: Interleaver α β}

def ofSum (s: α ⊕ β) : il.Interleaved := Quotient.mk (AreInterleaving.setoidOf il) s

def ofLeft (l: α) : il.Interleaved := .ofSum (.inl l)

def ofRight (r: β) : il.Interleaved := .ofSum (.inr r)

@[elab_as_elim]
protected theorem ind
  {motive: il.Interleaved → Prop}
  (ofLeft: (l: α) → motive (ofLeft l))
  (ofRight: (r: β) → motive (ofRight r))
  (t: il.Interleaved)
  : motive t := by
  dsimp [interleaved_def] at t
  cases t using Quotient.ind
  rename_i s
  rcases s with ⟨l⟩ | ⟨r⟩
  · exact ofLeft l
  · exact ofRight r

variable (il) in
def lift {T: Sort*} (f: (α ⊕ β) → T) (req: ∀(l: α) (r: β), (il.areShare l r = .true) → f (.inl l) = f (.inr r)) (ild: il.Interleaved) : T :=
  let aux req0 := Quotient.lift f req0 ild
  aux (by
    subst aux
    intro s1 s2 lm1
    change il.AreInterleaving s1 s2 at lm1
    replace lm1 := lm1.eq_or_rel_exists
    rcases s1 with l1 | r1
    <;> rcases s2 with l2 | r2
    <;> simp at lm1 ⊢
    · subst lm1
      rfl
    · exact req l1 r2 lm1
    · revert lm1
      simp
      intro _ _ lm1 lm2 lm3
      subst lm2 lm3
      symm
      exact req l2 r1 lm1
    · subst lm1
      rfl)


def liftOn (ild: il.Interleaved) {T: Sort*} (f: (α ⊕ β) → T) (req: ∀(l: α) (r: β), (il.areShare l r = .true) → f (.inl l) = f (.inr r)) : T :=
  lift il f req ild


variable (il) in
def interleave {T: Sort*} (fl: α → T) (fr: β → T) (req: ∀(l: α) (r: β), (il.areShare l r = .true) → fl l = fr r) (ild: il.Interleaved) : T :=
  ild.liftOn (fun s => match s with | .inl l => fl l | .inr r => fr r) req

def interleaveOn (ild: il.Interleaved) {T: Sort*} (fl: α → T) (fr: β → T) (req: ∀(l: α) (r: β), (il.areShare l r = .true) → fl l = fr r) : T :=
  interleave il fl fr req ild

section

variable {T: Sort*} {fl: α → T} {fr: β → T} {req: ∀(l: α) (r: β), (il.areShare l r = .true) → fl l = fr r}

@[defeq, simp]
theorem interleaveOn_ofLeft {l: α} : (.ofLeft l: il.Interleaved).interleaveOn fl fr req = fl l := by
  dsimp [interleaveOn, interleave, liftOn, lift, ofLeft, ofSum]
  rfl

@[defeq, simp]
theorem interleaveOn_ofRight {r: β} : (.ofRight r: il.Interleaved).interleaveOn fl fr req = fr r := by
  dsimp [interleaveOn, interleave, liftOn, lift, ofLeft, ofSum]
  rfl

end

def isLeft (ild: il.Interleaved) : Bool := ild.interleaveOn (fun l => il.shareLeft? l |>.isSome) (fun _ => .true) (by
    intro l r lm1
    apply Option.isSome_iff_exists.mpr
    rewrite [← il.valid.shareLeft?_areShare] at lm1
    exists r)

def isRight (ild: il.Interleaved) : Bool := ild.interleaveOn (fun _ => .true) (fun r => il.shareRight? r |>.isSome) (by
    intro l r lm1
    symm
    apply Option.isSome_iff_exists.mpr
    rewrite [← il.valid.shareRight?_areShare] at lm1
    exists l)

end Interleaved



end Nemonuri.Interleaver

end
