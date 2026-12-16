module

public import Nemonuri.Interleaver.Multivariate.Box
public import Nemonuri.Interleaver.Interleaved


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.MvInterleaver

universe u

variable {cats: List (Interleaver.Cat.{u})}

inductive AreInterleaving (mvil: MvInterleaver cats) (box1 box2: Box cats) : Prop
  | rel (idx1 idx2: Fin2 cats.length) (x1: cats.get2 idx1) (x2: cats.get2 idx2) (req1: (mvil.get idx1 idx2).areShare x1 x2 = .true)
        (req2: box1 = .ofDepth cats idx1 x1) (req3: box2 = .ofDepth cats idx2 x2)


namespace AreInterleaving

variable {mvil: MvInterleaver cats}

variable (mvil) in
@[refl]
protected theorem refl (box: Box cats) : mvil.AreInterleaving box box := by
  refine .rel box.fixedDepth box.fixedDepth box.getFixed box.getFixed ?_ box.ofDepth_eta.symm box.ofDepth_eta.symm
  · rw [mvil.get_refl_eq_id box.fixedDepth]
    dsimp [Interleaver.id]
    simp


variable {box1 box2: Box cats}


protected theorem symm (h: AreInterleaving mvil box1 box2) : mvil.AreInterleaving box2 box1 := by
  rcases h with ⟨idx1, idx2, x1, x2, lm1, lm2, lm3⟩
  refine .rel idx2 idx1 x2 x1 ?_ lm3 lm2
  · rw [← mvil.get_symm idx1 idx2]
    dsimp [Interleaver.symm, flip]
    exact lm1


protected theorem trans {box3: Box cats} (h1: AreInterleaving mvil box1 box2) (h2: AreInterleaving mvil box2 box3) : AreInterleaving mvil box1 box3 := by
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

variable (mvil) in
theorem equivalence : Equivalence (mvil.AreInterleaving) where
  refl := AreInterleaving.refl mvil
  symm h := h.symm
  trans h1 h2 := h1.trans h2

variable (mvil) in
@[reducible]
def setoidOf : Setoid (Box cats) where
  r := mvil.AreInterleaving
  iseqv := equivalence mvil


end AreInterleaving


def Interleaved (mvil: MvInterleaver.{u} cats) : Type (u+1) := Quotient (AreInterleaving.setoidOf mvil)

@[defeq]
theorem interleaved_def {mvil: MvInterleaver cats} : mvil.Interleaved = Quotient (AreInterleaving.setoidOf mvil) := rfl

def CanInterleave (mvil: MvInterleaver.{u} cats) {T: Sort*} (f: (idx: Fin2 cats.length) → (x: cats.get2 idx) → T) : Prop :=
  ∀⦃idx1 idx2: Fin2 cats.length⦄ ⦃x1: cats.get2 idx1⦄ ⦃x2: cats.get2 idx2⦄, ((mvil.get idx1 idx2).areShare x1 x2 = .true) → f idx1 x1 = f idx2 x2

@[defeq]
theorem canInterleave_def {mvil: MvInterleaver.{u} cats} {T: Sort*} {f: (idx: Fin2 cats.length) → (x: cats.get2 idx) → T}
  : mvil.CanInterleave f = (∀(idx1 idx2: Fin2 cats.length) (x1: cats.get2 idx1) (x2: cats.get2 idx2), ((mvil.get idx1 idx2).areShare x1 x2 = .true) → f idx1 x1 = f idx2 x2) :=
  rfl

namespace Interleaved

variable {mvil: MvInterleaver cats}

def ofBox (box: Box cats) : mvil.Interleaved := Quotient.mk (AreInterleaving.setoidOf mvil) box

def ofDepth (idx: Fin2 cats.length) (x: cats.get2 idx) : mvil.Interleaved := Interleaved.ofBox (Box.ofDepth cats idx x)

@[elab_as_elim]
protected theorem ind
  {motive: mvil.Interleaved → Prop}
  (ofDepth: (idx: Fin2 cats.length) → (x: cats.get2 idx) → motive (.ofDepth idx x))
  (t: mvil.Interleaved)
  : motive t := by
  dsimp [interleaved_def] at t
  cases t using Quotient.ind
  rename_i box
  cases box using Box.recOfDepthOn
  rename_i idx x
  specialize ofDepth idx x
  dsimp [Interleaved.ofDepth, Interleaved.ofBox] at ofDepth
  exact ofDepth

variable (mvil) in
def lift {T: Sort*} (f: Box cats → T)
  (req: ∀(idx1 idx2: Fin2 cats.length) (x1: cats.get2 idx1) (x2: cats.get2 idx2), ((mvil.get idx1 idx2).areShare x1 x2 = .true) → f (.ofDepth cats idx1 x1) = f (.ofDepth cats idx2 x2))
  (ild: mvil.Interleaved) : T :=
  let aux req0 := Quotient.lift f req0 ild
  aux (by
    subst aux
    intro box1 box2 lm1
    change mvil.AreInterleaving box1 box2 at lm1
    rcases lm1 with ⟨idx1, idx2, x1, x2, lm1, lm2, lm3⟩
    subst lm2 lm3
    exact req idx1 idx2 x1 x2 lm1)

def liftOn (ild: mvil.Interleaved) {T: Sort*} (f: Box cats → T) (req: ∀(idx1 idx2: Fin2 cats.length) (x1: cats.get2 idx1) (x2: cats.get2 idx2), ((mvil.get idx1 idx2).areShare x1 x2 = .true) → f (.ofDepth cats idx1 x1) = f (.ofDepth cats idx2 x2)) : T :=
  lift mvil f req ild

variable (mvil) in
def interleave {T: Sort*} (f: (idx: Fin2 cats.length) → (x: cats.get2 idx) → T) (req: mvil.CanInterleave f) (ild: mvil.Interleaved) : T :=
  ild.liftOn (fun box => f box.fixedDepth box.getFixed) (by
    intro idx1 idx2 x1 x2 lm1
    have lm2 := req lm1
    calc
      _ = f idx1 x1 := by
        congr
        · exact Box.ofDepth_fixedDepth cats idx1 x1
        · exact Box.ofDepth_getFixed cats idx1 x1
      _ = _ := lm2
      f idx2 x2 = _ := by
        congr
        · symm; exact Box.ofDepth_fixedDepth cats idx2 x2
        · symm; exact Box.ofDepth_getFixed cats idx2 x2)

def interleaveOn {T: Sort*} (ild: mvil.Interleaved) (f: (idx: Fin2 cats.length) → (x: cats.get2 idx) → T) (req: mvil.CanInterleave f) : T :=
  interleave mvil f req ild


/-
def depths (ild: mvil.Interleaved) : List (Fin2 cats.length) :=
  match cats with
  | [] => []
  | _::cats => go ild cats.length Fin2.fz []
  where
    go (ild: mvil.Interleaved) (n: ℕ) (idx: Fin2 (n+1)) (idxs: List (Fin2 (n+1))) : List (Fin2 (n+1)) :=
      match idx with
      | Fin2.fz =>
-/



end Interleaved

end Nemonuri.MvInterleaver

end
