module


public import Nemonuri.Interleaver.Cat
public import Nemonuri.Data.List.BuildStep

@[expose] public section

set_option autoImplicit false


namespace Nemonuri

universe u

inductive Box : List (Interleaver.Cat.{u}) → Type (u+1) where
  | fix (cat: Interleaver.Cat) (x: cat) (cats: List (Interleaver.Cat)) : Box (cat::cats)
  | intro (cat: Interleaver.Cat) (cats: List (Interleaver.Cat)) : Box cats → Box (cat::cats)

namespace Box

def fixedDepth {cats: List (Interleaver.Cat.{u})} (box: Box cats) : Fin2 cats.length :=
  match box with
  | .fix cat _ cats => Fin2.fz
  | .intro cat cats box => box.fixedDepth.fs

def fixedHeight {cats: List (Interleaver.Cat.{u})} (box: Box cats) : Fin2 cats.length :=
  match box with
  | .fix cat _ cats => Fin2.last
  | .intro cat cats box => box.fixedHeight.castSucc

theorem fixedHeight_rev_eq_fixedDepth {cats: List (Interleaver.Cat.{u})} (box: Box cats) : box.fixedHeight.rev = box.fixedDepth := by
  rcases box with _ | ⟨_,_,box⟩
  · dsimp [fixedHeight, fixedDepth]
    exact Fin2.rev_last
  · dsimp [fixedHeight, fixedDepth]
    simp
    exact box.fixedHeight_rev_eq_fixedDepth


section FixedCatSection

variable {cats: List (Interleaver.Cat.{u})}

def FixedCat (box: Box cats) : Interleaver.Cat := cats.get2 (box.fixedDepth)

@[defeq]
theorem fixedCat_def (box: Box cats) : box.FixedCat = cats.get2 (box.fixedDepth) := rfl

theorem fixedCat_eq_fixedHeight_rev (box: Box cats) : box.FixedCat = cats.get2 (box.fixedHeight.rev) := by
  dsimp [fixedCat_def]
  apply congrArg _
  exact box.fixedHeight_rev_eq_fixedDepth.symm

@[defeq]
theorem fix_fixedCat_eq_head {cat: Interleaver.Cat} {x: cat} : (fix cat x cats).FixedCat = cat := by
  dsimp [fixedCat_def, fixedDepth]

@[defeq]
theorem intro_fixedCat_eq {cat: Interleaver.Cat} (box: Box cats) : (intro cat cats box).FixedCat = box.FixedCat := by
  dsimp [fixedCat_def, fixedDepth]

end FixedCatSection

def getFixed {cats: List (Interleaver.Cat.{u})} (box: Box cats) : box.FixedCat :=
  match box with
  | .fix cat x cats => x
  | .intro cat cats box => box.getFixed

@[defeq]
theorem intro_getFixed {cat: Interleaver.Cat} {cats: List (Interleaver.Cat.{u})} (box: Box cats) : (intro cat cats box).getFixed = box.getFixed := by
  conv => lhs; dsimp [getFixed]


def ofDepth (cats: List (Interleaver.Cat.{u})) (idx: Fin2 cats.length) (x: cats.get2 idx) : Box cats :=
  match cats, idx with
  | cat::cats, Fin2.fz => .fix cat x cats
  | cat::cats, Fin2.fs idx => .intro cat cats (ofDepth cats idx x)

theorem ofDepth_fixedDepth (cats: List (Interleaver.Cat.{u})) (idx: Fin2 cats.length) (x: cats.get2 idx) : (ofDepth cats idx x).fixedDepth = idx := by
  rcases cats with _ | _
  · exact idx.toFin.elim0
  · rcases idx with _ | ⟨idx⟩
    · simp [ofDepth, fixedDepth]
    · simp [ofDepth, fixedDepth]
      exact ofDepth_fixedDepth _ _ _


theorem ofDepth_getFixed (cats: List (Interleaver.Cat.{u})) (idx: Fin2 cats.length) (x: cats.get2 idx) : (ofDepth cats idx x).getFixed ≍ x := by
  rcases cats with _ | ⟨cat, cats⟩
  · exact idx.toFin.elim0
  · dsimp at idx
    have (eq := lm1) box := ofDepth (cat :: cats) idx x
    rw [← lm1]
    rcases idx with _ | ⟨idx⟩
    · simp [ofDepth] at lm1
      subst lm1
      dsimp [getFixed]
      rfl
    · simp [ofDepth] at lm1
      subst lm1
      dsimp [getFixed]
      exact ofDepth_getFixed cats idx x

theorem ofDepth_getFixed_cast (cats: List (Interleaver.Cat.{u})) (idx: Fin2 cats.length) (x: cats.get2 idx) (req: (ofDepth cats idx x).FixedCat.carrier = (cats.get2 idx).carrier)
  : cast req (ofDepth cats idx x).getFixed = x := by
  rw [cast_eq_iff_heq]
  exact ofDepth_getFixed _ _ _


@[ext]
protected theorem ext {cats: List (Interleaver.Cat.{u})} {box1 box2: Box cats} (req1: box1.fixedDepth = box2.fixedDepth) (req2: box1.getFixed ≍ box2.getFixed) : box1 = box2 := by
  rcases box1 <;> rcases box2
  · dsimp [getFixed] at req2
    simp
    apply eq_of_heq
    exact req2
  · dsimp [fixedDepth] at req1
    simp only [reduceCtorEq] at req1
  · dsimp [fixedDepth] at req1
    simp only [reduceCtorEq] at req1
  · simp [fixedDepth] at req1
    simp [getFixed] at req2
    simp
    exact Box.ext req1 req2

theorem ofDepth_eta {cats: List (Interleaver.Cat.{u})} (box: Box cats) : (ofDepth cats box.fixedDepth box.getFixed) = box := by
  refine Box.ext ?_ ?_
  · exact ofDepth_fixedDepth _ _ _
  · exact ofDepth_getFixed _ _ _


theorem ofDepth_eq_iff {cats: List (Interleaver.Cat.{u})} {idx1 idx2: Fin2 cats.length} {x1: cats.get2 idx1} {x2: cats.get2 idx2}
  : (ofDepth cats idx1 x1 = ofDepth cats idx2 x2) ↔ (idx1 = idx2 ∧ x1 ≍ x2) := by
  conv => lhs; rw [Box.ext_iff]; simp [ofDepth_fixedDepth]
  simp only [and_congr_right_iff]
  intro lm1
  subst lm1
  constructor
  · intro lm1
    replace lm1 := (ofDepth_getFixed cats idx1 x1).symm.trans lm1
    exact lm1.trans (ofDepth_getFixed cats idx1 x2)
  · intro lm1
    simp only [heq_eq_eq] at lm1
    subst lm1
    rfl




@[elab_as_elim]
def recOfDepth.{um} {cats: List (Interleaver.Cat.{u})}
  {motive: Box cats → Sort um}
  (ofDepth: (idx: Fin2 cats.length) → (x: cats.get2 idx) → motive (.ofDepth cats idx x))
  (t: Box cats)
  : motive t :=
  ofDepth t.fixedDepth t.getFixed |> cast (congrArg _ t.ofDepth_eta)

@[elab_as_elim]
def recOfDepthOn.{um} {cats: List (Interleaver.Cat.{u})}
  {motive: Box cats → Sort um} (t: Box cats) (ofDepth: (idx: Fin2 cats.length) → (x: cats.get2 idx) → motive (.ofDepth cats idx x))
  : motive t :=
  recOfDepth ofDepth t


section

universe um

variable {cats: List (Interleaver.Cat.{u})} {motive0: Box cats → Sort um}
         (ofDepth0: (idx: Fin2 cats.length) → (x: cats.get2 idx) → motive0 (.ofDepth cats idx x))


theorem ofDepth_recOfDepth (idx0: Fin2 cats.length) (x0: cats.get2 idx0)
  : recOfDepth ofDepth0 (.ofDepth cats idx0 x0) = ofDepth0 idx0 x0 := by
  dsimp [recOfDepth]
  rw [cast_eq_iff_heq]
  have lm1 := ofDepth_fixedDepth cats idx0 x0
  have lm2 := ofDepth_getFixed cats idx0 x0
  congr

end




def shuffle {cats: List (Interleaver.Cat.{u})} (perm: Equiv.Perm (Fin2 cats.length)) (box: Box cats) : Box (cats.shuffleOfPerm perm) := by
  cases box using recOfDepthOn
  rename_i idx x
  exact Box.ofDepth (cats.shuffleOfPerm perm) ((perm.symm idx).cast (List.shuffleOfPerm_length |>.symm)) (x |> cast (by {simp [List.shuffleOfPerm_get2]}))

theorem shuffle_fixedDepth_cast {cats: List (Interleaver.Cat.{u})} (perm: Equiv.Perm (Fin2 cats.length)) (box: Box cats)
  : (shuffle perm box).fixedDepth.cast (by simp [List.shuffleOfPerm_length]) = (perm.symm box.fixedDepth) := by
  generalize lm1: shuffle perm box = box2
  cases box2 using recOfDepthOn
  rename_i idx2 x2
  simp [ofDepth_fixedDepth]
  cases box using recOfDepthOn
  rename_i idx x
  simp [ofDepth_fixedDepth]
  conv at lm1 =>
    simp [shuffle, recOfDepthOn, ofDepth_recOfDepth]
    rw [ofDepth_eq_iff]
  rcases lm1 with ⟨lm1, lm2⟩
  simp [← lm1]

theorem shuffle_fixedDepth {cats: List (Interleaver.Cat.{u})} (perm: Equiv.Perm (Fin2 cats.length)) (box: Box cats)
  : (shuffle perm box).fixedDepth = (perm.symm box.fixedDepth).cast (by simp [List.shuffleOfPerm_length]) := by
  rw [← shuffle_fixedDepth_cast]
  simp


theorem shuffle_fixedCat {cats: List (Interleaver.Cat.{u})} (perm: Equiv.Perm (Fin2 cats.length)) (box: Box cats)
  : (shuffle perm box).FixedCat = box.FixedCat := by
  dsimp [fixedCat_def]
  simp [shuffle_fixedDepth, List.shuffleOfPerm_get2]

theorem shuffle_getFixed {cats: List (Interleaver.Cat.{u})} (perm: Equiv.Perm (Fin2 cats.length)) (box: Box cats)
  : (shuffle perm box).getFixed ≍ box.getFixed := by
  generalize lm2: shuffle perm box = box2
  cases box2 using recOfDepthOn
  rename_i idx2 x2
  rw! [ofDepth_getFixed]
  simp
  cases box using recOfDepthOn
  rename_i idx x
  rw! [ofDepth_getFixed]
  simp
  conv at lm2 =>
    rewrite [Box.ext_iff]
    simp [shuffle_fixedDepth, ofDepth_fixedDepth]
    rhs
    rw! [ofDepth_getFixed]
    simp
  rcases lm2 with ⟨lm2, lm3⟩
  refine lm3.symm.trans ?_
  clear lm3
  dsimp [shuffle, recOfDepthOn]
  rw [ofDepth_recOfDepth]
  rw! [ofDepth_getFixed]
  simp



def followPath {cats1 cats2: List (Interleaver.Cat.{u})} (path: cats1.BuildPath cats2) (box: Box cats1) : Box cats2 :=
  let ⟨qpath⟩ := path
  match qpath with
  | .nil => box
  | .cons qpath (.cons cat) => (followPath ⟨qpath⟩ box).intro cat
  | .cons qpath (.shuffle perm _ lm1) => (followPath ⟨qpath⟩ box) |> shuffle perm |> cast (congrArg _ lm1.symm)

theorem followPath_fixedCat {cats1 cats2: List (Interleaver.Cat.{u})} (path: cats1.BuildPath cats2) (box: Box cats1)
  : (followPath path box).FixedCat = box.FixedCat := by
  rcases path with ⟨qpath⟩
  rcases qpath with _ | ⟨qpath, step⟩
  · simp [followPath]
  · rcases step with _ | ⟨_,_,lm1⟩
    · simp [followPath, intro_fixedCat_eq]
      exact followPath_fixedCat _ _
    · dsimp at lm1
      subst lm1
      unfold followPath
      simp [shuffle_fixedCat]
      exact followPath_fixedCat _ _


theorem followPath_getFixed {cats1 cats2: List (Interleaver.Cat.{u})} (path: cats1.BuildPath cats2) (box: Box cats1)
  : (followPath path box).getFixed ≍ box.getFixed := by
  have (eq := lm2) box2 := followPath path box
  rw [← lm2] at ⊢
  rcases path with ⟨qpath⟩
  rcases qpath with _ | ⟨qpath, step⟩
  · simp [followPath] at lm2
    subst lm2
    rfl
  · rcases step with _ | ⟨_,_,lm1⟩
    · simp [followPath] at lm2
      subst lm2
      simp [intro_getFixed]
      exact followPath_getFixed _ _
    · dsimp at lm1
      subst lm1
      conv at lm2 =>
        unfold followPath
        simp
      subst lm2
      rw! [shuffle_getFixed]
      simp
      exact followPath_getFixed _ _
  termination_by sizeOf path
  decreasing_by
    · simp
      rename_i lm3 _ _ _ _ _
      simp at lm3
      simp [lm3]
      apply Nat.zero_lt_of_ne_zero
      simp
    · simp
      rename_i lm3 _ _ _ _ _ _ _
      simp at lm3
      simp [lm3]
      apply Nat.zero_lt_of_ne_zero
      simp





/-
theorem shuffle_fixedCat {cats: List (Interleaver.Cat.{u})} (perm: Equiv.Perm (Fin2 cats.length)) (box: Box cats)
  : (shuffle perm box).FixedCat = box.FixedCat := by
  cases lm1: box using recOfDepthOn
  rename_i idx x
  dsimp [fixedCat_def]
  simp [ofDepth_fixedDepth]
  generalize lm2 : (shuffle perm (ofDepth cats idx x)).fixedDepth = idx2
-/
/-
    conv =>
      arg 1
      arg 2
      ext
-/
/-
      conv =>
        rw! (castMode := .all) (occs := [5]) [ofDepth_fixedDepth]
-/
      --rw! (castMode := .all) [ofDepth_fixedDepth]





/-
variable {cats: List (Interleaver.Cat.{u})} in
def depths (mvil: MvInterleaver cats) (box: Box cats) : List (Fin2 cats.length) :=
  match cats with
  | [] => nomatch box
  | hCat::tCats => loop mvil box Fin2.last []
  where
    loop {hCat: Interleaver.Cat} {tCats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver (hCat::tCats)) (box: Box (hCat::tCats)) (idx: Fin2 (tCats.length+1)) (idxs: List (Fin2 (tCats.length+1))) : List (Fin2 (tCats.length+1)) :=
      let nextIdxs := if ((mvil.get box.fixedDepth idx).shareLeft? box.getFixed).isSome = .true then (idx::idxs) else idxs
      match idx with
      | Fin2.fz => nextIdxs
      | Fin2.fs idx => loop mvil box idx.castSucc nextIdxs
    termination_by idx.toNat
    decreasing_by
      rw [Fin2.toNat_lt_iff_lt]
      exact Fin2.castSucc_lt_succ _


theorem depths_singleton {cat: Interleaver.Cat} (mvil: MvInterleaver [cat]) (box: Box [cat]) : box.depths mvil = [Fin2.fz] := by
  rcases mvil
  rcases box with ⟨_,x,_⟩ | ⟨_,_,box⟩
  · unfold depths
    simp
    unfold Fin2.last
    unfold depths.loop
    simp
    dsimp [fixedDepth]
    rw [MvInterleaver.get_refl_eq_id]
    dsimp [Interleaver.id]
    simp
  · rcases box
-/



/-
theorem depths_mem_fixedDepth {cats} (mvil: MvInterleaver cats) (box: Box cats) : box.fixedDepth ∈ (box.depths mvil) := by
  rcases cats with _ | ⟨cat, cats⟩
  · rcases box
  · dsimp [depths]
    generalize lm1: Fin2.last = idx
    cases box using recOfDepthOn
    rename_i idx2 x
    dsimp at idx2
    simp [ofDepth_fixedDepth]
    rcases idx2 with _ | ⟨idx2⟩
    · dsimp at x
      unfold ofDepth
      simp
      let rec aux1 (idx : Fin2 (cats.length + 1)) : Fin2.fz ∈ depths.loop mvil (fix cat x cats) idx [] := by
        rcases idx with _ | ⟨idx⟩
        · unfold depths.loop
          simp
          dsimp [fixedDepth, getFixed]
          rw [MvInterleaver.get_refl_eq_id]
          dsimp [Interleaver.id]
        · unfold depths.loop
          simp
-/
      --rw [← lm2] at idx
/-
      rcases idx with _ | ⟨idx⟩
      · unfold depths.loop
        simp
        dsimp [fixedDepth, getFixed]
        rw [MvInterleaver.get_refl_eq_id]
        dsimp [Interleaver.id]
      · unfold depths.loop
        extract_lets idxs
        simp only
-/

/-
    rcases box with ⟨_,x,_⟩ | ⟨_,_,box⟩
    · dsimp [Box.fixedDepth]
      rcases idx with _ | ⟨idx⟩
      · unfold Box.depths.loop
        simp
        unfold Fin2.last at lm1
        rcases cats with _ | _
        · simp at lm1
          dsimp [Box.fixedDepth, Box.getFixed]
          rcases mvil
          unfold MvInterleaver.get
          simp
          dsimp [Interleaver.id]
        · simp at lm1
      ·
-/


/-

  where
    go (ild: mvil.Interleaved) (n: ℕ) (idx: Fin2 (n+1)) (idxs: List (Fin2 (n+1))) : List (Fin2 (n+1)) :=
      match idx with
      | Fin2.fz =>
-/

end Box


end Nemonuri

end
