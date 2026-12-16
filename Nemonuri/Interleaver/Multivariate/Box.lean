module


public import Nemonuri.Interleaver.Multivariate.Basic


@[expose] public section

set_option autoImplicit false


namespace Nemonuri.MvInterleaver

universe u

inductive Box : List (Interleaver.Cat.{u}) → Type _ where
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

def ofDepth (cats: List (Interleaver.Cat.{u})) (idx: Fin2 cats.length) (x: cats.get2 idx) : Box cats :=
  match cats, idx with
  | cat::cats, Fin2.fz => .fix cat x cats
  | cat::cats, Fin2.fs idx => .intro cat cats (ofDepth cats idx x)

theorem ofDepth_fixedDepth (cats: List (Interleaver.Cat.{u})) (idx: Fin2 cats.length) (x: cats.get2 idx) : (ofDepth cats idx x).fixedDepth = idx := by
  rcases cats with _ | _
  · exact idx.toFin.elim0
  · rcases idx with _ | ⟨idx⟩
    · dsimp at x
      unfold ofDepth
      simp [fixedDepth]
    · dsimp at x
      unfold ofDepth
      simp [fixedDepth]
      exact ofDepth_fixedDepth _ _ _

theorem ofDepth_getFixed (cats: List (Interleaver.Cat.{u})) (idx: Fin2 cats.length) (x: cats.get2 idx) : (ofDepth cats idx x).getFixed ≍ x := by
  rcases cats with _ | ⟨cat, cats⟩
  · exact idx.toFin.elim0
  · dsimp at idx
    have (eq := lm1) box := ofDepth (cat :: cats) idx x
    rw [← lm1]
    rcases idx with _ | ⟨idx⟩
    · dsimp at x
      unfold ofDepth at lm1
      simp at lm1
      subst lm1
      dsimp [getFixed]
      rfl
    · dsimp at x
      unfold ofDepth at lm1
      simp at lm1
      subst lm1
      dsimp [getFixed]
      exact ofDepth_getFixed cats idx x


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


end Nemonuri.MvInterleaver

end
