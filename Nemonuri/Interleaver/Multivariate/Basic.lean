module


public import Nemonuri.Interleaver.Cat
public import Nemonuri.Data.TypeVec.TypeList
public import Nemonuri.Data.List.Get2
public import Nemonuri.Data.Fin2.Lemma

@[expose] public section

set_option autoImplicit false


namespace Nemonuri

universe u

inductive MvInterleaver : List (Interleaver.Cat.{u}) → Type (u+1) where
  | nil (cat: Interleaver.Cat) : MvInterleaver [cat]
  | cons (cat1 cat2: Interleaver.Cat) (cats: List (Interleaver.Cat)) : Interleaver cat1 cat2 → MvInterleaver (cat2::cats) → MvInterleaver (cat1::cat2::cats)


namespace MvInterleaver

def get {cats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver.{u} cats) (idx1 idx2: Fin2 cats.length) : Interleaver (cats.get2 idx1) (cats.get2 idx2) :=
  match cats, mvil with
  | [cat], .nil _ =>
    match idx1, idx2 with
    | Fin2.fz, Fin2.fz => (Interleaver.id: Interleaver cat cat)
  | cat1::_::_, .cons _ _ _ il mvil =>
    match idx1, idx2 with
    | Fin2.fz, Fin2.fz => (Interleaver.id: Interleaver cat1 cat1)
    | Fin2.fz, Fin2.fs idx2 => il.comp (mvil.get Fin2.fz idx2)
    | Fin2.fs idx1, Fin2.fz => (mvil.get Fin2.fz idx1).symm.comp il.symm
    | Fin2.fs idx1, Fin2.fs idx2 => mvil.get idx1 idx2

theorem get_refl_eq_id {cats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver cats) (idx: Fin2 cats.length) : mvil.get idx idx = Interleaver.id := by
  rcases mvil with _ | ⟨_,_,_,_,mvil⟩
  · dsimp at idx
    rcases idx with _ | ⟨idx⟩
    · unfold get
      simp
      rfl
    · exact idx.toFin.elim0
  · dsimp at idx
    rcases idx with _ | ⟨idx⟩
    · unfold get
      simp
      rfl
    · unfold get
      simp
      exact get_refl_eq_id mvil idx

theorem get_symm {cats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver cats) (idx1 idx2: Fin2 cats.length) : (mvil.get idx1 idx2).symm = mvil.get idx2 idx1 := by
  rcases mvil with _ | ⟨_,_,_,il,mvil⟩
  · dsimp at idx1 idx2
    rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    · unfold get
      simp
      exact Interleaver.id_symm
    · exact idx2.toFin.elim0
    · exact idx1.toFin.elim0
    · exact idx1.toFin.elim0
  · dsimp at idx1 idx2
    rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    <;> (unfold get; simp)
    · exact Interleaver.id_symm
    · exact Interleaver.comp_symm _ _
    · conv => lhs; rw [Interleaver.comp_symm]; simp [Interleaver.symm_symm]
    · exact mvil.get_symm idx1 idx2

theorem get_trans_areShare_eq_true {cats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver cats)
  (idx1 idx2 idx3: Fin2 cats.length) (x1: cats.get2 idx1) (x2: cats.get2 idx2) (x3: cats.get2 idx3)
  (req1: (mvil.get idx1 idx2).areShare x1 x2 = .true) (req2: (mvil.get idx2 idx3).areShare x2 x3 = .true)
  : (mvil.get idx1 idx3).areShare x1 x3 = .true := by
  rcases mvil with _ | ⟨_,_,_,il,mvil⟩
  · dsimp at idx1 idx2 idx3
    have lm1 : idx1 = idx2 := Subsingleton.elim _ _
    subst lm1
    have lm1 : idx1 = idx3 := Subsingleton.elim _ _
    subst lm1
    rcases idx1 with _ | ⟨idx1⟩
    · revert req1 req2
      unfold get
      simp [Interleaver.id_areShare_eq_true_iff_eq]
      exact Eq.trans
    · exact idx1.toFin.elim0
  · dsimp at idx1 idx2 idx3
    revert req1 req2
    rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    <;> rcases idx3 with _ | ⟨idx3⟩
    <;> (unfold get; simp [Interleaver.id_areShare_eq_true_iff_eq])
    · exact Eq.trans
    · intro lm1
      subst lm1
      exact id
    · intro lm1 lm2
      rewrite [← Interleaver.comp_symm, Interleaver.symm_areShare_eq_areShare] at lm2
      have (eq := lm3) il2 := il.comp (mvil.get Fin2.fz idx2)
      rewrite [← lm3] at lm1
      conv at lm2 => arg 1; arg 1; arg 1; erw [← lm3]
      exact il2.valid.areShare_leftUnique lm1 lm2
    · intro lm1 lm2
      simp [il.comp_areShare_eq_true_iff_exists] at lm1 ⊢
      rcases lm1 with ⟨b1, lm1, lm3⟩
      exists b1
      refine ⟨lm1, ?_⟩
      exact get_trans_areShare_eq_true mvil Fin2.fz idx2 idx3 b1 x2 x3 lm3 lm2
    · intro lm1 lm2
      subst lm2
      exact lm1
    · intro lm1 lm2
      rewrite [← Interleaver.comp_symm, Interleaver.symm_areShare_eq_areShare] at lm1
      rewrite (transparency := default) [il.comp_areShare_eq_true_iff_exists] at lm1 lm2
      simp at lm1 lm2
      rcases lm1 with ⟨b1, lm1_1, lm1_2⟩
      rcases lm2 with ⟨b2, lm2_1, lm2_2⟩
      have lm3 := il.valid.areShare_rightUnique lm1_1 lm2_1
      subst lm3
      rw [← get_symm, Interleaver.symm_areShare_eq_areShare] at lm1_2
      exact get_trans_areShare_eq_true mvil idx1 Fin2.fz idx3 x1 b1 x3 lm1_2 lm2_2
    · intro lm1 lm2
      rewrite [← Interleaver.comp_symm, Interleaver.symm_areShare_eq_areShare] at lm2 ⊢
      rewrite (transparency := default) [il.comp_areShare_eq_true_iff_exists] at lm2 ⊢
      simp at lm2 ⊢
      rcases lm2 with ⟨b1, lm2, lm3⟩
      exists b1
      refine ⟨lm2, ?_⟩
      rw [← get_symm, Interleaver.symm_areShare_eq_areShare] at lm1
      exact get_trans_areShare_eq_true mvil Fin2.fz idx2 idx1 b1 x2 x1 lm3 lm1
    · intro lm1 lm2
      exact get_trans_areShare_eq_true mvil idx1 idx2 idx3 x1 x2 x3 lm1 lm2




      --conv at lm2 => arg 1; arg 1; arg 1; simp only [List.get2_fz]
/-
      have (eq := lm3) il2 := il.comp (mvil.get Fin2.fz idx2)
      rewrite [← lm3] at lm1
      rewrite [← lm3] at lm2
-/
      --simp [← lm3] at lm1 lm2
      --generalize (il.comp (mvil.get Fin2.fz idx2)) = il2 at lm1 lm2

/-
theorem get_trans {cats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver cats) (idx1 idx2 idx3: Fin2 cats.length)
  : ((mvil.get idx1 idx2).comp (mvil.get idx2 idx3)) = (mvil.get idx1 idx3) := by
  apply Interleaver.ext
  intro x1 x3
  rw [Bool.eq_iff_iff, Interleaver.comp_areShare_eq_true_iff_exists]
  simp
-/



/-
@[reducible]
def decidableEqOfHead {α: Type u} {tys: List (Type u)} (mvil: MvInterleaver.{u} (α::tys)) : DecidableEq α :=
  match mvil with
  | .nil _ inst => inst
  | .cons _ inst _ _ _ _ => inst

def get {tys: List (Type u)} (mvil: MvInterleaver.{u} tys) (idx1 idx2: Fin tys.length) : Interleaver tys[idx1] tys[idx2] :=
  match tys, mvil with
  | [α], .nil _ _ =>
    match idx1, idx2 with
    | ⟨0,_⟩, ⟨0,_⟩ => (Interleaver.id: Interleaver α α)
  | α::β::tys, .cons _ _ _ _ il mvil =>
    match idx1, idx2 with
    | ⟨0,_⟩, ⟨0,_⟩ => (Interleaver.id: Interleaver α α)
    | ⟨0,_⟩, ⟨idx2+1,lm2⟩ => letI := mvil.decidableEqOfHead; il.comp (mvil.get 0 ⟨idx2, by simpa using lm2⟩)
    | ⟨idx1+1,lm1⟩, ⟨0,_⟩ =>
      letI : DecidableEq ((β::tys)[(0: Fin (β :: tys).length)]) := mvil.decidableEqOfHead;
      (mvil.get 0 ⟨idx1, by simpa using lm1⟩).symm.comp il.symm
    | ⟨idx1+1,lm1⟩, ⟨idx2+1,lm2⟩ => mvil.get ⟨idx1, by simpa using lm1⟩ ⟨idx2, by simpa using lm2⟩
-/





end MvInterleaver

end Nemonuri

end
