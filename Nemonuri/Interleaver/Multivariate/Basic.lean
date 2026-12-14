module


public import Nemonuri.Interleaver.Cat
public import Nemonuri.Data.TypeVec.TypeList
public import Nemonuri.Data.List.Get2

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

theorem get_refl_eq_id {cats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver.{u} cats) (idx: Fin2 cats.length) : mvil.get idx idx = Interleaver.id := by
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
