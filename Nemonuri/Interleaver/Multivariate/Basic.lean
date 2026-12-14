module


public import Nemonuri.Interleaver.Basic
public import Nemonuri.Data.TypeVec.TypeList

@[expose] public section

set_option autoImplicit false


namespace Nemonuri

universe u

/-
inductive MvInterleaver : List (Type u) → Type (u+1) where
  | nil : MvInterleaver .nil
  | cons (tys: List (Type u)) (α: Type u) (_: DecidableEq α) (f: (idx: Fin tys.length) → Interleaver α tys[idx])
        : MvInterleaver tys → MvInterleaver (α::tys)
-/

inductive MvInterleaver : List (Type u) → Type (u+1) where
  | nil (α: Type u) (_: DecidableEq α) : MvInterleaver [α]
  | cons (α: Type u) (_: DecidableEq α) (β: Type u) (tys: List (Type u)) : Interleaver α β → MvInterleaver (β::tys) → MvInterleaver (α::β::tys)


namespace MvInterleaver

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



--variable

/-
def get {tys: List (Type u)} (mvil: MvInterleaver.{u} tys) (idx1 idx2: Fin tys.length) : Interleaver tys[idx1] tys[idx2] :=
  match tys, mvil with
  | [], .nil => idx1.elim0
  | α::tys, .cons _ _ _ f mvil =>
  match idx1, idx2 with
  | ⟨0,_⟩, ⟨0,_⟩ => (Interleaver.id: Interleaver α α)
  | ⟨0,_⟩, ⟨idx2+1,lm2⟩ => f ⟨idx2, by simpa using lm2⟩
  | ⟨idx1+1,lm1⟩, ⟨0,_⟩ => f ⟨idx1, by simpa using lm1⟩ |>.symm
  | ⟨idx1+1,lm1⟩, ⟨idx2+1,lm2⟩ => mvil.get ⟨idx1, by simpa using lm1⟩ ⟨idx2, by simpa using lm2⟩
-/


/-
def get {len: ℕ} {tyv: TypeVec.{u} len} (mvil: MvInterleaver tyv) (idx1 idx2: Fin2 len) : Interleaver (tyv idx1) (tyv idx2) :=
  match mvil with
  | .cons tyv1 α f _ lm1 =>
-/
/-
  match len, tyv, inst, idx1, idx2 with
  | _+1, _, _, Fin2.fz, Fin2.fz => Interleaver.id
  | _+1, _, _, Fin2.fz, Fin2.fs idx2 =>
-/




end MvInterleaver

end Nemonuri

end
