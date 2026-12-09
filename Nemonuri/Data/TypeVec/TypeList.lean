module


public import Mathlib.Data.TypeVec


@[expose] public section

set_option autoImplicit false

universe u

namespace TypeVec

def toTypeList {n: ℕ} (tyv: TypeVec.{u} n) : List (Type u) :=
  match n with
  | 0 => []
  | _+1 => tyv.last::(toTypeList tyv.drop)

@[defeq, typevec]
theorem toTypeList_zero {tyv: TypeVec.{u} 0} : tyv.toTypeList = [] := rfl

@[defeq, typevec]
theorem toTypeList_add_one {n: ℕ} {tyv: TypeVec.{u} (n+1)} : tyv.toTypeList = tyv.last::(toTypeList tyv.drop) := rfl

attribute [typevec] last_append1


def ofTypeList (tys: List (Type u)) : TypeVec.{u} tys.length :=
  match tys with
  | [] => (fun idx => @Fin2.elim0 (fun _ => Type u) idx)
  | Head::tys => (ofTypeList tys) ::: Head


theorem ofTypeList_toTypeList (tys: List (Type u)) : (ofTypeList tys).toTypeList = tys := by
  rcases tys with _ | ⟨_,tys⟩
  · dsimp [ofTypeList]
    simp [typevec]
  · dsimp [ofTypeList]
    simp [typevec]
    exact ofTypeList_toTypeList tys

@[defeq, typevec]
theorem apply_fz {n: ℕ} (tyv: TypeVec.{u} n) (T: Type u) : (tyv ::: T) Fin2.fz = T := rfl

@[defeq, typevec]
theorem apply_fs {n: ℕ} (tyv: TypeVec.{u} n) (T: Type u) (idx: Fin2 n) : (tyv ::: T) (idx.fs) = tyv idx := rfl



def eraseIdx {n: ℕ} (tyv: TypeVec n) (idx: Fin2 n) : TypeVec (n-1) :=
  match n, idx with
  | _+1, Fin2.fz => tyv.drop
  | 1, Fin2.fs idx => idx.toFin.elim0  --(eraseIdx tyv.drop idx) ::: (tyv.last)
  | n+2, Fin2.fs idx => (eraseIdx tyv.drop idx) ::: (tyv.last)



end TypeVec

end
