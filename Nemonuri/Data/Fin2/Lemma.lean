module

public meta import Mathlib.Tactic.Attr.Register
public import Mathlib.Data.Fin.Fin2

@[expose] public section

set_option autoImplicit false

universe u

namespace Fin2


@[defeq, typevec]
theorem toNat_fz {n: ℕ} : (Fin2.fz: Fin2 (n+1)).toNat = 0 := rfl

@[defeq, typevec]
theorem toNat_fs {n: ℕ} (x: Fin2 n) : x.fs.toNat = x.toNat + 1 := rfl

@[ext]
protected theorem ext_toNat {n: ℕ} {x1 x2: Fin2 n} (req: x1.toNat = x2.toNat) : x1 = x2 := by
  rcases x1 <;> rcases x2
  <;> simp [typevec] at req
  · rfl
  · simp
    exact Fin2.ext_toNat req

--scoped instance {n: ℕ} : DecidableEq (Fin2 n) := fun x1 x2 => decidable_of_iff' (x1.toNat = x2.toNat) (Fin2.ext_toNat_iff)

theorem not_fz_heq_fs (n1 n2: ℕ) (req: n1 = n2) (idx: Fin2 n2) : ¬((Fin2.fz : Fin2 (n1+1)) ≍ idx.fs) := by
  subst req
  simp

theorem fs_hcongr (n1 n2: ℕ) (req1: n1 = n2) (idx1: Fin2 n1) (idx2: Fin2 n2) (req2: idx1.fs ≍ idx2.fs) : idx1 ≍ idx2 := by
  subst req1
  simpa using req2

def pred {n: ℕ} (x: Fin2 (n+1)) (req: x ≠ Fin2.fz) : Fin2 n :=
  match x with
  | Fin2.fs idx => idx


def areEq {n: ℕ} (x1 x2: Fin2 n) : Bool :=
  match x1, x2 with
  | Fin2.fz, Fin2.fz => .true
  | Fin2.fs x1, Fin2.fs x2 => areEq x1 x2
  | _, _ => .false

theorem areEq_eq_true_iff_eq {n: ℕ} (x1 x2: Fin2 n) : ((areEq x1 x2) = .true) ↔ (x1 = x2) := by
  rcases x1 <;> rcases x2 <;> (simp [areEq])
  exact areEq_eq_true_iff_eq _ _

instance {n: ℕ} : DecidableEq (Fin2 n) := fun x1 x2 => decidable_of_decidable_of_iff (areEq_eq_true_iff_eq x1 x2)

def toHash {n: ℕ} : Fin2 n → UInt64
  | Fin2.fz => 0
  | Fin2.fs idx => idx.toHash + 1

instance {n: ℕ} : Hashable (Fin2 n) where
  hash := toHash


instance : Subsingleton (Fin2 1) where
  allEq a b := by
    rcases a with _ | ⟨a⟩
    <;> rcases b with _ | ⟨b⟩
    · rfl
    · exact b.toFin.elim0
    · exact a.toFin.elim0
    · exact a.toFin.elim0


end Fin2

end
