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


end Fin2

end
