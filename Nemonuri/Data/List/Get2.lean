module

public import Mathlib.Data.Fin.Fin2


@[expose] public section

set_option autoImplicit false

universe u

namespace List

variable {α: Type u}

def get2 (xs: List α) (idx: Fin2 xs.length) : α :=
  match xs, idx with
  | x::xs, Fin2.fz => x
  | _::xs, Fin2.fs idx => xs.get2 idx

section

variable {x: α} {xs: List α}

@[defeq, simp]
theorem get2_fz : (x :: xs).get2 Fin2.fz = x := rfl

@[defeq, simp]
theorem get2_fs {idx: Fin2 xs.length} : ((x :: xs).get2 (Fin2.fs idx)) = (xs.get2 idx) := rfl

end


end List

end
