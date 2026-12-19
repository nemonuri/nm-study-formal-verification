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

theorem get2_mem (xs: List α) (idx: Fin2 xs.length) : (xs.get2 idx) ∈ xs := by
  rcases xs with _ | ⟨x, xs⟩
  · contradiction
  · dsimp at idx
    rcases idx with _ | ⟨idx⟩ <;> simp
    · right
      exact get2_mem _ _


theorem get2_injective_of_nodup (xs: List α) (req: xs.Nodup) : Function.Injective (xs.get2) := by
  intro idx1 idx2 lm1
  rcases xs with _ | ⟨x, xs⟩
  · contradiction
  · simp at req idx1 idx2
    rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    <;> (revert lm1; simp)
    <;> (rcases req with ⟨lm2, lm3⟩)
    · intro lm1; subst lm1
      have := xs.get2_mem idx2
      contradiction
    · intro lm1
      replace lm1 := lm1.symm
      subst lm1
      have := xs.get2_mem idx1
      contradiction
    · intro lm4
      exact xs.get2_injective_of_nodup lm3 lm4


end List

end
