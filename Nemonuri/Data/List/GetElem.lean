module

@[expose] public section

set_option autoImplicit false

namespace List

universe u

variable {α: Type u}

theorem getElem_cons_castSucc_rev (ls: List α) (x: α) (idx: Fin ls.length) : (x :: ls)[idx.castSucc.rev] = ls[idx.rev] := by
  suffices goal: idx.castSucc.rev = idx.rev.succ by simp only [goal]; simp
  apply Fin.ext
  simp
  omega



/-
  rcases idx with ⟨idx, lm1⟩
  simp
  have lm2 req := List.getElem_cons_succ x ls (ls.length - idx - 1) req
-/


end List

end
