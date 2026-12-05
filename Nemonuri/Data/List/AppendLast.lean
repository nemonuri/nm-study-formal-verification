module

@[expose] public section

set_option autoImplicit false

namespace List

universe u u2

variable {α: Type u}

theorem singleton_ne_nil {a: α} : [a] ≠ [] := List.cons_ne_nil _ _

theorem append_singleton_cons_getLast (as: List α) (a1 a2: α) : (a1 :: (as ++ [a2])).getLast (List.cons_ne_nil _ _) = a2 := by
  simp only [← List.cons_append]
  rw [List.getLast_append_right List.singleton_ne_nil]
  simp

theorem append_singleton_cons_dropLast (as: List α) (a1 a2: α)
  : (a1 :: (as ++ [a2])).dropLast = (a1::as) := by
  simp only [← List.cons_append]
  rw [List.dropLast_append_of_ne_nil List.singleton_ne_nil]
  simp


theorem append_singleton_cons_dropLast_reverse (as: List α) (a1 a2: α)
  : (a1 :: (as ++ [a2])).dropLast.reverse = (as.reverse ++ [a1]) := by
  simp [append_singleton_cons_dropLast]


end List

end
