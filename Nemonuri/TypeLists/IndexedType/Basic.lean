module


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists

universe u




namespace IndexedType

inductive Explicit (Tye: Type u) : Nat → Type u → List (Type u) → Type _ where
  | zero (tail: List (Type u)) : Explicit Tye 0 Tye tail
  | succ (i: Nat) (Head1 Head2: Type u) (tail: List (Type u)) : Explicit Tye i Head2 tail → Explicit Tye (i+1) Head1 (Head2::tail)


end IndexedType

structure IndexedType (Ty: Type u) (tys: List (Type u)) where
  ToType: Type u
  index: Nat
  explicit: IndexedType.Explicit ToType index Ty tys

namespace IndexedType

variable {Ty: Type u} {tys: List (Type u)}

def ofExplicit {Tye: Type u} {i: Nat} (expl: Explicit Tye i Ty tys) : IndexedType Ty tys := ⟨Tye, i, expl⟩

theorem index_le_length {Ty tys} (it: IndexedType Ty tys) : it.index ≤ tys.length := by
  rcases it with ⟨ITy, idx, expl⟩
  dsimp
  rcases expl with _ | ⟨i, _, ITy2, tail, expl⟩
  · exact Nat.zero_le _
  · simp
    exact index_le_length (ofExplicit expl)

theorem index_sub_one_lt_length_of_ne_zero (it: IndexedType Ty tys) (req: it.index ≠ 0) : (it.index - 1) < tys.length := by
  have lm1 := index_le_length it
  omega

theorem toType_eq_dite {Ty tys} (it: IndexedType Ty tys) : it.ToType = if h1: it.index = 0 then Ty else tys[it.index - 1]'(it.index_sub_one_lt_length_of_ne_zero h1) := by
  rcases it with ⟨ITy, idx, expl⟩
  dsimp
  rcases expl with _ | ⟨i, _, ITy2, tail, expl⟩
  · dsimp
  · dsimp
    have lm1 := toType_eq_dite (ofExplicit expl)
    dsimp [ofExplicit] at lm1
    rcases i with _ | ⟨i⟩ <;> (
      dsimp at ⊢ lm1
      exact lm1 )


end IndexedType


end Nemonuri.TypeLists

end
