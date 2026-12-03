module

public import Nemonuri.TypeLists.TypeIndex.Basic
public import Mathlib.Data.Vector.Basic

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.TypeIndex

universe u

abbrev Vector (Ty: Type u) (tys: List (Type u)) (arity: Nat) : Type _ := List.Vector (TypeIndex Ty tys) arity

@[defeq]
theorem vector_def (Ty: Type u) (tys: List (Type u)) (arity: Nat) : Vector Ty tys arity = List.Vector (TypeIndex Ty tys) arity := rfl

namespace Vector

variable {Ty: Type u} {tys: List (Type u)}

def listVector {arity: ℕ} (tiv: Vector Ty tys arity) : List.Vector (TypeIndex Ty tys) arity := tiv

def ofListVector {arity: ℕ} (lv: List.Vector (TypeIndex Ty tys) arity) : Vector Ty tys arity := lv

def one (ti: TypeIndex Ty tys) : List.Vector (TypeIndex Ty tys) 1 := ti::ᵥ(.nil)

def two (ti1 ti2: TypeIndex Ty tys) : List.Vector (TypeIndex Ty tys) 2 := ti1::ᵥti2::ᵥ(.nil)

def ofList (tis: List (TypeIndex Ty tys)) : Vector Ty tys tis.length := ⟨tis, rfl⟩

variable {arity: ℕ}

def minIndex (tiv: Vector Ty tys (arity+1)) : ℕ := (List.Vector.toList tiv.tail).foldr (fun ti acc => Nat.min ti.index acc) tiv.head.index

theorem head_index_ne_zero_of_minIndex_ne_zero (tiv: Vector Ty tys (arity+1)) (req: tiv.minIndex ≠ 0) : tiv.head.index ≠ 0 := by
  cases tiv using List.Vector.casesOn
  rename_i ti tiv
  simp
  intro lm1
  revert req
  simp
  dsimp [minIndex]
  simp [lm1]
  rcases tiv with ⟨tis, lm2⟩
  simp
  let rec aux1 (tis: List (TypeIndex Ty tys)) : tis.foldr (fun ti acc => Nat.min ti.index acc) 0 = 0 := by
    rcases tis with _ | ⟨ti, tis⟩
    · dsimp
    · simp
      right
      exact aux1 tis
  exact aux1 tis

theorem forall_cons_minIndex_eq_zero_of_index_ne_zero_and_cons_minIndex_eq_zero {arity}
  (ti: TypeIndex Ty tys) (tiv: Vector Ty tys arity) (req1: ti.index ≠ 0) (req2: minIndex (ti ::ᵥ tiv) = 0) (ti2: TypeIndex Ty tys) : minIndex (ti2 ::ᵥ tiv) = 0 := by
  dsimp [minIndex] at req2 ⊢
  simp at req2 ⊢
  cases tiv using List.Vector.casesOn with
  | nil =>
    dsimp at req2
    contradiction
  | @cons arity ti3 tiv =>
    simp at req2 ⊢
    rcases req2 with lm1 | lm1
    · left
      exact lm1
    · right
      exact forall_cons_minIndex_eq_zero_of_index_ne_zero_and_cons_minIndex_eq_zero ti tiv req1 lm1 ti2


theorem tail_minIndex_ne_zero_of_minIndex_ne_zero {arity} (tiv: Vector Ty tys (arity+2)) (req: tiv.minIndex ≠ 0) : (minIndex tiv.tail) ≠ 0 := by
  intro lm1
  revert req
  simp
  cases tiv using List.Vector.casesOn
  rename_i ti tiv
  cases tiv using List.Vector.casesOn
  rename_i ti2 tiv
  dsimp [minIndex] at lm1 ⊢
  simp at lm1 ⊢
  by_cases lm2: ti2.index = 0
  · left
    exact lm2
  · right
    exact forall_cons_minIndex_eq_zero_of_index_ne_zero_and_cons_minIndex_eq_zero ti2 tiv lm2 lm1 ti


def pred {Ty1 Ty2: Type u} {tys: List (Type u)} {arity: ℕ} (tiv: Vector Ty1 (Ty2::tys) (arity+1)) (req: tiv.minIndex ≠ 0) : Vector Ty2 tys (arity+1) :=
  let ti : TypeIndex Ty2 tys := tiv.head.pred (head_index_ne_zero_of_minIndex_ne_zero tiv req)
  match arity with
  | 0 => .one ti
  | _+1 =>
    let tiv := pred tiv.tail (tail_minIndex_ne_zero_of_minIndex_ne_zero tiv req)
    ti ::ᵥ tiv







--def pred (tiv: Vector Ty tys arity) (req: tiv.minIndex ≠ 0)

 --(List.Vector.map (TypeIndex.index) tiv).toList.min (by rcases tiv with ⟨_, lm1⟩; simp; intro lm2; subst lm2; simp at lm1)

end Vector


end Nemonuri.TypeLists.TypeIndex

end
