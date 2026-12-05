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

abbrev nil : Vector Ty tys 0 := List.Vector.nil

@[defeq, simp]
theorem nil_def : (Vector.nil: Vector Ty tys 0) = List.Vector.nil := rfl

def one (ti: TypeIndex Ty tys) : List.Vector (TypeIndex Ty tys) 1 := ti::ᵥ(.nil)

def two (ti1 ti2: TypeIndex Ty tys) : List.Vector (TypeIndex Ty tys) 2 := ti1::ᵥti2::ᵥ(.nil)

def ofList (tis: List (TypeIndex Ty tys)) : Vector Ty tys tis.length := ⟨tis, rfl⟩

variable {arity: ℕ}

def minIndex (tiv: Vector Ty tys (arity+1)) : ℕ := (List.Vector.toList tiv.tail).foldr (fun ti acc => Nat.min ti.index acc) tiv.head.index

@[defeq]
theorem cons_minIndex_def (ti: TypeIndex Ty tys) (tiv: Vector Ty tys arity)
  : minIndex (ti ::ᵥ tiv) = ((List.Vector.toList tiv).foldr (fun ti acc => Nat.min ti.index acc) ti.index) := by
  dsimp [minIndex]
  simp

theorem minIndex_eq_zero_of_head_index_eq_zero (tiv: Vector Ty tys (arity+1)) (req: tiv.head.index = 0) : tiv.minIndex = 0 := by
  cases tiv using List.Vector.casesOn
  rename_i ti tiv
  simp at req
  simp [minIndex]
  simp [req]
  let rec aux1 (tis: List (TypeIndex Ty tys)) : tis.foldr (fun ti acc => Nat.min ti.index acc) 0 = 0 := by
    rcases tis with _ | ⟨ti, tis⟩
    · dsimp
    · simp
      right
      exact aux1 tis
  exact aux1 tiv.toList

theorem head_index_ne_zero_of_minIndex_ne_zero (tiv: Vector Ty tys (arity+1)) (req: tiv.minIndex ≠ 0) : tiv.head.index ≠ 0 :=
  not_imp_not.mpr (minIndex_eq_zero_of_head_index_eq_zero tiv) req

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

theorem minIndex_eq_zero_of_index_ne_zero_and_cons_minIndex_eq_zero {arity}
  (ti: TypeIndex Ty tys) (tiv: Vector Ty tys (arity+1)) (req1: ti.index ≠ 0) (req2: minIndex (ti ::ᵥ tiv) = 0) : minIndex tiv = 0 := by
  cases tiv using List.Vector.casesOn
  rename_i ti2 tiv
  simp [minIndex] at req2 ⊢
  rcases req2 with lm1 | lm1
  · dsimp [← cons_minIndex_def]
    apply minIndex_eq_zero_of_head_index_eq_zero
    simpa using lm1
  · dsimp [← cons_minIndex_def] at ⊢ lm1
    exact forall_cons_minIndex_eq_zero_of_index_ne_zero_and_cons_minIndex_eq_zero ti tiv req1 lm1 ti2

theorem cons_minIndex_zero_of_index_ne_zero_and_minIndex_eq_zero {arity}
  (ti: TypeIndex Ty tys) (tiv: Vector Ty tys (arity+1)) (req: tiv.minIndex = 0) : minIndex (ti ::ᵥ tiv) = 0 := by
  cases tiv using List.Vector.casesOn
  rename_i ti2 tiv
  simp [minIndex]
  by_cases lm2: ti2.index = 0
  · left
    exact lm2
  · right
    dsimp [← cons_minIndex_def]
    exact forall_cons_minIndex_eq_zero_of_index_ne_zero_and_cons_minIndex_eq_zero ti2 tiv lm2 req ti


theorem cons_minIndex_eq_zero_iff (ti: TypeIndex Ty tys) (tiv: Vector Ty tys (arity+1))
  : (minIndex (ti ::ᵥ tiv) = 0) ↔ (ti.index = 0 ∨ (minIndex tiv = 0)) := by
  constructor
  · intro lm1
    by_cases lm2: ti.index = 0
    · left
      exact lm2
    · right
      exact minIndex_eq_zero_of_index_ne_zero_and_cons_minIndex_eq_zero ti tiv lm2 lm1
  · intro lm1
    by_cases lm2: ti.index = 0
    · refine minIndex_eq_zero_of_head_index_eq_zero (ti ::ᵥ tiv) ?_
      simpa using lm2
    · replace lm1 := or_iff_not_imp_left.mp lm1 lm2
      exact cons_minIndex_zero_of_index_ne_zero_and_minIndex_eq_zero ti tiv lm1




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


def tailType {Ty1 Ty2: Type u} {tys: List (Type u)} {arity: ℕ} (tiv: Vector Ty1 (Ty2::tys) (arity+1)) (req: tiv.minIndex ≠ 0) : Vector Ty2 tys (arity+1) :=
  let ti : TypeIndex Ty2 tys := tiv.head.tailType (head_index_ne_zero_of_minIndex_ne_zero tiv req)
  match arity with
  | 0 => .one ti
  | _+1 =>
    let tiv := tailType tiv.tail (tail_minIndex_ne_zero_of_minIndex_ne_zero tiv req)
    ti ::ᵥ tiv


def consType (Ty0: Type u) (tiv: Vector Ty tys arity) : Vector Ty0 (Ty::tys) arity := tiv.map (fun ti => ti.consType Ty0)

@[defeq, simp]
theorem consType_nil (Ty0: Type u) : consType Ty0 (.nil: Vector Ty tys 0) = (.nil: Vector Ty0 (Ty::tys) 0) := by
  dsimp [consType]

@[defeq, simp]
theorem consType_cons (Ty0: Type u) (ti: TypeIndex Ty tys) (tiv: Vector Ty tys arity)
  : consType Ty0 (ti ::ᵥ tiv) = ((ti.consType Ty0) ::ᵥ (tiv.consType Ty0)) := by
  dsimp [consType]
  simp only [List.Vector.map_cons]

end Vector


end Nemonuri.TypeLists.TypeIndex

end
