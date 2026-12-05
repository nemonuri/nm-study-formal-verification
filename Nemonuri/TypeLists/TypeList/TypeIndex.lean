module

public import Nemonuri.TypeLists.TypeList.Basic
public import Nemonuri.TypeLists.TypeIndex.Basic
public import Nemonuri.Data.List.MapRange

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.TypeList

universe u

variable {Ty: Type u} {tys: List (Type u)}

def getTypeAt (tl: TypeList Ty tys) (idx: Nat) (req: idx < tl.length) : Type u :=
  go Ty tys idx req
  where
    go (Ty: Type u) (tys: List (Type u)) (idx: Nat) (req: idx < tys.length + 1) : Type u :=
      match tys, idx with
      | [], 0
      | _::_, 0 => Ty
      | Ty2::_, 1 => Ty2
      | Ty2::tys, idx+2 => go Ty2 tys (idx+1) (by simpa using req)

theorem getTypeAt_zero {tl: TypeList Ty tys} : tl.getTypeAt 0 (by dsimp [length]; simp) = Ty := by
  dsimp [getTypeAt]
  rcases tys <;> rfl



def getTypeIndex (tl: TypeList Ty tys) (idx: Nat) (req: idx < tl.length) : TypeIndex Ty tys :=
  .mk (getTypeAt tl idx req) idx (go Ty tys idx req)
  where
    go (Ty: Type u) (tys: List (Type u)) (idx: Nat) (req: idx < tys.length + 1) : TypeIndex.Explicit ((.mk: TypeList Ty tys).getTypeAt idx req) idx Ty tys :=
      match tys, idx with
      | [], 0 => .zero []
      | Ty2::tys, 0 => .zero (Ty2::tys)
      | Ty2::tys, 1 => .succ 0 Ty Ty2 tys (.zero tys)
      | Ty2::tys, idx+2 => .succ (idx+1) Ty Ty2 tys (go Ty2 tys (idx+1) (by simpa using req))

def headTypeIndex (tl: TypeList Ty tys) : TypeIndex Ty tys := tl.getTypeIndex 0 (tl.length_pos)

--theorem getTypeIndex_injective (tl: TypeList Ty tys) : Fun



def range (tt: TypeList Ty tys) : List (TypeIndex Ty tys) := --List.range tt.length |>.attach |>.map getByListRangeMem
  let ns := List.range tt.length
  ns.pmap tt.getTypeIndex (by subst ns; intro n; dsimp [length]; simp)


theorem range_complete (tt: TypeList Ty tys) (ti: TypeIndex Ty tys) : ti ∈ tt.range := by
  dsimp [range]
  simp
  exists ti.index
  refine ⟨?_, ?_⟩
  · dsimp [length]
    apply Nat.le_iff_lt_add_one.mp
    exact ti.index_le_length
  · apply TypeIndex.ext
    dsimp [getTypeIndex]



theorem range_ne_nil {tt: TypeList Ty tys} : tt.range ≠ [] := by
  dsimp [range]
  simp
  exact NeZero.ne _


theorem pos_index_of_mem_of_range_tail {Ty2: Type u} (tt: TypeList Ty (Ty2::tys)) (ti: TypeIndex Ty (Ty2::tys)) (req: ti ∈ tt.range.tail)
  : 0 < ti.index := by
  dsimp [range] at req
  simp at req
  rcases req with ⟨idx, lm1, lm2⟩
  rw [← lm2]
  rcases lm1 with ⟨lm1, lm3⟩
  dsimp [getTypeIndex]
  apply Nat.lt_of_add_one_le
  exact lm1

@[defeq]
theorem range_single (tt: TypeList Ty []) : tt.range = [tt.headTypeIndex] := by
  dsimp [range, length, headTypeIndex]



theorem consType_range_eq (Ty: Type u) {Ty2: Type u} {tys: List (Type u)} (tt: TypeList Ty2 tys)
  : (tt.cons Ty).range = (TypeIndex.zero Ty (Ty2::tys))::(tt.range.map (fun ti => ti.consType Ty)) := by
  dsimp [range]
  dsimp [tail_length, length]
  simp [List.range_eq_cons_range'_1]
  refine ⟨?_, ?_⟩
  · apply TypeIndex.ext
    dsimp [getTypeIndex, TypeIndex.zero]
  · simp [List.map_pmap]
    dsimp [List.range']
    simp
    refine ⟨?_, ?_⟩
    · apply TypeIndex.ext
      dsimp [getTypeIndex, TypeIndex.consType]
    · refine List.range'_pmap_congr 2 1 tys.length (fun s n => n < tys.length + s) _ _ _ _ ?_
      intro idx lm1
      apply TypeIndex.ext
      simp [getTypeIndex, TypeIndex.consType]
      conv =>
        rhs
        rw [Nat.add_assoc]
        conv => rhs; rw [Nat.add_comm]
        rw [← Nat.add_assoc]


def range_length (tl: TypeList Ty tys) : tl.range.length = tl.length := by
  dsimp [range]
  simp only [List.length_pmap, List.length_range]


end Nemonuri.TypeLists.TypeList

end
