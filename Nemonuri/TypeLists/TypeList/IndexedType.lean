module

public import Nemonuri.TypeLists.TypeList.Basic
public import Nemonuri.TypeLists.IndexedType.Basic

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



def getIndexedType (tl: TypeList Ty tys) (idx: Nat) (req: idx < tl.length) : IndexedType Ty tys :=
  .mk (getTypeAt tl idx req) idx (go Ty tys idx req)
  where
    go (Ty: Type u) (tys: List (Type u)) (idx: Nat) (req: idx < tys.length + 1) : IndexedType.Explicit ((.mk: TypeList Ty tys).getTypeAt idx req) idx Ty tys :=
      match tys, idx with
      | [], 0 => .zero []
      | Ty2::tys, 0 => .zero (Ty2::tys)
      | Ty2::tys, 1 => .succ 0 Ty Ty2 tys (.zero tys)
      | Ty2::tys, idx+2 => .succ (idx+1) Ty Ty2 tys (go Ty2 tys (idx+1) (by simpa using req))





end Nemonuri.TypeLists.TypeList

end
