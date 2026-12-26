module

public import Nemonuri.Data.List.Get2
public import Mathlib.Combinatorics.Quiver.Path

@[expose] public section

set_option autoImplicit false

universe u

namespace List


inductive BuildStep {α: Type*} (ls: List α) : (List α) → Type _ where
  | cons (x: α) : BuildStep ls (x::ls)
  | shuffle (perm: Equiv.Perm (Fin2 ls.length)) (ls2: List α) (req: ls2 = (ls.shuffleOfPerm perm)) : BuildStep ls ls2

namespace BuildStep

variable {α: Type u}

/-
protected def id (ls: List α) : BuildStep ls ls := .shuffle (Equiv.refl (Fin2 ls.length)) ls (by {
    simp [shuffleOfPerm]
    apply List.ext_get2
    simp [List.get2_of_funToList, Fin2.funToList_length]})

protected def comp {ls1 ls2 ls3: List α} : BuildStep ls1 ls2 → BuildStep ls2 ls3 → BuildStep ls1 ls3
  | .cons x1, .cons x2 => .cons
-/

structure PathQuiv (α: Type*) where ofList :: toList : List α

instance : Quiver (PathQuiv α) where
  Hom v1 v2 := List.BuildStep v1.toList v2.toList

end BuildStep

open BuildStep in
structure BuildPath {α: Type*} (ls1 ls2: List α) where ofPath :: toPath : Quiver.Path (PathQuiv.ofList ls1) (PathQuiv.ofList ls2)

instance {α: Type*} (ls1 ls2: List α) : WellFoundedRelation (BuildPath ls1 ls2) := invImage (fun x => x.toPath) inferInstance


end List


/-
namespace Nemonuri


structure BuildPathQuiv (α: Type*) where ofList :: toList : List α


variable {α: Type u}

instance : Quiver (BuildPathQuiv α) where
  Hom v1 v2 := List.BuildStep v1.toList v2.toList


end Nemonuri
-/

end
