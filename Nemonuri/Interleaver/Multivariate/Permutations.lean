module


public import Nemonuri.Interleaver.Multivariate.Basic


@[expose] public section

set_option autoImplicit false


namespace Nemonuri.MvInterleaver

universe u


def swap (cat1 cat2: Interleaver.Cat) (cats: List (Interleaver.Cat.{u})) (mvil: MvInterleaver (cat1::cat2::cats)) : MvInterleaver (cat2::cat1::cats) :=
  match mvil with
  | .cons _ _ _ il1 mvil =>
  match cats with
  | [] => .cons cat2 cat1 [] il1.symm (.nil cat1)
  | cat3::cats =>
  match mvil with
  | .cons _ _ _ il2 mvil =>
  let mvil2 : MvInterleaver (cat1::cat3::cats) := .cons cat1 cat3 cats (il1.comp il2) mvil
  .cons cat2 cat1 (cat3::cats) il1.symm mvil2

/-
theorem swap_swap (cat1 cat2: Interleaver.Cat) (cats: List (Interleaver.Cat.{u})) (mvil: MvInterleaver (cat1::cat2::cats)) : mvil.swap.swap = mvil := by
  rcases mvil with _ | ⟨_,_,_,il1,mvil⟩
  rcases cats with _ | ⟨cat3, cats⟩
  · dsimp [swap]
    simp
    refine ⟨?_, ?_⟩
    · exact il1.symm_symm
    · exact Subsingleton.elim _ _
  · rcases mvil with _ | ⟨_,_,_,il2,mvil⟩
    dsimp [swap]
    simp
    refine ⟨?_, ?_⟩
    · exact il1.symm_symm
    · rw [← Interleaver.assoc]
-/




end Nemonuri.MvInterleaver

end
