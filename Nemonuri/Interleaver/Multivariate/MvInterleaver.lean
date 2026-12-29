module


public import Nemonuri.Interleaver.Multivariate.IsAllCompEq


@[expose] public section

set_option autoImplicit false


namespace Nemonuri

universe u


structure MvInterleaver (cats: List (Interleaver.Cat.{u})) : Type (u+1) where
  toPre: PreMvInterleaver cats
  valid: toPre.IsAllCompEq

namespace MvInterleaver

open PreMvInterleaver

def ofNil : MvInterleaver [] where
  toPre := .nil
  valid := IsAllCompEq.of_nil _

def ofSingleton {cat: Interleaver.Cat.{u}} (ind: cat → Bool) : MvInterleaver [cat] where
  toPre := .cons cat ind [] (fun x => nomatch x) (.nil)
  valid := IsAllCompEq.of_singleton _

def ofInterleaver {cat1 cat2: Interleaver.Cat.{u}} (il: Interleaver cat1 cat2) : MvInterleaver [cat1, cat2] where
  toPre := .ofInterleaver il
  valid := IsAllCompEq.of_ofInterleaver il

def extend {cats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver cats) (cat: Interleaver.Cat) (idx: Fin2 cats.length) (il: Interleaver cat (cats.get2 idx)) (req: il.AreConnected (mvil.toPre.getInterleaver idx idx)) : MvInterleaver (cat::cats) where
  toPre := mvil.toPre.extend cat idx il
  valid := mvil.valid.extend cat idx il req

@[elab_as_elim]
def recExtend.{um}
  {motive: (cats: List Interleaver.Cat.{u}) → (mvil: MvInterleaver cats) → Sort um}
  (nil: motive [] (.ofNil))
  (single: (cat: Interleaver.Cat) → (ind: cat → Bool) → motive [cat] (.ofSingleton ind))
  (extend: (cats: List Interleaver.Cat.{u}) → (mvil: MvInterleaver cats) → (motive cats mvil) →
           (cat: Interleaver.Cat) → (idx: Fin2 cats.length) → (il: Interleaver cat.carrier (cats.get2 idx).carrier) →
           (req: il.AreConnected (mvil.toPre.getInterleaver idx idx)) → motive (cat::cats) (mvil.extend cat idx il req))
  (cats: List Interleaver.Cat.{u}) (mvil: MvInterleaver cats)
  : motive cats mvil :=
  let ⟨pmvil, h⟩ := mvil
  match cats, pmvil with
  | [], .nil => nil
  | cat::cats, .cons _ ind _ ilMap pmvil =>
  match cats, pmvil with
  | [], .nil => single cat ind |> cast (by
    congr
    dsimp [ofSingleton]
    simp
    apply funext
    intro _
    contradiction)
  | cat2::cats, .cons _ ind2 _ ilMap2 pmvil =>
    let cats2 := cat2::cats
    let pmvil2 : PreMvInterleaver cats2 := .cons _ ind2 _ ilMap2 pmvil
    have lm1 : pmvil2.IsAllCompEq := h.of_cons
    have lm2 : (ilMap Fin2.fz).AreConnected (pmvil2.getInterleaver Fin2.fz Fin2.fz) := by
      have (eq := lm2_1) pmvil2_1 := pmvil2
      subst pmvil2
      have lm2_2 := h.isAllConnected
      rw [← lm2_1] at lm1 ⊢ lm2_2
      specialize lm2_2 Fin2.fz Fin2.fz.fs Fin2.fz.fs
      simp [AreConnectedTriple, getInterleaver] at lm2_2
      exact lm2_2
    let mvil2 : MvInterleaver cats2 := ⟨pmvil2, lm1⟩
    extend cats2 mvil2 (recExtend nil single extend cats2 mvil2) cat Fin2.fz (ilMap Fin2.fz) lm2 |> cast (by
      subst cats2
      congr
      subst mvil2
      simp [MvInterleaver.extend]
      dsimp [PreMvInterleaver.extend]
      simp
      refine ⟨?_, ?_, ?_⟩
      · have lm3 := h.isAllConnected
        apply funext
        specialize lm3 Fin2.fz Fin2.fz Fin2.fz.fs
        simp [AreConnectedTriple, getInterleaver] at lm3
        erw [Interleaver.areConnected_iff] at lm3
        simp [Interleaver.ofIndicator] at lm3
        intro x
        specialize lm3 x
        rw [Bool.eq_iff_iff]
        dsimp [Sharer.isSharableLeft]
        rw [Option.isSome_iff_exists]
        have lm4 := (ilMap Fin2.fz).valid.shareLeft?_areShare x
        dsimp at lm4
        simp [lm4]
        constructor
        · intro lm5
          simp [lm5] at lm3
          revert lm3
          simp
          intro _ lm6
          erw [decide_eq_true_iff] at lm6
          subst lm6
          exact id
        · intro lm5
          have lm6 req := lm3.mp ⟨x, req⟩
          simp at lm6
          exact lm6 lm5
      · apply funext
        intro idx
        have (eq := lm3) pmvil2_1 := pmvil2
        subst pmvil2
        rw [← lm3] at ⊢ lm1 lm2 h
        have lm4 := h.comp_eq Fin2.fz Fin2.fz.fs idx.fs
        simp [getInterleaver] at lm4
        erw [Interleaver.comp_symm, Interleaver.symm_symm, pmvil2_1.getInterleaver_symm]
        exact lm4
      · subst pmvil2
        rfl)


def recExtendOn.{um}
  {motive: (cats: List Interleaver.Cat.{u}) → (mvil: MvInterleaver cats) → Sort um}
  {cats: List Interleaver.Cat.{u}} (mvil: MvInterleaver cats)
  (nil: motive [] (.ofNil))
  (single: (cat: Interleaver.Cat) → (ind: cat → Bool) → motive [cat] (.ofSingleton ind))
  (extend: (cats: List Interleaver.Cat.{u}) → (mvil: MvInterleaver cats) → (motive cats mvil) →
           (cat: Interleaver.Cat) → (idx: Fin2 cats.length) → (il: Interleaver cat.carrier (cats.get2 idx).carrier) →
           (req: il.AreConnected (mvil.toPre.getInterleaver idx idx)) → motive (cat::cats) (mvil.extend cat idx il req))
  : motive cats mvil :=
  recExtend nil single extend cats mvil


end MvInterleaver


end Nemonuri

end
