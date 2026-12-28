module



public import Nemonuri.Interleaver.Multivariate.PreMvInterleaver
public import Nemonuri.Interleaver.AreConnected


@[expose] public section

set_option autoImplicit false


namespace Nemonuri.PreMvInterleaver

universe u

variable {cats: List (Interleaver.Cat.{u})}



def AreConnectedTriple (pmvil: PreMvInterleaver cats) (idx1 idx2 idx3: Fin2 cats.length) : Prop :=
  (pmvil.getInterleaver idx1 idx2).AreConnected (pmvil.getInterleaver idx2 idx3)


namespace AreConnectedTriple

theorem one_one_one (pmvil: PreMvInterleaver cats) (idx: Fin2 cats.length) : pmvil.AreConnectedTriple idx idx idx :=
  pmvil.getInterleaver_areConnected idx

theorem one_two_one (pmvil: PreMvInterleaver cats) (idx1 idx2: Fin2 cats.length) : pmvil.AreConnectedTriple idx1 idx2 idx1 := by
  dsimp [AreConnectedTriple]
  conv => arg 2; rw [← (pmvil.getInterleaver_symm idx1 idx2)]
  exact Interleaver.AreConnected.self_symm _

open Interleaver in
theorem triple_flip {pmvil: PreMvInterleaver cats} {idx1 idx2 idx3: Fin2 cats.length} (h: pmvil.AreConnectedTriple idx1 idx2 idx3)
  : pmvil.AreConnectedTriple idx3 idx2 idx1 := by
  dsimp [AreConnectedTriple] at h ⊢
  apply AreConnected.of_symm_symm
  simp [pmvil.getInterleaver_symm]
  exact h



open Interleaver in
theorem comp_one_two_one {pmvil: PreMvInterleaver cats} {idx1 idx2: Fin2 cats.length} (h: pmvil.AreConnectedTriple idx1 idx1 idx2)
  : (pmvil.getInterleaver idx1 idx2).comp (pmvil.getInterleaver idx2 idx1) = pmvil.getInterleaver idx1 idx1 := by
  refine IsSubId.eq_of_areConnected ?_ ?_ ?_
  · rw [← (pmvil.getInterleaver_symm idx1 idx2)]
    exact IsSubId.of_comp_right_symm _
  · exact pmvil.getInterleaver_isSubId _
  · refine AreConnected.comp_left ?_ ?_
    · rw [← (pmvil.getInterleaver_symm idx1 idx2)]
      exact AreConnected.self_symm _
    · have lm1 := h.triple_flip
      dsimp [AreConnectedTriple] at lm1
      exact lm1




end AreConnectedTriple

/-
def IsConnectedFinset (pmvil: PreMvInterleaver cats) (fs: Finset (Fin2 cats.length)) : Prop :=
  ∀(idx1 idx2 idx3: fs), pmvil.AreConnectedTriple idx1 idx2 idx3
-/


def IsAllConnected (pmvil: PreMvInterleaver cats) : Prop := ∀(idx1 idx2 idx3: Fin2 cats.length), pmvil.AreConnectedTriple idx1 idx2 idx3 --pmvil.IsConnectedFinset Finset.univ


namespace IsAllConnected


theorem of_nil (pmvil: PreMvInterleaver []) : pmvil.IsAllConnected := by
  simp [IsAllConnected]

open Interleaver in
theorem of_singleton {cat: Interleaver.Cat} (pmvil: PreMvInterleaver [cat]) : pmvil.IsAllConnected := by
  rcases pmvil
  simp [IsAllConnected, AreConnectedTriple]
  intro idx
  rcases idx with _ | _
  · simp [getInterleaver]
    refine IsSubId.areConnected ?_
    exact IsSubId.of_ofIndicator _
  · contradiction

open Interleaver in
theorem of_ofInterleaver {cat cat2: Interleaver.Cat} (il: Interleaver cat cat2) : (PreMvInterleaver.ofInterleaver il).IsAllConnected := by
  dsimp [IsAllConnected]
  intro idx1 idx2 idx3
  rcases idx1 with _ | ⟨idx1⟩
  <;> rcases idx2 with _ | ⟨idx2⟩
  <;> rcases idx3 with _ | ⟨idx3⟩
  · exact AreConnectedTriple.one_one_one _ _
  · dsimp [AreConnectedTriple]
    simp [ofInterleaver, getInterleaver]
    rcases idx3
    · conv =>
        arg 2
        cbv
      exact AreConnected.of_isSharableLeft_ofIndicator il
    · contradiction
  · exact AreConnectedTriple.one_two_one _ _ _
  · revert idx2 idx3
    simp
    intro idx
    rcases idx
    · dsimp [AreConnectedTriple]
      simp [ofInterleaver, getInterleaver]
      conv =>
        arg 1
        cbv
      exact AreConnected.of_isSharableRight_ofIndicator il
    · contradiction
  · rcases idx1
    · dsimp [AreConnectedTriple]
      simp [ofInterleaver, getInterleaver]
      apply AreConnected.of_symm_symm
      erw [Interleaver.symm_symm, ofIndicator_symm]
      conv =>
        arg 2
        cbv
      exact AreConnected.of_isSharableLeft_ofIndicator il
    · contradiction
  · revert idx1 idx3
    simp
    intro idx
    exact AreConnectedTriple.one_two_one _ _ _
  · revert idx1 idx2
    simp
    intro idx
    rcases idx
    · dsimp [AreConnectedTriple]
      simp [ofInterleaver, getInterleaver]
      apply AreConnected.of_symm_symm
      erw [Interleaver.symm_symm, ofIndicator_symm]
      conv =>
        arg 1
        cbv
      exact AreConnected.of_isSharableRight_ofIndicator il
    · contradiction
  · revert idx1 idx2 idx3
    simp
    intro _
    exact AreConnectedTriple.one_one_one _ _


theorem of_cons {pmvil: PreMvInterleaver cats} {cat: Interleaver.Cat} {ind: cat → Bool} {ilMap: (idx: Fin2 cats.length) → Interleaver cat (cats.get2 idx)}
  (req: (pmvil.cons cat ind cats ilMap).IsAllConnected) : pmvil.IsAllConnected := by
  dsimp [IsAllConnected, AreConnectedTriple] at req ⊢
  intro idx1 idx2 idx3
  specialize req idx1.fs idx2.fs idx3.fs
  simpa [getInterleaver] using req





open Interleaver in
theorem areConnected_of_areConnected {pmvil: PreMvInterleaver cats} (h: pmvil.IsAllConnected) (idx1: Fin2 cats.length) (α: Type*)
  (il: Interleaver α (cats.get2 idx1).carrier) (idx2: Fin2 cats.length) (req: il.AreConnected (pmvil.getInterleaver idx1 idx2)) (idx3: Fin2 cats.length)
  : il.AreConnected (pmvil.getInterleaver idx1 idx3) := by
  by_cases lm1: idx1 = idx3
  · subst lm1
    have lm2 := (h idx1 idx1 idx2).comp_one_two_one
    rw [← lm2]
    refine AreConnected.comp_right ?_ ?_
    · exact req
    · rw [← (pmvil.getInterleaver_symm idx1 idx2)]
      exact AreConnected.self_symm _
  · have lm2 := h.areConnected_of_areConnected idx1 α il idx2 req idx1
    have lm3 := h idx1 idx1 idx3
    dsimp [AreConnectedTriple] at lm3
    have lm4 := lm2.comp_right lm3
    rw [IsSubId.comp_right_eq_right_of_areConnected ?h1 _ lm3] at lm4
    case h1 => exact pmvil.getInterleaver_isSubId _
    exact lm4
  termination_by (if idx1 = idx3 then 0 else 1)
  decreasing_by
    simp [lm1]




open Interleaver in
theorem extend {cats: List Interleaver.Cat} {pmvil: PreMvInterleaver cats} (h: pmvil.IsAllConnected) (cat: Interleaver.Cat) (idx: Fin2 cats.length)
  (il: Interleaver cat.carrier (cats.get2 idx).carrier) (req: il.AreConnected (pmvil.getInterleaver idx idx))
  : (pmvil.extend cat idx il).IsAllConnected := by
  generalize lm1: pmvil.extend cat idx il = pmvil2
  replace lm1 := lm1.symm
  have lm2 (idx3: Fin2 cats.length) : pmvil2.AreConnectedTriple Fin2.fz Fin2.fz idx3.fs := by
    subst lm1
    simp [AreConnectedTriple, PreMvInterleaver.extend, getInterleaver]
    rw [Interleaver.comp_symm, Interleaver.symm_symm]
    refine AreConnected.comp_right ?_ ?_
    · exact AreConnected.of_isSharableLeft_ofIndicator _
    · rw [pmvil.getInterleaver_symm]
      exact h.areConnected_of_areConnected _ _ il idx req idx3
  have lm3 (idx2 idx3: Fin2 cats.length) : pmvil2.AreConnectedTriple Fin2.fz idx2.fs idx3.fs := by
    subst lm1
    simp [AreConnectedTriple, PreMvInterleaver.extend, getInterleaver]
    rw [Interleaver.comp_symm, Interleaver.symm_symm]
    refine AreConnected.comp_left ?_ ?_
    · rw [pmvil.getInterleaver_symm]
      exact h.areConnected_of_areConnected _ _ il idx req idx2
    · rw [pmvil.getInterleaver_symm]
      exact h idx idx2 idx3
  intro idx1 idx2 idx3
  dsimp at idx1 idx2 idx3
  rcases idx1 with _ | ⟨idx1⟩
  <;> rcases idx2 with _ | ⟨idx2⟩
  <;> rcases idx3 with _ | ⟨idx3⟩
  · exact AreConnectedTriple.one_one_one _ _
  · exact lm2 idx3
  · exact AreConnectedTriple.one_two_one _ _ _
  · exact lm3 idx2 idx3
  · apply AreConnectedTriple.triple_flip
    exact lm2 idx1
  · subst lm1
    simp [AreConnectedTriple, PreMvInterleaver.extend, getInterleaver]
    simp [Interleaver.comp_symm, Interleaver.symm_symm, pmvil.getInterleaver_symm]
    refine AreConnected.comp_left ?_ ?_
    · apply AreConnected.of_symm_symm
      simp [Interleaver.symm_symm, pmvil.getInterleaver_symm]
      exact h.areConnected_of_areConnected _ _ il idx req idx1
    · refine AreConnected.comp_right ?_ ?_
      · exact AreConnected.symm_self _
      · exact h.areConnected_of_areConnected _ _ il idx req idx3
  · apply AreConnectedTriple.triple_flip
    exact lm3 idx2 idx1
  · subst lm1
    simp [AreConnectedTriple, PreMvInterleaver.extend, getInterleaver]
    have lm4 := h idx1 idx2 idx3
    dsimp [AreConnectedTriple] at lm4
    exact lm4

/-
theorem getInterleaver_eq_comp_of_map {cats: List Interleaver.Cat.{u}} {pmvil: PreMvInterleaver cats}
  {cat: Interleaver.Cat} {ind: cat → Bool} {ilMap: (idx: Fin2 cats.length) → Interleaver cat (cats.get2 idx)}
  (h: (pmvil.cons cat ind cats ilMap).IsAllConnected) (idx1 idx2: Fin2 cats.length)
  : pmvil.getInterleaver idx1 idx2 = (ilMap idx1).symm.comp (ilMap idx2) := by
  apply Interleaver.ext
  intro x1 x2
  rw [Bool.eq_iff_iff, Interleaver.comp_areShare_eq_true_iff_exists]
  simp [Interleaver.symm_areShare_eq_areShare]
  constructor
  · intro lm1
    have lm2 := h Fin2.fz idx1.fs idx2.fs
    have lm3 := h Fin2.fz idx2.fs idx1.fs
    simp [AreConnectedTriple, getInterleaver] at lm2 lm3
    rcases lm2 with ⟨lm2_1, lm2_2⟩
    rcases lm3 with ⟨lm3_1, lm3_2⟩
    specialize lm2_2 x1 x2 lm1
    specialize lm3_2 x2 x1 ?h1
    case h1 =>
      rw [← pmvil.getInterleaver_symm]
      dsimp [Interleaver.symm_areShare_eq_areShare]
      exact lm1
    rcases lm2_2 with ⟨x_1, lm2_2⟩
    rcases lm3_2 with ⟨x_2, lm3_2⟩
    exists x_1
    simp [lm2_2]
    have lm4 := h idx1.fs Fin2.fz idx2.fs
    simp [AreConnectedTriple, getInterleaver] at lm4
    rcases lm4 with ⟨lm4_1, lm4_2⟩
    dsimp [Interleaver.symm_areShare_eq_areShare] at lm4_1 lm4_2
    specialize lm4_1 x_1 x1 lm2_2
    specialize lm4_2 x_2 x2 lm3_2
    rcases lm4_1 with ⟨x2_2, lm4_1⟩
    rcases lm4_2 with ⟨x1_2, lm4_2⟩
-/



/-
    specialize lm2_1 x1 x_1 lm2_2
    specialize lm3_1 x2 x_2 lm3_2
    rcases lm2_1 with ⟨x2_2, lm2_1⟩
    rcases lm3_1 with ⟨x1_2, lm3_1⟩
    conv at lm3_1 =>
      rw [← pmvil.getInterleaver_symm]
      dsimp [Interleaver.symm_areShare_eq_areShare]
    have lm4 := (pmvil.getInterleaver idx1 idx2).valid
    have lm5 := lm4.areShare_rightUnique lm1 lm2_1
    subst lm5
    have lm5 := lm4.areShare_leftUnique lm2_1 lm3_1
    subst lm5
-/
    --replace lm2 := lm2.left_exists x1 x2 lm1
/-
  have lm1 := h Fin2.fz idx1.fs idx2.fs
  simp [AreConnectedTriple, getInterleaver] at lm1
  rcases lm1 with ⟨lm1_1, lm1_2⟩
-/



/-
open Interleaver in
theorem comp_eq_of_zero_succ_succ {cat: Interleaver.Cat} {cats: List Interleaver.Cat.{u}} {pmvil: PreMvInterleaver (cat::cats)}
  (h: pmvil.IsAllConnected) (idx1 idx2: Fin2 cats.length)
  : (pmvil.getInterleaver Fin2.fz idx1.fs).comp (pmvil.getInterleaver idx1.fs idx2.fs) = pmvil.getInterleaver Fin2.fz idx2.fs := by
  rcases lm2: pmvil with _ | ⟨_,ind,_,ilMap,pmvil2⟩
  simp [getInterleaver]
  by_cases lm1: idx1 = idx2
  · subst lm1
    refine IsSubId.comp_left_eq_left_of_areConnected ?_ _ ?_
    · exact pmvil2.getInterleaver_isSubId idx1
    · subst lm2
      have lm1 := h Fin2.fz idx1.fs idx1.fs
      simp [AreConnectedTriple, getInterleaver] at lm1
      exact lm1
  · have lm3 := lm2 ▸ h
-/


/-
def recExtend.{um}
  {motive: (cats: List Interleaver.Cat.{u}) → (pmvil: PreMvInterleaver cats) → pmvil.IsAllConnected → Sort um}
  (nil: motive [] (.nil) (.of_nil _))
  (single: (cat: Interleaver.Cat) → (ind: cat → Bool) → motive [cat] (.cons cat ind [] (fun x => nomatch x) .nil) (.of_singleton _))
  (extend: (cats: List Interleaver.Cat.{u}) → (pmvil: PreMvInterleaver cats) → (req1: pmvil.IsAllConnected) → (motive cats pmvil req1) →
           (cat: Interleaver.Cat) → (idx: Fin2 cats.length) → (il: Interleaver cat.carrier (cats.get2 idx).carrier) →
           (req2: il.AreConnected (pmvil.getInterleaver idx idx)) → motive (cat::cats) (pmvil.extend cat idx il) (req1.extend cat idx il req2))
  (cats: List Interleaver.Cat.{u}) (pmvil: PreMvInterleaver cats) (h: pmvil.IsAllConnected)
  : motive cats pmvil h :=
  match cats, pmvil with
  | [], .nil => nil
  | cat::cats, .cons _ ind _ ilMap pmvil =>
  match cats, pmvil with
  | [], .nil => single cat ind |> cast (by
    congr
    apply funext
    intro idx
    contradiction)
  | cat2::cats, .cons _ ind2 _ ilMap2 pmvil =>
    let cats2 := cat2::cats
    let pmvil2 : PreMvInterleaver cats2 := .cons _ ind2 _ ilMap2 pmvil
    have lm1 : pmvil2.IsAllConnected := h.of_cons
    have lm2 : (ilMap Fin2.fz).AreConnected (pmvil2.getInterleaver Fin2.fz Fin2.fz) := by
      have (eq := lm2_1) pmvil2_1 := pmvil2
      subst pmvil2
      rw [← lm2_1] at lm1 ⊢ h
      specialize h Fin2.fz Fin2.fz.fs Fin2.fz.fs
      simp [AreConnectedTriple, getInterleaver] at h
      exact h
    extend cats2 pmvil2 lm1 (recExtend nil single extend cats2 pmvil2 lm1) cat Fin2.fz (ilMap Fin2.fz) lm2 |> cast (by
      have (eq := lm3) pmvil2_1 := pmvil2
      subst cats2
      subst pmvil2
      congr
      rw [← lm3] at h ⊢ lm2 lm1
      simp [PreMvInterleaver.extend]
      refine ⟨?_, ?_⟩
      · apply funext
        specialize h Fin2.fz Fin2.fz Fin2.fz.fs
        simp [AreConnectedTriple, getInterleaver] at h
        erw [Interleaver.areConnected_iff] at h
        simp [Interleaver.ofIndicator] at h
        intro x
        specialize h x
        rw [Bool.eq_iff_iff]
        dsimp [Sharer.isSharableLeft]
        rw [Option.isSome_iff_exists]
        have lm4 := (ilMap Fin2.fz).valid.shareLeft?_areShare x
        dsimp at lm4
        simp [lm4]
        constructor
        · intro lm5
          simp [lm5] at h
          revert h
          simp
          intro _ lm6
          erw [decide_eq_true_iff] at lm6
          subst lm6
          exact id
        · intro lm5
          have lm6 req := h.mp ⟨x, req⟩
          simp at lm6
          exact lm6 lm5
      · apply funext
        intro idx
        erw [Interleaver.comp_symm, Interleaver.symm_symm, pmvil2_1.getInterleaver_symm]
        rcases idx with _ | ⟨idx⟩
        · erw [Interleaver.IsSubId.comp_left_eq_left_of_areConnected ?h1 _ lm2]
          case h1 => exact pmvil2_1.getInterleaver_isSubId _
        ·
-/
/-
          subst lm3
          simp [getInterleaver] at lm2 ⊢
          have lm3 := h Fin2.fz.fs Fin2.fz idx.fs.fs
          simp [AreConnectedTriple, getInterleaver] at lm3
-/

/-
      apply PreMvInterleaver.ext
      intro idx1 idx2
      rcases idx1 with _ | ⟨idx1⟩
      <;> rcases idx2 with _ | ⟨idx2⟩
      <;> simp [PreMvInterleaver.extend, getInterleaver]
      · erw [Interleaver.ofIndicator_injective.eq_iff]
        specialize h Fin2.fz Fin2.fz Fin2.fz.fs
        simp [AreConnectedTriple, getInterleaver] at h
        erw [Interleaver.areConnected_iff] at h
        simp [Interleaver.ofIndicator] at h
        apply funext
        intro x
        specialize h x
        rw [Bool.eq_iff_iff]
        dsimp [Sharer.isSharableLeft]
        rw [Option.isSome_iff_exists]
        have lm4 := (ilMap Fin2.fz).valid.shareLeft?_areShare x
        dsimp at lm4
        simp [lm4]
        constructor
        · intro lm5
          simp [lm5] at h
          revert h
          simp
          intro _ lm6
          erw [decide_eq_true_iff] at lm6
          subst lm6
          exact id
        · intro lm5
          have lm6 req := h.mp ⟨x, req⟩
          simp at lm6
          exact lm6 lm5
      ·
-/
--    )
    --extend cats2 pmvil2
    --have lm1 : pmvil.IsAllConnected := h.of_cons
    --extend cats pmvil lm1 (recExtend nil extend cats pmvil lm1) cat

/-
  induction pmvil with
  | nil => dsimp at idx; contradiction
  | cons cat2 ind cats ilMap pmvil lm1 =>
    specialize lm1 h.of_cons
    dsimp at idx
    generalize lm2: PreMvInterleaver.cons cat2 ind cats ilMap pmvil = pmvil2
    generalize lm3: pmvil2.extend cat idx il = pmvil3
    rcases idx with _ | ⟨idx⟩
    · --simp [getInterleaver] at req
      dsimp at il
      rw [PreMvInterleaver.ext_iff] at lm3
      intro idx1 idx2 idx3
      have lm4 := lm3 Fin2.fz Fin2.fz
      simp [PreMvInterleaver.extend, getInterleaver] at lm4
      rcases idx1 with _ | ⟨idx1⟩
      <;> rcases idx2 with _ | ⟨idx2⟩
      <;> rcases idx3 with _ | ⟨idx3⟩
      · exact AreConnectedTriple.one_one_one _ _
      · dsimp [AreConnectedTriple]
        simp [← lm4]
        specialize lm3 Fin2.fz idx3.fs
        conv at lm3 =>
          lhs
          simp [PreMvInterleaver.extend, getInterleaver]
          erw [Interleaver.comp_symm]
          simp [Interleaver.symm_symm]
        simp [← lm3]
        refine AreConnected.comp_right ?_ ?_
        · exact AreConnected.of_isSharableLeft_ofIndicator _
        · rcases idx3 with _ | ⟨idx3⟩
          · simp [← lm2, getInterleaver]
            erw [ofIndicator_symm]
            exact req
          · simp [← lm2, getInterleaver]
            erw [Interleaver.symm_symm]
-/




/-

-/
      --conv at lm3 =>
      --  simp [PreMvInterleaver.extend]

      --simp [PreMvInterleaver.extend]



/-


open Interleaver in
theorem getInterleaver_eq_comp {cat: Interleaver.Cat} {ind: cat → Bool} {ilMap: (idx: Fin2 cats.length) → Interleaver cat (cats.get2 idx)}
  (req: (pmvil.cons cat ind cats ilMap).IsAllConnected) (idx1 idx2: Fin2 cats.length) : pmvil.getInterleaver idx1 idx2 = (ilMap idx1).symm.comp (ilMap idx2) := by
  by_cases lm1: idx1 = idx2
  · subst lm1
    specialize req Fin2.fz idx1.fs idx1.fs
    simp [AreConnectedTriple, getInterleaver] at req
    refine IsSubId.eq_of_areConnected ?_ ?_ ?_
    · exact pmvil.getInterleaver_isSubId _
    · exact IsSubId.of_comp_left_symm _
    · refine AreConnected.comp_right ?_ ?_
      · have lm1 := req.symm_symm
        simpa [getInterleaver_symm] using lm1
      · exact AreConnected.symm_self _
  · have lm2 := req idx1.fs Fin2.fz idx2.fs
    simp [AreConnectedTriple, getInterleaver] at lm2
  --have lm1 := req.of_cons
-/
/-
  rcases cats with _ | ⟨cat2, cats⟩
  · dsimp at idx1
    contradiction
  · dsimp at idx1 idx2 ilMap req
    rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    · specialize req Fin2.fz Fin2.fz.fs Fin2.fz.fs
      simp [AreConnectedTriple, getInterleaver] at req
      refine IsSubId.eq_of_areConnected ?_ ?_ ?_
      · exact pmvil.getInterleaver_isSubId _
      · exact IsSubId.of_comp_left_symm _
      · refine AreConnected.comp_right ?_ ?_
        · have lm2 := req.symm_symm
          erw [pmvil.getInterleaver_symm Fin2.fz Fin2.fz] at lm2
          exact lm2
        · exact AreConnected.symm_self _
    · specialize req Fin2.fz.fs Fin2.fz idx2.fs.fs
-/


/-
  rcases pmvil with _ | ⟨cat2, ind2, cats, ilMap2, pmvil⟩
  · dsimp at idx1; contradiction
  · dsimp at ilMap idx1 idx2
    rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    · simp [getInterleaver]
-/



/-
theorem comp_eq {pmvil: PreMvInterleaver cats} (h: pmvil.IsAllConnected) (idx1 idx2 idx3: Fin2 cats.length)
  : ((pmvil.getInterleaver idx1 idx2).comp (pmvil.getInterleaver idx2 idx3)) = pmvil.getInterleaver idx1 idx3 := by
  induction pmvil with
  | nil => dsimp at idx1; contradiction
  | cons cat ind cats ilMap pmvil lm1 =>
    specialize lm1 h.of_cons
    dsimp at idx1 idx2 idx3
    rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    <;> rcases idx3 with _ | ⟨idx3⟩
    <;> simp [getInterleaver]
    · refine Interleaver.IsSubId.comp_self_self_eq_self ?_
      exact Interleaver.IsSubId.of_ofIndicator _
    · refine Interleaver.IsSubId.comp_right_eq_right_of_areConnected ?_ (ilMap idx3) ?_
      · exact Interleaver.IsSubId.of_ofIndicator _
      · specialize h Fin2.fz Fin2.fz idx3.fs
        simp [AreConnectedTriple, getInterleaver] at h
        exact h
    · specialize h idx2.fs Fin2.fz Fin2.fz
      simp [AreConnectedTriple, getInterleaver] at h
      have lm2 := h.symm_comp_left_comp_right_eq_right
      conv at lm2 =>
        simp [Interleaver.symm_symm]
        lhs
        rw [Interleaver.IsSubId.comp_left_eq_left_of_areConnected ?h1 _ ?h2]
        case h1 => tactic => exact Interleaver.IsSubId.of_ofIndicator _
        case h2 => tactic =>
          refine Interleaver.AreConnected.comp_left ?_ h
          · exact Interleaver.AreConnected.self_symm _
      exact lm2
    · refine Interleaver.AreConnected.comp_right_inj (ilMap idx2).symm _ _ ?_ ?_ |>.mp ?_
      · refine Interleaver.AreConnected.comp_right ?_ ?_
        · exact Interleaver.AreConnected.symm_self _
        · specialize h Fin2.fz idx2.fs idx3.fs
          simpa [AreConnectedTriple, getInterleaver] using h
      · specialize h idx2.fs Fin2.fz idx3.fs
        simpa [AreConnectedTriple, getInterleaver] using h
      · conv =>
          lhs
          rw [← Interleaver.assoc]
          rw [Interleaver.IsSubId.comp_right_eq_right_of_areConnected ?h1 _ ?h2]
          case h1 => tactic => exact Interleaver.IsSubId.of_comp_left_symm (ilMap idx2)
          case h2 => tactic =>
            refine Interleaver.AreConnected.comp_left ?_ ?_
            · exact Interleaver.AreConnected.symm_self _
            · specialize h Fin2.fz idx2.fs idx3.fs
              simpa [AreConnectedTriple, getInterleaver] using h


        --
-/
      --(pmvil.getInterleaver idx3 idx2) _ _ ?_ ?_ |>.mp ?_
/-
      have lm2 := h idx2.fs idx3.fs Fin2.fz
      have lm3 := h Fin2.fz idx2.fs idx3.fs
      simp [AreConnectedTriple, getInterleaver] at lm2 lm3
      have lm4 := lm3.comp_left lm2
-/
      --specialize lm1 idx2 idx3 idx3
      --specialize h Fin2.fz idx2.fs idx3.fs
      ----simp [AreConnectedTriple, getInterleaver] at h
      --specialize lm1


/-
  dsimp [IsAllConnected, AreConnectedTriple] at h
  apply Interleaver.ext
  intro x1 x3
  rw [Bool.eq_iff_iff, Interleaver.comp_areShare_eq_true_iff_exists]
  simp
  constructor
  · rintro ⟨x2, lm3, lm4⟩
-/
/-
  dsimp [AreConnectedTriple] at h

  rcases h with ⟨lm1, lm2⟩
  simp
  constructor
  · rintro ⟨x2, lm3, lm4⟩
    specialize lm1 x2 x1 lm3
    specialize lm2 x2 x3 lm4
-/

/-
theorem of_single {cat: Interleaver.Cat} (pmvil: PreMvInterleaver [cat]) : pmvil.IsAllConnected := by
  rcases pmvil with _ | _
  · dsimp [IsAllConnected]
    simp
  · contradiction


theorem getInterleaver_comp {cats: List (Interleaver.Cat)} {pmvil: PreMvInterleaver cats} (h: pmvil.IsAllConnected) (idx1 idx2 idx3: Fin2 cats.length)
  : (pmvil.getInterleaver idx1 idx2).comp (pmvil.getInterleaver idx2 idx3) = pmvil.getInterleaver idx1 idx3 := by
  rcases pmvil with _ | ⟨cat,cats,ilMap,pmvil⟩
  · revert idx1 idx2 idx3
    simp
    intro idx
    rcases idx
    · simp [getInterleaver, Interleaver.comp_id]
    · contradiction
  · dsimp at idx1 idx2 idx3
    dsimp [IsAllConnected] at h
    simp [areConnectedTriple_iff] at h
    have lm3 (idx1 idx2 idx3: Fin2 (cats.length)) := h idx1.fs idx2.fs idx3.fs
    simp [getInterleaver] at lm3
    simp [← areConnectedTriple_iff] at lm3
    change pmvil.IsAllConnected at lm3
    rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    <;> rcases idx3 with _ | ⟨idx3⟩
    <;> simp [getInterleaver]
    · simp [Interleaver.comp_id]
    · simp [Interleaver.id_comp]
    · specialize h Fin2.fz idx2.castSucc idx2.fs
      have := Interleaver.comp_symm
-/
/-
theorem whisker_areConnected {cats: List (Interleaver.Cat)} {pmvil: PreMvInterleaver cats} (h: pmvil.IsAllConnected)
  {cat: Interleaver.Cat} {idx1: Fin2 cats.length} {il: Interleaver cat (cats.get2 idx1)} {idx2: Fin2 cats.length}
  (req: il.AreConnected (pmvil.getInterleaver idx1 idx2)) (idx3: Fin2 cats.length)
  : il.AreConnected (pmvil.getInterleaver idx1 idx3) := by
  rcases pmvil with _ | ⟨cat2,cats,ilMap,pmvil⟩
  · revert idx1 idx2 idx3
    simp
  · dsimp at idx1 idx2 idx3
    dsimp [IsAllConnected] at h
    simp [areConnectedTriple_iff] at h
    have lm3 (idx1 idx2 idx3: Fin2 (cats.length)) := h idx1.fs idx2.fs idx3.fs
    simp [getInterleaver] at lm3
    simp [← areConnectedTriple_iff] at lm3
    change pmvil.IsAllConnected at lm3
    rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    <;> rcases idx3 with _ | ⟨idx3⟩
    <;> (simp [getInterleaver] at req ⊢)
    · assumption
    · dsimp at il
      simp [Interleaver.areConnected_iff] at req ⊢
      simp [Interleaver.id_areShare_eq_true_iff_eq] at req
      intro x2
      specialize req x2
      simp [req]
      rcases req with ⟨x1, req⟩
      specialize h Fin2.fz.fs
-/
/-
    rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    <;> rcases idx3 with _ | ⟨idx3⟩
    <;> (simp [getInterleaver] at req ⊢)
    · assumption
    · dsimp at il
      dsimp [IsAllConnected] at h
      simp [areConnectedTriple_iff] at h
      have lm3 (idx1 idx2 idx3: Fin2 (cats.length)) := h idx1.fs idx2.fs idx3.fs
      simp [getInterleaver] at lm3
      rcases req with ⟨lm1, lm2⟩
      simp [Interleaver.id_areShare_eq_true_iff_eq] at lm1 lm2
      simp [Interleaver.areConnected_iff]
      intro x2
      specialize lm2 x2
      simp [lm2]
-/

  --dsimp [IsAllConnected] at h

/-
theorem extend {cats: List (Interleaver.Cat)} {pmvil: PreMvInterleaver cats} (h: pmvil.IsAllConnected)
  (cat: Interleaver.Cat) (idx: Fin2 cats.length) (il: Interleaver cat (cats.get2 idx)) (idx2: Fin2 cats.length) (req: il.AreConnected (pmvil.getInterleaver idx idx2))
  : (pmvil.extend cat idx il).IsAllConnected := by
  revert h
  simp [IsAllConnected]
  intro lm1 sIdx1 sIdx2 sIdx3
  rcases sIdx1 with _ | ⟨sIdx1⟩
  <;> rcases sIdx2 with _ | ⟨sIdx2⟩
  <;> rcases sIdx3 with _ | ⟨sIdx3⟩
  <;> (try simp)
  <;> (simp [areConnectedTriple_iff] at ⊢ lm1)
  · simp [extend_getInterleaver_zero_succ, extend_getInterleaver_succ_zero]
    exact Interleaver.AreConnected.symm_self _
  · intro lm2
    simp [extend_getInterleaver_zero_succ]
    conv =>
      rhs
      simp [PreMvInterleaver.extend, PreMvInterleaver.getInterleaver]
    conv =>
      lhs
      rw [Interleaver.comp_symm, Interleaver.symm_symm]
    refine Interleaver.AreConnected.comp_left ?_ ?_
    · rw [pmvil.getInterleaver_symm_eq_symm]
-/
/-
    by_cases lm3: idx = sIdx3
    · subst lm3
      refine Interleaver.AreConnected.comp_symm ?_
    --
-/



end IsAllConnected


/-
structure AllConnected (cats: List (Interleaver.Cat.{u})) where
  toPre: PreMvInterleaver cats
  valid: toPre.IsAllConnected
-/





/-
def AgreeConnected (pmvil: PreMvInterleaver cats) (idx1 idx3: Fin2 cats.length) (level: Fin2 (cats.length+1)) : Prop :=
  ∀(idx2: Fin2 cats.length), (level.rev ≤ idx2.castSucc) → pmvil.AreConnectedTriple idx1 idx2 idx3


structure PartialConnected (pmvil: PreMvInterleaver cats) (idx1 idx3: Fin2 cats.length) where
  agreeLevel: Fin2 (cats.length+1)
  valid: pmvil.AgreeConnected idx1 idx3 agreeLevel
-/


/-
structure Connection {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (idx1 idx2: Fin2 cats.length) where
  val: Fin2 cats.length
  valid: (pmvil.getInterleaver idx1 val).CanConnect (pmvil.getInterleaver val idx2)
-/


/-
def CanConnectAt {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (idx1 idx2 idx3: Fin2 cats.length) : Prop :=
  (pmvil.getInterleaver idx1 idx2).CanConnect (pmvil.getInterleaver idx2 idx3)

def AgreeConnect {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (n: Fin2 cats.length) : Prop :=
  ∀⦃idx1 idx2 idx3: Fin2 cats.length⦄, (idx1 < n) → (idx2 < n) → (idx3 < n) → (pmvil.CanConnectAt idx1 idx2 idx3)
-/



end Nemonuri.PreMvInterleaver

end
