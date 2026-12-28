module


public import Nemonuri.Interleaver.Cat
public import Nemonuri.Interleaver.AreConnected
public import Nemonuri.Data.List.BuildStep


@[expose] public section

set_option autoImplicit false


namespace Nemonuri

universe u

inductive PreMvInterleaver : List (Interleaver.Cat.{u}) → Type (u+1) where
  | nil : PreMvInterleaver []
  | cons (cat: Interleaver.Cat) (ind: cat → Bool)
         (cats: List (Interleaver.Cat)) (ilMap: (idx: Fin2 cats.length) → Interleaver cat (cats.get2 idx)) :
         PreMvInterleaver cats → PreMvInterleaver (cat::cats)


namespace PreMvInterleaver

instance : Inhabited (PreMvInterleaver []) := ⟨.nil⟩

instance : Subsingleton (PreMvInterleaver []) where
  allEq x1 x2 := by
    rcases x1
    rcases x2
    rfl


def count {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) : ℕ :=
  match pmvil with
  | .nil => 0
  | .cons cat _ cats _ pmvil => pmvil.count + cats.length + 1

theorem count_eq {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) : pmvil.count = (cats.length * (cats.length + 1) / 2) := by
  have lm_aux (n: ℕ) : (2 ∣ (n * (n+1))) := by
    induction n with
    | zero => simp
    | succ n lm1 =>
      dsimp [Dvd.dvd] at ⊢ lm1
      rcases lm1 with ⟨c1, lm1⟩
      conv =>
        arg 1
        ext
        lhs
        rw [Nat.add_assoc, Nat.mul_comm, Nat.add_mul, lm1]
      exists (c1 + (n+1))
      conv =>
        rhs
        rw [Nat.mul_add]
  rw [← Nat.mul_left_inj (?h1: 2 ≠ 0)]
  case h1 => simp
  conv =>
    rhs
    rw [Nat.div_mul_cancel (lm_aux _)]
  induction pmvil with
  | nil => simp [count]
  | cons cat _ cats _ pmvil lm1 =>
    simp [count]
    conv =>
      conv =>
        lhs
        rw [Nat.add_assoc, Nat.add_mul, lm1]
        rhs
        rw [Nat.mul_comm]
      conv =>
        rhs
        rw [Nat.add_assoc, Nat.mul_comm, Nat.add_mul]


def getInterleaver {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (idx1 idx2: Fin2 cats.length) : Interleaver (cats.get2 idx1) (cats.get2 idx2) :=
  match cats, pmvil with
  | [], .nil => False.elim (by dsimp at idx1; contradiction)
  | cat::cats, .cons _ ind _ ilMap pmvil =>
  match idx1, idx2 with
  | Fin2.fz, Fin2.fz => Interleaver.ofIndicator ind
  | Fin2.fz, Fin2.fs idx2 => ilMap idx2
  | Fin2.fs idx1, Fin2.fz => (ilMap idx1).symm
  | Fin2.fs idx1, Fin2.fs idx2 => pmvil.getInterleaver idx1 idx2


theorem getInterleaver_symm {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (idx1 idx2: Fin2 cats.length)
  : (pmvil.getInterleaver idx1 idx2).symm = (pmvil.getInterleaver idx2 idx1) := by
  induction pmvil with
  | nil => dsimp at idx1; contradiction
  | cons cat ind cats ilMap pmvil lm1 =>
    dsimp at idx1 idx2
    rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    <;> simp [getInterleaver]
    · refine Interleaver.IsSubId.symm_eq_self ?_
      exact Interleaver.IsSubId.of_ofIndicator _
    · simp [Interleaver.symm_symm]
    · exact lm1 idx1 idx2

theorem getInterleaver_isSubId {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (idx: Fin2 cats.length)
  : (pmvil.getInterleaver idx idx).IsSubId := by
  induction pmvil with
  | nil => dsimp at idx; contradiction
  | cons cat ind cats ilMap pmvil lm1 =>
    dsimp at idx
    rcases idx with _ | ⟨idx⟩
    · simp [getInterleaver]
      exact Interleaver.IsSubId.of_ofIndicator _
    · simp [getInterleaver]
      exact lm1 idx

theorem getInterleaver_areConnected {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (idx: Fin2 cats.length)
  : (pmvil.getInterleaver idx idx).AreConnected (pmvil.getInterleaver idx idx) :=
  (pmvil.getInterleaver_isSubId idx).areConnected



def ofInterleaver {cat1 cat2: Interleaver.Cat} (il: Interleaver cat1 cat2) : PreMvInterleaver [cat1, cat2] :=
  PreMvInterleaver.cons cat2 il.isSharableRight [] (fun idx => nomatch idx) (.nil)
  |> .cons cat1 il.isSharableLeft [cat2] (fun idx => match idx with | Fin2.fz => il)


def extend {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (cat: Interleaver.Cat) (idx: Fin2 cats.length) (il: Interleaver cat (cats.get2 idx)) : PreMvInterleaver (cat::cats) :=
  pmvil.cons cat il.isSharableLeft _ (fun idx2 => ((pmvil.getInterleaver idx2 idx).comp il.symm).symm)

@[ext]
protected theorem ext {cats: List (Interleaver.Cat)} {pmvil1 pmvil2: PreMvInterleaver cats} (req: ∀(idx1 idx2: Fin2 cats.length), pmvil1.getInterleaver idx1 idx2 = pmvil2.getInterleaver idx1 idx2)
  : pmvil1 = pmvil2 := by
  rcases pmvil1 with _ | ⟨_,ind1,cats,ilMap1,pmvil1⟩
  <;> rcases pmvil2 with _ | ⟨_,ind2,_,ilMap2,pmvil2⟩
  · rfl
  · simp at req ⊢
    refine ⟨?_, ?_, ?_⟩
    · specialize req Fin2.fz Fin2.fz
      simp [getInterleaver] at req
      exact Interleaver.ofIndicator_injective.eq_iff.mp req
    · apply funext
      intro idx
      specialize req Fin2.fz idx.fs
      simp [getInterleaver] at req
      exact req
    · have lm1 (idx1 idx2: Fin2 cats.length) := req idx1.fs idx2.fs
      simp [getInterleaver] at lm1
      exact PreMvInterleaver.ext lm1


open Interleaver in
theorem comp_one_one_one {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (idx: Fin2 cats.length)
  : (pmvil.getInterleaver idx idx).comp (pmvil.getInterleaver idx idx) = (pmvil.getInterleaver idx idx) := by
  generalize lm1: pmvil.getInterleaver idx idx = il
  rw [Eq.comm] at lm1
  refine IsSubId.comp_left_eq_left_of_areConnected ?_ il ?_
  · subst il
    exact pmvil.getInterleaver_isSubId idx
  · subst il
    exact pmvil.getInterleaver_areConnected idx


/-
def extend {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (cat: Interleaver.Cat) (idx: Fin2 cats.length) (il: Interleaver cat (cats.get2 idx)) : PreMvInterleaver (cat::cats) :=
  pmvil.cons cat (il.comp il.symm) cats (fun idx2 => ((pmvil.getInterleaver idx2 idx).comp il.symm).symm)
-/

/-

theorem getInterleaver_refl_eq_id {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (idx: Fin2 cats.length) : pmvil.getInterleaver idx idx = Interleaver.id := by
  rcases pmvil with _ | ⟨_,_,_,pmvil⟩
  · dsimp at idx
    rcases idx with _ | ⟨idx⟩
    · simp [getInterleaver]
      rfl
    · exact isEmptyElim idx.toFin
  · dsimp at idx
    rcases idx with _ | ⟨idx⟩
    <;> (unfold getInterleaver; simp)
    · rfl
    · exact pmvil.getInterleaver_refl_eq_id idx

theorem getInterleaver_symm_eq_symm {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (idx1 idx2: Fin2 cats.length) : (pmvil.getInterleaver idx1 idx2).symm = pmvil.getInterleaver idx2 idx1 := by
  rcases pmvil with _ | ⟨_,_,_,pmvil⟩
  · dsimp at idx1 idx2
    rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    <;> (try contradiction)
    · unfold getInterleaver
      simp
      exact Interleaver.id_symm
  · rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    · simp [getInterleaver_refl_eq_id]
      exact Interleaver.id_symm
    · simp [getInterleaver]
    · simp [getInterleaver, Interleaver.symm_symm]
    · simp [getInterleaver]
      exact pmvil.getInterleaver_symm_eq_symm idx1 idx2


@[ext]
protected theorem ext_getInterleaver {cats: List (Interleaver.Cat)} {pmvil1 pmvil2: PreMvInterleaver cats} (req: ∀(idx1 idx2: Fin2 cats.length), pmvil1.getInterleaver idx1 idx2 = pmvil2.getInterleaver idx1 idx2)
  : pmvil1 = pmvil2 := by
  rcases cats with _ | ⟨cat, cats⟩
  · contradiction
  · dsimp at req
    rcases pmvil1 with _ | ⟨_,_,ilMap1,pmvil1⟩
    <;> rcases pmvil2 with _ | ⟨_,_,ilMap2,pmvil2⟩
    · rfl
    · contradiction
    · contradiction
    · simp
      refine ⟨?_, ?_⟩
      · apply funext
        intro idx
        specialize req Fin2.fz idx.fs
        simp [getInterleaver] at req
        exact req
      · have lm1 (idx1 idx2: Fin2 (cats.length)) := req idx1.fs idx2.fs
        simp [getInterleaver] at lm1
        exact PreMvInterleaver.ext_getInterleaver lm1






def extend {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (cat: Interleaver.Cat) (idx: Fin2 cats.length) (il: Interleaver cat (cats.get2 idx)) : PreMvInterleaver (cat::cats) :=
  pmvil.cons cat cats (fun idx2 => ((pmvil.getInterleaver idx2 idx).comp il.symm).symm)

theorem extend_getInterleaver_zero_succ {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (cat: Interleaver.Cat) (idx: Fin2 cats.length) (il: Interleaver cat (cats.get2 idx)) (idx2: Fin2 cats.length)
  : ((pmvil.extend cat idx il).getInterleaver Fin2.fz idx2.fs) = ((pmvil.getInterleaver idx2 idx).comp il.symm).symm := by
  dsimp [extend]
  conv => lhs; simp [getInterleaver]

theorem extend_getInterleaver_succ_zero {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (cat: Interleaver.Cat) (idx: Fin2 cats.length) (il: Interleaver cat (cats.get2 idx)) (idx2: Fin2 cats.length)
  : ((pmvil.extend cat idx il).getInterleaver idx2.fs Fin2.fz) = ((pmvil.getInterleaver idx2 idx).comp il.symm) := by
  conv =>
    lhs
    rw [← getInterleaver_symm_eq_symm, extend_getInterleaver_zero_succ]
    simp [Interleaver.symm_symm]
-/

end PreMvInterleaver





end Nemonuri

end
