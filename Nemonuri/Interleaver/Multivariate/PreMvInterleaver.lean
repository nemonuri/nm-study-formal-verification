module


public import Nemonuri.Interleaver.Cat
public import Nemonuri.Data.List.BuildStep


@[expose] public section

set_option autoImplicit false


namespace Nemonuri

universe u

inductive PreMvInterleaver : List (Interleaver.Cat.{u}) → Type (u+1) where
  | nil (cat: Interleaver.Cat) : PreMvInterleaver [cat]
  | cons (cat: Interleaver.Cat) (cats: List (Interleaver.Cat)) (ilMap: (idx: Fin2 cats.length) → Interleaver cat (cats.get2 idx)) :
    PreMvInterleaver cats → PreMvInterleaver (cat::cats)


namespace PreMvInterleaver

instance : IsEmpty (PreMvInterleaver []) where
  false a := nomatch a

instance (cat: Interleaver.Cat) : Inhabited (PreMvInterleaver [cat]) := ⟨.nil cat⟩

instance (cat: Interleaver.Cat) : Subsingleton (PreMvInterleaver [cat]) where
  allEq a b := by
    rcases a with _ | ⟨_,_,_,a⟩
    <;> rcases b with _ | ⟨_,_,_,b⟩
    · rfl
    · revert b; simp only [IsEmpty.forall_iff]
    · revert a; simp only [IsEmpty.forall_iff]
    · revert a; simp only [IsEmpty.forall_iff]


def count {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) : ℕ :=
  match pmvil with
  | .nil _ => 0
  | .cons cat cats _ pmvil => pmvil.count + cats.length

theorem count_eq {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) : pmvil.count = (cats.length * (cats.length - 1) / 2) := by
  generalize lm1: cats.length = cl
  rcases pmvil with ⟨cat⟩ | ⟨cat, cats, _, pmvil⟩
  · dsimp at lm1
    dsimp [count]
    rewrite [Eq.comm] at lm1
    subst lm1
    simp
  · dsimp at lm1
    dsimp [count]
    rewrite [Eq.comm] at lm1
    subst lm1
    simp
    rw [pmvil.count_eq]
    generalize lm1: cats.length = cl
    have lm2 x1 x2 := @Nat.mul_left_inj 2 x1 x2 (by simp)
    rw [← lm2]
    clear lm2
    conv =>
      conv =>
        lhs; rw [Nat.add_mul]; arg 1; rw [Nat.div_mul_cancel ?h1]
        case h1 => tactic =>
          dsimp [Dvd.dvd]
          clear lm1
          induction cl with
          | zero => simp; exists 0
          | succ cl lm1 =>
            rcases lm1 with ⟨c2, lm1⟩
            simp
            simp [Nat.mul_sub] at lm1
            replace lm1 := congrArg (· + cl) lm1
            conv at lm1 => lhs; rw [Nat.sub_add_cancel (Nat.le_mul_self cl)]
            simp [Nat.add_mul, lm1]
            exists (c2 + cl)
            omega
      conv =>
        rhs
        rw [Nat.div_mul_cancel ?h1]
        case h1 => tactic =>
          dsimp [Dvd.dvd]
          clear lm1
          induction cl with
          | zero => simp; exists 0
          | succ cl lm1 =>
            rcases lm1 with ⟨c2, lm1⟩
            conv => arg 1; ext; lhs; rw [Nat.mul_comm]; simp [Nat.mul_add]; rw [lm1]
            exists (c2 + cl + 1)
            omega
    rcases cl with _ | ⟨cl⟩
    · simp
    · simp [Nat.mul_add, Nat.add_mul]
      omega

def getInterleaver {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (idx1 idx2: Fin2 cats.length) : Interleaver (cats.get2 idx1) (cats.get2 idx2) :=
  match cats, pmvil with
  | [cat], .nil _ =>
    match idx1, idx2 with
    | Fin2.fz, Fin2.fz => (Interleaver.id: Interleaver cat cat)
  | .cons cat _, .cons _ _ ilMap pmvil =>
    match idx1, idx2 with
    | Fin2.fz, Fin2.fz => (Interleaver.id: Interleaver cat cat)
    | Fin2.fz, Fin2.fs idx2 => ilMap idx2
    | Fin2.fs idx1, Fin2.fz => (ilMap idx1).symm
    | Fin2.fs idx1, Fin2.fs idx2 => pmvil.getInterleaver idx1 idx2

/-
def getInterleaver {cats: List (Interleaver.Cat)} (pmvil: PreMvInterleaver cats) (idx1 idx2: Fin2 cats.length) : Interleaver (cats.get2 idx1) (cats.get2 idx2) :=
  match pmvil, idx1, idx2 with
  | .nil cat, Fin2.fz, Fin2.fz => (Interleaver.id: Interleaver cat cat)
  | .cons cat _ _ _, Fin2.fz, Fin2.fz => (Interleaver.id: Interleaver cat cat)
  | .cons _ _ ilMap _, Fin2.fz, Fin2.fs idx2 => ilMap idx2
  | .cons _ _ ilMap _, Fin2.fs idx1, Fin2.fz => (ilMap idx1).symm
  | .cons _ _ _ pmvil, Fin2.fs idx1, Fin2.fs idx2 => pmvil.getInterleaver idx1 idx2
-/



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


end PreMvInterleaver





end Nemonuri

end
