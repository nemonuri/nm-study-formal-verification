module

public import Nemonuri.Data.Fin2.Lemma


@[expose] public section

set_option autoImplicit false

universe u

namespace List

variable {α: Type u}

def get2 (xs: List α) (idx: Fin2 xs.length) : α :=
  match xs, idx with
  | x::xs, Fin2.fz => x
  | _::xs, Fin2.fs idx => xs.get2 idx

--def get2Cast (xs: List α) {n: ℕ} (idx: Fin2 n) (req: n = xs.length) : α := xs.get2 (req ▸ idx)

section

variable {x: α} {xs: List α}

@[defeq, simp]
theorem get2_fz : (x :: xs).get2 Fin2.fz = x := rfl

@[defeq, simp]
theorem get2_fs {idx: Fin2 xs.length} : ((x :: xs).get2 (Fin2.fs idx)) = (xs.get2 idx) := rfl

end

theorem get2_mem (xs: List α) (idx: Fin2 xs.length) : (xs.get2 idx) ∈ xs := by
  rcases xs with _ | ⟨x, xs⟩
  · contradiction
  · dsimp at idx
    rcases idx with _ | ⟨idx⟩ <;> simp
    · right
      exact get2_mem _ _


theorem get2_injective_of_nodup (xs: List α) (req: xs.Nodup) : Function.Injective (xs.get2) := by
  intro idx1 idx2 lm1
  rcases xs with _ | ⟨x, xs⟩
  · contradiction
  · simp at req idx1 idx2
    rcases idx1 with _ | ⟨idx1⟩
    <;> rcases idx2 with _ | ⟨idx2⟩
    <;> (revert lm1; simp)
    <;> (rcases req with ⟨lm2, lm3⟩)
    · intro lm1; subst lm1
      have := xs.get2_mem idx2
      contradiction
    · intro lm1
      replace lm1 := lm1.symm
      subst lm1
      have := xs.get2_mem idx1
      contradiction
    · intro lm4
      exact xs.get2_injective_of_nodup lm3 lm4

section PermSection


def shuffleOfPerm (xs: List α) (perm: Equiv.Perm (Fin2 xs.length)) : List α :=
  Fin2.funToList (fun (idx: Fin2 xs.length) => xs.get2 (perm idx))

section ShuffleOfPermSection

variable {xs: List α} {perm: Equiv.Perm (Fin2 xs.length)}

theorem shuffleOfPerm_length : (xs.shuffleOfPerm perm).length = xs.length := by
  dsimp [shuffleOfPerm]
  exact Fin2.funToList_length _



end ShuffleOfPermSection

/-
theorem shuffleOfPerm_get2 (xs: List α) (perm: Equiv.Perm (Fin2 xs.length)) (idx1: Fin2 ((xs.shuffleOfPerm perm).length)) (idx2: Fin2 xs.length) (req: idx1 ≍ idx2)
  : (xs.shuffleOfPerm perm).get2 idx1 = xs.get2 (perm.symm idx2) := by
  have lm1 : (xs.shuffleOfPerm perm).length = xs.length := shuffleOfPerm_length
  revert idx1
  rw! (castMode := .all) [lm1]
  intro idx1 lm2
  have (eq := lm3) xs2 := (xs.shuffleOfPerm perm)
  revert lm1
  rw! [← lm3]
  intro lm1
  rcases xs with _ | ⟨x, xs⟩
  · contradiction
  · dsimp at perm idx1 idx2 lm1
    have lm3_1 := lm3
    dsimp [shuffleOfPerm] at ⊢ lm3
    conv at lm3 => rhs; simp [Fin2.funToList_succ_eq_cons]
    simp at lm2
    subst lm2
    generalize lm2: perm.symm idx1 = idx1_1
    generalize lm4: perm Fin2.fz = idx1_2 at lm3
    generalize lm5: Fin2.funToList (fun idx => (x :: xs).get2 (perm idx.fs)) = xs3 at lm3
    rcases idx1_2 with _ | ⟨idx1_2⟩
    · simp at lm3
      rcases idx1_1 with _ | ⟨idx1_1⟩
      · conv at lm2 => rewrite [← perm.apply_eq_iff_eq, lm4]; simp
        subst lm2
        simp
        subst lm3; revert lm1; simp
        intro lm1
        rw! [← lm1]
        simp
      · simp
        conv at lm2 => rewrite [← perm.apply_eq_iff_eq]; simp
        rcases idx1 with _ | ⟨idx1⟩
        · conv at lm2 => rw [← lm4]; simp
          solve_by_elim
        · subst lm3; revert lm1; simp
          intro lm1
          rw! (castMode := .all) [← lm1]
          simp
          have lm6 := congrArg (perm.symm) lm4
          simp at lm6
          let perm2 : Equiv.Perm (Fin2 xs.length) := {
            toFun x := (perm x.fs).pred (by as_aux_lemma => rw [← lm4]; simp)
            invFun x := (perm.symm x.fs).pred (by as_aux_lemma => rw [lm6]; simp)
            left_inv := by as_aux_lemma =>
              intro idx; simp [Fin2.pred]
              split
              rename_i lm7 _
              split at lm7
              rename_i lm8 _
              simp [← lm8] at lm7
              exact lm7.symm
            right_inv := by as_aux_lemma =>
              intro idx; simp [Fin2.pred]
              split
              rename_i lm7 _
              split at lm7
              rename_i lm8 _
              simp [← lm8] at lm7
              exact lm7.symm }
          have lm7 := shuffleOfPerm_get2 xs perm2

    · simp at lm3
      rcases idx1_1 with _ | ⟨idx1_1⟩
      · simp
        conv at lm2 => rewrite [← perm.apply_eq_iff_eq]; simp; rewrite [lm4]
        subst lm2 lm3
        revert lm1
        simp
        intro lm1
        rw! (castMode := .all) [← lm1]
        simp
      · simp
-/


          --have lm6 := shuffleOfPerm_get2 xs3 perm



        -- at lm2
        --simp at lm2
/-
    dsimp [shuffleOfPerm] at ⊢ lm1
    conv => lhs; rw! [Fin2.funToList_succ_eq_cons]
    simp at lm2
    subst lm2
    generalize lm2: perm.symm idx1 = idx1_1
    have (eq := lm3) idx1_2 := perm Fin2.fz
    rw! [← lm3]
    rcases idx1_2 with _ | ⟨idx1_2⟩
    · simp
      rcases idx1_1 with _ | ⟨idx1_1⟩
      · simp
        rewrite [← perm.apply_eq_iff_eq, ← lm3] at lm2
        simp at lm2
        subst lm2
    --· simp
-/

        --have := Fin2.funToList_succ_eq_cons

  --rw! (castMode := .all) [shuffleOfPerm_length]
/-
  rcases xs with _ | ⟨x, xs⟩
  · contradiction
  · dsimp at perm idx1
-/
    --generalize lm1: perm idx = idx2




end PermSection



end List

end
