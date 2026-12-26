module

public import Nemonuri.Data.Fin2.Equiv
--public import Mathlib.Data.List.Induction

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


theorem get2_eq_toFin_get (xs: List α) (idx: Fin2 xs.length)
  : xs.get2 idx = xs.get idx.toFin := by
  rcases xs with _ | ⟨x, xs⟩
  · contradiction
  · dsimp at idx
    rcases idx with _ | ⟨idx⟩
    · simp
    · simp
      exact get2_eq_toFin_get xs idx

@[ext]
protected theorem ext_get2 {xs1 xs2: List α} (req: ∃(h: xs1.length = xs2.length), ∀(idx: Fin2 xs1.length), xs1.get2 idx = xs2.get2 (idx.cast h)) : xs1 = xs2 := by
  rcases req with ⟨lm1, lm2⟩
  rcases xs1 with _ | ⟨x1, xs1⟩
  <;> rcases xs2 with _ | ⟨x2, xs2⟩
  <;> simp at lm1
  · rfl
  · simp
    rename_i lm1_1
    have lm3 := lm2 Fin2.fz
    simp at lm3
    generalize lm4: Fin2.cast lm1_1 Fin2.fz = idx at lm3
    rcases idx with _ | ⟨idx⟩
    · simp at lm3
      refine ⟨lm3, ?_⟩
      refine List.ext_get2 ⟨lm1, fun idx => ?_⟩
      specialize lm2 idx.fs
      simp at lm2
      clear lm4
      generalize lm4: Fin2.cast lm1_1 idx.fs = idx2 at lm2
      dsimp at idx2
      rcases idx2 with _ | ⟨idx2⟩
      · replace lm4 := Fin2.heq_of_cast_eq _ _ _ lm4
        conv at lm4 =>
          rw! (castMode := .all) [lm1]
          simp
        solve_by_elim
      · simp at lm2
        rw [lm2]
        apply congrArg _
        replace lm4 := Fin2.heq_of_cast_eq _ _ _ lm4
        conv at lm4 =>
          rw! (castMode := .all) [lm1]
          simp
        dsimp [Fin2.cast]
        exact lm4.symm
    · replace lm4 := Fin2.heq_of_cast_eq _ _ _ lm4
      conv at lm4 =>
        rw! (castMode := .all) [lm1]
        simp
      solve_by_elim


/-
    specialize lm2 Fin2.fz
    simp at lm2
    clear lm1
    generalize lm3: Fin2.cast lm1 Fin2.fz = idx at lm2
    rcases idx with _ | ⟨idx⟩
-/
    --refine ⟨?_, ?_⟩




def eraseIdx2 (xs: List α) (idx: Fin2 xs.length) : List α :=
  match xs, idx with
  | _::xs, Fin2.fz => xs
  | x::xs, Fin2.fs idx => x::(eraseIdx2 xs idx)

theorem eraseIdx2_length (xs: List α) (idx: Fin2 xs.length) : xs.length = (eraseIdx2 xs idx).length + 1 := by
  rcases xs with _ | ⟨x, xs⟩
  · dsimp at idx
    contradiction
  · dsimp at idx
    rcases idx with _ | ⟨idx⟩
    · simp [eraseIdx2]
    · simp [eraseIdx2]
      exact eraseIdx2_length xs idx




theorem get2_of_funToList {n: ℕ} (f: Fin2 n → α) (idx: Fin2 n) : (Fin2.funToList f).get2 (idx.cast (Fin2.funToList_length f |>.symm)) = f idx := by
  have (eq := lm1) xs := Fin2.funToList f
  rw! [← lm1]
  have lm2 : n = xs.length := by
    subst lm1
    symm
    exact Fin2.funToList_length f
  generalize lm3: Fin2.cast lm2 idx = idx2
  replace lm3 := lm3.symm
  rcases xs with _ | ⟨x, xs⟩
  · contradiction
  · dsimp at lm2 idx2
    rcases n with _ | ⟨n⟩
    · contradiction
    · rcases idx with _ | ⟨idx⟩
      <;> rcases idx2 with _ | ⟨idx2⟩
      <;> try (
        as_aux_lemma =>
          simp at lm2
          subst lm2
          replace lm3 := Fin2.heq_of_cast_eq _ _ _ lm3.symm
          simp at lm3 )
      · simp
        simp [Fin2.funToList_succ_eq_cons] at lm1
        exact lm1.left
      · simp
        have lm4 := get2_of_funToList (fun (idx: Fin2 n) => f idx.fs) idx
        simp [Fin2.funToList_succ_eq_cons] at lm1
        rcases lm1 with ⟨lm1_1, lm1_2⟩
        rw! [← lm1_2] at lm4
        refine Eq.trans ?_ lm4
        simp at lm2
        subst lm2
        simp at lm3
        congr
  termination_by n
  decreasing_by
    subst_vars
    simp_all
    simp at lm2
    subst lm2
    rename_i _ lm4
    simp [← lm4]

  --generalize lm1: Fin2.funToList f = xs
  --have lm1 : n = (Fin2.funToList f).length := by symm; exact Fin2.funToList_length f
/-
  rcases n with _ | ⟨n⟩
  · contradiction
  · generalize lm2: Fin2.cast lm1 idx = idx2
    revert idx2
-/
/-
    rcases idx with _ | ⟨idx⟩
    · rw [Eq.comm] at lm2
      revert idx2
-/
  --generalize lm2: Fin2.cast lm1 idx = idx2
  --rw [Eq.comm] at lm2





def shuffleOfPerm (xs: List α) (perm: Equiv.Perm (Fin2 xs.length)) : List α :=
  Fin2.funToList (fun (idx: Fin2 xs.length) => xs.get2 (perm idx))

section ShuffleOfPermSection

variable {xs: List α} {perm: Equiv.Perm (Fin2 xs.length)}

theorem shuffleOfPerm_length : (xs.shuffleOfPerm perm).length = xs.length := by
  dsimp [shuffleOfPerm]
  exact Fin2.funToList_length _



end ShuffleOfPermSection



theorem shuffleOfPerm_get2 (xs: List α) (perm: Equiv.Perm (Fin2 xs.length)) (idx: Fin2 xs.length)
  : (xs.shuffleOfPerm perm).get2 (idx.cast shuffleOfPerm_length.symm) = xs.get2 (perm idx) := by
  dsimp [shuffleOfPerm]
  exact get2_of_funToList _ _


/-
theorem shuffleOfPerm_get2 (xs: List α) (perm: Equiv.Perm (Fin2 xs.length)) (idx: Fin2 xs.length)
  : (xs.shuffleOfPerm perm).get2 (idx.cast shuffleOfPerm_length.symm) = xs.get2 (perm idx) := by
  have (eq := lm1) xs2 := (xs.shuffleOfPerm perm)
  rw! [← lm1]
  have lm2 : xs.length = xs2.length := by
    subst lm1
    symm
    exact shuffleOfPerm_length
  generalize lm3: Fin2.cast lm2 idx = idx2
  rcases xs2 with _ | ⟨x2, xs2⟩
  · contradiction
  · dsimp at lm2 idx2
    rcases idx2 with _ | ⟨idx2⟩
    · simp
      have lm4 := congrArg (Fin2.cast lm2.symm) lm3
      simp at lm4
      rcases xs with _ | ⟨x, xs⟩
      · contradiction
      · conv at lm1 =>
          simp [shuffleOfPerm, Fin2.funToList_succ_eq_cons]
        rcases lm1 with ⟨lm1_1, lm1_2⟩
        subst lm1_1
        apply congrArg
        subst lm4
        clear lm3
        simp
        rw [Fin2.cast_eq_cast]
        symm
        rw [cast_eq_iff_heq]
        congr 1
        simp at lm2
        exact lm2.symm
    · simp
      rcases xs with _ | ⟨x, xs⟩
      · dsimp at idx
        contradiction
      · conv at lm1 =>
          simp [shuffleOfPerm, Fin2.funToList_succ_eq_cons]
        rcases lm1 with ⟨lm1_1, lm1_2⟩
        dsimp at idx
        have lm2_1 := lm2
        simp at lm2_1
        rcases idx with _ | ⟨idx⟩
        · conv at lm3 =>
            rw [Fin2.cast_eq_cast, cast_eq_iff_heq]
            rw! (castMode := .all) [← lm2_1]
            simp
          solve_by_elim
        · subst lm1_2
-/
/-
          dsimp at perm
          have lm4 := shuffleOfPerm_get2 xs2 (Fin2.eraseOfPerm Fin2.fz (perm |> cast ?h1)) (idx.cast lm2_1)
          case h1 => as_aux_lemma => congr 2
          skip
-/





/-
        dsimp at lm2
        have (eq := lm3) n := xs.length + 1
        revert lm2
        simp [← lm3]
        intro lm4
        dsimp [Fin2.cast]
        rw! (castMode := .all) [← lm3, ← lm4]
        simp
-/



/-

-/
  --generalize lm1: (Equiv.symm perm) idx2 = idx3
/-
  simp [Fin2.perm_symm_coe_eq_invEmbedding_coe, Fin2.invEmbedding] at lm1
  conv at lm1 =>
    rw [Eq.comm, ← perm.apply_eq_iff_eq, (Fin2.chooseDomain_rightInverse perm)]
-/
/-
  have (eq := lm2) xs2 := (xs.shuffleOfPerm perm)
  rw! (castMode := .all) [← lm2]
  have lm3 : xs2.length = xs.length := by
    subst lm2
    exact shuffleOfPerm_length
  rcases xs with _ | ⟨x, xs⟩
  · dsimp at idx3
    contradiction
  · dsimp at perm idx1 idx2 idx3 lm3
    rcases idx3 with _ | ⟨idx3⟩
    · simp
      conv at lm1 =>
        rw [← perm.apply_eq_iff_eq]
        simp
      have := List.
-/

/-
    conv at lm2 =>
      simp [shuffleOfPerm, Fin2.funToList_succ_eq_append]
      rw [← List.reverse_injective.eq_iff]
      conv =>
        rhs
        simp
-/





  --replace lm1 := lm1.symm
  --rcases (perm.surjective idx2) with ⟨idx3, lm1⟩

  --have := choosedom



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
