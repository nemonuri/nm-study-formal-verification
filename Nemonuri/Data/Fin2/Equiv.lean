module


public import Nemonuri.Data.Fin2.Lemma


@[expose] public section

set_option autoImplicit false

universe u

namespace Fin2

def perm0 : Equiv.Perm (Fin2 0) := default

/-
theorem insertToPerm_leftInverse {n: ℕ} (dom cod: Fin2 (n+1)) (perm: Equiv.Perm (Fin2 n)) : Function.LeftInverse (insertToHom cod dom perm.symm) (insertToHom dom cod perm) := by
  rcases n with _ | ⟨n⟩
  · dsimp [Function.LeftInverse]
    revert dom cod
    simp
    intro
    subsingleton
  · intro dom2
    generalize lm1: dom.insertToHom cod perm dom2 = dom2_1
    rcases dom with _ | ⟨dom⟩
    <;> rcases cod with _ | ⟨cod⟩
    · unfold insertToHom
      split_ifs with lm2
      · replace lm2 := lm2.symm
        subst lm2
        rcases dom2 with _ | ⟨dom2⟩
        · rfl
        · conv at lm1 => unfold insertToHom; simp [succAbove]
          solve_by_elim
      · rcases dom2_1 with _ | ⟨dom2_1⟩
        · contradiction
        · simp [predAboveOfNe]
          clear lm2
          rcases dom2 with _ | ⟨dom2⟩
          · conv at lm1 => unfold insertToHom; simp
            solve_by_elim
          · conv at lm1 => unfold insertToHom; simp [succAbove]
            simp [succAbove]
            replace lm1 := lm1.symm
            subst lm1
            simp [predAboveOfNe]
    ·
      unfold insertToHom
-/
/-
      split_ifs with lm2
      · replace lm2 := lm2.symm
        subst lm2
        rcases dom2 with _ | ⟨dom2⟩
        · rfl
        · conv at lm1 => unfold insertToHom; simp [predAboveOfNe, succAbove]
          split_ifs at lm1 with lm2
          · simp [lm1, Std.lt_irrefl] at lm2
          · simp at lm1
            simp [lm1] at lm2
      · simp [predAboveOfNe]
        rcases dom2 with _ | ⟨dom2⟩
        · conv at lm1 => unfold insertToHom; simp
          contradiction
        · conv at lm1 => unfold insertToHom; simp [predAboveOfNe, succAbove]
          simp [succAbove]
          rcases dom2_1 with _ | ⟨dom2_1⟩
          · split_ifs at lm1 with lm3
            · simp [predAbove]
              rw! [← lm1]
              simp [castSucc_castPred]
          · split_ifs at lm1 with lm3
            · simp [predAbove]
              rw [← lm1]
              simp [castSucc_castPred]
              rw [← perm.apply_eq_iff_eq]
              simp
              intro lm4
              simp [lm1] at lm3
              generalize lm5: perm dom2 = dom3 at lm1
              rcases dom3 with _ | ⟨dom3⟩
              <;> dsimp [castSucc] at lm1
              · contradiction
              · simp at lm1
                replace lm1 := lm1.symm
                subst lm1
                have lm6 := Std.lt_trans lm3 lm4
-/









/-

    rcases dom2 with _ | ⟨dom2⟩
    · generalize lm1: dom.insertToHom cod perm Fin2.fz = dom2
-/


/-
def insertToPerm {n: ℕ} (dom cod: Fin2 (n+1)) (perm: Equiv.Perm (Fin2 n)) : Equiv.Perm (Fin2 (n+1)) where
  toFun := insertToHom dom cod perm
  invFun := insertToHom cod dom perm.symm
  left_inv dom2 := by
    generalize lm1: dom.insertToHom cod perm dom2 = cod2
    dsimp [insertToHom] at lm1
    split_ifs at lm1 with lm2
    · subst lm1 lm2
      simp [insertToHom]
    · simp [insertToHom]
      generalize lm3: (perm (dom.predAboveOfNe dom2 lm2)) = dom3 at lm1
      split_ifs with lm4
      · subst lm4
        dsimp [succAbove] at lm1
        split_ifs at lm1 with lm4
        · simp [lm1, Std.lt_irrefl] at lm4
        · simp [← lm1] at lm4
      · generalize lm5: perm.symm (cod.predAboveOfNe cod2 lm4) = cod3
        dsimp [succAbove]
        split_ifs with lm6
        · dsimp [succAbove] at lm1
          split_ifs at lm1 with lm7
          · rcases cod with _ | ⟨cod⟩
            · simp at lm7
            · rcases dom with _ | ⟨dom⟩
              · simp at lm6
              · simp [predAboveOfNe] at lm3 lm5
                refine Std.eq_of_not_lt_of_not_gt ?_ ?_
                · rw [Std.not_lt]
                  rewrite [Eq.comm] at lm3 lm5
                  subst lm3 lm5 lm1
                  dsimp [predAbove]
            --replace lm1 := lm1.symm
            --subst lm1
          --subst lm3
-/


/-
    rcases lm1: compare dom dom2
    · unfold insertToHom
      rw! [lm1]
      simp
      have (eq := lm2) cod2 := (perm (dom2.pred ?h1)).fs
      case h1 => as_aux_lemma =>
        intro lm1_1; subst lm1_1; simp [Std.compare_eq_lt] at lm1
      rw! [← lm2]
      have (eq := lm3) ord := compare cod cod2
      rcases ord
      <;> (rw! [← lm3]; simp)
      <;> (replace lm3 := lm3.symm)
      · simp at lm3
        simp [Std.compare_eq_lt] at lm1
        subst lm2 lm3
-/


end Fin2

end
