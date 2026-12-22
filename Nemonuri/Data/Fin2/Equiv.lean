module


public import Nemonuri.Data.Fin2.InsertErase


@[expose] public section

set_option autoImplicit false

universe u

namespace Fin2

def perm0 : Equiv.Perm (Fin2 0) := default


theorem apply_eq_zero_exists_of_injective {n: ℕ} (f: (Fin2 (n+1)) → (Fin2 (n+1))) (req: Function.Injective f) : ∃(dom: Fin2 (n+1)), f dom = Fin2.fz := by
  induction n with
  | zero =>
    dsimp at f ⊢
    exists Fin2.fz
    subsingleton
  | succ n lm1 =>
    by_cases lm2: f (Fin2.last) = Fin2.fz
    · exists Fin2.last
    · have lm1_1 := lm1 (Fin2.eraseOfHom Fin2.last f req) (Fin2.eraseOfHom_injective Fin2.last f req)
      rcases lm1_1 with ⟨dom, lm1_1⟩
      generalize lm3: f Fin2.last = cod at lm2
      rcases cod with _ | ⟨cod⟩
      · contradiction
      · clear lm2
        conv at lm1_1 =>
          simp [eraseOfHom, lm3]
          simp [predAboveOfNe, succAbove]
        generalize lm2: (f dom.castSucc) = dom2 at lm1_1
        rcases dom2 with _ | ⟨dom2⟩
        · exists dom.castSucc
        · simp [predAbove] at lm1_1
          split_ifs at lm1_1 with lm4
          · subst lm1_1
            have lm1_1 := lm1 (Fin2.eraseOfHom dom.castSucc f req) (Fin2.eraseOfHom_injective _ f req)
            rcases lm1_1 with ⟨dom2, lm1_1⟩
            conv at lm1_1 =>
              simp [eraseOfHom, lm2]
              simp [predAboveOfNe]
            generalize lm5: dom.castSucc.succAbove dom2 = dom3 at lm1_1
            generalize lm6: f dom3 = cod3 at lm1_1
            rcases cod3 with _ | ⟨cod3⟩
            · exists dom3
            · simp [predAbove, castSucc] at lm1_1
              subst lm1_1
              have lm7 := lm2.trans lm6.symm
              rewrite [req.eq_iff, Eq.comm] at lm7
              subst lm7
              clear lm6
              simp [succAbove] at lm5
              split_ifs at lm5 with lm6
              · conv at lm6 => rw [← castSucc_lt_iff_lt, lm5]; simp [Std.lt_irrefl]
                solve_by_elim
              · conv at lm6 => rw [← castSucc_lt_iff_lt, ← lm5]; simp
                solve_by_elim
          · simp [castPred] at lm1_1




/-
          dsimp [predAbove]
        split_ifs at lm1_1 with lm2
        · replace lm1_1 := congrArg Fin2.fs lm1_1
          simp at lm1_1
          simp [lm1_1] at lm2
          rcases cod with _ | ⟨cod⟩
          · clear lm2
            have lm2 := lm1_1.trans lm3.symm
            conv at lm2 => rw [req.eq_iff]
-/








    --specialize lm1 (Fin2.eraseOfHom Fin2.last f req)


/-
theorem apply_eq_last_exists_of_injective {n: ℕ} (f: (Fin2 (n+1)) → (Fin2 (n+1))) (req: Function.Injective f) : ∃(dom: Fin2 (n+1)), f dom = Fin2.last := by
  induction n with
  | zero =>
    dsimp at f ⊢
    exists Fin2.fz
    subsingleton
  | succ n lm1 =>
    let f2 := Fin2.eraseOfHom Fin2.last f req
    specialize lm1 f2 ?h1
    case h1 =>
      subst f2
      exact Fin2.eraseOfHom_injective Fin2.last f req
    subst f2
    dsimp [eraseOfHom] at lm1
-/

/-
  rcases n with _ | ⟨n⟩
  · dsimp at f ⊢
    exists Fin2.fz
    subsingleton
  · by_cases lm1: f Fin2.last = Fin2.last
    · exists Fin2.last
    · let f2 := Fin2.eraseOfHom Fin2.last f req
-/

/-
theorem domain_exists_unique_of_injective {n: ℕ} (f: (Fin2 n) → (Fin2 n)) (req: Function.Injective f) (cod: Fin2 n) : ∃!(dom: Fin2 n), f dom = cod := by
  suffices lm1: ∃(dom: Fin2 n), f dom = cod from by
    rcases lm1 with ⟨dom, lm1⟩
    refine ExistsUnique.intro dom lm1 ?_
    intro dom2
    simp [← lm1]
    exact req.eq_iff.mp
  induction n with
  | zero => contradiction
  | succ n lm1 =>
    rcases cod with _ | ⟨cod⟩
    ·
-/
  --have lm1: ∃(dom: Fin2 n), f dom = cod := by
  --  rca
  --refine ExistsUnique.intro ?_ ?_ ?_



/-
def invFunOfInjective {n: ℕ} (f: (Fin2 n) → (Fin2 n)) (req: Function.Injective f) (idx: Fin2 n) : Fin2 n :=
  (Fin2.funToList f).get2 idx
-/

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
