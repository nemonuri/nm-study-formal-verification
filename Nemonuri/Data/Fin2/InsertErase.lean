module


public import Nemonuri.Data.Fin2.Lemma


@[expose] public section

set_option autoImplicit false

universe u

namespace Fin2




def insertToHom {n: ℕ} (dom cod: Fin2 (n+1)) (f: (Fin2 n) → (Fin2 n)) (dom2: Fin2 (n+1)) : Fin2 (n+1) :=
  if h: dom = dom2 then cod else cod.succAbove (f (dom.predAboveOfNe dom2 h))


theorem insertToHom_dom {n: ℕ} (dom cod: Fin2 (n+1)) (f: (Fin2 n) → (Fin2 n)) : (insertToHom dom cod f dom) = cod := by
  simp [insertToHom]


theorem insertToHom_eq_cod_iff_eq_dom {n: ℕ} (dom cod: Fin2 (n+1)) (f: (Fin2 n) → (Fin2 n)) (dom2: Fin2 (n+1))
  : (insertToHom dom cod f dom2 = cod) ↔ (dom2 = dom) := by
  constructor
  · simp [insertToHom]
    exact Eq.comm.mp
  · intro lm1
    subst lm1
    exact insertToHom_dom _ _ f


theorem insertToHom_injective_of_injective {n: ℕ} (dom cod: Fin2 (n+1)) (f: (Fin2 n) → (Fin2 n)) (req: Function.Injective f)
  : Function.Injective (insertToHom dom cod f) := by
  intro idx1 idx2 lm1
  dsimp [insertToHom] at lm1
  split_ifs at lm1 with lm2 lm3 lm3
  · subst_eqs
    rfl
  · conv at lm1 => rw [Eq.comm]; simp
    solve_by_elim
  · simp at lm1
  · conv at lm1 => rw [(succAbove_right_injective cod).eq_iff, req.eq_iff]
    have lm4 := @dom.predAboveOfNe_injective.eq_iff
    simp at lm4
    specialize lm4 _ lm2 _ lm3
    exact lm4.mp lm1

theorem insertToHom_surjective_of_surjective {n: ℕ} (dom cod: Fin2 (n+1)) (f: (Fin2 n) → (Fin2 n)) (req: Function.Surjective f)
  : Function.Surjective (insertToHom dom cod f) := by
  intro cod2
  rcases cod2 with _ | ⟨cod2⟩
  · dsimp [insertToHom]
    rcases cod with _ | ⟨cod⟩
    · exists dom
      simp
    · rcases n with _ | ⟨n⟩
      · contradiction
      · rcases (req Fin2.fz) with ⟨dom2, lm1⟩
        rcases dom with _ | ⟨dom⟩
        · simp [predAboveOfNe]
          exists dom2.fs
          simp [lm1, succAbove, castSucc]
        · simp [predAboveOfNe]
          by_cases lm2: dom < dom2
          · exists dom2.fs
            simp [(Std.ne_of_lt lm2)]
            generalize lm3: dom.predAbove dom2.fs = dom3
            conv at lm3 =>
              simp [predAbove]
              rw [dite_eq_left ?hc]
              case hc => tactic => as_aux_lemma =>
                calc
                  dom.castSucc < dom2.castSucc := by simpa using lm2
                  _ < dom2.fs := by simp
            subst lm3
            simp [lm1, succAbove, castSucc]
          · simp [Std.not_lt] at lm2
            exists dom2.castSucc
            rw [ite_eq_right ?hnc]
            case hnc => as_aux_lemma =>
              intro lm3
              conv at lm2 =>
                rw [← castSucc_le_iff_le, ← lm3, ← Std.not_lt]
                simp
              assumption
            have lm3 := Std.not_lt.mpr lm2
            simp [predAbove, lm3, castSucc_castPred, lm1, succAbove, castSucc]
  · dsimp [insertToHom]
    rcases Std.lt_trichotomy cod cod2.fs with lm1 | lm1 | lm1
    · rcases (req cod2) with ⟨dom2, lm2⟩
      by_cases lm3: dom < dom2.fs
      · exists dom2.fs
        rw [dite_eq_right ?hnc]
        case hnc => as_aux_lemma =>
          intro lm4
          subst lm4
          simp [Std.lt_irrefl] at lm3
        rcases dom with _ | ⟨dom⟩
        · simp [predAboveOfNe, lm2, succAbove, not_lt_succ_of_gt_castSucc, lm1]
        · simp [predAboveOfNe, predAbove]
          rw [dite_eq_left ?hc]
          case hc => as_aux_lemma =>
            calc
              dom.castSucc < dom.fs := by simp
              _ < _ := lm3
          simp [lm2, succAbove, not_lt_succ_of_gt_castSucc, lm1]
      · exists dom2.castSucc
        rw [dite_eq_right ?hnc]
        case hnc => as_aux_lemma => intro lm4; subst lm4; simp at lm3
        rcases dom with _ | ⟨dom⟩
        · simp at lm3
        · simp at lm3
          simp [predAboveOfNe, predAbove, lm3, castSucc_castPred, lm2, succAbove,
                not_lt_succ_of_gt_castSucc, lm1]
    · subst lm1
      exists dom
      simp
    · by_cases lm2: cod2.fs = Fin2.last
      · simp [lm2, ← Std.not_le] at lm1
      · let cod3 := cod2.fs.castPred lm2
        rcases req cod3 with ⟨dom2, lm3⟩
        by_cases lm4: dom < dom2.fs
        · exists dom2.fs
          rw [dite_eq_right ?hnc]
          case hnc => as_aux_lemma =>
            intro lm5
            subst lm5
            simp [Std.lt_irrefl] at lm4
          rcases dom with _ | ⟨dom⟩
          · simp [predAboveOfNe, lm3, succAbove]
            subst cod3
            simp [castPred_castSucc, lm1]
          · simp [predAboveOfNe, predAbove]
            rw [dite_eq_left ?hc]
            case hc => as_aux_lemma =>
              calc
                dom.castSucc < dom.fs := by simp
                _ < _ := lm4
            simp [succAbove, lm3]
            subst cod3
            simp [castPred_castSucc, lm1]
        · exists dom2.castSucc
          rw [dite_eq_right ?hnc]
          case hnc => as_aux_lemma => intro lm5; subst lm5; simp at lm4
          rcases dom with _ | ⟨dom⟩
          · simp at lm4
          · simp at lm4
            simp [predAboveOfNe, predAbove, lm4, castSucc_castPred, lm3, succAbove]
            subst cod3
            simp [castPred_castSucc, lm1]


def eraseOfHom {n: ℕ} (dom: Fin2 (n+1)) (f: (Fin2 (n+1)) → (Fin2 (n+1))) (req: Function.Injective f) (dom2: Fin2 n) : Fin2 n :=
  let cod := (f dom)
  let cod2 := (f (dom.succAbove dom2))
  cod.predAboveOfNe cod2 (by
    subst cod cod2
    symm
    simp [req.eq_iff])


theorem eraseOfHom_injective {n: ℕ} (dom: Fin2 (n+1)) (f: (Fin2 (n+1)) → (Fin2 (n+1))) (req: Function.Injective f)
  : Function.Injective (eraseOfHom dom f req) := by
  intro idx1 idx2 lm1
  conv at lm1 =>
    dsimp [eraseOfHom]
    simp [predAboveOfNe_inj, req.eq_iff, (succAbove_right_injective dom).eq_iff]
  exact lm1






end Fin2


end
