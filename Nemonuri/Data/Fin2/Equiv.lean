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


theorem apply_eq_exists_of_injective {n: ℕ} (f: (Fin2 n) → (Fin2 n)) (req: Function.Injective f) (cod: Fin2 n) : ∃(dom: Fin2 n), f dom = cod := by
  induction cod
  · exact apply_eq_zero_exists_of_injective f req
  · rename_i n cod lm1
    rcases (apply_eq_zero_exists_of_injective f req) with ⟨dom, lm2⟩
    specialize lm1 (Fin2.eraseOfHom dom f req) (Fin2.eraseOfHom_injective _  f req)
    rcases lm1 with ⟨dom2, lm1⟩
    conv at lm1 =>
      simp [eraseOfHom, lm2]
      simp [predAboveOfNe]
    replace lm1 := congrArg Fin2.fs lm1
    simp at lm1
    exists (dom.succAbove dom2)

theorem surjective_of_injective {n: ℕ} (f: (Fin2 n) → (Fin2 n)) (req: Function.Injective f) : Function.Surjective f := apply_eq_exists_of_injective f req


theorem apply_eq_exists_unique_of_injective {n: ℕ} (f: (Fin2 n) → (Fin2 n)) (req: Function.Injective f) (cod: Fin2 n) : ∃!(dom: Fin2 n), f dom = cod := by
  rcases (apply_eq_exists_of_injective f req cod) with ⟨dom, lm1⟩
  refine ExistsUnique.intro dom lm1 ?_
  intro dom2
  exact (req.eq_iff' lm1).mp



def chooseUniqueX {n: ℕ} (P: (Fin2 n) → Bool) (req: ∃!(idx: Fin2 n), P idx) : { idx: Fin2 n // P idx = .true } :=
  match n with
  | 0 => False.elim (by rcases req; contradiction)
  | n+1 =>
    if h: P Fin2.last then ⟨Fin2.last, h⟩ else
    let x := chooseUniqueX (fun (idx: Fin2 n) => P idx.castSucc) (by
      rcases req with ⟨idx, lm1, lm2⟩
      by_cases lm3: idx = Fin2.last
      · subst lm3; contradiction
      · refine ExistsUnique.intro (idx.castPred lm3) ?_ ?_
        · simp [castPred_castSucc]; exact lm1
        · intro idx2 lm4
          specialize lm2 idx2.castSucc lm4
          simp [← lm2, castSucc_castPred] )
    ⟨x.val.castSucc, x.property⟩

def chooseUnique {n: ℕ} (P: (Fin2 n) → Bool) (req: ∃!(idx: Fin2 n), P idx) : Fin2 n := (chooseUniqueX P req).val

theorem chooseUnique_spec {n: ℕ} (P: (Fin2 n) → Bool) (req: ∃!(idx: Fin2 n), P idx) : (P (chooseUnique P req) = .true) := (chooseUniqueX P req).property

theorem chooseUnique_spec_of_eq {n: ℕ} {P: (Fin2 n) → Bool} {req1: ∃!(idx: Fin2 n), P idx} (idx: Fin2 n) (req2: chooseUnique P req1 = idx)
  : P idx = .true := by
  have lm1 := chooseUnique_spec P req1
  simpa [← req2] using lm1


def chooseDomain {n: ℕ} (f: (Fin2 n) → (Fin2 n)) (req: Function.Injective f) (cod: Fin2 n) : Fin2 n :=
  chooseUnique (fun dom => decide (f dom = cod)) (by {simp; exact apply_eq_exists_unique_of_injective f req cod})


theorem chooseDomain_spec {n: ℕ} (f: (Fin2 n) → (Fin2 n)) (req: Function.Injective f) (cod: Fin2 n) : f (chooseDomain f req cod) = cod := by
  generalize lm1: chooseDomain f req cod = dom
  dsimp [chooseDomain] at lm1
  have lm2 := chooseUnique_spec_of_eq dom lm1
  simpa using lm2

theorem chooseDomain_spec_of_eq {n: ℕ} {f: (Fin2 n) → (Fin2 n)} {req1: Function.Injective f} {cod: Fin2 n} (dom: Fin2 n) (req2: chooseDomain f req1 cod = dom)
  : f dom = cod := by
  simp [← req2]
  exact chooseDomain_spec f req1 cod


theorem chooseDomain_rightInverse {n: ℕ} (f: (Fin2 n) → (Fin2 n)) (req: Function.Injective f)
  : Function.RightInverse (chooseDomain f req) f :=
  chooseDomain_spec f req


theorem chooseDomain_leftInverse {n: ℕ} (f: (Fin2 n) → (Fin2 n)) (req: Function.Injective f)
  : Function.LeftInverse (chooseDomain f req) f := by
  intro _
  rw [← req.eq_iff, (chooseDomain_rightInverse f req)]


def permOfInjective {n: ℕ} (f: (Fin2 n) → (Fin2 n)) (req: Function.Injective f) : Equiv.Perm (Fin2 n) where
  toFun := f
  invFun := chooseDomain f req
  left_inv := chooseDomain_leftInverse f req
  right_inv := chooseDomain_rightInverse f req


def invEmbedding {n: ℕ} (emb: (Fin2 n) ↪ (Fin2 n)) : (Fin2 n) ↪ (Fin2 n) where
  toFun := chooseDomain emb emb.injective
  inj' := (chooseDomain_rightInverse emb emb.injective).injective


def equivOfEmbeddingAndPerm {n: ℕ} : ((Fin2 n) ↪ (Fin2 n)) ≃ (Equiv.Perm (Fin2 n)) where
  toFun emb := permOfInjective emb emb.injective
  invFun eqv := eqv.toEmbedding



def insertToEmbedding {n: ℕ} (dom cod: Fin2 (n+1)) (emb: (Fin2 n) ↪ (Fin2 n)) : (Fin2 (n+1)) ↪ (Fin2 (n+1)) where
  toFun := insertToHom dom cod emb
  inj' := insertToHom_injective_of_injective dom cod emb emb.injective

def eraseOfEmbedding {n: ℕ} (dom: Fin2 (n+1)) (emb: (Fin2 (n+1)) ↪ (Fin2 (n+1))) : (Fin2 n) ↪ (Fin2 n) where
  toFun := eraseOfHom dom emb emb.injective
  inj' := eraseOfHom_injective dom emb emb.injective

theorem eraseOfEmbedding_insertToEmbedding_leftInverse {n: ℕ} (dom cod: Fin2 (n+1))
  : Function.LeftInverse (eraseOfEmbedding dom) (insertToEmbedding dom cod) := by
  intro emb
  apply DFunLike.ext
  intro idx
  generalize lm1 : (dom.insertToEmbedding cod emb) = emb2
  dsimp [eraseOfEmbedding]
  conv at lm1 => rw [← DFunLike.coe_injective.eq_iff]; dsimp [insertToEmbedding]
  have lm2 : emb2 dom = cod := by rw [← lm1]; simp [insertToHom]
  simp [eraseOfHom, lm2]
  rcases cod with _ | ⟨cod⟩
  · simp [predAboveOfNe]
    apply Fin2.fs.inj
    simp only [pred_succ, ← lm1]
    generalize lm3: (dom.succAbove idx) = dom2
    simp [insertToHom]
    rw [dite_eq_right ?hnc]
    case hnc => as_aux_lemma => intro lm4; subst lm4; simp at lm3
    simp [succAbove]
    rcases dom with _ | ⟨dom⟩
    · simp [succAbove] at lm3
      simp [predAboveOfNe, ← lm3]
    · replace lm3 := lm3.symm
      subst lm3
      revert lm3
      simp [predAboveOfNe, predAbove]
      split_ifs with lm3
      · simp [succAbove]
        split_ifs with lm4
        · conv at lm3 =>
            simp [succAbove, lm4]
            rw [← Fin2.fs_lt_iff_lt]
          have lm5 := Fin2.not_lt_succ_of_gt_castSucc _ _ lm3 lm4
          solve_by_elim
        · simp
      · simp [succAbove]
        split_ifs with lm4
        · simp [castSucc_castPred]
        · simp [succAbove, lm4] at lm3
          rw [Std.not_lt, Fin2.le_castSucc] at lm3 lm4
          have lm5 := Std.Asymm.asymm _ _ lm4 lm3
          solve_by_elim
  · simp [predAboveOfNe]
    generalize lm3: (dom.succAbove idx) = dom2
    simp [predAbove]
    split_ifs with lm4
    · apply Fin2.fs.inj
      simp
      generalize lm5: emb2 dom2 = cod2 at lm4
      conv at lm5 =>
        simp [← lm1, insertToHom]
        rw [dite_eq_right ?hnc]
        case hnc => tactic => as_aux_lemma => intro lm6; subst lm6; simp at lm3
      rcases dom with _ | ⟨dom⟩
      · simp [succAbove] at lm3
        replace lm3 := lm3.symm
        subst lm3
        simp [predAboveOfNe] at lm5
        replace lm5 := lm5.symm
        subst lm5
        clear lm3 lm5
        simp [succAbove] at ⊢ lm4
        intro lm3
        conv at lm4 =>
          simp [lm3]
          rw [← Fin2.fs_lt_iff_lt]
        have lm5 := Fin2.not_lt_succ_of_gt_castSucc _ _ lm4 lm3
        solve_by_elim
      · rewrite [Eq.comm] at lm3 lm5
        simp [predAboveOfNe] at lm5
        simp [succAbove] at lm3
        split_ifs at lm3 with lm6
        · subst lm3
          clear lm3
          simp [predAbove] at lm5
          split_ifs at lm5 with lm7
          · rw [← castSucc_lt_iff_lt] at lm7
            have lm8 := Fin2.not_lt_succ_of_gt_castSucc _ _ lm6 lm7
            solve_by_elim
          · simp [castSucc_castPred] at lm5
            subst lm5
            clear lm5
            simp [succAbove] at lm4 ⊢
            intro lm3
            conv at lm4 =>
              simp [lm3]
              rw [← castSucc_lt_iff_lt]
            have lm5 := Fin2.not_lt_succ_of_gt_castSucc _ _ lm3 lm4
            solve_by_elim
        · subst lm3
          clear lm3
          simp [predAbove] at lm5
          split_ifs at lm5 with lm7
          · subst lm5
            clear lm5
            simp [succAbove] at ⊢ lm4
            intro lm3
            conv at lm4 =>
              simp [lm3]
              rw [← Fin2.castSucc_lt_iff_lt]
            have lm5 := Fin2.not_lt_succ_of_gt_castSucc _ _ lm3 lm4
            solve_by_elim
          · rw [Std.not_lt, Fin2.le_castSucc] at lm6 lm7
            have lm8 := Std.Asymm.asymm _ _ lm6 lm7
            solve_by_elim
    · rw [← Fin2.castSucc_injective.eq_iff]
      simp [Fin2.castPred_castSucc]
      simp [Std.not_lt] at lm4
      generalize lm5: emb2 dom2 = cod2 at lm4
      rewrite [Eq.comm] at lm3 lm5
      subst lm3
      conv at lm5 =>
        simp [← lm1, insertToHom]
        rw [dite_eq_right ?hnc]
        case hnc => tactic => as_aux_lemma => rw [Eq.comm]; simp
      rcases dom with _ | ⟨dom⟩
      · simp [predAboveOfNe, succAbove] at lm5
        subst lm5
        simp
        intro lm3
        simp [lm3] at lm4
        simp [Std.not_lt] at lm3
        rw [Fin2.le_castSucc] at lm3 lm4
        have lm5 := Std.Asymm.asymm _ _ lm4 lm3
        solve_by_elim
      · simp [predAboveOfNe] at lm5
        have lm6: dom.predAbove (dom.fs.succAbove idx) = idx := by
          simp [succAbove]
          split_ifs with lm6_1
          · simp [predAbove]
            split_ifs with lm6_2
            · rw [← Fin2.castSucc_lt_iff_lt] at lm6_2
              have := Fin2.not_lt_succ_of_gt_castSucc _ _ lm6_1 lm6_2
              solve_by_elim
            · simp [castSucc_castPred]
          · simp [predAbove]
            intro lm6_2
            rw [Std.not_lt, Fin2.le_castSucc] at lm6_1 lm6_2
            have := Std.Asymm.asymm _ _ lm6_1 lm6_2
            solve_by_elim
        simp [lm6] at lm5
        subst lm5
        simp [succAbove] at ⊢ lm4
        intro lm3
        simp [lm3] at lm4
        simp [Std.not_lt] at lm3
        rw [Fin2.le_castSucc] at lm3 lm4
        have lm5 := Std.Asymm.asymm _ _ lm4 lm3
        solve_by_elim





      --simp [succAbove] at lm3


        --simp [lm3] at lm4

        --simp [succAbove] at lm5


/-
      simp [← lm1, insertToHom] --simp [succAbove] at lm3
      rw [dite_eq_right ?hnc]
      case hnc => as_aux_lemma => intro lm5; subst lm5; simp at lm3
      rcases dom with _ | ⟨dom⟩
      · simp [predAboveOfNe]
        replace lm3 := lm3.symm
        subst lm3
        revert lm3
        simp [succAbove] at ⊢ lm4
        intro lm5
        conv at lm4 =>
          simp [← lm1, insertToHom]
        --simp [← lm1] at lm4
-/
/-
      split_ifs at lm3 with lm5
      · simp [← lm1]
        replace lm3 := lm3.symm
        subst lm3
        simp [insertToHom]
-/
          --simp [succAbove, lm4] at lm3
          --have lm5 := Fin2.not




/-
    split_ifs with lm3
    · simp [← lm1]
      simp [insertToHom]
-/

  --dsimp [eraseOfHom]




def insertToPerm {n: ℕ} (dom cod: Fin2 (n+1)) (perm: Equiv.Perm (Fin2 n)) : Equiv.Perm (Fin2 (n+1)) :=
  perm
  |> equivOfEmbeddingAndPerm.symm
  |> insertToEmbedding dom cod
  |> equivOfEmbeddingAndPerm

def eraseOfPerm {n: ℕ} (dom: Fin2 (n+1)) (perm: Equiv.Perm (Fin2 (n+1))) : Equiv.Perm (Fin2 n) :=
  perm
  |> equivOfEmbeddingAndPerm.symm
  |> eraseOfEmbedding dom
  |> equivOfEmbeddingAndPerm



@[defeq]
theorem insertToPerm_coe_eq_inserToHom {n: ℕ} (dom cod: Fin2 (n+1)) (perm: Equiv.Perm (Fin2 n))
  : (⇑(insertToPerm dom cod perm): Fin2 (n+1) → Fin2 (n+1)) = (insertToHom dom cod perm) := by
  dsimp [insertToPerm, equivOfEmbeddingAndPerm, insertToEmbedding]
  dsimp [permOfInjective]

@[defeq]
theorem eraseOfPerm_coe_eq_eraseOfHom {n: ℕ} (dom: Fin2 (n+1)) (perm: Equiv.Perm (Fin2 (n+1)))
  : (⇑(eraseOfPerm dom perm): (Fin2 n) → (Fin2 n)) = (eraseOfHom dom perm perm.injective) := by
  dsimp [eraseOfPerm, equivOfEmbeddingAndPerm, eraseOfEmbedding]
  dsimp [permOfInjective]


theorem perm_symm_coe_eq_invEmbedding_coe {n: ℕ} (perm: Equiv.Perm (Fin2 n))
  : (⇑perm.symm: Fin2 n → Fin2 n) = ⇑(invEmbedding perm.toEmbedding) := by
  apply funext
  intro idx
  dsimp [invEmbedding]
  rw [← perm.injective.eq_iff,
      chooseDomain_spec perm perm.injective idx,
      Equiv.apply_symm_apply perm]

/-
theorem symm_insertPerm_eq_erase {n: ℕ} (dom cod: Fin2 (n+1)) (perm: Equiv.Perm (Fin2 n))
  : (insertToPerm cod dom perm.symm) = (eraseOfPerm )

theorem insertToPerm_symm {n: ℕ} (dom cod: Fin2 (n+1)) (perm: Equiv.Perm (Fin2 n))
  : (insertToPerm dom cod perm).symm = (insertToPerm cod dom perm.symm) := by
  rw [← Equiv.symm_bijective.injective.eq_iff]
  simp
  apply Equiv.Perm.ext
  intro idx
  generalize lm1: cod.insertToPerm dom (Equiv.symm perm) = perm2
  replace lm1 := lm1.symm
  rw [← perm2.apply_eq_iff_eq]
  simp
-/
  --simp [perm_symm_coe_eq_invEmbedding_coe, invEmbedding]
  --generalize lm1: cod.insertToHom dom (Equiv.symm perm) = perm2
  --erw [lm1]
  --rw [Eq.comm] at lm1

/-
  apply Equiv.Perm.ext
  intro idx
  generalize lm1: dom.insertToPerm cod perm = perm2
  conv => lhs; rw [perm_symm_coe_eq_invEmbedding_coe]; dsimp [invEmbedding]
  rw [← perm2.injective.eq_iff,
      chooseDomain_spec perm2]
  replace lm1 := lm1.symm
  subst lm1
  dsimp [insertToPerm_coe_eq_inserToHom]
  conv =>
    rhs
    arg 4
    arg 3
    rw [perm_symm_coe_eq_invEmbedding_coe]
    dsimp [invEmbedding]
-/



  --conv => lhs; rw [perm_symm_coe_eq_invEmbedding_coe]; dsimp [invEmbedding]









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
