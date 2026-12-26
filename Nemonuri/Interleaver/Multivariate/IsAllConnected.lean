module



public import Nemonuri.Interleaver.Multivariate.PreMvInterleaver
public import Nemonuri.Interleaver.AreConnected


@[expose] public section

set_option autoImplicit false


namespace Nemonuri.PreMvInterleaver

universe u

variable {cats: List (Interleaver.Cat.{u})}


/-
def AreConnectedTriple (pmvil: PreMvInterleaver cats) (idx1 idx2 idx3: Fin2 cats.length) : Prop :=
  (pmvil.getInterleaver idx1 idx2).AreConnected (pmvil.getInterleaver idx2 idx3)
-/

inductive AreConnectedTriple (pmvil: PreMvInterleaver cats) (idx1 idx2 idx3: Fin2 cats.length) : Prop where
  | eq_1_2 (req: idx1 = idx2)
  | eq_2_3 (req: idx2 = idx3)
  | areConnected (req: (pmvil.getInterleaver idx1 idx2).AreConnected (pmvil.getInterleaver idx2 idx3))

section

variable {pmvil: PreMvInterleaver cats} {idx1 idx2 idx3: Fin2 cats.length}

namespace AreConnectedTriple

theorem areConnected_of_ne_ne (h: pmvil.AreConnectedTriple idx1 idx2 idx3) (req1: idx1 ≠ idx2) (req2: idx2 ≠ idx3) : (pmvil.getInterleaver idx1 idx2).AreConnected (pmvil.getInterleaver idx2 idx3) := by
  rcases h with _ | _ | _
  · contradiction
  · contradiction
  · assumption

@[simp]
theorem of_eq_1_2 : pmvil.AreConnectedTriple idx1 idx1 idx2 := .eq_1_2 rfl

@[simp]
theorem of_eq_2_3 : pmvil.AreConnectedTriple idx1 idx2 idx2 := .eq_2_3 rfl

end AreConnectedTriple

theorem areConnectedTriple_iff : (pmvil.AreConnectedTriple idx1 idx2 idx3) ↔ ((idx1 ≠ idx2) → (idx2 ≠ idx3) → ((pmvil.getInterleaver idx1 idx2).AreConnected (pmvil.getInterleaver idx2 idx3))) := by
  constructor
  · intro lm1
    exact lm1.areConnected_of_ne_ne
  · intro lm1
    simp [Decidable.imp_iff_not_or] at lm1
    rcases lm1 with lm1 | lm1 | lm1
    · exact .eq_1_2 lm1
    · exact .eq_2_3 lm1
    · exact .areConnected lm1

end


def IsConnectedFinset (pmvil: PreMvInterleaver cats) (fs: Finset (Fin2 cats.length)) : Prop :=
  ∀(idx1 idx2 idx3: fs), pmvil.AreConnectedTriple idx1 idx2 idx3

def IsAllConnected (pmvil: PreMvInterleaver cats) : Prop := ∀(idx1 idx2 idx3: Fin2 cats.length), pmvil.AreConnectedTriple idx1 idx2 idx3 --pmvil.IsConnectedFinset Finset.univ


namespace IsAllConnected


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
