module


public import Nemonuri.TypeVectors.TypeMap.Univariate.Basic



@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeVectors.TypeMap


universe u u2

variable {n: ℕ} {tyv: TypeVec n}

namespace Approx

inductive Cofix (tm: TypeMap tyv) : ℕ → Type _ where
 | continue : Cofix tm 0
 | intro {an: ℕ} (ti: TypeIndex tyv) (cont: tm.ToType ti → Cofix tm an) : Cofix tm (an+1)

namespace Cofix

protected def default {tyv: TypeVec (n+1)} (tm: TypeMap tyv) (an: ℕ) : Cofix tm an :=
  match an with
  | 0 => .continue
  | an+1 => .intro default (fun _ => Cofix.default tm an)

instance {tyv: TypeVec (n+1)} (tm: TypeMap tyv) (an: ℕ) : Inhabited (Cofix tm an) := ⟨Cofix.default tm an⟩

end Cofix

theorem cofix_eq_zero (tm: TypeMap tyv) (x y: Cofix tm 0) : x = y := by rcases x; rcases y; rfl

variable {tm: TypeMap tyv} {an: ℕ}

def head' : Cofix tm (an+1) → TypeIndex tyv
  | .intro ti _ => ti

def children' (x: Cofix tm (an+1)) : tm.ToType (head' x) → Cofix tm an :=
  match x with
  | .intro _ cont => cont

theorem approx_eta (x: Cofix tm (an+1)) : Cofix.intro (head' x) (children' x) = x := by
  rcases x
  dsimp [children', head']
  simp
  rfl


inductive Agree {tm: TypeMap tyv} : {an: ℕ} → Cofix tm an → Cofix tm (an+1) → Prop
  | continue (x: Cofix tm 0) (y: Cofix tm 1) : Agree x y
  | intro {an: ℕ} {ti: TypeIndex tyv} (x1: tm.ToType ti → Cofix tm an) (x2: tm.ToType ti → Cofix tm (an+1))
          (req: (i: tm.ToType ti) → Agree (x1 i) (x2 i)) : Agree (Cofix.intro ti x1) (Cofix.intro ti x2)

def AllAgree {tm: TypeMap tyv} (x: (an: ℕ) → Cofix tm an) : Prop := ∀(an: ℕ), Agree (x an) (x (an+1))

@[simp]
theorem agree_trivial {tm: TypeMap tyv} {x: Cofix tm 0} {y: Cofix tm 1} : Agree x y := .continue x y

theorem agree_children {tm: TypeMap tyv} {an: ℕ} (x1: Cofix tm (an+1)) (x2: Cofix tm (an+2))
                       {i1: tm.ToType (head' x1)} {i2: tm.ToType (head' x2)} (req1: i1 ≍ i2) (req2: Agree x1 x2)
  : Agree (children' x1 i1) (children' x2 i2) := by
  rcases req2 with _ | ⟨x1, x2, req2⟩
  dsimp [children']
  simp
  specialize req2 i1
  revert req2
  apply Iff.mp
  apply Iff.of_eq
  congr
  revert req1
  exact eq_of_heq


def truncate {tm: TypeMap tyv} {an: ℕ} (x: Cofix tm (an+1)) : Cofix tm an :=
  match an, x with
  | 0, .intro _ _ => .continue
  | _+1, .intro ti cont => .intro ti (fun i => truncate (cont i))

theorem truncate_eq_of_agree {an: ℕ} (x: Cofix tm an) (y: Cofix tm (an+1)) (h: Agree x y) : truncate y = x := by
  have (eq := lm1) anProxy := an
  rcases an with _ | ⟨an⟩
  · rcases x
    rcases y
    rfl
  · rcases h with _ | ⟨x1,x2,req⟩
    unfold truncate
    simp
    apply funext
    intro i
    specialize req i
    exact truncate_eq_of_agree (x1 i) (x2 i) req

def sCorec {X: Type*} (f: X → tm.F X) : X → (an: ℕ) → Cofix tm an
  | _, 0 => .continue
  | x, an+1 => .intro (f x).typeIndex (fun i => sCorec f ((f x).toFun ⟨i⟩) an)

theorem P_corec {X: Type*} (f: X → tm.F X) (i: X) (an: ℕ) : Agree (sCorec f i an) (sCorec f i (an+1)) := by
  have (eq := lm1) anProxy := an
  rcases an with _ | ⟨an⟩
  · simp
  · unfold sCorec
    apply Agree.intro
    intro ti
    generalize (f i).toFun ⟨ti⟩ = i2
    exact P_corec f i2 an

def Path (tm: TypeMap tyv) : Type _ := List tm.Idx

instance : Inhabited (Path tm) := ⟨[]⟩

instance : Subsingleton (Cofix tm 0) where
  allEq a b := by rcases a; rcases b; rfl

theorem head_succ' (an1 an2: ℕ) (x: (an: ℕ) → Cofix tm an) (Hconsistent: AllAgree x) : head' (x (an1+1)) = head' (x (an2+1)) := by
  have lm1 := Hconsistent (an1)
  have lm2 := Hconsistent (an2)
  rcases lm1_1:an1 with _ | ⟨an1⟩
  · rcases lm1_2:an2 with _ | ⟨an2⟩
    · rfl
    · subst lm1_1 lm1_2
      simp
      have lm3 := head_succ' 0 an2 x Hconsistent
      refine Eq.trans lm3 ?_
      generalize (x (an2+1)) = cof1 at lm2
      generalize (x (an2+1+1)) = cof2 at lm2
      rcases lm2
      unfold head'
      simp
  · subst lm1_1
    have lm3 := head_succ' an1 an2 x Hconsistent
    refine Eq.trans ?_ lm3
    generalize (x (an1+1)) = cof1 at lm1
    generalize (x (an1+1+1)) = cof2 at lm1
    rcases lm1
    unfold head'
    simp
  termination_by (an1, an2)
  decreasing_by
  · subst lm1_1 lm1_2
    simp [Prod.lex_def]
  · subst lm1_1
    simp [Prod.lex_def]



/-
  generalize lm3: (x (an1 + 1)) = cof1 at lm1
  generalize lm4: (x (an2 + 1)) = cof2 at lm2
  generalize x an1 = cof1_1 at lm1
  generalize x an2 = cof2_1 at lm2
  rcases an1 with _ | ⟨an1⟩
  · clear lm1
    rcases an2 with _ | ⟨an2⟩
    · clear lm2
      rcases cof1
      rcases cof2
      unfold head'
      simp
      have lm5 := lm3.symm.trans lm4
      simp at lm5
      exact lm5.left
    ·
-/
/-
  generalize lm1: (x (an1 + 1)) = cof1
  generalize lm2: (x (an2 + 1)) = cof2
  rcases cof1
  rcases cof2
  rename_i ti1 cont1 ti2 cont2
  dsimp [head']
  simp
-/



end Approx

end Nemonuri.TypeVectors.TypeMap

end
