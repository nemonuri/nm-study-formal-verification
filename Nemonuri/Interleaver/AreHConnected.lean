module

public import Nemonuri.Interleaver.AreConnected


@[expose] public section

set_option autoImplicit false


namespace Nemonuri.Interleaver

universe u

def ofTypeEq {T1 T2: Type u} [DecidableEq T2] (req: T1 = T2) : Interleaver T1 T2 where
  shareLeft? x := .some (cast req x)
  shareRight? x := .some (cast req.symm x)
  areShare x1 x2 := decide ((cast req x1) = x2)
  valid := by
    subst req
    constructor <;> simp [Eq.comm]

@[simp]
theorem ofTypeEq_eq_id {T1: Type u} [DecidableEq T1]
  : Interleaver.ofTypeEq (Eq.refl T1) = Interleaver.id := by
  apply Interleaver.ext
  dsimp [ofTypeEq, Interleaver.id]
  intro _ _
  rfl


variable {T1: Type*} {T2 T3: Type u} {T4: Type*}

open Classical in
structure AreHConnected (il1: Interleaver T1 T2) (il2: Interleaver T3 T4) : Prop where
  type_eq: T2 = T3
  areConnected_left: (il1.comp (ofTypeEq type_eq)).AreConnected il2

namespace AreHConnected

variable {il1: Interleaver T1 T2} {il2: Interleaver T3 T4}

open Classical in
theorem areConnected_right (h: AreHConnected il1 il2) : il1.AreConnected ((ofTypeEq h.type_eq).comp il2) := by
  rcases h with ⟨lm1, lm2⟩
  subst lm1
  simp [Interleaver.comp_id, Interleaver.id_comp] at ⊢ lm2
  exact lm2


theorem of_isSubId_heq {il1: Interleaver T2 T2} {il2: Interleaver T3 T3} (h: IsSubId il1) (req1: T2 = T3) (req2: il1 ≍ il2)
  : il1.AreHConnected il2 := by
  subst req1
  constructor; rotate_left
  · rfl
  · simp at req2 ⊢
    let : DecidableEq T2 := fun _ _ => Classical.propDecidable _
    rw [il1.comp_id]
    subst req2
    exact h.areConnected



/-
theorem of_isSubId_isSubId {il1: Interleaver T2 T2} {il2: Interleaver T3 T3}
  (h1: IsSubId il1) (h2: IsSubId il2) (req: T2 = T3) : il1.AreHConnected il2 := by
  subst req
  constructor; rotate_left
  · rfl
  · simp
-/



end AreHConnected





end Nemonuri.Interleaver

end
