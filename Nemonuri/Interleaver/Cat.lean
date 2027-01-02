module

public import Nemonuri.Interleaver.Basic
public import Mathlib.CategoryTheory.Category.Basic

@[expose] public section

set_option autoImplicit false


namespace Nemonuri.Interleaver

universe u

structure Cat where
  carrier: Type u
  decidableEq: DecidableEq carrier


namespace Cat

open CategoryTheory

instance (c: Cat) : DecidableEq c.carrier := c.decidableEq


instance : Category Cat.{u} where
  Hom c1 c2 := Interleaver c1.carrier c2.carrier
  id _ := Interleaver.id
  comp := Interleaver.comp
  id_comp il := il.id_comp
  comp_id il := il.comp_id
  assoc il1 il2 il3 := il1.assoc il2 il3


theorem carrier_injective : Function.Injective (Cat.carrier.{u}) := by
  rintro ⟨c1, inst1⟩ ⟨c2, inst2⟩
  simp
  intro lm1
  subst lm1
  simp
  exact Subsingleton.elim _ _


instance : CoeSort (Cat.{u}) (Type u) where
  coe x := x.carrier

@[reducible]
def tensor (cat1 cat2: Cat.{u}) : Cat.{u} where
  carrier := cat1.carrier × cat2.carrier
  decidableEq := inferInstance




end Cat




end Nemonuri.Interleaver

end
