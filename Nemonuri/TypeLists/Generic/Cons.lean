module

public import Nemonuri.TypeLists.Generic.Basic
public import Nemonuri.TypeLists.Generic.Schema.Basic

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic

universe u u2

variable {Ty: Type u} {tys: List (Type u)}

def consMono (gs: Schema.Mono) (Ty0: Type u) (gn: Generic Ty tys 1) : Generic Ty0 (Ty::tys) 1 :=
  ⟨fun args =>
    let ti := args.head
    if h1: ti.index = 0 then gs.ToType₁ ti else gn.ToType ((ti.tailType h1)::ᵥ(.nil))⟩

def consBi (gs: Schema.Bi) (Ty0: Type u) (gn: Generic Ty tys 2) : Generic Ty0 (Ty::tys) 2 :=
  ⟨fun args =>
    let ti1 := args.head
    let ti2 := args.tail.head
    if h1: ti1.index ≠ 0 then
      if h2: ti2.index ≠ 0 then
        gn.ToType ((ti1.tailType h1)::ᵥ(ti2.tailType h2)::ᵥ(.nil))
      else
        gs.ToType₂ ti1 ti2
    else
      gs.ToType₂ ti1 ti2⟩

def ofMono (gs: Schema.Mono) (Ty: Type u) (tys: List (Type u)) : Generic Ty tys 1 :=
  ⟨fun args => gs.ToType args⟩

end Nemonuri.TypeLists.Generic

end
