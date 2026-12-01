module


public import Nemonuri.TypeLists.Generic.Basic
public import Nemonuri.TypeLists.Generic.Schema.Basic

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic

universe u u2

variable {Ty: Type u} {tys: List (Type u)} {arity: Nat}

def SatSchema (gn: Generic Ty tys arity) (gns: Generic.Schema arity) : Prop := gns.ToTypeFun Ty tys = gn.ToType





end Nemonuri.TypeLists.Generic

end
