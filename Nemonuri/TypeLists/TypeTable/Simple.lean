module


public import Nemonuri.TypeLists.GenericSchema.Basic


@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists

universe u u2

namespace TypeTable

structure SimpleT (mono: GenericSchema.Mono) (Ty: Type u) (tys: List (Type u)) : Prop where
  mono_nonempty (ti: TypeIndex Ty tys) : Nonempty (mono.ToType₁ ti)

namespace SimpleT

variable {mono: GenericSchema.Mono} {Ty: Type u} {tys: List (Type u)}




end SimpleT


end TypeTable

end Nemonuri.TypeLists

end
