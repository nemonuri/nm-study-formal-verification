module

public import Nemonuri.TypeLists.Generic.Builder.Defs

@[expose] public section

set_option autoImplicit false

namespace Nemonuri.TypeLists.Generic.Builder

universe u u2

variable {Ty: Type u} {tys: List (Type u)}

def BuildNonempty (bd: Builder Ty tys) (arity: Nat) : Prop := (bd.build arity).Nonempty

@[defeq]
theorem buildNonempty_def {bd: Builder Ty tys} {arity: Nat} : bd.BuildNonempty arity = (bd.build arity).Nonempty := rfl

@[defeq]
theorem buildNonempty_eq_toType_nonempty {bd: Builder Ty tys} {arity: Nat}
  : bd.BuildNonempty arity = ((args : Vector (TypeIndex Ty tys) arity) → Nonempty (bd.ToType args.toList)) := by
  dsimp [buildNonempty_def, Generic.nonempty_def, build]

def AllBuildNonempty (app: TypeIndex Ty tys → Builder Ty tys) (arity: Nat) : Prop := (ti: TypeIndex Ty tys) → (app ti).BuildNonempty arity

@[defeq, infer_build_nonempty ←]
theorem allBuildNonempty_def {app: TypeIndex Ty tys → Builder Ty tys} {arity: Nat}
  : AllBuildNonempty app arity = ((ti: TypeIndex Ty tys) → (app ti).BuildNonempty arity) :=
  rfl

namespace BuildNonempty

variable {bd: Builder Ty tys} {arity: Nat}

theorem toType_nonempty (h: bd.BuildNonempty arity) : (args : Vector (TypeIndex Ty tys) arity) → Nonempty (bd.ToType args.toList) := h

theorem of_toType_nonempty (req: (args : Vector (TypeIndex Ty tys) arity) → Nonempty (bd.ToType args.toList)) : bd.BuildNonempty arity := req

@[infer_build_nonempty]
theorem empty_not_buildNonempty : ¬(Builder.empty: Builder Ty tys).BuildNonempty arity := by
  dsimp [buildNonempty_eq_toType_nonempty]
  simp only [Classical.not_forall]
  let ary : List (TypeIndex Ty tys) := List.replicate arity default
  exists ⟨⟨ary⟩, by subst ary; simp⟩
  subst ary
  dsimp
  intro lm1
  simp [infer_build_nonempty] at lm1
  rcases lm1 with ⟨x⟩
  rcases x

@[infer_build_nonempty]
theorem nonempty_sort_zero_buildNonempty (S: Sort u2) [Nonempty S] : (Builder.sort S: Builder Ty tys).BuildNonempty 0 := by
  dsimp [buildNonempty_eq_toType_nonempty]
  rintro ⟨⟨args⟩, lm1⟩
  simp at lm1
  subst args
  dsimp [infer_build_nonempty]
  assumption

variable {app: TypeIndex Ty tys → Builder Ty tys}

@[infer_build_nonempty]
theorem buildNonempty_add_one_of_allBuildNonempty (req: AllBuildNonempty app arity) : (Builder.fn app).BuildNonempty (arity+1) := by
  dsimp [allBuildNonempty_def] at req
  dsimp [buildNonempty_eq_toType_nonempty] at req ⊢
  rintro ⟨⟨args⟩, lm1⟩
  revert lm1
  simp
  rcases args with _ | ⟨arg, args⟩
  · simp
  · simp
    intro lm1
    dsimp [ToType]
    specialize req arg ⟨⟨args⟩, lm1⟩
    dsimp at req
    exact req




end BuildNonempty

end Nemonuri.TypeLists.Generic.Builder

end
