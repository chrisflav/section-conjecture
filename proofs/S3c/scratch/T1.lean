import OAI.NumberTheory.Transcendence.RingSh.SchemeModules
import OAI.NumberTheory.Transcendence.ModSh.TensorOperations
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.LineBundles

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

variable (X : Scheme.{0})

noncomputable abbrev J0 : GrothendieckTopology (TopSite X).Obj := Opens.grothendieckTopology X
noncomputable abbrev R0 : Sheaf (J0 X) CommRingCat := X.sheaf

noncomputable def e0 : RingSh.Realization X.𝒪 (RingSh.Realization.asRingSheaf (R0 X)) :=
  X.ringRealization

noncomputable def foo (M N : ModSh.{0,0,0} X.𝒪) :=
  RingSh.Realization.tensorComparison (e0 X) M N
      (RingSh.Realization.modSheafifyAdj (R0 X))

example (M N : ModSh.{0,0,0} X.𝒪) :
    OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.ProductSheaf.tensorModule
      (X.modFunctor.obj M) (X.modFunctor.obj N) ≅ X.modFunctor.obj (M.tensor N) :=
  foo X M N
