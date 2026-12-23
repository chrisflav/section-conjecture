import OAI.NumberTheory.Transcendence.RingSh.SchemeModules
import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.PicardPullbackId

/-!
# S3c, milestone M1 (interface only): from `X.Line` to the Picard group of `X.Modules`

LOCAL INTERFACE, with `sorry`. It is replaced by `proofs.S3c.Bridge`, which proves
exactly these statements (same names, same namespace).

For a scheme `X`, `Masser.Bridge.toPic X : X.Line →* IsoClass X` sends a line bundle of OAI
Transcendence (`LineBundle X.𝒪`, used by `AV.weilHeight`) to the isomorphism class of the
corresponding locally free rank-one `X.Modules` (OAI `HilbertConstruction`, used by the
theorem of the cube). It is injective on isomorphism classes and natural for pullback.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace Masser.Bridge

/-- The `HilbertConstruction` line bundle of `L : X.Line`; its sheaf is
`X.modFunctor.obj L.toMod`. -/
noncomputable def toLineBundle {X : Scheme.{0}} (L : X.Line) :
    OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle X :=
  sorry

/-- The class map `X.Line → Pic X`, a group homomorphism. -/
noncomputable def toPic (X : Scheme.{0}) :
    X.Line →* OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle.IsoClass
      X :=
  sorry

theorem toPic_apply {X : Scheme.{0}} (L : X.Line) :
    toPic X L =
      OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle.classOf
        (toLineBundle L) :=
  sorry

/-- Injectivity on isomorphism classes. -/
theorem toPic_eq_iff {X : Scheme.{0}} {L M : X.Line} :
    toPic X L = toPic X M ↔ L.Isomorphic M :=
  sorry

/-- Naturality for pullback. -/
theorem toPic_lineMap {X Y : Scheme.{0}} (f : X ⟶ Y) (L : Y.Line) :
    toPic X (f.lineMap L) =
      OAI.AlgebraicGeometry.Quotients.FiniteDescent.PicardPullbackId.Construction.PicardPullback.map
        f (toPic Y L) :=
  sorry

end Masser.Bridge
