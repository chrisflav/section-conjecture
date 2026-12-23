import masser.Scaffold.S4.Uniformization
import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
import OAI.NumberTheory.Transcendence.MixedTate.AV.Lie
import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological

/-!
# S4a (model form), interface only

LOCAL INTERFACE, with `sorry`; proved in `proofs.S4a.Uniformization` under the same name.

The embedded abelian variety `E` comes with an algebraic model: an OAI abelian variety
`A : AGp (Sp k)` (`A.AbVar`), a complex point `s` of the base, sections `t` generating a line
bundle `L`, and an isomorphism `e` of the `s`-points of `A` with `E.G` under which `E.ι` is
given by the homogeneous coordinates `t`. Then `E` has a theta uniformization, of dimension
the dimension of the Lie algebra of `A`.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace Masser

theorem exists_uniformization_of_model {σ : Type} [Fintype σ] (E : ProjGroup σ)
    {k : Type} [Field k] (A : AGp (Sp k)) (hA : A.AbVar) (s : (Sp k).pt ℂ)
    {L : A.alg.X.Line} {t : σ → A.alg.X.Raw} (ht : L.Generates t)
    (e : A.pt s ≃+ E.G)
    (he : ∀ x : A.pt s, ∃ h : (fun i => x.val.eval (t i)) ≠ 0,
      E.ι (e x) = PS.mk (fun i => x.val.eval (t i)) h) :
    ∃ U : Uniformization E, U.g = Module.finrank ℂ (A.Lie s) := by
  sorry

end Masser
