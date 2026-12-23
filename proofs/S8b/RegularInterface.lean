import proofs.S8b.Restrict

/-!
# S8b (v). Regularity of the Poincaré projections (interface)

Let `H, K` be abelian subvarieties of `E` (closed irreducible subgroups, defined over `ℚ̄`)
with `H + K = E` and `H ∩ K` finite, and let `f : E → H` be a homomorphism with
`n x - f x ∈ K` (the projection of `exists_projections`, OAI `Poincare/Torsion.lean`;
it is unique since `E.G` is divisible and `H ∩ K` finite). Then `f` is given by a complete
system of forms with algebraic coefficients.

Suggested proof: the graph `{(x, y) | y ∈ H, n x - y ∈ K}` modulo the finite group
`H ∩ K` is a closed subgroup mapping bijectively onto `E` (via `f`); in characteristic `0`
its function field equals that of `E`, so `f` is a rational map, and translates by the group
law make it a complete system.
-/

namespace Masser

variable {σ : Type} [Fintype σ]

theorem isAlgHom_projection (E : ProjGroup σ) (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar)
    (H K : AddSubgroup E.G) (hHc : IsClosed (E.ι '' H)) (hHi : IsIrreducible (E.ι '' H))
    (hKc : IsClosed (E.ι '' K)) (hKi : IsIrreducible (E.ι '' K))
    (hHQ : (E.restrict H hHc hHi).IsDefinedOverQbar)
    (hKQ : (E.restrict K hKc hKi).IsDefinedOverQbar)
    (hsup : H ⊔ K = ⊤) (hinf : Finite ↥(H ⊓ K)) (n : ℕ) (hn : 0 < n) (f : E.G →+ H)
    (hf : ∀ x, n • x - (f x : E.G) ∈ K) :
    ∃ d : ℕ, E.IsAlgHom (E.restrict H hHc hHi) d f := by
  sorry

end Masser
