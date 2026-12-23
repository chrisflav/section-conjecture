import assembled.S4.Uniformization

/-!
# S8b. Restriction to a closed irreducible subgroup, and regularity of projections

The definitions of the scaffold module `S8/Poincare.lean` that its proofs build on:
`ProjGroup.restrict` and the interface `isAlgHom_projection` (S8b, step v). The module
`assembled.S8.Poincare` adds `poincare` and `exists_height_map_le`.
-/

namespace Masser

variable {σ : Type} [Fintype σ]

/-- A closed irreducible subgroup of `E`, as an embedded group. -/
def ProjGroup.restrict (E : ProjGroup σ) (B : AddSubgroup E.G) (hc : IsClosed (E.ι '' B))
    (hi : IsIrreducible (E.ι '' B)) : ProjGroup σ where
  G := B
  ι := E.ι ∘ Subtype.val
  injective := E.injective.comp Subtype.val_injective
  isLocallyClosed := by
    rw [Set.range_comp, Subtype.range_coe]
    exact hc.isLocallyClosed
  isIrreducible := by
    rw [Set.range_comp, Subtype.range_coe]
    exact hi
  addLaw := by
    obtain ⟨J, hJ, a, b, F, hP, hh, hne, hrep⟩ := E.addLaw
    exact ⟨J, hJ, a, b, F, hP, hh, fun x y => hne x y, fun x y j h => hrep x y j h⟩
  negLaw := by
    obtain ⟨d, J, hJ, F, hP, hh, hne, hrep⟩ := E.negLaw
    exact ⟨d, J, hJ, F, hP, hh, fun x => hne x, fun x j h => hrep x j h⟩

/-- Regularity of the Poincaré projections: for abelian subvarieties `H, K` with `H + K = E`
and `H ∩ K` finite, a homomorphism `f : E → H` with `f (h + k) = n h` is algebraic. Suggested
proof: the graph of `f` modulo `H ∩ K` maps bijectively onto `E`; in characteristic `0` its
function field is that of `E`, so `f` is rational, and translates make it a complete
system. -/
theorem isAlgHom_projection (E : ProjGroup σ) (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar)
    (H K : AddSubgroup E.G) (hHc : IsClosed (E.ι '' H)) (hHi : IsIrreducible (E.ι '' H))
    (hKc : IsClosed (E.ι '' K)) (hKi : IsIrreducible (E.ι '' K))
    (hHQ : (E.restrict H hHc hHi).IsDefinedOverQbar)
    (hKQ : (E.restrict K hKc hKi).IsDefinedOverQbar)
    (hsup : H ⊔ K = ⊤) (hinf : Finite ↥(H ⊓ K)) (n : ℕ) (hn : 0 < n) (f : E.G →+ H)
    (hf : ∀ h ∈ H, ∀ k ∈ K, (f (h + k) : E.G) = n • h) :
    ∃ d : ℕ, E.IsAlgHom (E.restrict H hHc hHi) d f := by
  sorry

end Masser
