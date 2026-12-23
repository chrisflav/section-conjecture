import masser.Scaffold.S4.Uniformization

/-!
# S8b. Poincaré reducibility and functoriality of heights (Masser 1984, §5)

* `poincare`: an embedded abelian variety over `ℚ̄` contains abelian subvarieties `Bᵢ`
  (closed irreducible subgroups, `ProjGroup.restrict`) with algebraic homomorphisms
  `fᵢ : E → Bᵢ` such that `∑ fᵢ = [n]`, the `Bᵢ` simple and defined over `ℚ̄`, and
  uniformizations inherited from `E`. Poincaré's complete reducibility: Mumford,
  *Abelian Varieties*, §19 Thm 1; Birkenhake–Lange, Thm 5.3.7 (analytic proof via the
  Riemann form, S4a); OAI `Poincare/Torsion.lean` (`exists_projections`). Regularity of
  the projections: `isAlgHom_projection`. Estimated 8–15k lines.
* `exists_height_map_le`, `degree_map_le` (Masser 1984, Lemma 16 and its proof): an
  algebraic map of degree `d` raises heights by at most `d h + O(1)` (Mathlib's
  `Height.logHeight_eval_le`) and degrees by a bounded factor. Estimated 1–2k lines.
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

theorem poincare (E : ProjGroup σ) (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar) :
    ∃ (k : ℕ) (B : Fin k → AddSubgroup E.G) (hc : ∀ i, IsClosed (E.ι '' B i))
      (hi : ∀ i, IsIrreducible (E.ι '' B i)) (d n : ℕ) (f : ∀ i, E.G →+ B i),
      0 < n ∧ (∀ x, ∑ i, (f i x : E.G) = n • x) ∧
      ∀ i, (E.restrict (B i) (hc i) (hi i)).IsSimple ∧
        (E.restrict (B i) (hc i) (hi i)).IsDefinedOverQbar ∧
        (Nonempty (Uniformization E) →
          Nonempty (Uniformization (E.restrict (B i) (hc i) (hi i)))) ∧
        E.IsAlgHom (E.restrict (B i) (hc i) (hi i)) d (f i) := by
  sorry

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

theorem exists_height_map_le {τ : Type} [Fintype τ] (E : ProjGroup σ) (E' : ProjGroup τ)
    (d : ℕ) (f : E.G →+ E'.G) (hf : E.IsAlgHom E' d f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E.G, PS.IsAlgPt (E.ι x) →
      PS.IsAlgPt (E'.ι (f x)) ∧ PS.height (E'.ι (f x)) ≤ d * PS.height (E.ι x) + C ∧
        (PS.degree (E'.ι (f x)) : ℝ) ≤ C * PS.degree (E.ι x) := by
  sorry

end Masser