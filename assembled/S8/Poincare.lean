import assembled.S8.Poincare.Poincare
import assembled.S8.Poincare.HeightMap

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

theorem poincare (E : ProjGroup σ) (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar) :
    ∃ (k : ℕ) (B : Fin k → AddSubgroup E.G) (hc : ∀ i, IsClosed (E.ι '' B i))
      (hi : ∀ i, IsIrreducible (E.ι '' B i)) (d n : ℕ) (f : ∀ i, E.G →+ B i),
      0 < n ∧ (∀ x, ∑ i, (f i x : E.G) = n • x) ∧
      ∀ i, (E.restrict (B i) (hc i) (hi i)).IsSimple ∧
        (E.restrict (B i) (hc i) (hi i)).IsDefinedOverQbar ∧
        (Nonempty (Uniformization E) →
          Nonempty (Uniformization (E.restrict (B i) (hc i) (hi i)))) ∧
        E.IsAlgHom (E.restrict (B i) (hc i) (hi i)) d (f i) :=
  S8b.poincare E hE hQ

theorem exists_height_map_le {τ : Type} [Fintype τ] (E : ProjGroup σ) (E' : ProjGroup τ)
    (d : ℕ) (f : E.G →+ E'.G) (hf : E.IsAlgHom E' d f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E.G, PS.IsAlgPt (E.ι x) →
      PS.IsAlgPt (E'.ι (f x)) ∧ PS.height (E'.ι (f x)) ≤ d * PS.height (E.ι x) + C ∧
        (PS.degree (E'.ι (f x)) : ℝ) ≤ C * PS.degree (E.ι x) :=
  S8b.exists_height_map_le E E' d f hf

end Masser
