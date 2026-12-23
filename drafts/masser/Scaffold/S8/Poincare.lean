import masser.Scaffold.S4.Uniformization

/-!
# S8b. Poincaré reducibility and functoriality of heights (Masser 1984, §5)

* `poincare`: an embedded abelian variety over `ℚ̄` admits algebraic homomorphisms
  `fᵢ : E → Eᵢ` to simple embedded abelian varieties over `ℚ̄` with finite joint kernel
  (an isogeny onto `∏ Eᵢ` composed with the projections). Poincaré's complete
  reducibility: Mumford, *Abelian Varieties*, §19 Thm 1; Birkenhake–Lange, Thm 5.3.7
  (analytic proof via the Riemann form, S4a); the factors are embedded and defined over
  `ℚ̄` (rigidity of abelian subvarieties / Chow). Estimated 8–15k lines.
* `exists_height_map_le`, `degree_map_le` (Masser 1984, Lemma 16 and its proof): an
  algebraic map of degree `d` raises heights by at most `d h + O(1)` (Mathlib's
  `Height.logHeight_eval_le`) and degrees by a bounded factor. Estimated 1–2k lines.
-/

namespace Masser

variable {σ : Type} [Fintype σ]

theorem poincare (E : ProjGroup σ) (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar) :
    ∃ (k : ℕ) (τ : Fin k → Type) (_ : ∀ i, Fintype (τ i)) (E' : ∀ i, ProjGroup (τ i))
      (d : ℕ) (f : ∀ i, E.G →+ (E' i).G),
      (∀ i, (E' i).IsSimple ∧ (E' i).IsDefinedOverQbar ∧ E.IsAlgHom (E' i) d (f i)) ∧
      {x : E.G | ∀ i, f i x = 0}.Finite := by
  sorry

theorem exists_height_map_le {τ : Type} [Fintype τ] (E : ProjGroup σ) (E' : ProjGroup τ)
    (d : ℕ) (f : E.G →+ E'.G) (hf : E.IsAlgHom E' d f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E.G, PS.IsAlgPt (E.ι x) →
      PS.IsAlgPt (E'.ι (f x)) ∧ PS.height (E'.ι (f x)) ≤ d * PS.height (E.ι x) + C ∧
        (PS.degree (E'.ι (f x)) : ℝ) ≤ C * PS.degree (E.ι x) := by
  sorry

end Masser
