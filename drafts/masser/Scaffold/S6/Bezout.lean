import masser.Scaffold.S6.Hilbert

/-!
# S6b. Bézout's inequality for hypersurface sections

Let `S ⊆ ℙ^σ(ℂ)` be closed and irreducible and cut it with hypersurfaces of degree
`≤ D`. The irreducible components `Z` of dimension `e` of the intersection satisfy
`∑ deg Z ≤ deg S · D^(dim S - e)`.

References: Masser 1984, Lemma 3 (= Masser–Wüstholz, Invent. Math. 72 (1983), Ch. 2,
Thm II, stated for isolated primary components of `𝔓 + (P₁, …, P_k)`); Fulton,
*Intersection Theory*, Example 8.4.6; Heintz, *Definability and fast quantifier
elimination…*, Theoret. Comput. Sci. 24 (1983), Thm 1; Philippon, Bull. SMF 114 (1986),
§3. Proof via Hilbert functions and induction on the number of hypersurfaces (choose
generic combinations; `PS.dim_inter_lt`, `PS.hilbertFn_le`). Estimated 5–10k lines.

Also: the degree is additive over top-dimensional components, so `deg Z` is at least the
number of components of dimension `dim Z` (`sum_deg_components_le_deg`, `card_le_deg`).
Proof: the Hilbert polynomial of `Z` and of the union of its top-dimensional components
agree in leading order, and for distinct components `Y, Y'` of the same dimension
`dim (Y ∩ Y') < dim Y` (Hartshorne I.7.6(b)); here 0.5–1k lines on top of S6a.
-/

namespace Masser.PS

variable {σ : Type} [Fintype σ]

theorem sum_deg_components_le (S : Set (PS σ)) (hS : IsClosed S) (hi : IsIrreducible S)
    (D : ℕ) (hD : 1 ≤ D) (f : Finset (MvPolynomial σ ℂ))
    (hf : ∀ p ∈ f, ∃ n ≤ D, p.IsHomogeneous n) (e : ℕ) (T : Finset (Set (PS σ)))
    (hT : ∀ Z ∈ T, IsComponentOf Z (S ∩ zeroLocus f) ∧ dim Z = e) :
    ∑ Z ∈ T, deg Z ≤ deg S * (D : ℝ) ^ (dim S - e) := by
  sorry

/-- Additivity of the degree over components of maximal dimension. -/
theorem sum_deg_components_le_deg (Z : Set (PS σ)) (hZ : IsClosed Z)
    (T : Finset (Set (PS σ))) (hT : ∀ Y ∈ T, IsComponentOf Y Z ∧ dim Y = dim Z) :
    ∑ Y ∈ T, deg Y ≤ deg Z := by
  sorry

/-- The degree bounds the number of components of maximal dimension. -/
theorem card_le_deg (Z : Set (PS σ)) (hZ : IsClosed Z)
    (T : Finset (Set (PS σ))) (hT : ∀ Y ∈ T, IsComponentOf Y Z ∧ dim Y = dim Z) :
    (T.card : ℝ) ≤ deg Z := by
  sorry

end Masser.PS