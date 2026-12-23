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
-/

namespace Masser.PS

variable {σ : Type} [Fintype σ]

theorem sum_deg_components_le (S : Set (PS σ)) (hS : IsClosed S) (hi : IsIrreducible S)
    (D : ℕ) (hD : 1 ≤ D) (f : Finset (MvPolynomial σ ℂ))
    (hf : ∀ p ∈ f, ∃ n ≤ D, p.IsHomogeneous n) (e : ℕ) (T : Finset (Set (PS σ)))
    (hT : ∀ Z ∈ T, IsComponentOf Z (S ∩ zeroLocus f) ∧ dim Z = e) :
    ∑ Z ∈ T, deg Z ≤ deg S * (D : ℝ) ^ (dim S - e) := by
  sorry

end Masser.PS
