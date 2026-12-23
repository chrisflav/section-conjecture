import masser.Scaffold.S4.Uniformization

/-!
# S4b. Box principle for the period lattice (Masser 1984, Lemma 8)

For `B ≥ 1` and `u ∈ ℂ^g` there is an integer `1 ≤ b ≤ B` and a period `ω` with
`|b u - ω| ≤ c B^(-1/(2g))`. Dirichlet's box principle in the real torus
`ℂ^g/Λ ≅ (ℝ/ℤ)^{2g}` (Anderson–Masser, Math. Z. 174 (1980), Lemma 5 p. 28); the idea is
Stewart's (Bull. SMF 106 (1978)). Uses only `Uniformization.cocompact/discrete`.
Estimated 0.5–1k lines.
-/

namespace Masser

variable {σ : Type} [Fintype σ] {E : ProjGroup σ}

theorem Uniformization.exists_small_multiple (U : Uniformization E) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ℝ), 1 ≤ B → ∀ u : Fin U.g → ℂ, ∃ b : ℕ, 1 ≤ b ∧ (b : ℝ) ≤ B ∧
      ∃ ω ∈ U.exp.ker, ‖b • u - ω‖ ≤ c * B ^ (-(1 / (2 * U.g : ℝ))) := by
  sorry

end Masser
