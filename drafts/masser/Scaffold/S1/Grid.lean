import masser.Scaffold.S1.Interpolation
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# S1c. Schwarz lemma on a Cartesian grid (Masser 1984, Lemma 10)

An entire function of `t` variables vanishing on the grid `{0, …, N}^t` is small on the
polydisc of radius `r ≥ N` when it is bounded on the polydisc of radius `R ≥ c r`.

Masser cites Waldschmidt, *Nombres transcendants et groupes algébriques*, Astérisque
69–70 (1979), Proposition 7.2.1 (with a missing factor `1/n`). The form below follows
by induction on `t` from `Masser.norm_le_of_zeros` (first variable) and
`Masser.norm_le_of_small_values` (the others): with `ε_k` the bound after `k` variables,
`ε_{k+1} ≤ M (4r/R)^(N+1) + 3 (N+1) (16 e r / N)^N ε_k`.
The norm on `Fin t → ℂ` is the sup norm, so balls are polydiscs.
-/

namespace Masser

theorem norm_le_of_grid (t : ℕ) :
    ∃ c : ℝ, 2 ≤ c ∧ ∀ (N : ℕ) (r R M : ℝ), 1 ≤ N → (N : ℝ) ≤ r → c * r ≤ R →
      ∀ F : (Fin t → ℂ) → ℂ, Differentiable ℂ F →
        (∀ s : Fin t → ℕ, (∀ i, s i ≤ N) → F (fun i => (s i : ℂ)) = 0) →
        (∀ w, ‖w‖ ≤ R → ‖F w‖ ≤ M) →
        ∀ z, ‖z‖ ≤ r → ‖F z‖ ≤ M * (c * r / R) ^ (N + 1) * (c * r / N) ^ (t * N) := by
  sorry

end Masser
