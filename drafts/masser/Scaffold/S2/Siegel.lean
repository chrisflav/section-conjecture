import OAI.NumberTheory.Transcendence.Shared.ConjugateSiegel
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# S2b. Siegel's lemma in height form (Masser 1984, Lemma 6)

`M` linear forms in `N ≥ 4 d M` unknowns, with coefficients in a number field of degree
`≤ d` and affine heights `≤ H`, have a nonzero integer zero `x` with
`log |xⱼ| ≤ C (log N + d H + 1)`, `C` absolute.

Proof: clear denominators row by row (a natural denominator `≤ exp(d H)`,
`Arith.exists_nat_denom`), so that the entries are algebraic integers of house
`≤ exp(2 d H)`, and apply openai/math's `Shared.conjugate_siegel` (no discriminant).
Reference: Anderson–Masser, *Lower bounds for heights on elliptic curves*, Math. Z. 174
(1980), Proposition p. 32; Bombieri–Gubler, *Heights*, §2.9.
-/

namespace Masser

open OAI.NumberTheory.Transcendence

theorem exists_int_solution :
    ∃ C : ℝ, 0 < C ∧ ∀ {I J : Type} [Fintype I] [Fintype J] (a : I → J → ℂ) (d : ℕ) (H : ℝ),
      (∀ i j, IsAlgebraic ℚ (a i j)) →
      Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range fun p : I × J => a p.1 p.2)) ≤ d →
      (∀ i, Arith.affineHeight (a i) ≤ H) → 4 * d * Fintype.card I ≤ Fintype.card J →
      0 < Fintype.card J →
      ∃ x : J → ℤ, x ≠ 0 ∧ (∀ i, ∑ j, a i j * x j = 0) ∧
        ∀ j, Real.log |(x j : ℝ)| ≤ C * (Real.log (Fintype.card J) + d * H + 1) := by
  sorry

end Masser
