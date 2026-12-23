import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# S2c. Heights of polynomials and of their values

* `height_eval_le` (Masser 1984, (3); Anderson–Masser, Lemma 1 p. 26):
  for `P ∈ ℤ[x]` of total degree `≤ D` and length `L(P) = ∑ |coefficients|`,
  `h(P(α)) ≤ log L(P) + D ∑ h(αᵢ)`.
* `polyHeight_add_le` (Masser 1984, (2); Gelfond's inequality, Gelfond,
  *Transcendental and algebraic numbers*, p. 135): for one-variable polynomials with
  algebraic coefficients, `h(P) + h(Q) ≤ h(PQ) + 2 (deg PQ + 1)`. Archimedean places by
  Mahler measure (`M(PQ) = M(P) M(Q)`, `H(P) ≤ 2^deg M(P)`, `M(P) ≤ √(deg+1) H(P)`),
  non-archimedean places by Gauss's lemma. Bombieri–Gubler, *Heights*, Thm 1.6.13.
-/

namespace Masser

open OAI.NumberTheory.Transcendence

noncomputable section

/-- The absolute logarithmic height of a polynomial: of its coefficient vector. -/
def polyHeight (P : Polynomial ℂ) : ℝ :=
  Arith.projectiveHeight fun i : Fin (P.natDegree + 1) => P.coeff i

/-- The length `∑ |aₘ|` of an integer polynomial. -/
def length {ι : Type} (P : MvPolynomial ι ℤ) : ℝ := ∑ m ∈ P.support, |(P.coeff m : ℝ)|

theorem height_eval_le {ι : Type} [Fintype ι] (P : MvPolynomial ι ℤ) (α : ι → ℂ)
    (hα : ∀ i, IsAlgebraic ℚ (α i)) :
    Arith.height (MvPolynomial.aeval α P) ≤
      Real.log (length P) + P.totalDegree * ∑ i, Arith.height (α i) := by
  sorry

theorem polyHeight_add_le (P Q : Polynomial ℂ) (hP : ∀ i, IsAlgebraic ℚ (P.coeff i))
    (hQ : ∀ i, IsAlgebraic ℚ (Q.coeff i)) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) :
    polyHeight P + polyHeight Q ≤ polyHeight (P * Q) + 2 * ((P * Q).natDegree + 1) := by
  sorry

end

end Masser
