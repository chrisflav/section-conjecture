import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import Mathlib.FieldTheory.Minpoly.Basic

/-!
# S2a. Liouville's inequality

A nonzero algebraic number `α` of degree `d` satisfies `log |α| ≥ -d h(α)`, where `h` is
the absolute logarithmic Weil height (openai/math's `Arith.height`).

Proof: `h(α) = h(α⁻¹)` (product formula) and `|σ β| ≤ exp(d h(β))` for every embedding
(`Arith.Emb.abv_le`). Reference: Waldschmidt, *Diophantine approximation on linear
algebraic groups*, Springer (2000), §3.5 (Liouville's inequality); Bombieri–Gubler,
*Heights in Diophantine Geometry*, Prop. 1.5.15.
-/

namespace Masser

open OAI.NumberTheory.Transcendence

theorem neg_mul_height_le_log_norm {α : ℂ} (hα : IsAlgebraic ℚ α) (h0 : α ≠ 0) :
    -((minpoly ℚ α).natDegree : ℝ) * Arith.height α ≤ Real.log ‖α‖ := by
  sorry

end Masser
