import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# S3d. Tate's limit, abstractly

Let `G` be an abelian group and `h : G → ℝ` with
* `h̃ = h + h ∘ neg` satisfying the parallelogram law up to `C`, and
* `|h(2x) - 3 h(x) - h(-x)| ≤ C`.
Then `h(2ⁿ x)/4ⁿ → q(x)` for every `x`, `q` satisfies the parallelogram law exactly, and
`|2 q - h̃| ≤ C'`. (Writing `a = h + h∘neg`, `b = h - h∘neg`: `a(2x) = 4a(x) + O(1)` and
`b(2x) = 2b(x) + O(1)`, so `h(2ⁿx)/4ⁿ = (a + b)(2ⁿ x)/(2·4ⁿ) → lim a(2ⁿx)/(2·4ⁿ)`.)
Hindry–Silverman, *Diophantine Geometry*, Thm B.4.1 and proof of B.5.1; compare
TauCeti's `LinearAlgebra/QuadraticForm/OfParallelogram` and openai/math's
`Exponential/Heights/Canonical` (`scale`). Pure analysis, about 0.5–1k lines.
-/

open Filter Topology

namespace Masser

theorem tate_limit {G : Type} [AddCommGroup G] (h : G → ℝ) (C : ℝ)
    (hpar : ∀ x y, |(h (x + y) + h (-(x + y))) + (h (x - y) + h (-(x - y))) -
      2 * (h x + h (-x)) - 2 * (h y + h (-y))| ≤ C)
    (htwo : ∀ x, |h (2 • x) - 3 * h x - h (-x)| ≤ C) :
    ∃ q : G → ℝ, (∀ x, Tendsto (fun n : ℕ => h ((2 ^ n : ℕ) • x) / 4 ^ n) atTop (𝓝 (q x))) ∧
      (∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) ∧
      ∃ C' : ℝ, ∀ x, |2 * q x - h x - h (-x)| ≤ C' := by
  sorry

end Masser
