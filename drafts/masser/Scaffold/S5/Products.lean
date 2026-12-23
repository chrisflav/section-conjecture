import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Complex.Basic

/-!
# S5a. Cartesian products (Masser 1984, Lemma 5)

If a nonzero polynomial of total degree `≤ D` in `t` blocks of `n` variables vanishes on
`Sᵗ`, then a nonzero polynomial of total degree `≤ D` in `n` variables vanishes on `S`.
Induction on `t`: expand in the last block; some coefficient polynomial is nonzero on
`S^(t-1)` at a point, specialize. Self-contained commutative algebra, about 0.3–0.6k lines.
-/

namespace Masser

open MvPolynomial

theorem exists_poly_of_cartesian {n t D : ℕ} (S : Set (Fin n → ℂ))
    (P : MvPolynomial (Fin t × Fin n) ℂ) (hP0 : P ≠ 0) (hdeg : P.totalDegree ≤ D)
    (hvan : ∀ x : Fin t → Fin n → ℂ, (∀ i, x i ∈ S) → eval (fun ij => x ij.1 ij.2) P = 0) :
    ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧ ∀ y ∈ S, eval y Q = 0 := by
  sorry

end Masser
