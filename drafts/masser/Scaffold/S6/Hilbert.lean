import masser.Scaffold.S0.Embedded
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic

/-!
# S6a. Hilbert functions, dimension and degree of subsets of `ℙ^σ(ℂ)`

For `S ⊆ ℙ^σ(ℂ)`, `hilbertFn S ν` is the dimension of the space of homogeneous
polynomials of degree `ν` modulo those vanishing on `S`, i.e. the Hilbert function of the
homogeneous vanishing ideal `I(S)`. Dimension and degree are read off its growth
(Hilbert polynomial `deg S · ν^dim / dim! + …`).

References: Hartshorne, *Algebraic Geometry*, I.7 (Thm 7.5, Hilbert polynomial);
Masser–Wüstholz, *Fields of large transcendence degree…*, Invent. Math. 72 (1983),
Ch. 2; Chardin, *Une majoration de la fonction de Hilbert…*, Bull. SMF 117 (1989)
(upper bound `H(S; ν) ≤ deg S · C(ν + dim, dim)`); Waldschmidt, *Diophantine
approximation on linear algebraic groups* (2000), §5.1 and Ch. 8.
Estimated 4–8k lines (graded modules over `MvPolynomial`, Hilbert polynomial,
Noether normalization in the graded setting).
-/

open MvPolynomial Filter

namespace Masser.PS

noncomputable section

variable {σ : Type} [Fintype σ]

/-- Evaluation at the representative, on homogeneous polynomials of degree `ν`. -/
def evalLin (x : PS σ) (ν : ℕ) : homogeneousSubmodule σ ℂ ν →ₗ[ℂ] ℂ :=
  (MvPolynomial.aeval x.rep).toLinearMap.comp (homogeneousSubmodule σ ℂ ν).subtype

/-- Homogeneous polynomials of degree `ν` vanishing on `S`. -/
def vanishing (S : Set (PS σ)) (ν : ℕ) : Submodule ℂ (homogeneousSubmodule σ ℂ ν) :=
  ⨅ x ∈ S, LinearMap.ker (evalLin x ν)

/-- The Hilbert function of `S`. -/
def hilbertFn (S : Set (PS σ)) (ν : ℕ) : ℕ :=
  Module.finrank ℂ (homogeneousSubmodule σ ℂ ν ⧸ vanishing S ν)

/-- Projective dimension: the growth exponent of the Hilbert function. -/
def dim (S : Set (PS σ)) : ℕ :=
  sInf {d : ℕ | ∃ C : ℝ, ∀ ν : ℕ, (hilbertFn S ν : ℝ) ≤ C * ((ν : ℝ) + 1) ^ d}

/-- Degree: `dim! ×` the leading coefficient of the Hilbert polynomial. -/
def deg (S : Set (PS σ)) : ℝ :=
  limsup (fun ν : ℕ => ((dim S).factorial : ℝ) * hilbertFn S ν / (ν : ℝ) ^ dim S) atTop

/-- Hilbert: the Hilbert function is eventually a polynomial. -/
theorem exists_hilbertPoly (S : Set (PS σ)) :
    ∃ P : Polynomial ℚ, ∀ᶠ ν in atTop, (hilbertFn S ν : ℚ) = P.eval (ν : ℚ) := by
  sorry

/-- The degree of a nonempty set is a positive integer. -/
theorem exists_deg_eq (S : Set (PS σ)) (hS : S.Nonempty) :
    ∃ n : ℕ, 0 < n ∧ deg S = n := by
  sorry

theorem hilbertFn_closure (S : Set (PS σ)) : hilbertFn (closure S) = hilbertFn S := by
  sorry

/-- Chardin's bound (for irreducible closed `S`). -/
theorem hilbertFn_le (S : Set (PS σ)) (hS : IsClosed S) (hi : IsIrreducible S) (ν : ℕ) :
    (hilbertFn S ν : ℝ) ≤ deg S * (ν + dim S).choose (dim S) := by
  sorry

/-- Lower bound by Noether normalization (for irreducible closed `S`). -/
theorem choose_le_hilbertFn (S : Set (PS σ)) (hS : IsClosed S) (hi : IsIrreducible S)
    (ν : ℕ) : (ν + dim S).choose (dim S) ≤ hilbertFn S ν := by
  sorry

/-- A hypersurface not containing an irreducible closed set cuts its dimension. -/
theorem dim_inter_lt (S : Set (PS σ)) (hS : IsClosed S) (hi : IsIrreducible S)
    (p : MvPolynomial σ ℂ) (n : ℕ) (hp : p.IsHomogeneous n) (hne : ¬S ⊆ zeroLocus {p})
    (hdim : 0 < dim S) : dim (S ∩ zeroLocus {p}) < dim S := by
  sorry

end

end Masser.PS
