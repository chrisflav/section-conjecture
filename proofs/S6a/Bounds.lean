import proofs.S6a.Monomial
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Placeholder (development only): the bounds for homogeneous prime ideals. -/

open MvPolynomial

namespace Masser.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

theorem prime_bounds {σ k : Type*} [Fintype σ] [Field k] [IsAlgClosed k] [CharZero k]
    (P : Ideal (MvPolynomial σ k)) (hP : P.IsPrime)
    (hhom : P.IsHomogeneous (homogeneousSubmodule σ k)) (hX : ∃ i, X i ∉ P) :
    ∃ r e : ℕ, 0 < e ∧ (∀ ν, (ν + r).choose r ≤ hf P ν) ∧
      (∀ ν, hf P ν ≤ e * (ν + r).choose r) ∧ (∀ ν, e * (ν + r - e).choose r ≤ hf P ν) := by
  sorry

end Masser.Hilbert
