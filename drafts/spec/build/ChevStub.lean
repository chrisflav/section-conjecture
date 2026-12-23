import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace SectionConjecture

theorem ValuationSubring.exists_extend {K Ω : Type*} [Field K] [Field Ω] [IsAlgClosed Ω]
    (R : Subring K) (φ : R →+* Ω) :
    ∃ (W : ValuationSubring K) (h : R ≤ W.toSubring) (ψ : W →+* Ω),
      (∀ x : R, ψ ⟨x, h x.2⟩ = φ x) ∧ ∀ x : W, ψ x ≠ 0 → IsUnit x := by
  sorry

end SectionConjecture
