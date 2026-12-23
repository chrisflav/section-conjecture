import proofs.S8b.Restrict
import masser.Scaffold.S4.Uniformization

namespace Masser

variable {σ : Type} [Fintype σ]

theorem poincare (E : ProjGroup σ) (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar) :
    ∃ (k : ℕ) (B : Fin k → AddSubgroup E.G) (hc : ∀ i, IsClosed (E.ι '' B i))
      (hi : ∀ i, IsIrreducible (E.ι '' B i)) (d n : ℕ) (f : ∀ i, E.G →+ B i),
      0 < n ∧ (∀ x, ∑ i, (f i x : E.G) = n • x) ∧
      ∀ i, (E.restrict (B i) (hc i) (hi i)).IsSimple ∧
        (E.restrict (B i) (hc i) (hi i)).IsDefinedOverQbar ∧
        (Nonempty (Uniformization E) → Nonempty (Uniformization (E.restrict (B i) (hc i) (hi i)))) ∧
        E.IsAlgHom (E.restrict (B i) (hc i) (hi i)) d (f i) := by
  sorry

end Masser
