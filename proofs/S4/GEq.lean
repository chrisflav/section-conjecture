import proofs.S4.Upper
import proofs.S4.Lower
import proofs.S4.Analytic

/-!
# S4. The dimension of a uniformized abelian variety

For a theta uniformization `U` of `E`, `U.g = dim E`: `dim E ≤ g` by the Schwarz lemma
(`dim_le_g`) and `g ≤ dim E` since the periods are discrete (`g_le_dim`). The statement of
the scaffold's `Uniformization.g_eq` is `Proofs.Uniformization.g_eq`.
-/

namespace Masser

variable {σ : Type} [Fintype σ]

theorem Uniformization.g_le_dim {E : ProjGroup σ} (U : Uniformization E) :
    U.g ≤ PS.dim (Set.range E.ι) :=
  U.g_le_dim_of_contDiff U.contDiff_theta

/-- The scaffold's `Uniformization.g_eq` (renamed here, since the scaffold module declaring
that name is imported). -/
theorem Proofs.Uniformization.g_eq {E : ProjGroup σ} (U : Uniformization E) :
    U.g = PS.dim (Set.range E.ι) :=
  le_antisymm U.g_le_dim U.dim_le_g

end Masser
