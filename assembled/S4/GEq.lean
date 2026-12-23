import assembled.S4.GEq.Upper
import assembled.S4.GEq.Lower
import assembled.S4.GEq.Analytic

/-!
# S4. The dimension of a uniformized abelian variety

For a theta uniformization `U` of `E`, `U.g = dim E`: `dim E ≤ g` by the Schwarz lemma
(`dim_le_g`) and `g ≤ dim E` since the periods are discrete (`g_le_dim`). The statement of
the scaffold's `Uniformization.g_eq` is proved here, after its halves (it is removed from
`assembled.S4.Uniformization`, which the proofs import).
-/

namespace Masser

variable {σ : Type} [Fintype σ]

theorem Uniformization.g_le_dim {E : ProjGroup σ} (U : Uniformization E) :
    U.g ≤ PS.dim (Set.range E.ι) :=
  U.g_le_dim_of_contDiff U.contDiff_theta

/-- The dimension of a uniformization is the dimension of `E`. -/
theorem Uniformization.g_eq {E : ProjGroup σ} (U : Uniformization E) :
    U.g = PS.dim (Set.range E.ι) :=
  le_antisymm U.g_le_dim U.dim_le_g

end Masser
