import masser.Scaffold.S3.Cube
import masser.Scaffold.S3.TateLimit

/-!
# S3e. The Néron–Tate limit on `SAV.AbVar`

The three final targets of `SectionConjecture/Standard/NeronTateLimit.lean`, with the
same statements. Proof: `Masser.tate_limit` applied to `h = AV.weilHeight s` on the
group `A(F̄)`, with inputs from S3c; `limUnder` agrees with the limit.
-/

open CategoryTheory AlgebraicGeometry SAV OAI.NumberTheory.Transcendence Filter SectionConjecture

namespace Masser

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]} [FiniteDimensional ℚ F]
variable (A : AbVar F) {σ : Type} [Finite σ] {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}

local notation "F̄" => algebraicClosure F ℂ_[p]

theorem tendsto_neronTate (hs : L.Generates s) (y : A.Point F̄) :
    Tendsto (fun n : ℕ => AV.weilHeight s ((2 ^ n : ℕ) • A.map F̄.val y) / 4 ^ n) atTop
      (nhds (AV.neronTate s (A.map F̄.val y))) := by
  sorry

theorem neronTate_parallelogram (hs : L.Generates s) (y z : A.Point F̄) :
    AV.neronTate s (A.map F̄.val y + A.map F̄.val z) +
        AV.neronTate s (A.map F̄.val y - A.map F̄.val z) =
      2 * AV.neronTate s (A.map F̄.val y) + 2 * AV.neronTate s (A.map F̄.val z) := by
  sorry

theorem exists_abs_two_mul_neronTate_sub_le (hs : L.Generates s) :
    ∃ C : ℝ, ∀ y : A.Point F̄,
      |2 * AV.neronTate s (A.map F̄.val y) - AV.weilHeight s (A.map F̄.val y) -
        AV.weilHeight s (-A.map F̄.val y)| ≤ C := by
  sorry

end Masser
