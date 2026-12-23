import assembled.S3.Cube
import assembled.S3.TateLimit

/-!
# S3e. The Néron–Tate limit on `SAV.AbVar`

The three final targets of `SectionConjecture/Standard/NeronTateLimit.lean`, with the
same statements. Proof: `Masser.tate_limit` (S3d) applied to `h = AV.weilHeight s ∘ A.map`
on the group `A(F̄)`, with the inputs `exists_abs_sym_parallelogram_le` and
`exists_abs_two_nsmul_le` from S3c; `limUnder` agrees with the limit.
-/

open CategoryTheory AlgebraicGeometry SAV OAI.NumberTheory.Transcendence Filter SectionConjecture

namespace Masser

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]} [FiniteDimensional ℚ F]
variable (A : AbVar F) {σ : Type} [Finite σ] {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}

local notation "F̄" => algebraicClosure F ℂ_[p]

/-- Tate's limit for `h = AV.weilHeight s` on `A(F̄)`, with the quadratic part `q`. -/
theorem exists_neronTate_eq (hs : L.Generates s) :
    ∃ q : A.Point F̄ → ℝ, (∀ x, AV.neronTate s (A.map F̄.val x) = q x) ∧
      (∀ x, Tendsto (fun n : ℕ => AV.weilHeight s ((2 ^ n : ℕ) • A.map F̄.val x) / 4 ^ n)
        atTop (nhds (q x))) ∧
      (∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) ∧
      ∃ C' : ℝ, ∀ x, |2 * q x - AV.weilHeight s (A.map F̄.val x) -
        AV.weilHeight s (-A.map F̄.val x)| ≤ C' := by
  obtain ⟨C₁, h₁⟩ := exists_abs_sym_parallelogram_le A hs
  obtain ⟨C₂, h₂⟩ := exists_abs_two_nsmul_le A hs
  obtain ⟨q, hq, hpar, C', hC'⟩ := tate_limit (fun x => AV.weilHeight s (A.map F̄.val x))
    (max C₁ C₂)
    (fun x y => by
      have := h₁ x y
      dsimp only at this
      simp only [map_add, map_sub, map_neg]
      exact this.trans (le_max_left _ _))
    (fun x => by
      have := h₂ x
      simp only [map_nsmul, map_neg]
      exact this.trans (le_max_right _ _))
  have hq' (x : A.Point F̄) : Tendsto
      (fun n : ℕ => AV.weilHeight s ((2 ^ n : ℕ) • A.map F̄.val x) / 4 ^ n) atTop
      (nhds (q x)) := by
    simpa only [map_nsmul] using hq x
  refine ⟨q, fun x => (hq' x).limUnder_eq, hq', hpar, C', fun x => ?_⟩
  simpa only [map_neg] using hC' x

theorem tendsto_neronTate (hs : L.Generates s) (y : A.Point F̄) :
    Tendsto (fun n : ℕ => AV.weilHeight s ((2 ^ n : ℕ) • A.map F̄.val y) / 4 ^ n) atTop
      (nhds (AV.neronTate s (A.map F̄.val y))) := by
  obtain ⟨q, hq, ht, -⟩ := exists_neronTate_eq A hs
  rw [hq]
  exact ht y

theorem neronTate_parallelogram (hs : L.Generates s) (y z : A.Point F̄) :
    AV.neronTate s (A.map F̄.val y + A.map F̄.val z) +
        AV.neronTate s (A.map F̄.val y - A.map F̄.val z) =
      2 * AV.neronTate s (A.map F̄.val y) + 2 * AV.neronTate s (A.map F̄.val z) := by
  obtain ⟨q, hq, -, hpar, -⟩ := exists_neronTate_eq A hs
  rw [← map_add, ← map_sub, hq, hq, hq, hq]
  exact hpar y z

theorem exists_abs_two_mul_neronTate_sub_le (hs : L.Generates s) :
    ∃ C : ℝ, ∀ y : A.Point F̄,
      |2 * AV.neronTate s (A.map F̄.val y) - AV.weilHeight s (A.map F̄.val y) -
        AV.weilHeight s (-A.map F̄.val y)| ≤ C := by
  obtain ⟨q, hq, -, -, C', hC'⟩ := exists_neronTate_eq A hs
  exact ⟨C', fun y => by rw [hq]; exact hC' y⟩

end Masser

#print axioms Masser.tendsto_neronTate
#print axioms Masser.neronTate_parallelogram
#print axioms Masser.exists_abs_two_mul_neronTate_sub_le
