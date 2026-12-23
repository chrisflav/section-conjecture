import masser.Scaffold.S3.WeilMachine

/-!
# S3c. Theorem of the cube and its height consequences

* `pullback_two`: `[2]^* L ≅ L^3 ⊗ [-1]^* L` for every line bundle `L` on an abelian
  variety (Mumford, *Abelian Varieties*, §6 Cor. 3, p. 59; Milne, *Abelian Varieties*,
  Cor. 5.4). Consequence of the theorem of the cube (Mumford §6 Thm, p. 55; proof via
  the seesaw principle and the rigidity lemma, Mumford §5).
* `exists_abs_sym_parallelogram_le`: for `h̃ = h + h ∘ [-1]` (the Weil height of the
  symmetric bundle `L ⊗ [-1]^* L`), `h̃(y+z) + h̃(y-z) = 2 h̃(y) + 2 h̃(z) + O(1)`.
  From `m^* M ⊗ d^* M ≅ p₁^* M^2 ⊗ p₂^* M^2` on `A × A` for symmetric `M`
  (Mumford §6 Cor. 2, p. 58) and S3b on `A × A`.
* `exists_abs_two_nsmul_le`: `h(2y) = 3 h(y) + h(-y) + O(1)`, from `pullback_two` and S3b.
These are the only inputs of the Néron–Tate limit (S3d).
Estimated 10–25k lines (cube theorem: cohomology and base change, seesaw).
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence SectionConjecture
open scoped MonObj

namespace Masser

theorem pullback_two {k : Type} [Field k] (A : AbVar k) (L : A.sch.left.Line) :
    (Scheme.Hom.lineMap (𝟙 A.sch * 𝟙 A.sch).left L).Isomorphic
      (L ^ 3 * Scheme.Hom.lineMap (GrpObj.inv : A.sch ⟶ A.sch).left L) := by
  sorry

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]} [FiniteDimensional ℚ F]
  (A : AbVar F) {σ : Type} [Finite σ] {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}

local notation "F̄" => algebraicClosure F ℂ_[p]

theorem exists_abs_sym_parallelogram_le (hs : L.Generates s) :
    ∃ C : ℝ, ∀ y z : A.Point F̄,
      let h := fun x : A.Point ℂ_[p] => AV.weilHeight s x + AV.weilHeight s (-x)
      |h (A.map F̄.val y + A.map F̄.val z) + h (A.map F̄.val y - A.map F̄.val z) -
        2 * h (A.map F̄.val y) - 2 * h (A.map F̄.val z)| ≤ C := by
  sorry

theorem exists_abs_two_nsmul_le (hs : L.Generates s) :
    ∃ C : ℝ, ∀ y : A.Point F̄,
      |AV.weilHeight s (2 • A.map F̄.val y) - 3 * AV.weilHeight s (A.map F̄.val y) -
        AV.weilHeight s (-A.map F̄.val y)| ≤ C := by
  sorry

end Masser
