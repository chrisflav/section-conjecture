import nt.NeronTate
import Mathlib.NumberTheory.Padics.Complex

/-!
# S3b. The Weil height machine for `AV.weilHeight`

* `exists_projectiveHeight_le`: final target `SectionConjecture.Standard.
  exists_projectiveHeight_le` (same statement). Hindry–Silverman, *Diophantine
  Geometry*, Thm B.2.5(a): on each principal open `D(r)` of a cover by finitely many,
  the ratios `t j / t i` are polynomials in the generators divided by powers of `t i`;
  use Mathlib's `Height.logHeight_eval_le` (`Mathlib/NumberTheory/Height/MvPolynomial`).
* `exists_abs_weilHeight_sub_le`: two generating families of isomorphic line bundles
  give heights differing by `O(1)` on algebraic points (Hindry–Silverman Thm B.3.2(b),
  via the Nullstellensatz on the proper variety `A`).
* `weilHeight_mul`: for generating families `s` of `L` and `t` of `M`, the products
  `sᵢ tⱼ` generate `L ⊗ M` and the height is additive exactly (Segre;
  `Arith.projectiveHeight` of a tensor product). Without the generation hypotheses it is
  false (all `sᵢ` may vanish at `y`).
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence SectionConjecture

namespace Masser

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]}

theorem exists_projectiveHeight_le [FiniteDimensional ℚ F] {R : Type} [CommRing R]
    [Algebra F R] {σ : Type} [Finite σ] {L : (spec F R).left.Line}
    {t : σ → (spec F R).left.Raw} (ht : L.Generates t) (r : Finset R)
    (hr : Algebra.adjoin F (r : Set R) = ⊤) :
    ∃ B : ℝ, ∀ g : R →ₐ[F] ℂ_[p], (∀ x, IsAlgebraic ℚ (g x)) →
      Arith.projectiveHeight
          (fun i => (⟨(specMap g).left⟩ : (spec F R).left.pt ℂ_[p]).eval (t i)) ≤
        B * (1 + Arith.affineHeight fun x : r => g x) := by
  sorry

local notation "F̄" => algebraicClosure F ℂ_[p]

variable [FiniteDimensional ℚ F] (A : AbVar F)

theorem exists_abs_weilHeight_sub_le {σ τ : Type} [Finite σ] [Finite τ]
    {L M : A.sch.left.Line} {s : σ → A.sch.left.Raw} {t : τ → A.sch.left.Raw}
    (hs : L.Generates s) (ht : M.Generates t) (e : L.Isomorphic M) :
    ∃ C : ℝ, ∀ y : A.Point F̄,
      |AV.weilHeight s (A.map F̄.val y) - AV.weilHeight t (A.map F̄.val y)| ≤ C := by
  sorry

theorem weilHeight_mul {σ τ : Type} [Finite σ] [Finite τ]
    {L M : A.sch.left.Line} {s : σ → A.sch.left.Raw} {t : τ → A.sch.left.Raw}
    (hs : L.Generates s) (ht : M.Generates t) (y : A.Point F̄) :
    AV.weilHeight (fun i : σ × τ => s i.1 * t i.2) (A.map F̄.val y) =
      AV.weilHeight s (A.map F̄.val y) + AV.weilHeight t (A.map F̄.val y) := by
  sorry

end Masser