import masser.Scaffold.S9.Bridge

/-!
# S9b. The six final targets

Exactly the statements of the sorried standard results in `SectionConjecture/Standard/`
(task a: `Projective.lean`, `WeilHeight.lean`, `NeronTateLimit.lean`, `Masser.lean`),
proved from the stage deliverables. In the repository these proofs replace the
`sorry`s in place.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence Filter
open SectionConjecture

namespace Masser.Final

theorem AbVar.isProjective {k : Type} [Field k] (A : AbVar k) : IsProjective A.sch.hom :=
  Masser.AbVar.isProjective A

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]}

theorem exists_projectiveHeight_le [FiniteDimensional ℚ F] {R : Type} [CommRing R]
    [Algebra F R] {σ : Type} [Finite σ] {L : (spec F R).left.Line}
    {t : σ → (spec F R).left.Raw} (ht : L.Generates t) (r : Finset R)
    (hr : Algebra.adjoin F (r : Set R) = ⊤) :
    ∃ B : ℝ, ∀ g : R →ₐ[F] ℂ_[p], (∀ x, IsAlgebraic ℚ (g x)) →
      Arith.projectiveHeight
          (fun i => (⟨(specMap g).left⟩ : (spec F R).left.pt ℂ_[p]).eval (t i)) ≤
        B * (1 + Arith.affineHeight fun x : r => g x) :=
  Masser.exists_projectiveHeight_le ht r hr

theorem masser [FiniteDimensional ℚ F] (A : AbVar F) {σ : Type} [Finite σ]
    {L : A.sch.left.Line} {s : σ → A.sch.left.Raw} (hs : L.Generates s)
    (hi : IsClosedImmersion (prod.lift A.sch.hom hs.hom)) :
    ∃ c : ℝ, 0 < c ∧ ∃ κ : ℕ, ∀ (K : IntermediateField F ℂ_[p]) [FiniteDimensional F K]
      (y : A.Point K), ¬IsOfFinAddOrder y →
        c / (Module.finrank F K : ℝ) ^ κ ≤ AV.neronTate s (A.map K.val y) :=
  Masser.masser A hs hi

variable [FiniteDimensional ℚ F] (A : AbVar F) {σ : Type} [Finite σ] {L : A.sch.left.Line}
  {s : σ → A.sch.left.Raw}

local notation "F̄" => algebraicClosure F ℂ_[p]

theorem tendsto_neronTate (hs : L.Generates s) (y : A.Point F̄) :
    Tendsto (fun n : ℕ => AV.weilHeight s ((2 ^ n : ℕ) • A.map F̄.val y) / 4 ^ n) atTop
      (nhds (AV.neronTate s (A.map F̄.val y))) :=
  Masser.tendsto_neronTate A hs y

theorem neronTate_parallelogram (hs : L.Generates s) (y z : A.Point F̄) :
    AV.neronTate s (A.map F̄.val y + A.map F̄.val z) +
        AV.neronTate s (A.map F̄.val y - A.map F̄.val z) =
      2 * AV.neronTate s (A.map F̄.val y) + 2 * AV.neronTate s (A.map F̄.val z) :=
  Masser.neronTate_parallelogram A hs y z

theorem exists_abs_two_mul_neronTate_sub_le (hs : L.Generates s) :
    ∃ C : ℝ, ∀ y : A.Point F̄,
      |2 * AV.neronTate s (A.map F̄.val y) - AV.weilHeight s (A.map F̄.val y) -
        AV.weilHeight s (-A.map F̄.val y)| ≤ C :=
  Masser.exists_abs_two_mul_neronTate_sub_le A hs

end Masser.Final
