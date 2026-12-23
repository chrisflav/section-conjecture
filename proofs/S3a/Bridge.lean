import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.SpaceBaseChange
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# From HilbertConstruction's projective presentations to `IsProjective`

openai/math has two notions of projective embedding: `ProjectivePresentation` in
`AbelianModuli.HilbertConstruction` (a closed immersion into `projectiveSpaceOver S n`) and
`IsProjective` in `Transcendence.Geo.Proj` (a closed immersion into `S ⨯ PSpace ι`). Over
an affine base the first implies the second.
-/

open CategoryTheory Limits AlgebraicGeometry
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective

namespace Masser

theorem isIso_prod_lift_of_isTerminal {C : Type*} [Category C] {T X : C} (hT : IsTerminal T)
    [HasBinaryProduct T X] (f : X ⟶ T) : IsIso (prod.lift f (𝟙 X)) :=
  ⟨⟨prod.snd, by simp, by
    apply prod.hom_ext
    · exact hT.hom_ext _ _
    · simp⟩⟩

theorem isClosedImmersion_prod_lift_of_isTerminal {T X : Scheme.{0}} (hT : IsTerminal T)
    (f : X ⟶ T) : IsClosedImmersion (prod.lift f (𝟙 X)) := by
  have := isIso_prod_lift_of_isTerminal hT f
  infer_instance

theorem isProjective_affineProjectiveSpace_int (n : ℕ) :
    IsProjective (ProjectivePresentations.affineProjectiveSpace ℤ n).hom where
  embedding := by
    exact ⟨Fin (n + 1), inferInstance, 𝟙 _,
      isClosedImmersion_prod_lift_of_isTerminal specZIsTerminal _⟩

theorem isProjective_affineProjectiveSpace (k : Type) [CommRing k] (n : ℕ) :
    IsProjective (ProjectivePresentations.affineProjectiveSpace k n).hom := by
  have := isProjective_affineProjectiveSpace_int n
  let e := SpaceBaseChange.affineProjectiveSpaceBaseChangeIso (R := ℤ) (A := k) n
  have : IsIso e.hom.left := (inferInstance : IsIso ((Over.forget _).map e.hom))
  rw [← Over.w e.hom]
  have : IsProjective ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℤ k)))).obj
      (ProjectivePresentations.affineProjectiveSpace ℤ n)).hom := by
    change IsProjective (pullback.snd _ _)
    infer_instance
  exact IsProjective.comp_isClosedImmersion _ _

/-- A projective presentation over an affine base gives `IsProjective`. -/
theorem isProjective_of_projectivePresentation {X : Scheme.{0}} {R : CommRingCat.{0}}
    (f : X ⟶ Spec R) (P : ProjectivePresentations.ProjectivePresentation (Over.mk f)) :
    IsProjective f := by
  let e := SpaceBaseChange.projectiveSpaceOverSpecIso R P.dimension
  have hw := Over.w (P.embedding ≫ e.hom)
  simp only [Over.mk_hom] at hw
  rw [← hw]
  have := isProjective_affineProjectiveSpace R P.dimension
  have : IsClosedImmersion (P.embedding ≫ e.hom).left := by
    rw [Over.comp_left]
    have := P.closedImmersion
    have : IsIso e.hom.left := (inferInstance : IsIso ((Over.forget _).map e.hom))
    exact IsClosedImmersion.comp _ _
  exact IsProjective.comp_isClosedImmersion _ _

end Masser
