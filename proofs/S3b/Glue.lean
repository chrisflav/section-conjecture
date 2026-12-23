import proofs.S3b.HeightBounds
import proofs.S3b.Chart
import proofs.S3a.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple

/-!
# S3b, glue: Weil heights on an abelian variety
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence SectionConjecture

namespace Masser

open Scheme LineBundle PSpace

section Immersion

variable {X S : Scheme.{0}}

/-- An immersion into projective space over `S`, through a proper map, is closed. -/
theorem isClosedImmersion_of_isImmersion {ι : Type} (f : X ⟶ S) [IsProper f]
    (g : X ⟶ PSpace ι) [Finite ι] [IsImmersion (prod.lift f g)] :
    IsClosedImmersion (prod.lift f g) := by
  have : IsProper (prod.lift f g) :=
    (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
  exact ⟨⟨(prod.lift f g).isEmbedding, (prod.lift f g).isClosedMap.isClosed_range⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The Segre product with an immersion is an immersion. -/
theorem isImmersion_prod_lift_segre {ι κ : Type} [Finite ι] [Finite κ] (f : X ⟶ S)
    (a : X ⟶ PSpace ι) (b : X ⟶ PSpace κ) [IsImmersion (prod.lift f b)] :
    IsImmersion (prod.lift f (prod.lift a b ≫ PSpace.segre ι κ)) := by
  have : IsImmersion (prod.lift f (prod.lift a b)) := by
    have : IsImmersion (prod.lift f (prod.lift a b) ≫ prod.map (𝟙 S) prod.snd) := by
      simpa [prod.lift_snd]
    exact .of_comp _ (prod.map (𝟙 S) prod.snd)
  have : IsImmersion (prod.map (𝟙 S) (PSpace.segre ι κ)) :=
    MorphismProperty.prod_map_mem (@IsImmersion : MorphismProperty Scheme)
      (by infer_instance) (by infer_instance)
  simpa using IsImmersion.comp (prod.lift f (prod.lift a b)) (prod.map (𝟙 S) (PSpace.segre ι κ))

theorem Generates.hom_mul {σ τ : Type} {L M : X.Line} {s : σ → X.Raw} {t : τ → X.Raw}
    (hs : L.Generates s) (ht : M.Generates t) :
    (hs.mul ht).hom = prod.lift hs.hom ht.hom ≫ PSpace.segre σ τ :=
  ((hs.mul ht).hom_eq_iff _).mpr (hs.hasCoords.segre ht.hasCoords)

end Immersion

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]}

local notation "F̄" => algebraicClosure F ℂ_[p]

variable (A : AbVar F)

theorem eval_schemePt_map (y : A.Point F̄) (r : A.sch.left.Raw) :
    (AV.schemePt (A.map F̄.val y)).eval r = F̄.val ((AV.schemePt y).eval r) := by
  have : IsLocalHom (F̄.val.toRingHom) :=
    ⟨fun a ha => isUnit_iff_ne_zero.mpr fun h => by simp [h] at ha⟩
  exact (AV.schemePt y).eval_map F̄.val.toRingHom r

theorem weilHeight_map {σ : Type} (s : σ → A.sch.left.Raw) (y : A.Point F̄) :
    AV.weilHeight s (A.map F̄.val y) =
      Arith.projectiveHeight fun i => (AV.schemePt y).eval (s i) := by
  simp only [AV.weilHeight, eval_schemePt_map]
  exact Arith.projectiveHeight_map _ _

theorem toRingHom_pt_schemePt (y : A.Point F̄) :
    (A.sch.hom.pt (AV.schemePt y)).toRingHom = algebraMap F F̄ := by
  have : A.sch.hom.pt (AV.schemePt y) = Sp.pt (algebraMap F F̄) :=
    Scheme.pt.ext (Over.w (Additive.toMul y))
  rw [this, Sp.toRingHom_pt]

theorem eval_ne_zero {σ : Type} {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}
    (hs : L.Generates s) (y : A.Point F̄) :
    (fun i => (AV.schemePt y).eval (s i)) ≠ 0 := by
  obtain ⟨i, hi⟩ := hs.exists_isUnit (AV.schemePt y).support
  refine Function.ne_iff.mpr ⟨i, ?_⟩
  rw [Scheme.pt.eval_def]
  exact (hi.map (AV.schemePt y).evalOs).ne_zero

variable [FiniteDimensional ℚ F]

instance : Algebra.IsAlgebraic ℚ F̄ := Algebra.IsAlgebraic.trans ℚ F F̄

theorem weilHeight_mul {σ τ : Type} [Finite σ] [Finite τ]
    {L M : A.sch.left.Line} {s : σ → A.sch.left.Raw} {t : τ → A.sch.left.Raw}
    (hs : L.Generates s) (ht : M.Generates t) (y : A.Point F̄) :
    AV.weilHeight (fun i : σ × τ => s i.1 * t i.2) (A.map F̄.val y) =
      AV.weilHeight s (A.map F̄.val y) + AV.weilHeight t (A.map F̄.val y) := by
  rw [weilHeight_map, weilHeight_map, weilHeight_map]
  have key := projectiveHeight_mul_tuple (K := F̄) (eval_ne_zero A hs y) (eval_ne_zero A ht y)
  rw [← key]
  congr 1
  funext a
  exact map_mul _ _ _

/-- The core inequality: against a family giving a closed embedding, the Weil height of
any family generating an isomorphic bundle is bounded above up to `O(1)`. -/
theorem exists_weilHeight_le_of_isClosedImmersion {σ τ : Type} [Finite σ] [Finite τ]
    {L M : A.sch.left.Line} {w : σ → A.sch.left.Raw} {t : τ → A.sch.left.Raw}
    (hw : L.Generates w) (ht : M.Generates t) (e : M.Isomorphic L)
    [IsClosedImmersion (prod.lift A.sch.hom hw.hom)] :
    ∃ C : ℝ, ∀ y : A.Point F̄,
      AV.weilHeight t (A.map F̄.val y) ≤ AV.weilHeight w (A.map F̄.val y) + C := by
  have : CompactSpace A.sch.left :=
    (quasiCompact_iff_compactSpace A.sch.hom).mp inferInstance
  have : QuasiSeparatedSpace A.sch.left := quasiSeparatedSpace_of_quasiSeparated A.sch.hom
  obtain ⟨u, rfl⟩ := isomorphic_iff.mp e
  obtain ⟨N, G, hG, hrel⟩ := exists_rel_uniform hw A.sch.hom (t := fun j => u.val * t j)
    fun j => reg_principalLine_mul.mpr (ht.reg j)
  obtain ⟨C, hC⟩ := exists_projectiveHeight_le_of_rel (K := F̄) (N := N)
    (G := fun k => (G k).map (algebraMap F F̄)) fun k => (hG k).map _
  refine ⟨C, fun y => ?_⟩
  rw [weilHeight_map, weilHeight_map]
  set x := AV.schemePt y
  have hu : x.eval u.val ≠ 0 := ((u.isUnit.map x.eval)).ne_zero
  have hT : (fun j => x.eval (u.val * t j)) ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (eval_ne_zero A ht y)
    exact Function.ne_iff.mpr ⟨j, by simpa [map_mul] using mul_ne_zero hu hj⟩
  have key := hC (fun i => x.eval (w i)) (fun j => x.eval (u.val * t j)) (eval_ne_zero A hw y)
    hT fun i j => by
      rw [← map_pow, ← map_mul, hrel i j, Scheme.pt.eval_polyRaw, toRingHom_pt_schemePt,
        MvPolynomial.eval_map]
      rfl
  simp only [map_mul] at key
  rwa [Arith.projectiveHeight_mul (Set.finite_range _) hu] at key

/-- Two generating families of isomorphic line bundles give Weil heights differing by a
bounded amount. -/
theorem exists_abs_weilHeight_sub_le {σ τ : Type} [Finite σ] [Finite τ]
    {L M : A.sch.left.Line} {s : σ → A.sch.left.Raw} {t : τ → A.sch.left.Raw}
    (hs : L.Generates s) (ht : M.Generates t) (e : L.Isomorphic M) :
    ∃ C : ℝ, ∀ y : A.Point F̄,
      |AV.weilHeight s (A.map F̄.val y) - AV.weilHeight t (A.map F̄.val y)| ≤ C := by
  have := AbVar.isProjective A
  obtain ⟨P, hP⟩ := IsProjective.exists_isVeryAmple A.sch.hom
  obtain ⟨ι, _, g, hg, -⟩ := hP.exists_closed
  have hu := generates_pull_X g
  have key : ∀ {σ τ : Type} [Finite σ] [Finite τ] {L M : A.sch.left.Line}
      {s : σ → A.sch.left.Raw} {t : τ → A.sch.left.Raw} (hs : L.Generates s)
      (ht : M.Generates t), M.Isomorphic L → ∃ C : ℝ, ∀ y : A.Point F̄,
        AV.weilHeight t (A.map F̄.val y) ≤ AV.weilHeight s (A.map F̄.val y) + C := by
    intro σ τ _ _ L M s t hs ht e
    have : IsClosedImmersion (prod.lift A.sch.hom (hs.mul hu).hom) := by
      rw [Generates.hom_mul hs hu, generates_pull_X_hom]
      have := isImmersion_prod_lift_segre A.sch.hom hs.hom g
      exact isClosedImmersion_of_isImmersion _ _
    obtain ⟨C, hC⟩ := exists_weilHeight_le_of_isClosedImmersion A (hs.mul hu) (ht.mul hu)
      (e.mul (.refl _))
    refine ⟨C, fun y => ?_⟩
    have := hC y
    rw [weilHeight_mul A hs hu y, weilHeight_mul A ht hu y] at this
    linarith
  obtain ⟨C₁, h₁⟩ := key hs ht e.symm
  obtain ⟨C₂, h₂⟩ := key ht hs e
  refine ⟨max C₁ C₂, fun y => abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · linarith [h₂ y, le_max_right C₁ C₂]
  · linarith [h₁ y, le_max_left C₁ C₂]

end Masser
