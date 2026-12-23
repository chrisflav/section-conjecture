import proofs.S9a.Assembly

/-!
# S9a, M7: heights, degrees and `exists_embedded`

The embedded group `E` has `G = A(ℂ)` (over `F̄ → ℂ`), `ι = PS.mk ∘ (s i)`. Heights of
`φ y` are those of the `F̄`-coordinates (`Arith.projectiveHeight_map` and invariance under
algebraic scalars); the ratios of the coordinates of a `K`-point lie in the image of `K`.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence
open SectionConjecture MvPolynomial

noncomputable section

namespace Masser

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]}

local notation "F̄" => algebraicClosure F ℂ_[p]

namespace Bridge

variable {A : AbVar F} {σ : Type} {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}

theorem eval_schemePt_map {R S : Type} [Field R] [Field S] [Algebra F R] [Algebra F S]
    (g : R →ₐ[F] S) (y : A.Point R) (r : A.sch.left.Raw) :
    (AV.schemePt (A.map g y)).eval r = g ((AV.schemePt y).eval r) := by
  have : IsLocalHom g.toRingHom :=
    ⟨fun a ha => isUnit_iff_ne_zero.mpr fun h => by simp [h] at ha⟩
  exact (AV.schemePt y).eval_map g.toRingHom r

theorem weilHeight_map (s : σ → A.sch.left.Raw) (y : A.Point F̄) :
    AV.weilHeight s (A.map F̄.val y) =
      Arith.projectiveHeight fun i => (AV.schemePt y).eval (s i) := by
  simp only [AV.weilHeight, eval_schemePt_map]
  exact Arith.projectiveHeight_map _ _

variable [FiniteDimensional ℚ F]

theorem height_embedPt_toC [Finite σ] (hs : L.Generates s) (y : A.Point F̄) :
    PS.height (embedPt hs (toC y)) = AV.weilHeight s (A.map F̄.val y) := by
  have h := isAlgPt_embedPt_toC hs y
  simp only [PS.height, h, ↓reduceDIte]
  rw [weilHeight_map]
  obtain ⟨hv, halg, hmk⟩ := h.choose_spec
  obtain ⟨a, ha⟩ := (ps_mk_eq_mk_iff _ _).mp (hmk.trans rfl :
    PS.mk h.choose hv = PS.mk _ (coords_ne_zero hs (pv (toC y))))
  rw [projectiveHeight_eq_of_smul a ha.symm halg fun i => by
    rw [eval_toC]; exact isAlgebraic_embed _, coords_toC]
  exact Arith.projectiveHeight_map _ _

theorem degree_embedPt_le (hs : L.Generates s) (P : CPt A) {K : Type} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (ψ : K →+* ℂ) (c : σ → K)
    (hc : (fun i => (pv P).eval (s i)) = fun i => ψ (c i)) :
    PS.degree (embedPt hs P) ≤ Module.finrank ℚ K := by
  obtain ⟨u, hu⟩ := ps_exists_rep_eq_smul (v := fun i => (pv P).eval (s i))
    (x := embedPt hs P) rfl
  rw [hc] at hu
  have hsub : PS.ratios (embedPt hs P) ⊆ ψ.toRatAlgHom.fieldRange := by
    rintro _ ⟨i, j, hj, rfl⟩
    rw [hu] at hj ⊢
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at hj ⊢
    rw [mul_div_mul_left _ _ u.ne_zero, ← map_div₀]
    exact ⟨c i / c j, rfl⟩
  have hle := IntermediateField.adjoin_le_iff.mpr hsub
  have e := AlgEquiv.ofInjectiveField ψ.toRatAlgHom
  have : FiniteDimensional ℚ ψ.toRatAlgHom.fieldRange := e.toLinearEquiv.finiteDimensional
  calc PS.degree _ ≤ Module.finrank ℚ ψ.toRatAlgHom.fieldRange :=
        IntermediateField.finrank_le_of_le_right hle
    _ = Module.finrank ℚ K := e.toLinearEquiv.finrank_eq.symm

theorem degree_embedPt_toC_le (hs : L.Generates s) (K : IntermediateField F ℂ_[p])
    [FiniteDimensional F K] (hK : K ≤ F̄) (y : A.Point K) :
    PS.degree (embedPt hs (toC (A.map (IntermediateField.inclusion hK) y))) ≤
      Module.finrank ℚ F * Module.finrank F K := by
  have : FiniteDimensional ℚ K := Module.Finite.trans F K
  have : Module.Free F K := Module.Free.of_divisionRing F K
  rw [Module.finrank_mul_finrank ℚ F K]
  refine degree_embedPt_le hs _ ((embed F).comp (IntermediateField.inclusion hK).toRingHom)
    (fun i => (AV.schemePt y).eval (s i)) ?_
  funext i
  rw [eval_toC, eval_schemePt_map]
  rfl

end Bridge

open Bridge

/-- **S9a.** The complex points of `A`, embedded by `s`, form an abelian `ProjGroup σ`
defined over `ℚ̄` with an algebraic model; `A(F̄)` gives exactly its algebraic points,
with the same heights and degrees at most `[K : ℚ]`. -/
theorem exists_embedded [FiniteDimensional ℚ F] (A : AbVar F) {σ : Type} [Finite σ]
    {L : A.sch.left.Line} {s : σ → A.sch.left.Raw} (hs : L.Generates s)
    (hi : IsClosedImmersion (prod.lift A.sch.hom hs.hom)) :
    ∃ (_ : Fintype σ) (E : ProjGroup σ) (φ : A.Point F̄ →+ E.G),
      Function.Injective φ ∧ E.IsAbelian ∧ E.IsDefinedOverQbar ∧ E.HasModel ∧
      (∀ P : E.G, PS.IsAlgPt (E.ι P) ↔ ∃ y, φ y = P) ∧
      (∀ y, PS.height (E.ι (φ y)) = AV.weilHeight s (A.map F̄.val y)) ∧
      ∀ (K : IntermediateField F ℂ_[p]) [FiniteDimensional F K] (hK : K ≤ F̄)
        (y : A.Point K),
        PS.degree (E.ι (φ (A.map (IntermediateField.inclusion hK) y))) ≤
          Module.finrank ℚ F * Module.finrank F K := by
  let : Fintype σ := Fintype.ofFinite σ
  have hadd := exists_addLaw hs hi
  obtain ⟨d, hneg⟩ := exists_negLaw hs hi
  let E : ProjGroup σ :=
    { G := CPt A
      ι := embedPt hs
      injective := embedPt_injective hs hi
      isLocallyClosed := (isClosed_range_embedPt hs hi).isLocallyClosed
      isIrreducible := isIrreducible_range_embedPt hs
      addLaw := by
        obtain ⟨J, hJ, a, b, G, -, h2, h3, h4⟩ := hadd
        exact ⟨J, hJ, a, b, G, fun _ _ _ => trivial, h2, h3, h4⟩
      negLaw := by
        obtain ⟨J, hJ, G, -, h2, h3, h4⟩ := hneg
        exact ⟨d, J, hJ, G, fun _ _ _ => trivial, h2, h3, h4⟩ }
  refine ⟨inferInstance, E, toC, toC_injective, isClosed_range_embedPt hs hi,
    ⟨?_, ?_, hadd, d, hneg⟩, ?_, fun P => ⟨exists_toC_of_isAlgPt hs hi, ?_⟩,
    height_embedPt_toC hs, fun K _ hK y => degree_embedPt_toC_le hs K hK y⟩
  · obtain ⟨T, hT, hTz⟩ := exists_finset_eqns hs
    refine ⟨T, fun q hq m => ?_, fun q hq => eqns_homogeneous hs q (hT hq), ?_⟩
    · obtain ⟨q₀, -, rfl⟩ := hT hq
      rw [coeff_map]
      exact isAlgebraic_φ₀ _
    · change closure (Set.range (embedPt hs)) = _
      rw [(isClosed_range_embedPt hs hi).closure_eq, range_embedPt hs hi, hTz]
  · change PS.IsAlgPt (embedPt hs 0)
    rw [← map_zero (toC (A := A))]
    exact isAlgPt_embedPt_toC hs 0
  · exact ⟨F, inferInstance, model A, model_abVar A, s₀ F, L, s, hs, AddEquiv.refl _,
      fun x => ⟨coords_ne_zero hs (pv x), rfl⟩⟩
  · rintro ⟨y, rfl⟩
    exact isAlgPt_embedPt_toC hs y

end Masser

end
