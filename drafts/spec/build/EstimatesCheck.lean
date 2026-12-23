import SectionConjecture.Valuation.Chevalley
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.ShaAV.Statement.Spec
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import SectionConjecture.LogBound.MarkedSamples.Tuple
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Degree
import SectionConjecture.LogBound.Height.Combine
import SectionConjecture.LogBound.Projection.Descent
import SectionConjecture.AbelianVarieties.ChartMap
import Mathlib.Algebra.Module.Submodule.Union
import SectionConjecture.Inputs.Classical
import SectionConjecture.LogBound.Height.PoleDegree
import SectionConjecture.Ported.WeilCurves.FunctionField.Divisor
import SectionConjecture.Standard.NeronTate
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tools for specialization at roots of unity

Roots of unity are Zariski dense in an algebraically closed field of
characteristic zero. They have height zero, and a fixed polynomial raises
the height at most linearly. An element of the fraction field of a
valuation ring with a polynomial relation whose leading coefficient is a
unit belongs to the ring.
-/

open OAI.NumberTheory.Transcendence.Arith MvPolynomial

namespace SectionConjecture.LogBound.RootsOfUnity

section Roots

variable (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]

/-- An algebraically closed field of characteristic zero has infinitely many roots
of unity: iterate square roots of `-1`. -/
theorem infinite_rootsOfUnity : {z : K | ∃ n, 0 < n ∧ z ^ n = 1}.Infinite := by
  choose sq hsq using fun x : K => IsAlgClosed.exists_pow_nat_eq x two_pos
  let r : ℕ → K := fun k => Nat.rec (-1) (fun _ y => sq y) k
  have hr (k : ℕ) : r k ^ 2 ^ k = -1 := by
    induction k with
    | zero => simp [r]
    | succ k ih =>
      change sq (r k) ^ 2 ^ (k + 1) = -1
      rw [pow_succ', pow_mul, hsq, ih]
  have hn : (-1 : K) ≠ 1 := by
    intro h
    have h2 : (2 : K) = 0 := by linear_combination -h
    exact two_ne_zero h2
  have hone (k l : ℕ) (h : k < l) : r k ^ 2 ^ l = 1 := by
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt h)
    rw [hc, pow_mul, pow_succ, pow_mul, hr, neg_one_sq, one_pow]
  refine Set.infinite_of_injective_forall_mem (f := r) ?_ fun k =>
    ⟨2 ^ (k + 1), by positivity, by rw [pow_succ, pow_mul, hr, neg_one_sq]⟩
  intro k l h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hkl | hkl
  · exact hn ((hr l).symm.trans (h ▸ hone k l hkl))
  · exact hn ((hr k).symm.trans (h.symm ▸ hone l k hkl))

variable {K}

/-- A nonzero polynomial does not vanish at some tuple of roots of unity. -/
theorem exists_rootsOfUnity_eval_ne_zero {σ : Type*} {Q : MvPolynomial σ K} (hQ : Q ≠ 0) :
    ∃ ζ : σ → K, (∀ i, ∃ n, 0 < n ∧ ζ i ^ n = 1) ∧ eval ζ Q ≠ 0 := by
  by_contra! h
  apply hQ
  refine funext_set (fun _ => {z : K | ∃ n, 0 < n ∧ z ^ n = 1})
    (fun _ => infinite_rootsOfUnity K) fun x hx => ?_
  rw [map_zero]
  exact h x fun i => hx i trivial

end Roots

section Heights

variable {k K σ : Type*} [Field k] [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Algebra k K] [Fintype σ]

/-- Roots of unity have height zero. -/
theorem affineHeight_eq_zero_of_rootsOfUnity {ζ : σ → K} (h : ∀ i, ∃ n, 0 < n ∧ ζ i ^ n = 1) :
    affineHeight ζ = 0 := by
  refine le_antisymm ((affineHeight_le_sum ζ).trans (le_of_eq ?_)) (affineHeight_nonneg ζ)
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨n, hn, h⟩ := h i
  exact height_eq_zero_of_pow_eq_one hn.ne' h

/-- A fixed polynomial raises the height at most linearly. -/
theorem exists_height_aeval_le (P : MvPolynomial σ k) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ y : σ → K, height (aeval y P) ≤ A + B * affineHeight y := by
  classical
  let c (m : σ →₀ ℕ) : K := algebraMap k K (P.coeff m)
  let deg (m : σ →₀ ℕ) : ℝ := ∑ i, (m i : ℝ)
  refine ⟨Real.log P.support.card + ∑ m ∈ P.support, height (c m),
    ∑ m ∈ P.support, deg m, ?_, ?_, fun y => ?_⟩
  · exact add_nonneg (Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun m _ => height_nonneg _)
  · exact Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hy := Set.finite_range y
  have hterm (m : σ →₀ ℕ) :
      height (c m * ∏ i, y i ^ m i) ≤ height (c m) + deg m * affineHeight y := by
    refine (height_mul_le _ _).trans (add_le_add_right ?_ _)
    refine (height_prod_le _ _).trans ?_
    simp only [height_pow, deg, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (height_le_affineHeight hy i) (Nat.cast_nonneg _)
  rw [aeval_def, eval₂_eq']
  refine (height_sum_le _ _).trans ?_
  rw [add_assoc, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact add_le_add_right (Finset.sum_le_sum fun m _ => hterm m) _

end Heights

section Valuation

variable {K Ω : Type*} [Field K] [CommRing Ω] (W : ValuationSubring K) (ψ : W →+* Ω)

/-- A root of a polynomial over a valuation ring whose leading coefficient survives a
local residue map lies in the ring. -/
theorem mem_of_aeval_eq_zero (hψ : ∀ x : W, ψ x ≠ 0 → IsUnit x) {f : Polynomial W} {y : K}
    (hf : Polynomial.aeval y f = 0) (hl : ψ f.leadingCoeff ≠ 0) : y ∈ W := by
  obtain ⟨u, hu⟩ := hψ _ hl
  have hm : (Polynomial.C (↑u⁻¹ : W) * f).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hi : IsIntegral W y :=
    ⟨_, hm, by rw [← Polynomial.aeval_def, map_mul, hf, mul_zero]⟩
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hx]
  exact x.property

theorem map_ne_zero_of_isUnit [Nontrivial Ω] {x : W} (hx : IsUnit x) : ψ x ≠ 0 :=
  (hx.map ψ).ne_zero

end Valuation

end SectionConjecture.LogBound.RootsOfUnity



/-!
# Points of abelian varieties over valuation rings

Let `W` be a valuation ring with fraction field `K`. By the valuative criterion of
properness, every `K`-point of an abelian variety extends uniquely to a `W`-point.
Composing the inverse with a residue map gives a reduction homomorphism on points.
-/

open CategoryTheory AlgebraicGeometry

namespace SAV.AbVar

variable {F : Type} [Field F] (A : AbVar F)
  (W K : Type) [CommRing W] [IsDomain W] [ValuationRing W] [Field K] [Algebra W K]
  [IsFractionRing W K] [Algebra F W] [Algebra F K] [IsScalarTower F W K]

/-- The valuative square of a `K`-point over the base field. -/
private noncomputable def square (P : A.Point K) : ValuativeCommSq A.sch.hom where
  R := W
  K := K
  i₁ := (Additive.toMul P).left
  i₂ := Spec.map (CommRingCat.ofHom (algebraMap F W))
  commSq := ⟨by
    rw [Over.w (Additive.toMul P), ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
    rfl⟩

/-- **Valuative criterion.** Over a valuation ring, the points of an abelian variety are
the points over its fraction field. -/
theorem map_bijective_of_valuationRing :
    Function.Bijective (A.map (IsScalarTower.toAlgHom F W K)) := by
  have hu : ValuativeCriterion.Uniqueness A.sch.hom :=
    IsSeparated.valuativeCriterion _
  have he : ValuativeCriterion.Existence A.sch.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) A.sch.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    exact h.1
  constructor
  · intro Q₁ Q₂ h
    let S := square A W K (A.map (IsScalarTower.toAlgHom F W K) Q₁)
    let l (Q : A.Point W) (hQ : A.map (IsScalarTower.toAlgHom F W K) Q =
        A.map (IsScalarTower.toAlgHom F W K) Q₁) : S.commSq.LiftStruct :=
      { l := (Additive.toMul Q).left
        fac_left := by
          change _ = (Additive.toMul (A.map (IsScalarTower.toAlgHom F W K) Q₁)).left
          rw [← hQ]
          rfl
        fac_right := Over.w (Additive.toMul Q) }
    have := hu S
    have e := congrArg CommSq.LiftStruct.l (Subsingleton.elim (l Q₁ rfl) (l Q₂ h.symm))
    apply Additive.toMul.injective
    exact Over.OverMorphism.ext e
  · intro P
    obtain ⟨⟨l⟩⟩ := he (square A W K P)
    refine ⟨Additive.ofMul (Over.homMk l.l l.fac_right), ?_⟩
    apply Additive.toMul.injective
    exact Over.OverMorphism.ext l.fac_left

/-- The points over a valuation ring and over its fraction field. -/
noncomputable def valuationEquiv : A.Point W ≃+ A.Point K :=
  AddEquiv.ofBijective _ (A.map_bijective_of_valuationRing W K)

@[simp] theorem valuationEquiv_apply (Q : A.Point W) :
    A.valuationEquiv W K Q = A.map (IsScalarTower.toAlgHom F W K) Q := rfl

end SAV.AbVar

namespace SAV.AbVar

variable {F K : Type} [Field F] [Field K] [Algebra F K] (A : AbVar F)
  (Ω : IntermediateField F K) (W : ValuationSubring K) (hΩ : ∀ z : Ω, (z : K) ∈ W)
  (ψ : W →+* Ω) (hψ : ∀ z : Ω, ψ ⟨z, hΩ z⟩ = z)

include hψ in
/-- **Reduction homomorphism.** Let `W` be a valuation ring of `K` containing a subfield
`Ω`, with a residue map `ψ : W → Ω` which is the identity on `Ω`. Extending a point to
`W` and reducing gives a homomorphism onto points over `Ω`. It is the identity on points
over `Ω` and is computed by `ψ` on points that are already defined over `W`. -/
theorem exists_reduction :
    ∃ σ : A.Point K →+ A.Point K, (∀ x, ∃ y : A.Point Ω, A.map Ω.val y = σ x) ∧
      (∀ y : A.Point Ω, σ (A.map Ω.val y) = A.map Ω.val y) ∧
      ∀ (R : Type) [CommRing R] [Algebra F R] (x : A.Point R) (q : R →ₐ[F] K)
        (hq : ∀ r, q r ∈ W), ∃ q' : R →ₐ[F] Ω, (∀ r, q' r = ψ ⟨q r, hq r⟩) ∧
          σ (A.map q x) = A.map (Ω.val.comp q') x := by
  have hF (a : F) : algebraMap F K a ∈ W := hΩ (algebraMap F Ω a)
  let : Algebra F W := ((algebraMap F K).codRestrict W.toSubring hF).toAlgebra
  have : IsScalarTower F W K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ψF : W →ₐ[F] Ω := { ψ with commutes' := fun a => hψ (algebraMap F Ω a) }
  let e := A.valuationEquiv W K
  refine ⟨(A.map (Ω.val.comp ψF)).comp e.symm.toAddMonoidHom,
    fun x => ⟨A.map ψF (e.symm x), ?_⟩, ?_, ?_⟩
  · change _ = A.map (Ω.val.comp ψF) _
    rw [A.map_comp]
    rfl
  · intro y
    let j : Ω →ₐ[F] W :=
      { toFun := fun z => ⟨z, hΩ z⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have he : e (A.map j y) = A.map Ω.val y := by
      rw [valuationEquiv_apply, ← A.map_comp]
      rfl
    change A.map (Ω.val.comp ψF) (e.symm (A.map Ω.val y)) = _
    have hj : (Ω.val.comp ψF).comp j = Ω.val :=
      AlgHom.ext fun z => congrArg Subtype.val (hψ z)
    rw [← he, AddEquiv.symm_apply_apply, ← A.map_comp, hj, he]
  · intro R _ _ x q hq
    let q₀ : R →ₐ[F] W :=
      { toFun := fun r => ⟨q r, hq r⟩
        map_one' := Subtype.ext q.map_one
        map_mul' := fun a b => Subtype.ext (q.map_mul a b)
        map_zero' := Subtype.ext q.map_zero
        map_add' := fun a b => Subtype.ext (q.map_add a b)
        commutes' := fun a => Subtype.ext (q.commutes a) }
    refine ⟨ψF.comp q₀, fun r => rfl, ?_⟩
    have he : e (A.map q₀ x) = A.map q x := by
      rw [valuationEquiv_apply, ← A.map_comp]
      rfl
    change A.map (Ω.val.comp ψF) (e.symm (A.map q x)) = _
    rw [← he, AddEquiv.symm_apply_apply, ← A.map_comp]
    rfl

end SAV.AbVar



/-!
# A place of the graph field at roots of unity

Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`. Specialize the
independent parameters to roots of unity, away from one nonzero polynomial,
and extend this to a place of `ℂ_[p]` with values in an algebraically closed
field of algebraic numbers (Chevalley). The coordinates of the distinguished
sheet are then integral at the place, and their specializations have height
`O(H)` by `Centres.height_at`.
-/

open OAI.NumberTheory.Transcendence.Arith
open IntermediateField

namespace SectionConjecture.LogBound

section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Algebraic over the field generated by a set implies algebraic over the
algebra generated by it. -/
theorem isAlgebraic_algebra_adjoin (S : Set L) {y : L}
    (hy : IsAlgebraic (IntermediateField.adjoin K S) y) : IsAlgebraic (Algebra.adjoin K S) y := by
  let R := Algebra.adjoin K S
  let E := IntermediateField.adjoin K S
  let i : R →ₐ[K] E.toSubalgebra := Subalgebra.inclusion (algebra_adjoin_le_adjoin K S)
  let : Algebra R E := i.toRingHom.toAlgebra
  have : IsScalarTower R E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic R E := ⟨fun x => by
    obtain ⟨a, ha, b, hb, hx⟩ := mem_adjoin_iff_div.mp x.property
    by_cases h0 : b = 0
    · have : x = 0 := Subtype.ext (by rw [hx, h0, div_zero]; rfl)
      rw [this]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - Polynomial.C ⟨a, ha⟩, fun h => ?_, ?_⟩
      · have h1 : (⟨b, hb⟩ : R) = 0 := by simpa using congrArg (Polynomial.coeff · 1) h
        exact h0 (congrArg Subtype.val h1)
      · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
        apply Subtype.ext
        change b * (x : L) - a = 0
        rw [hx, mul_div_cancel₀ _ h0, sub_self]⟩
  exact hy.restrictScalars R

end

/-- A ring homomorphism as a homomorphism of `ℤ`-algebras, for any `ℤ`-algebra
structures. -/
def intAlgHom {R S : Type*} [Ring R] [Ring S] {_ : Algebra ℤ R} {_ : Algebra ℤ S} (f : R →+* S) :
    R →ₐ[ℤ] S :=
  ⟨f, fun r => DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℤ R))
    (algebraMap ℤ S)) r⟩

namespace Approximation.Centres

open SectionConjecture.LogBound.RootsOfUnity

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {x : ι → ℂ_[p]} (s : Centres x)

/-- **A place at roots of unity.** Given finitely many nonzero elements of the
graph field at level `j`, there is a valuation ring of `ℂ_[p]` with a residue map
to `Ω` which is the identity on `Ω`, such that the given elements are units and the
coordinates of the sheet are integral, with specializations of height `O(H)`. -/
theorem exists_place {F : Type*} [Field F] [Algebra F ℂ_[p]] (Ω : IntermediateField F ℂ_[p])
    [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ Ω] (j : ℕ) {κ : Type} [Fintype κ] (y : κ → ℂ_[p])
    (hy : ∀ l, y l ∈ IntermediateField.adjoin (IntermediateField.adjoin Ω (Set.range s.base))
      (Set.range (s.point j))) (hy0 : ∀ l, y l ≠ 0) :
    ∃ (W : ValuationSubring ℂ_[p]) (hΩ : ∀ z : Ω, (z : ℂ_[p]) ∈ W) (ψ : W →+* Ω),
      (∀ z : Ω, ψ ⟨z, hΩ z⟩ = z) ∧ (∀ x : W, ψ x ≠ 0 → IsUnit x) ∧
      (∀ l, ∃ h : y l ∈ W, ψ ⟨y l, h⟩ ≠ 0) ∧
      ∃ hp : ∀ i, s.point j i ∈ W,
        1 + affineHeight (fun i => ψ ⟨s.point j i, hp i⟩) ≤
          Branches.cost (Fin s.m) ι (((p ^ s.b : ℕ) : ℚ)⁻¹) * s.family.H j := by
  classical
  let E := IntermediateField.adjoin Ω (Set.range s.base)
  let L := IntermediateField.adjoin E (Set.range (s.point j))
  have : FiniteDimensional E L := s.graph_finite Ω j
  let R := Algebra.adjoin Ω (Set.range s.base)
  have alg (z : ℂ_[p]) (hz : z ∈ L) : IsAlgebraic R z :=
    isAlgebraic_algebra_adjoin _ (IsAlgebraic.of_finite E (⟨z, hz⟩ : L)).algebraMap
  -- The ring of the height estimate.
  let gens : Set ℂ_[p] := Set.range s.base ∪ Set.range (s.point j)
  let T := Algebra.adjoin ℤ gens
  let a : Fin s.m → T := fun i => ⟨s.base i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩
  let v : ι → T := fun i => ⟨s.point j i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
  obtain ⟨b₀, hb₀, hH⟩ := s.height_at (T := T) (intAlgHom (T.val : T →+* ℂ_[p]))
    Subtype.val_injective j a v rfl rfl
  have hgL : gens ⊆ L := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact L.algebraMap_mem ⟨s.base i, subset_adjoin Ω _ ⟨i, rfl⟩⟩
    · exact subset_adjoin E _ ⟨i, rfl⟩
  have hTL : T ≤ L.toSubalgebra.restrictScalars ℤ := Algebra.adjoin_le hgL
  -- The elements which have to be integral at the place.
  let Y : ι ⊕ (Option κ ⊕ κ) → ℂ_[p] :=
    Sum.elim (s.point j) (Sum.elim (fun o => o.elim (b₀ : ℂ_[p])⁻¹ fun l => (y l)⁻¹) y)
  have hYL (l) : Y l ∈ L := by
    rcases l with i | (_ | l) | l
    · exact subset_adjoin E _ ⟨i, rfl⟩
    · exact L.inv_mem (hTL b₀.property)
    · exact L.inv_mem (hy l)
    · exact hy l
  choose f hf0 hf using fun l => alg (Y l) (hYL l)
  have hind := s.independent Ω
  let eqv := hind.aevalEquiv
  let Q := ∏ l, eqv.symm (f l).leadingCoeff
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ h => hf0 l
    (Polynomial.leadingCoeff_eq_zero.mp (eqv.symm.injective (h.trans (map_zero _).symm)))
  obtain ⟨ζ, hζ, hQζ⟩ := exists_rootsOfUnity_eval_ne_zero hQ
  rw [map_prod, Finset.prod_ne_zero_iff] at hQζ
  let φ₀ : R →ₐ[Ω] Ω := (MvPolynomial.aeval ζ).comp eqv.symm.toAlgHom
  have hφ (r : R) : φ₀ r = MvPolynomial.eval ζ (eqv.symm r) := by
    simp [φ₀]
  obtain ⟨W, hRW, ψ, hext, hloc⟩ :=
    SectionConjecture.ValuationSubring.exists_extend R.toSubring φ₀.toRingHom
  have hΩ (z : Ω) : (z : ℂ_[p]) ∈ W := hRW (Subalgebra.algebraMap_mem R z)
  have hψ (z : Ω) : ψ ⟨z, hΩ z⟩ = z := (hext (algebraMap Ω R z)).trans (φ₀.commutes z)
  let incl : R →+* W :=
    { toFun := fun r => ⟨r, hRW r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hincl : Function.Injective incl := fun a b h =>
    Subtype.ext (congrArg (fun z : W => (z : ℂ_[p])) h)
  have memY (l) : Y l ∈ W := by
    refine mem_of_aeval_eq_zero W ψ hloc (f := (f l).map incl) ?_ ?_
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hf l
    · rw [Polynomial.leadingCoeff_map_of_injective hincl]
      change ψ ⟨_, hRW (f l).leadingCoeff.2⟩ ≠ 0
      rw [hext, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ]
      exact hQζ l (Finset.mem_univ _)
  have hne (z : ℂ_[p]) (hz : z ∈ W) (hi : z⁻¹ ∈ W) (h0 : z ≠ 0) : ψ ⟨z, hz⟩ ≠ 0 := by
    have hu : (⟨z, hz⟩ : W) * ⟨z⁻¹, hi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    intro h
    have := congrArg ψ hu
    rw [map_mul, h, zero_mul, map_one] at this
    exact zero_ne_one this
  have hp (i : ι) : s.point j i ∈ W := memY (.inl i)
  have hgW : gens ⊆ W := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hRW (Algebra.subset_adjoin ⟨i, rfl⟩)
    · exact hp i
  have hTW (t : T) : (t : ℂ_[p]) ∈ W := by
    obtain ⟨t, ht⟩ := t
    change t ∈ W
    induction ht using Algebra.adjoin_induction with
    | mem z hz => exact hgW hz
    | algebraMap r => rw [eq_intCast]; exact intCast_mem W r
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  have hb₀0 : (b₀ : ℂ_[p]) ≠ 0 := fun h => hb₀ (Subtype.ext h)
  have hψb : ψ ⟨b₀, hTW b₀⟩ ≠ 0 := hne _ _ (memY (.inr (.inl none))) hb₀0
  refine ⟨W, hΩ, ψ, hψ, hloc, fun l => ⟨memY (.inr (.inr l)),
    hne _ _ (memY (.inr (.inl (some l)))) (hy0 l)⟩, hp, ?_⟩
  -- The number field generated by the specialized ring.
  let ψT : T →+* Ω := ψ.comp
    { toFun := fun t => ⟨t, hTW t⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let z : Fin s.m ⊕ ι → Ω := fun l => ψT (Sum.elim a v l)
  have : NumberField (jointField z) := numberField_jointField (Set.finite_range z)
  have hmem (t : T) : ψT t ∈ jointField z := by
    obtain ⟨t, ht⟩ := t
    induction ht using Algebra.adjoin_induction with
    | mem t ht =>
      rcases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact subset_adjoin ℚ _ ⟨.inl i, rfl⟩
      · exact subset_adjoin ℚ _ ⟨.inr i, rfl⟩
    | algebraMap r =>
      have h := map_intCast ψT r
      have e : ((r : T) : ℂ_[p]) = algebraMap ℤ ℂ_[p] r := by simp
      have e' : (⟨algebraMap ℤ ℂ_[p] r, Subalgebra.algebraMap_mem T r⟩ : T) = (r : T) :=
        Subtype.ext e.symm
      rw [e', h]
      exact intCast_mem _ r
    | add t₁ t₂ h₁ h₂ i₁ i₂ =>
      have := add_mem i₁ i₂
      rwa [← map_add] at this
    | mul t₁ t₂ h₁ h₂ i₁ i₂ =>
      have := mul_mem i₁ i₂
      rwa [← map_mul] at this
  let u (t : T) : jointField z := ⟨ψT t, hmem t⟩
  have h₁ : affineHeight (u ∘ v) = affineHeight (fun i => ψ ⟨s.point j i, hp i⟩) :=
    (affineHeight_map (jointField z).val (u ∘ v)).symm
  have hba (i : Fin s.m) : ψ ⟨s.base i, hgW (Or.inl ⟨i, rfl⟩)⟩ = ζ i := by
    have hx : eqv (MvPolynomial.X i) = ⟨s.base i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :=
      Subtype.ext (by simp [eqv])
    have := hext ⟨s.base i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    rw [this, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ, ← hx, AlgEquiv.symm_apply_apply,
      MvPolynomial.eval_X]
  have h₂ : affineHeight (u ∘ a) = 0 := by
    rw [← affineHeight_map (jointField z).val (u ∘ a)]
    refine Eq.trans ?_ (affineHeight_eq_zero_of_rootsOfUnity hζ)
    exact congrArg affineHeight (funext hba)
  have h := hH (intAlgHom (ψT.codRestrict (jointField z) hmem))
    (fun h => hψb (congrArg Subtype.val h))
  change 1 + affineHeight (u ∘ v) ≤ _ * (1 + affineHeight (u ∘ a)) at h
  rw [h₁, h₂, add_zero, mul_one] at h
  exact h

end Approximation.Centres

end SectionConjecture.LogBound



/-!
# Specialization of the arithmetic graph at roots of unity

Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`. At each level choose a
place of `ℂ_[p]` at roots of unity (`Centres.exists_place`) and reduce points of
the target along it (`SAV.AbVar.exists_reduction`). This is a homomorphism to
algebraic points which fixes the constants. The fixed endomorphisms are given by
fixed formulas on fixed charts. Their values at the projected point therefore
have height `O(H)` after reduction.
-/

open Filter SAV CategoryTheory
open OAI.NumberTheory.Transcendence.Arith

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared

open AV Approximation SectionConjecture.LogBound.RootsOfUnity

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  (d : c.Prepared u)

/-- The logarithm of the polynomial degree bound is a subpower index. -/
theorem small_log2 : d.SmallIndex fun j => (d.model.centres.family.H j).log2 := by
  let s := d.model.centres
  intro ε hε
  filter_upwards [s.family.subpower (ε / 2) (half_pos hε),
    s.scales.eventually (eventually_ge_atTop 2)] with j hj hs
  have hk : (s.family.k j : ℝ) ≤ (s.scale j : ℝ) ^ 2 := by
    have h : s.family.k j ≤ s.scale j ^ 2 := by
      rw [sq]
      exact (lt_twice_dyadic _).le.trans (Nat.mul_le_mul_right _ hs)
    exact_mod_cast h
  have hb : (2 : ℝ) ^ (s.family.H j).log2 ≤ (s.family.H j : ℝ) := by
    exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt (s.family.hH j))
  refine (hb.trans hj).trans ?_
  apply (Real.rpow_le_rpow (by positivity) hk (half_pos hε).le).trans
  rw [← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num)]

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`, specialization at roots
of unity on the whole group of points. -/
theorem exists_specialization (π : Projector G p) {t : ℕ}
    (v : Fin t → LogBound.Projection.ring π.A ℂ_[p]) :
    ∃ (N : ℕ) (C : Fin N → AV.Chart π.A) (s : ∀ l, Finset (C l).R),
      (∀ l, Algebra.adjoin π.F (s l : Set (C l).R) = ⊤) ∧
      ∃ b : ℕ → ℕ, d.SmallIndex b ∧ ∀ᶠ j in atTop,
        ∃ σ : π.A.Point ℂ_[p] →+ π.A.Point ℂ_[p],
          (∀ x, Constant π (σ x)) ∧ (∀ x, Constant π x → σ x = x) ∧
          ∀ i, ∃ (l : Fin N) (g : (C l).R →ₐ[π.F] ℂ_[p]),
            (C l).point g = σ ((v i).val (d.projected (π.model c) j)) ∧
              (∀ r, IsAlgebraic ℚ (g r)) ∧
              affineHeight (fun r : s l => g r) ≤ 2 ^ b j := by
  classical
  let S := d.model.centres
  let Ω := algebraicClosure π.F ℂ_[p]
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed π.F
  have : Algebra.IsAlgebraic ℚ π.F := Algebra.IsAlgebraic.of_finite ℚ π.F
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ π.F Ω
  have hk (a : k) : algebraMap k ℂ_[p] a ∈ Ω :=
    mem_algebraicClosure_iff.mpr
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algebraMap.tower_top π.F)
  let kΩ : k →+* Ω := (algebraMap k ℂ_[p]).codRestrict Ω hk
  let : Algebra k Ω := kΩ.toAlgebra
  -- The fixed endomorphisms on the source chart.
  choose f hf using fun i => (show Represented (v i).val from (v i).property)
  let : Algebra π.F w.chart.R := Projector.base π w.chart
  let x (i : Fin t) : π.A.Point w.chart.R :=
    Additive.ofMul (Additive.toMul (π.plot w.chart) ≫ f i)
  have hx (i : Fin t) (q : w.chart.R →ₐ[k] ℂ_[p]) :
      π.A.map (π.restrict w.chart q) (x i) = (v i).val (π.point (w.chart.point q)) := by
    rw [← π.apply_plot w.chart]
    apply Additive.toMul.injective
    refine Eq.trans ?_ (hf i _).symm
    exact (Category.assoc (specMap (π.restrict w.chart q))
      (Additive.toMul (π.plot w.chart)) (f i)).symm
  let q₀ := (completion k p).comp w.f
  choose D hD using fun i => Plot.exists_formula (K := ℂ_[p]) (x i) (π.restrict w.chart q₀)
  -- Fixed polynomial presentations and height constants.
  have hgen : Algebra.adjoin k (Set.range fun a : c.s => (a : w.chart.R)) = ⊤ := by
    rw [← c.gens]
    congr 1
    ext r
    exact ⟨by rintro ⟨a, rfl⟩; exact a.property, fun h => ⟨⟨r, h⟩, rfl⟩⟩
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at hgen
  choose P hP using hgen
  choose A B hA hB hAB using fun r => exists_height_aeval_le (K := Ω) (P r)
  let Ki (i : Fin t) : ℝ := ∑ a : (D i).s,
    (A ((D i).b a) + B ((D i).b a) + (D i).n a * (A (D i).r + B (D i).r))
  have hKi (i : Fin t) : 0 ≤ Ki i := Finset.sum_nonneg fun a _ => by
    have := hA ((D i).b a); have := hB ((D i).b a); have := hA (D i).r; have := hB (D i).r
    positivity
  let Kc := ∑ i, Ki i
  have hKc : 0 ≤ Kc := Finset.sum_nonneg fun i _ => hKi i
  let cost := Branches.cost (Fin S.m) (((c.s ⊕ c.t) ⊕ Fin n) ⊕ d.model.params)
    (((p ^ S.b : ℕ) : ℚ)⁻¹)
  have hcost : 0 < cost := Branches.cost_pos _ _ _
  obtain ⟨c₀, hc₀⟩ := pow_unbounded_of_one_lt (Kc * cost) (one_lt_two (α := ℝ))
  refine ⟨t, fun i => (D i).C, fun i => (D i).s, fun i => (D i).gen,
    fun j => c₀ + (S.family.H j).log2 + 1,
    ((d.smallIndex_const c₀).add d.small_log2).add (d.smallIndex_const 1), ?_⟩
  -- A single regular function: the product of the denominators.
  have hr : completion k p (w.f (∏ i, (D i).r)) ≠ 0 := by
    rw [map_prod, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hD i
  filter_upwards [d.regular hr] with j ⟨q, hq₁, hq₂, hq₃⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hq₂
  -- Values of q lie in any ring containing the constants and the coordinates.
  have hqmem (M : Subring ℂ_[p]) (hkM : ∀ a : k, algebraMap k ℂ_[p] a ∈ M)
      (hgM : ∀ a : c.s, S.point j (.inl (.inl (.inl a))) ∈ M) (r : w.chart.R) : q r ∈ M := by
    rw [← hP r]
    induction P r using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, AlgHom.commutes]; exact hkM a
    | add P Q hP hQ => rw [map_add, map_add]; exact M.add_mem hP hQ
    | mul_X P a hP =>
      rw [map_mul, map_mul, MvPolynomial.aeval_X]
      exact M.mul_mem hP ((hq₃ a).symm ▸ hgM a)
  let E := IntermediateField.adjoin Ω (Set.range S.base)
  let L := IntermediateField.adjoin E (Set.range (S.point j))
  have hyL (i : Fin t) : q (D i).r ∈ L := by
    refine hqmem L.toSubalgebra.toSubring (fun a => ?_) (fun a => ?_) _
    · exact L.algebraMap_mem ⟨_, IntermediateField.algebraMap_mem E ⟨_, hk a⟩⟩
    · exact IntermediateField.subset_adjoin E _ ⟨_, rfl⟩
  obtain ⟨W, hΩ, ψ, hψ, -, hyW, hp, hH⟩ :=
    S.exists_place Ω j (fun i => q (D i).r) hyL fun i => hq₂ i (Finset.mem_univ i)
  obtain ⟨σ, hσc, hσid, hσq⟩ := π.A.exists_reduction Ω W hΩ ψ hψ
  refine ⟨σ, fun z => hσc z, fun z ⟨y, hy⟩ => hy ▸ hσid y, fun i => ?_⟩
  have hqW (r : w.chart.R) : π.restrict w.chart q r ∈ W :=
    hqmem W.toSubring (fun a => hΩ ⟨_, hk a⟩) (fun a => hp _) r
  obtain ⟨q', hq', hσ⟩ := hσq w.chart.R (x i) (π.restrict w.chart q) hqW
  have hz : (v i).val (d.projected (π.model c) j) =
      π.A.map (π.restrict w.chart q) (x i) := by
    rw [hx, hq₁]
    rfl
  have hr0 : Ω.val.comp q' (D i).r ≠ 0 := by
    obtain ⟨_, h⟩ := hyW i
    rw [AlgHom.comp_apply, hq']
    exact fun h' => h ((map_eq_zero_iff Ω.val Ω.val.injective).mp h')
  obtain ⟨g, hg, hgb⟩ := (D i).computes (Ω.val.comp q') hr0
  let γ (a : (D i).s) : Ω := q' ((D i).b a) / q' (D i).r ^ (D i).n a
  have hr0' : Ω.val (q' (D i).r) ≠ 0 := hr0
  have hgγ (a : (D i).s) : g a = γ a := by
    have h := hgb a
    change g a = Ω.val (q' ((D i).b a) / q' (D i).r ^ (D i).n a)
    rw [map_div₀, map_pow, eq_div_iff (pow_ne_zero _ hr0')]
    exact h
  refine ⟨i, g, hg.trans (by rw [hz, hσ]), fun r => ?_, ?_⟩
  · have hrange : Set.range g ⊆ Ω := Chart.range_subset g (D i).gen (by
      rintro _ ⟨a, ha, rfl⟩
      rw [hgγ ⟨a, ha⟩]
      exact (γ ⟨a, ha⟩).property)
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨g r, hrange ⟨r, rfl⟩⟩ : Ω)).algebraMap
  -- The height estimate.
  let q'k : w.chart.R →ₐ[k] Ω :=
    { q'.toRingHom with
      commutes' := fun a => by
        apply Subtype.ext
        change ((q' (algebraMap k w.chart.R a) : Ω) : ℂ_[p]) = algebraMap k ℂ_[p] a
        rw [hq']
        have h := hψ ⟨_, hk a⟩
        have e : (⟨π.restrict w.chart q (algebraMap k w.chart.R a), hqW _⟩ : W) =
            ⟨_, hΩ ⟨_, hk a⟩⟩ := Subtype.ext (q.commutes a)
        rw [e, h] }
  let X := affineHeight fun a : c.s => q'k a
  have hX0 : 0 ≤ X := affineHeight_nonneg _
  have hXH : 1 + X ≤ cost * S.family.H j := by
    refine le_trans (add_le_add_right ?_ 1) hH
    have e : (fun a : c.s => q'k a) =
        (fun l => ψ ⟨S.point j l, hp l⟩) ∘ fun a : c.s => (.inl (.inl (.inl a))) := by
      funext a
      change q' a = ψ ⟨S.point j (.inl (.inl (.inl a))), hp _⟩
      rw [hq']
      exact congrArg ψ (Subtype.ext (hq₃ a))
    rw [show X = affineHeight (fun a : c.s => q'k a) from rfl, e]
    exact affineHeight_comp_le (x := fun l => ψ ⟨S.point j l, hp l⟩) (Set.finite_range _)
      fun a : c.s => (.inl (.inl (.inl a)))
  have hq'h (r : w.chart.R) : height (q' r) ≤ A r + B r * X := by
    have e : q' r = MvPolynomial.aeval (fun a : c.s => q'k a) (P r) := by
      change q'k r = _
      conv_lhs => rw [← hP r]
      exact MvPolynomial.comp_aeval_apply (φ := q'k) (p := P r) _
    rw [e]
    exact hAB r _
  have hγ : affineHeight γ ≤ Ki i * (1 + X) := by
    refine (affineHeight_le_sum γ).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    refine (height_div_le _ _).trans ?_
    rw [height_pow]
    have h₁ := hq'h ((D i).b a)
    have h₂ := hq'h (D i).r
    have := hA ((D i).b a); have := hB ((D i).b a); have := hA (D i).r; have := hB (D i).r
    have hn : (0 : ℝ) ≤ (D i).n a := Nat.cast_nonneg _
    calc height (q' ((D i).b a)) + (D i).n a * height (q' (D i).r)
        ≤ (A ((D i).b a) + B ((D i).b a) * X) + (D i).n a * (A (D i).r + B (D i).r * X) :=
          add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hn)
      _ ≤ (A ((D i).b a) + B ((D i).b a) + (D i).n a * (A (D i).r + B (D i).r)) * (1 + X) := by
          refine le_of_sub_nonneg ?_
          have e : (A ((D i).b a) + B ((D i).b a) + (D i).n a * (A (D i).r + B (D i).r)) *
              (1 + X) - ((A ((D i).b a) + B ((D i).b a) * X) +
                (D i).n a * (A (D i).r + B (D i).r * X)) =
              A ((D i).b a) * X + B ((D i).b a) + (D i).n a * (A (D i).r * X + B (D i).r) := by
            ring
          rw [e]
          positivity
  have hKi' : Ki i ≤ Kc := Finset.single_le_sum (fun l _ => hKi l) (Finset.mem_univ i)
  have hHlt : (S.family.H j : ℝ) ≤ 2 ^ ((S.family.H j).log2 + 1) := by
    exact_mod_cast (Nat.lt_log2_self (n := S.family.H j)).le
  have e : (fun r : (D i).s => g r) = fun a => Ω.val (γ a) := funext hgγ
  rw [e, affineHeight_map Ω.val γ]
  calc affineHeight γ ≤ Ki i * (1 + X) := hγ
    _ ≤ Kc * (cost * S.family.H j) :=
        mul_le_mul hKi' hXH (by positivity) hKc
    _ = Kc * cost * S.family.H j := by ring
    _ ≤ 2 ^ c₀ * 2 ^ ((S.family.H j).log2 + 1) :=
        mul_le_mul hc₀.le hHlt (Nat.cast_nonneg _) (by positivity)
    _ = 2 ^ (c₀ + (S.family.H j).log2 + 1) := by rw [← pow_add, add_assoc]

end

end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared



/-!
# Two height estimates on the arithmetic graph

Each estimate is uniform along the chosen sequence, for a fixed
projection and a fixed finite list of endomorphisms. The numerical
combination uses a sum of lengths, so no common polarization or
common choice of resolution is required in the two statements.
-/

open Filter SAV

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared

open AV Kummer Kummer.Two FixedField
open SectionConjecture.LogBound.Projection (Form integral)

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  (d : c.Prepared u)

namespace CurveDegree

section Integral

variable {M : Type} [AddCommGroup M] {q : M → ℕ}

/-- Parallelogram identity for integral degrees, before taking square roots. -/
def Parallelogram (q : M → ℕ) : Prop :=
  ∀ x y, q (x + y) + q (x - y) = 2 * (q x + q y)

variable (h : Parallelogram q)

include h

private theorem at_zero : q 0 = 0 := by
  have e := h 0 0
  simp only [add_zero, sub_zero] at e
  omega

private theorem line_nat (x y : M) (m : ℕ) :
    (q (m • x + y) : ℤ) = (m : ℤ) ^ 2 * q x +
      m * ((q (x + y) : ℤ) - q x - q y) + q y := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more m ih ih' =>
    have e := h ((m + 1) • x + y) x
    rw [show (m + 1) • x + y + x = (m + 2) • x + y by
      rw [show m + 2 = m + 1 + 1 from rfl, succ_nsmul x (n := m + 1)]; abel,
      show (m + 1) • x + y - x = m • x + y by rw [succ_nsmul]; abel] at e
    have e' : (q ((m + 2) • x + y) : ℤ) + q (m • x + y) =
        2 * ((q ((m + 1) • x + y) : ℤ) + q x) := by exact_mod_cast e
    rw [ih, ih'] at e'
    push_cast at e' ⊢
    linarith

private theorem line (x y : M) (m : ℤ) :
    (q (m • x + y) : ℤ) = m ^ 2 * q x +
      m * ((q (x + y) : ℤ) - q x - q y) + q y := by
  cases m with
  | ofNat n => simpa using line_nat h x y n
  | negSucc n =>
    have hn : q (-x) = q x := by
      have e := h 0 x
      rw [zero_add, zero_sub, at_zero h] at e
      omega
    have e : (q (y + x) : ℤ) + q (y - x) = 2 * ((q y : ℤ) + q x) := by
      exact_mod_cast h y x
    have E := line_nat h (-x) y (n + 1)
    rw [hn, add_comm (-x), ← sub_eq_add_neg, show (q (y - x) : ℤ) =
      2 * ((q y : ℤ) + q x) - q (y + x) by omega, add_comm y x] at E
    rw [negSucc_zsmul, ← smul_neg, E, Int.negSucc_eq]
    push_cast
    ring

private theorem scale (x : M) (m : ℤ) : (q (m • x) : ℤ) = m ^ 2 * q x := by
  simpa [at_zero h] using line h x 0 m

private theorem plane (x y : M) (m n : ℤ) :
    0 ≤ m ^ 2 * q x + m * n * ((q (x + y) : ℤ) - q x - q y) + n ^ 2 * q y := by
  have e : (0 : ℤ) ≤ q (m • x + n • y) := by positivity
  rw [line h, add_comm x, line h y x, add_comm y x, scale h] at e
  linarith

-- Integrality lets us test the discriminant at two lattice vectors.
private theorem cauchy (x y : M) :
    ((q (x + y) : ℤ) - q x - q y) ^ 2 ≤ 4 * (q x : ℤ) * q y := by
  let a : ℤ := q x
  let b : ℤ := q y
  let c : ℤ := (q (x + y) : ℤ) - q x - q y
  by_cases hz : q x + q y = 0
  · have e := h x y
    rw [show q (x + y) = 0 by omega, show q x = 0 by omega, show q y = 0 by omega]
    simp
  have hp : 0 < a + b := by
    dsimp [a, b]
    exact_mod_cast Nat.pos_of_ne_zero hz
  apply le_of_mul_le_mul_left _ hp
  have e := add_nonneg (plane h x y c (-2 * a)) (plane h x y (-2 * b) c)
  dsimp [a, b, c] at e ⊢
  linarith

private theorem triangle (x y : M) :
    Real.sqrt (q (x + y)) ≤ Real.sqrt (q x) + Real.sqrt (q y) := by
  have hxy : ((q (x + y) : ℝ) - q x - q y) ^ 2 ≤ 4 * (q x : ℝ) * q y := by
    exact_mod_cast cauchy h x y
  have he : (q (x + y) : ℝ) - q x - q y ≤ 2 * Real.sqrt (q x) * Real.sqrt (q y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    norm_num
    exact hxy
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith

private theorem sqrt_scale (x : M) (m : ℤ) :
    Real.sqrt (q (m • x)) = |(m : ℝ)| * Real.sqrt (q x) := by
  have e : (q (m • x) : ℝ) = (m : ℝ) ^ 2 * q x := by exact_mod_cast scale h x m
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end Integral

variable {Γ M : Type} [Group Γ] [AddCommGroup M]

/-- Only the fixed subgroup is used to compute curve degrees. -/
def fixed (ρ : Γ →* AddMonoid.End M) : AddSubgroup M where
  carrier := {x | ∀ σ, ρ σ x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro x y hx hy σ
    rw [map_add, hx σ, hy σ]
  neg_mem' := by
    intro x hx σ
    rw [map_neg, hx σ]

variable {ρ : Γ →* AddMonoid.End M}

/-- Extend the square root by zero away from the fixed subgroup. -/
private def root (q : fixed ρ → ℕ) (x : M) : ℝ := by
  classical
  exact if hx : x ∈ fixed ρ then Real.sqrt (q ⟨x, hx⟩) else 0

private theorem root_eq (q : fixed ρ → ℕ) (x : M) (hx : x ∈ fixed ρ) :
    root q x = Real.sqrt (q ⟨x, hx⟩) := by
  classical
  exact dite_eq_left hx

private def separates (q : fixed ρ → ℕ) (hq : Parallelogram q)
    {P : M → Prop} (hz : ∀ x, q x = 0 → P x.val) :
    Separates ρ (fun _ => True) P where
  val := root q
  zero := by
    rw [root_eq q _ (fixed ρ).zero_mem]
    change Real.sqrt (q 0) = 0
    simp [at_zero hq]
  nonneg x hx := by rw [root_eq q x hx]; exact Real.sqrt_nonneg _
  add x y hx hy := by
    rw [root_eq q _ ((fixed ρ).add_mem hx hy), root_eq q x hx, root_eq q y hy]
    exact triangle hq ⟨x, hx⟩ ⟨y, hy⟩
  scale x hx m := by
    rw [root_eq q _ ((fixed ρ).zsmul_mem hx m), root_eq q x hx]
    exact sqrt_scale hq ⟨x, hx⟩ m
  short x hx _ h := by
    rw [root_eq q x hx] at h
    apply hz ⟨x, hx⟩
    by_contra hn
    have hp : (1 : ℝ) ≤ q ⟨x, hx⟩ := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact h.not_ge (by simpa using Real.sqrt_le_sqrt hp)

end CurveDegree

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k]

open CurveDegree

/-- Degree of a scalar function on the curve obtained by leaving only
parameter i free. A constant on this curve gives an infinite extension,
whose natural finrank is zero. -/
def sliceDegree (π : Projector G p) (j : ℕ) (i : Fin d.model.centres.m)
    (z : ℂ_[p]) : ℕ :=
  let K := IntermediateField.adjoin π.F (d.model.centres.base '' {i}ᶜ)
  let E := IntermediateField.adjoin K {z}
  Module.finrank E (IntermediateField.adjoin E (d.arithmetic (π.model c) j : Set ℂ_[p]))

/-- Coordinates of an affine patch and the linear system used for testing poles. -/
structure DegreeChart (π : Projector G p) where
  C : AV.Chart π.A
  s : Finset C.R
  gen : Algebra.adjoin π.F (s : Set C.R) = ⊤

/-- Degrees tested by linear combinations of affine coordinates on one patch. -/
def tests (π : Projector G p) (j : ℕ) (i : Fin d.model.centres.m) (D : DegreeChart π)
    (g : D.C.R →ₐ[π.F] ℂ_[p]) : Set ℕ :=
  (fun r => d.sliceDegree π j i (g r)) '' (Submodule.span π.F (D.s : Set D.C.R) : Set D.C.R)

/-- The actual subgroup on which the degree is evaluated. -/
abbrev graphFixed (π : Projector G p) (j : ℕ) :=
  fixed (action π.A (d.arithmetic (π.model c) j))

section Orders

open Function

variable {F Ω R : Type} [Field F] [Field Ω] [Algebra F Ω] [CommRing R] [Algebra F R]

/-- An integer order on the subfield `L`, possibly weighted, trivial on `F`.
We set the order at zero to zero so its pole part is zero. Values outside
`L` play no role. -/
structure SliceOrder (L : IntermediateField F Ω) where
  ord : Ω → ℤ
  constant : ∀ a : F, ord (algebraMap F Ω a) = 0
  mul : ∀ {x y : Ω}, x ∈ L → y ∈ L → x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
  add : ∀ {x y : Ω}, x ∈ L → y ∈ L → x + y ≠ 0 → min (ord x) (ord y) ≤ ord (x + y)

variable {L : IntermediateField F Ω}

namespace SliceOrder

variable (v : SliceOrder L)

/-- The nonnegative pole order, including at zero. -/
def pole (z : Ω) : ℕ := (-v.ord z).toNat

private theorem pole_zero : v.pole 0 = 0 := by
  have h := v.constant 0
  rw [map_zero] at h
  simp [pole, h]

private theorem pole_add {x y : Ω} (hx : x ∈ L) (hy : y ∈ L) :
    v.pole (x + y) ≤ max (v.pole x) (v.pole y) := by
  by_cases h : x + y = 0
  · rw [h, v.pole_zero]
    exact Nat.zero_le _
  have := v.add hx hy h
  unfold pole
  omega

private theorem pole_smul (a : F) {x : Ω} (hx : x ∈ L) : v.pole (a • x) ≤ v.pole x := by
  by_cases ha : a = 0
  · rw [ha, zero_smul, v.pole_zero]
    exact Nat.zero_le _
  by_cases h : x = 0
  · rw [h, smul_zero]
  rw [Algebra.smul_def, pole, v.mul (L.algebraMap_mem a) hx ((map_ne_zero _).mpr ha) h,
    v.constant, zero_add]
  exact le_rfl

variable (g : R →ₐ[F] Ω) (hg : ∀ r, g r ∈ L)

/-- The elements satisfying one pole bound form a subspace. -/
private def bounded (b : ℕ) : Submodule F R where
  carrier := {r | v.pole (g r) ≤ b}
  zero_mem' := by simp [v.pole_zero]
  add_mem' := by
    intro r s hr hs
    change v.pole (g (r + s)) ≤ b
    rw [map_add]
    exact (v.pole_add (hg r) (hg s)).trans (max_le hr hs)
  smul_mem' := by
    intro a r hr
    change v.pole (g (a • r)) ≤ b
    rw [map_smul]
    exact (v.pole_smul a (hg r)).trans hr

/-- Largest pole part among the generators of a patch. -/
def maxPole (s : Finset R) : ℕ := s.sup fun r => v.pole (g r)

include hg in
private theorem pole_le_maxPole (s : Finset R) {r : R}
    (hr : r ∈ Submodule.span F (s : Set R)) : v.pole (g r) ≤ v.maxPole g s := by
  have h : Submodule.span F (s : Set R) ≤ v.bounded g hg (v.maxPole g s) :=
    Submodule.span_le.mpr fun _ hx => Finset.le_sup (f := fun t => v.pole (g t)) hx
  exact h hr

end SliceOrder

/-- Orders with finite support on each scalar and the product formula. -/
structure SlicePlaces (L : IntermediateField F Ω) where
  ι : Type
  place : ι → SliceOrder L
  finite : ∀ z ∈ L, HasFiniteSupport fun a => (place a).ord z
  product : ∀ z ∈ L, z ≠ 0 → ∑ᶠ a, (place a).ord z = 0

namespace SlicePlaces

variable (P : SlicePlaces L) (g : R →ₐ[F] Ω) (hg : ∀ r, g r ∈ L) (s : Finset R)

private theorem finite_pole {z : Ω} (hz : z ∈ L) :
    HasFiniteSupport fun a => (P.place a).pole z :=
  (P.finite z hz).fun_comp (g := fun n : ℤ => (-n).toNat) (by simp)

include hg

private theorem finite_maxPole :
    HasFiniteSupport fun a => (P.place a).maxPole g s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SliceOrder.maxPole, HasFiniteSupport]
  | @insert r s hr ih =>
    simp only [SliceOrder.maxPole, Finset.sup_insert]
    exact (P.finite_pole (hg r)).sup ih

/-- Avoid the proper subspaces where cancellation lowers a positive
maximum. The same linear combination then works at every place. -/
private theorem exists_full_poles [Infinite F] :
    ∃ r ∈ Submodule.span F (s : Set R), ∀ a, (P.place a).pole (g r) =
      (P.place a).maxPole g s := by
  let W := Submodule.span F (s : Set R)
  let b := fun a => (P.place a).maxPole g s
  have hb : (support b).Finite := P.finite_maxPole g hg s
  let := hb.fintype
  let bad (a : support b) : Submodule F W :=
    ((P.place a.val).bounded g hg (b a.val - 1)).comap W.subtype
  have proper (a : support b) : bad a ≠ ⊤ := by
    intro h
    have hle : b a.val ≤ b a.val - 1 := by
      apply Finset.sup_le
      intro r hr
      have : (⟨r, Submodule.subset_span hr⟩ : W) ∈ bad a := by rw [h]; trivial
      exact this
    exact (Nat.sub_one_lt (show b a.val ≠ 0 from a.property)).not_ge hle
  obtain ⟨r, hr⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad proper
  refine ⟨r.val, r.property, fun a => le_antisymm
    ((P.place a).pole_le_maxPole g hg s r.property) ?_⟩
  change b a ≤ (P.place a).pole (g r.val)
  by_contra! h
  exact hr ⟨a, ((Nat.zero_le _).trans_lt h).ne'⟩ (Nat.le_sub_one_of_lt h)

/-- On a single patch the sum of the maxima is attained by a test and
bounds every test. -/
private theorem greatest [Infinite F] (δ : Ω → ℕ)
    (hδ : ∀ z ∈ L, δ z = ∑ᶠ a, (P.place a).pole z) :
    IsGreatest ((fun r => δ (g r)) '' (Submodule.span F (s : Set R) : Set R))
      (∑ᶠ a, (P.place a).maxPole g s) := by
  obtain ⟨r, hr, he⟩ := P.exists_full_poles g hg s
  refine ⟨⟨r, hr, (hδ _ (hg r)).trans (finsum_congr he)⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  change δ (g t) ≤ _
  rw [hδ _ (hg t)]
  exact finsum_le_finsum (P.finite_pole (hg t)) (P.finite_maxPole g hg s)
    fun a => (P.place a).pole_le_maxPole g hg s ht

end SlicePlaces

private theorem sum_square {ι : Type} {x y u v : ι → ℕ} {e : ι → ℤ}
    (hx : HasFiniteSupport x) (hy : HasFiniteSupport y)
    (hu : HasFiniteSupport u) (hv : HasFiniteSupport v)
    (he : HasFiniteSupport e) (hz : ∑ᶠ a, e a = 0)
    (h : ∀ a, (u a : ℤ) + v a = 2 * ((x a : ℤ) + y a) + e a) :
    (∑ᶠ a, u a) + (∑ᶠ a, v a) = 2 * ((∑ᶠ a, x a) + (∑ᶠ a, y a)) := by
  have cast_sum {f : ι → ℕ} (hf : HasFiniteSupport f) :
      ((∑ᶠ a, f a : ℕ) : ℤ) = ∑ᶠ a, (f a : ℤ) :=
    (Nat.castAddMonoidHom ℤ).map_finsum hf
  have hd : HasFiniteSupport fun a => (2 : ℤ) * ↑(x a + y a) :=
    (hx.fun_add hy).fun_comp (g := fun n : ℕ => (2 : ℤ) * n) (by simp)
  have H : (∑ᶠ a, ((u a + v a : ℕ) : ℤ)) = ∑ᶠ a, ((2 : ℤ) * ↑(x a + y a) + e a) := by
    apply finsum_congr
    intro a
    simpa only [Nat.cast_add] using h a
  rw [finsum_add_distrib hd he, hz, add_zero, ← mul_finsum,
    ← cast_sum (hu.fun_add hv), ← cast_sum (hx.fun_add hy),
    finsum_add_distrib hu hv, finsum_add_distrib hx hy] at H
  exact_mod_cast H

end Orders

omit [IsAlgClosed k] in
/-- The chart values of a fixed point lie in the actual arithmetic field. -/
private theorem fixed_chart_mem (π : Projector G p) (j : ℕ) (D : DegreeChart π)
    (g : D.C.R →ₐ[π.F] ℂ_[p]) (hg : D.C.point g ∈ d.graphFixed π j) (r : D.C.R) :
    g r ∈ d.arithmetic (π.model c) j := by
  let L := d.arithmetic (π.model c) j
  apply (OAI.NumberTheory.Transcendence.Fields.fixed_iff_mem L (g r)).mp
  intro σ
  let τ := σ.restrictScalars π.F
  have ht : τ ∈ L.fixingSubgroup :=
    (L.mem_fixingSubgroup_iff τ).mpr fun z hz => σ.commutes ⟨z, hz⟩
  have he : π.A.map τ.toAlgHom (D.C.point g) = D.C.point g := hg ⟨τ, ht⟩
  rw [D.C.map_point] at he
  exact DFunLike.congr_fun (D.C.point_injective he) r

/-- A chart from a given family together with a presentation of the point. -/
structure ChartAt {π : Projector G p} (V : Set (DegreeChart π)) (x : π.A.Point ℂ_[p]) where
  D : DegreeChart π
  mem : D ∈ V
  g : D.C.R →ₐ[π.F] ℂ_[p]
  point : D.C.point g = x

/-- Local pole bound for this presentation. -/
def ChartAt.poles {π : Projector G p} {V : Set (DegreeChart π)} {x : π.A.Point ℂ_[p]}
    (X : ChartAt V x) {L : IntermediateField π.F ℂ_[p]} (v : SliceOrder L) : ℕ :=
  v.maxPole X.g X.D.s

omit [IsAlgClosed k] in
/-- **Open.** Proposition 11.1 (`prop:kummer2`), `eq:qform6`, local square
identity. Choose the ratio charts of a symmetric very ample embedding.
Compare the four denominator sections over the graph field by the square
isomorphism, giving one ratio `z`. Over each valuation ring properness
extends the points and generation by the sections identifies denominator
orders with the local maxima. This step needs further decomposition. -/
theorem symmetric_charts (π : Projector G p) :
    ∃ V : Set (DegreeChart π), (∀ x : π.A.Point ℂ_[p], Nonempty (ChartAt V x)) ∧
      ∀ (j : ℕ) (x y : d.graphFixed π j) (X : ChartAt V x.val) (Y : ChartAt V y.val)
        (A : ChartAt V (x + y).val) (B : ChartAt V (x - y).val),
        ∃ z ∈ d.arithmetic (π.model c) j, z ≠ 0 ∧
          ∀ v : SliceOrder (d.arithmetic (π.model c) j),
            (A.poles v : ℤ) + B.poles v = 2 * ((X.poles v : ℤ) + Y.poles v) + v.ord z := by
  sorry

section

open IntermediateField

/-- Exchange a parameter for `z`. Otherwise the tuple with `z` prepended
would be algebraically independent over `F`. -/
private theorem exists_algebraic_parameter {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω]
    (t : ι → Ω) {z : Ω} (hz : Transcendental F z)
    (ha : IsAlgebraic (adjoin F (Set.range t)) z) :
    ∃ i, IsAlgebraic (adjoin (adjoin F (t '' {i}ᶜ)) {z}) (t i) := by
  by_contra! h
  have hind : AlgebraicIndependent F (fun o : Option ι => o.elim z t) := by
    apply algebraicIndependent_of_set_of_finite {none}
    · rw [algebraicIndependent_singleton_iff (⟨none, rfl⟩ : ↥({none} : Set (Option ι)))]
      exact hz
    rintro s _ _ (_ | i) ho hi
    · exact (ho rfl).elim
    let K := adjoin F (t '' {i}ᶜ)
    let E := adjoin K {z}
    refine Transcendental.of_tower_top_of_subalgebra_le
      (B := (E.restrictScalars F).toSubalgebra) (Algebra.adjoin_le ?_) (h i)
    rintro _ ⟨_ | l, hl, rfl⟩
    · exact mem_adjoin_simple_self K z
    · have hli : l ≠ i := fun e => hi (e ▸ hl)
      exact E.algebraMap_mem ⟨t l, subset_adjoin F _ ⟨l, hli, rfl⟩⟩
  exact (AlgebraicIndependent.option_iff.mp hind).2 (isAlgebraic_adjoin_iff.mp ha)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] in
/-- Over any field over which the parameters are algebraic, the constants,
parameters and graph coordinates together generate a finite extension. -/
private theorem finite_adjoin_arithmetic (π : Projection G p) (j : ℕ)
    (E : IntermediateField π.F ℂ_[p]) (ht : ∀ i, IsAlgebraic E (d.model.centres.base i)) :
    FiniteDimensional E (adjoin E (d.arithmetic π j : Set ℂ_[p])) := by
  obtain ⟨s, hs⟩ : π.constants.FG := essFiniteType_iff.mp inferInstance
  rw [arithmetic, adjoin_adjoin_left, ← hs, ← adjoin_union, adjoin_adjoin_right]
  apply finiteDimensional_adjoin
  rintro x (hx | ⟨i, rfl⟩ | ⟨l, rfl⟩)
  · have hc : x ∈ π.constants := hs ▸ subset_adjoin π.F _ hx
    have ha := mem_algebraicClosure_iff.mp (le_algebraicClosure π.F _ π.constants hc)
    exact (ha.tower_top E).isIntegral
  · exact (ht i).isIntegral
  · have hx := d.model.centres.point_algebraic (algebraicClosure E ℂ_[p])
      (fun i => ⟨⟨_, mem_algebraicClosure_iff.mpr (ht i)⟩, rfl⟩) j l
    exact (hx.restrictScalars E).isIntegral

/-- Proposition 11.1 (`prop:kummer2`), `eq:qform6`, detecting constants on
the arithmetic graph. If `z` is transcendental, exchange makes the omitted
parameter algebraic over the other parameters and `z`. The graph then
has positive finite degree on that slice. -/
theorem constant_of_sliceDegree_zero (π : Projector G p) (j : ℕ) (z : ℂ_[p])
    (hz : z ∈ d.arithmetic (π.model c) j) (h : ∀ i, d.sliceDegree π j i z = 0) :
    z ∈ algebraicClosure π.F ℂ_[p] := by
  rw [mem_algebraicClosure_iff]
  by_contra htr
  let t := d.model.centres.base
  let L := d.arithmetic (π.model c) j
  let B := adjoin π.F (Set.range t)
  have ha : IsAlgebraic B z := by
    have : FiniteDimensional B (adjoin B (L : Set ℂ_[p])) :=
      d.finite_adjoin_arithmetic (π.model c) j B fun i =>
        isAlgebraic_algebraMap (⟨t i, subset_adjoin π.F _ ⟨i, rfl⟩⟩ : B)
    exact (isAlgebraic_adjoin_iff_isAlgebraic B ℂ_[p] (S := L)).mp
      (Algebra.IsAlgebraic.of_finite B (adjoin B (L : Set ℂ_[p]))) z hz
  obtain ⟨i, hi⟩ := exists_algebraic_parameter t htr ha
  let K := adjoin π.F (t '' {i}ᶜ)
  let E := adjoin K {z}
  have ht (l) : IsAlgebraic E (t l) := by
    by_cases hl : l = i
    · exact hl ▸ hi
    · exact isAlgebraic_algebraMap
        (⟨t l, E.algebraMap_mem ⟨t l, subset_adjoin π.F _ ⟨l, hl, rfl⟩⟩⟩ : E)
  have : FiniteDimensional E (adjoin E (L : Set ℂ_[p])) :=
    d.finite_adjoin_arithmetic (π.model c) j (E.restrictScalars π.F) ht
  exact (Module.finrank_pos (R := E) (M := adjoin E (L : Set ℂ_[p]))).ne' (h i)

end

section

open AlgebraicGeometry CategoryTheory PrimeSpectrum Topology

-- Plot.exists_formula chooses its own patch. Here the generator list is prescribed.
private theorem formula_on_chart {F R Ω : Type} [Field F] [CommRing R] [Field Ω]
    [Algebra F R] [Algebra F Ω] {A : AbVar F} (C : AV.Chart A) (s : Finset C.R)
    (x : A.Point R) (q₀ : R →ₐ[F] Ω) (h : ∃ g : C.R →ₐ[F] Ω, C.point g = A.map q₀ x) :
    ∃ (r : R) (b : s → R) (e : s → ℕ), q₀ r ≠ 0 ∧
      ∀ q : R →ₐ[F] Ω, q r ≠ 0 → ∃ g : C.R →ₐ[F] Ω, C.point g = A.map q x ∧
        ∀ a : s, g a = q (b a) / q (r ^ e a) := by
  let v := Additive.toMul x
  let z : PrimeSpectrum R := ⟨RingHom.ker q₀, RingHom.ker_isPrime q₀⟩
  have hm : v.left z ∈ Set.range C.inclusion.left := by
    obtain ⟨g, hg⟩ := h
    refine ⟨AV.Chart.support g, ?_⟩
    rw [← AV.Chart.point_image, hg]
    change v.left (PrimeSpectrum.comap q₀.toRingHom (default : PrimeSpectrum Ω)) = _
    rw [show (default : PrimeSpectrum Ω) = ⟨⊥, inferInstance⟩ from Subsingleton.elim _ _]
    rfl
  have ho : v.left ⁻¹' Set.range C.inclusion.left ∈ 𝓝 z :=
    (C.inclusion.left.isOpenEmbedding.isOpen_range.preimage v.left.continuous).mem_nhds hm
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp ho
  let l : R →ₐ[F] Localization.Away r := IsScalarTower.toAlgHom F R _
  have hd : Set.range (specMap l ≫ v).left ⊆ Set.range C.inclusion.left := by
    rintro _ ⟨u, rfl⟩
    apply hsub
    intro h
    change algebraMap R (Localization.Away r) r ∈ u.asIdeal at h
    exact u.isPrime.ne_top (u.asIdeal.eq_top_of_isUnit_mem h
      (IsLocalization.Away.algebraMap_isUnit _))
  obtain ⟨f, hf⟩ := lift_spec_patch C.inclusion (specMap l ≫ v) hd
  choose e b he using fun a : s => IsLocalization.Away.surj r (f a)
  refine ⟨r, b, e, (mem_basicOpen r z).mp hr, fun q hq => ?_⟩
  have hu : ∀ y : Submonoid.powers r, IsUnit (q y) := by
    rintro ⟨_, m, rfl⟩
    exact (map_pow q r m).symm ▸ (isUnit_iff_ne_zero.mpr hq).pow m
  let q' : Localization.Away r →ₐ[F] Ω := IsLocalization.liftAlgHom hu
  have hl : q'.comp l = q := by
    ext z
    exact IsLocalization.lift_eq (g := q.toRingHom) hu _
  refine ⟨q'.comp f, ?_, fun a => ?_⟩
  · change Additive.ofMul (specMap (q'.comp f) ≫ C.inclusion) =
      Additive.ofMul (specMap q ≫ v)
    rw [specMap_comp, Category.assoc, hf, ← Category.assoc, ← specMap_comp, hl]
  · have h : f a * l r ^ e a = l (b a) := he a
    rw [map_pow, eq_div_iff (pow_ne_zero _ hq), ← hl, AlgHom.comp_apply,
      AlgHom.comp_apply, AlgHom.comp_apply, ← map_pow, ← map_mul, h]

omit [IsAlgClosed k] in
private theorem projected_formula (π : Projector G p) (v : LogBound.Projection.ring π.A ℂ_[p])
    (D : DegreeChart π) (hD : ∃ g : D.C.R →ₐ[π.F] ℂ_[p],
      D.C.point g = v.val (π.point (w.chart.point ((completion k p).comp w.f)))) :
    ∃ (b r : D.s → w.chart.R), ∀ᶠ j in atTop,
      ∃ (q : w.chart.R →ₐ[k] ℂ_[p]) (g : D.C.R →ₐ[π.F] ℂ_[p]),
        (∀ a : c.s, q a = d.model.point j (.inl (.inl a))) ∧
        D.C.point g = v.val (d.projected (π.model c) j) ∧
        ∀ a : D.s, g a = q (b a) / q (r a) := by
  obtain ⟨f, hf⟩ := (show Represented v.val from v.property)
  let : Algebra π.F w.chart.R := Projector.base π w.chart
  let x : π.A.Point w.chart.R := Additive.ofMul (Additive.toMul (π.plot w.chart) ≫ f)
  have hx (q : w.chart.R →ₐ[k] ℂ_[p]) :
      π.A.map (π.restrict w.chart q) x = v.val (π.point (w.chart.point q)) := by
    rw [← π.apply_plot w.chart]
    apply Additive.toMul.injective
    refine Eq.trans ?_ (hf _).symm
    exact (Category.assoc (specMap (π.restrict w.chart q))
      (Additive.toMul (π.plot w.chart)) f).symm
  rw [← hx] at hD
  obtain ⟨r, b, e, hr, he⟩ := formula_on_chart D.C D.s x _ hD
  refine ⟨b, fun a => r ^ e a, ?_⟩
  filter_upwards [d.regular (r := r) hr] with j hj
  obtain ⟨q, hq, hne, ha⟩ := hj
  obtain ⟨g, hg, hb⟩ := he (π.restrict w.chart q) hne
  rw [hx, hq] at hg
  exact ⟨q, g, ha, hg, hb⟩

end

section

open IntermediateField

omit [IsAlgClosed k] in
private theorem sliceDegree_algebraic (π : Projector G p) (j : ℕ) (i : Fin d.model.centres.m)
    (z : ℂ_[p]) (hz : IsAlgebraic (adjoin π.F (d.model.centres.base '' {i}ᶜ)) z) :
    d.sliceDegree π j i z = 0 := by
  let K := adjoin π.F (d.model.centres.base '' {i}ᶜ)
  let E := adjoin K {z}
  let L := d.arithmetic (π.model c) j
  have ht : Transcendental K (d.model.centres.base i) :=
    transcendental_adjoin_iff.mpr ((d.model.centres.independent π.F).transcendental_adjoin
      (s := {i}ᶜ) (by simp))
  have hm : d.model.centres.base i ∈ L := by
    unfold L arithmetic
    rw [adjoin_adjoin_left]
    exact (show adjoin π.F _ ≤ _ from le_sup_right)
      (subset_adjoin π.F _ (.inl ⟨i, rfl⟩))
  by_contra hn
  have : FiniteDimensional E (adjoin E (L : Set ℂ_[p])) :=
    .of_finrank_pos (Nat.pos_of_ne_zero hn)
  have : FiniteDimensional K E := adjoin.finiteDimensional hz.isIntegral
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  have ha := (isAlgebraic_adjoin_iff_isAlgebraic E ℂ_[p] (S := L)).mp
    (Algebra.IsAlgebraic.of_finite E (adjoin E (L : Set ℂ_[p]))) _ hm
  exact ht (ha.restrictScalars K)

private theorem simple_degree_le {F E Ω : Type} [Field F] [Field E] [Field Ω]
    [Algebra F E] [Algebra F Ω] [Algebra E Ω] [IsScalarTower F E Ω]
    {z : Ω} (hz : IsAlgebraic F z) :
    Module.finrank E (adjoin E {z}) ≤ (minpoly F z).natDegree := by
  rw [adjoin.finrank (hz.tower_top E).isIntegral]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower F E z)
    ((minpoly.monic hz.isIntegral).map (algebraMap F E)).ne_zero).trans
      Polynomial.natDegree_map_le

private theorem finrank_adjoin_union (E : Type) {Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    (S U : Set Ω) :
    Module.finrank E (adjoin E (S ∪ U)) =
      Module.finrank E (adjoin E S) * Module.finrank (adjoin E S) (adjoin (adjoin E S) U) := by
  rw [← adjoin_adjoin_left]
  exact (Module.finrank_mul_finrank E (adjoin E S) (adjoin (adjoin E S) U)).symm

/-- Compute the degree over a simple subfield of `K(S)` in the ambient field. -/
private theorem finrank_over_simple {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (S : Set Ω) (a : adjoin K S) :
    Module.finrank (adjoin K {a}) (adjoin K S) =
      Module.finrank (adjoin K {a.val}) (adjoin (adjoin K {a.val}) S) := by
  have h : (adjoin (adjoin K {a.val}) S).restrictScalars K = adjoin K S := by
    rw [adjoin_adjoin_left, adjoin_union, sup_eq_right.mpr (adjoin_simple_le_iff.mpr a.property)]
  let i : adjoin K {a} ≃ₐ[K] adjoin K {a.val} :=
    (liftAlgEquiv _).trans (equivOfEq (lift_adjoin_simple K (adjoin K S) a))
  let j : adjoin K S ≃+* adjoin (adjoin K {a.val}) S := (equivOfEq h.symm).toRingEquiv
  exact Algebra.finrank_eq_of_equiv_equiv i.toRingEquiv j (RingHom.ext fun _ => rfl)

/-- If `K(S)` is finite over the parameter field, a transcendental element
of `K(S)` can replace the parameter. -/
private theorem finite_over_simple {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (S : Set Ω) (t : Ω)
    (hf : ∀ E : IntermediateField K Ω, IsAlgebraic E t → FiniteDimensional E (adjoin E S))
    {a : Ω} (ha : a ∈ adjoin K S) (htr : Transcendental K a) :
    FiniteDimensional (adjoin K {a}) (adjoin (adjoin K {a}) S) := by
  let B := adjoin K {t}
  have : FiniteDimensional B (adjoin B (adjoin K S : Set Ω)) := by
    rw [adjoin_adjoin_right]
    exact hf B (isAlgebraic_algebraMap (⟨t, mem_adjoin_simple_self K t⟩ : B))
  have halg := (isAlgebraic_adjoin_iff_isAlgebraic B Ω (S := adjoin K S)).mp
    (Algebra.IsAlgebraic.of_finite B (adjoin B (adjoin K S : Set Ω))) a ha
  let v : Unit → Ω := fun _ => t
  obtain ⟨i, hi⟩ := exists_algebraic_parameter v htr (by
    rw [show Set.range v = {t} from Set.range_const]
    exact halg)
  change IsAlgebraic ((adjoin (adjoin K (v '' {i}ᶜ)) {a}).restrictScalars K) t at hi
  have he : ({i}ᶜ : Set Unit) = ∅ := by ext j; simp [Subsingleton.elim j i]
  apply hf
  rwa [adjoin_adjoin_left, he, Set.image_empty, Set.empty_union] at hi

/-- Adjoining the two inputs after the graph preserves finiteness. -/
private theorem finite_adjoin_graph_pair {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (L E : IntermediateField F Ω) {x y : Ω} (hx : IsAlgebraic L x) (hy : IsAlgebraic L y)
    (hf : FiniteDimensional E (adjoin E (L : Set Ω))) :
    FiniteDimensional E (adjoin E ((L : Set Ω) ∪ {x, y})) := by
  let T := adjoin E (L : Set Ω)
  let : Algebra L T := (inclusion (show L ≤ T.restrictScalars F from subset_adjoin E _)).toAlgebra
  have : IsScalarTower L T Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional T (adjoin T {x, y}) :=
    finiteDimensional_adjoin_pair (hx.tower_top T).isIntegral (hy.tower_top T).isIntegral
  apply FiniteDimensional.of_finrank_pos
  rw [finrank_adjoin_union]
  exact Nat.mul_pos Module.finrank_pos Module.finrank_pos

/-- Over a field already containing `x`, the only additional cost beyond
the graph is the degree of `y`, which can only decrease under base change. -/
private theorem finrank_adjoin_graph_le {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (L E : IntermediateField F Ω) {x y : Ω} (hx : x ∈ E) (hy : IsAlgebraic L y) :
    Module.finrank E (adjoin E ((L : Set Ω) ∪ {x, y})) ≤
      Module.finrank L (adjoin L {y}) * Module.finrank E (adjoin E (L : Set Ω)) := by
  have h : adjoin E {x} = ⊥ := adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨⟨x, hx⟩, rfl⟩)
  rw [adjoin_union, ← Set.singleton_union, adjoin_union, h, sup_eq_right.mpr bot_le, ← adjoin_union,
    finrank_adjoin_union, mul_comm, adjoin.finrank hy.isIntegral]
  let T := adjoin E (L : Set Ω)
  let : Algebra L T := (inclusion (show L ≤ T.restrictScalars F from subset_adjoin E _)).toAlgebra
  have : IsScalarTower L T Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Nat.mul_le_mul_right _ (simple_degree_le (E := T) hy)

/-- Apply the pole inequality inside the common field, then compute all
three degrees in the ambient field. -/
private theorem finrank_adjoin_add_mul_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (S : Set Ω) (hf : ∀ a ∈ adjoin K S, Transcendental K a →
      FiniteDimensional (adjoin K {a}) (adjoin (adjoin K {a}) S))
    {x y z : Ω} (hx : x ∈ adjoin K S) (hy : y ∈ adjoin K S) (hz : z ∈ adjoin K S)
    (he : z = x + y ∨ z = x * y) (ht : Transcendental K z) :
    Module.finrank (adjoin K {z}) (adjoin (adjoin K {z}) S) ≤
      Module.finrank (adjoin K {x}) (adjoin (adjoin K {x}) S) +
      Module.finrank (adjoin K {y}) (adjoin (adjoin K {y}) S) := by
  let M := adjoin K S
  let X : M := ⟨x, hx⟩
  let Y : M := ⟨y, hy⟩
  let Z : M := ⟨z, hz⟩
  have hfin (a : M) (ha : Transcendental K a) : FiniteDimensional (adjoin K {a}) M := by
    have := hf a.val a.property (fun h => ha (IntermediateField.isAlgebraic_iff.mpr h))
    apply FiniteDimensional.of_finrank_pos
    rw [finrank_over_simple]
    exact Module.finrank_pos
  have he' : Z = X + Y ∨ Z = X * Y := he.imp Subtype.ext Subtype.ext
  have ht' : Transcendental K Z := fun h => ht (IntermediateField.isAlgebraic_iff.mp h)
  have h := PoleDegree.finrank_add_mul_le (hfin X) (hfin Y) he' ht'
  rw [finrank_over_simple, finrank_over_simple, finrank_over_simple] at h
  exact h

omit [IsAlgClosed k] in
/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`.
On one parameter curve, work in the compositum of two finite extensions
of the arithmetic graph. Bound pole orders of sums and products there,
then account for the two degrees of pullback. -/
theorem sliceDegree_add_mul_le (π : Projector G p) (j : ℕ) (i : Fin d.model.centres.m)
    (x y z : ℂ_[p]) (hx : IsAlgebraic (d.arithmetic (π.model c) j) x)
    (hy : IsAlgebraic (d.arithmetic (π.model c) j) y) (hz : z = x + y ∨ z = x * y) :
    let L := d.arithmetic (π.model c) j
    d.sliceDegree π j i z ≤ Module.finrank L (adjoin L {y}) * d.sliceDegree π j i x +
      Module.finrank L (adjoin L {x}) * d.sliceDegree π j i y := by
  intro L
  let t := d.model.centres.base
  let K := adjoin π.F (t '' {i}ᶜ)
  by_cases ht : IsAlgebraic K z
  · rw [d.sliceDegree_algebraic π j i z ht]
    exact Nat.zero_le _
  let S := (L : Set ℂ_[p]) ∪ {x, y}
  let M := adjoin K S
  have hf (E : IntermediateField K ℂ_[p]) (hi : IsAlgebraic E (t i)) :
      FiniteDimensional E (adjoin E S) := by
    refine finite_adjoin_graph_pair L (E.restrictScalars π.F) hx hy
      (d.finite_adjoin_arithmetic (π.model c) j (E.restrictScalars π.F) ?_)
    intro l
    by_cases hl : l = i
    · exact hl ▸ hi
    · exact isAlgebraic_algebraMap
        (⟨t l, E.algebraMap_mem ⟨t l, subset_adjoin π.F _ ⟨l, hl, rfl⟩⟩⟩ : E)
  have hfin (a : ℂ_[p]) (ha : a ∈ M) := finite_over_simple S (t i) hf ha
  have hX : x ∈ M := subset_adjoin K S (.inr (Set.mem_insert x {y}))
  have hY : y ∈ M := subset_adjoin K S (.inr (Set.mem_insert_of_mem x rfl))
  have hZ : z ∈ M := by
    rcases hz with rfl | rfl
    · exact M.add_mem hX hY
    · exact M.mul_mem hX hY
  have := hfin z hZ ht
  refine (finrank_le_of_le_right (adjoin.mono (adjoin K {z}) (L : Set ℂ_[p]) S
    Set.subset_union_left)).trans ((finrank_adjoin_add_mul_le S hfin hX hY hZ hz ht).trans
      (Nat.add_le_add ?_ ?_))
  · exact finrank_adjoin_graph_le L ((adjoin K {x}).restrictScalars π.F)
      (mem_adjoin_simple_self K x) hy
  · unfold S
    rw [Set.pair_comm x y]
    exact finrank_adjoin_graph_le L ((adjoin K {y}).restrictScalars π.F)
      (mem_adjoin_simple_self K y) hx

section

open MvPolynomial OAI.NumberTheory.Transcendence.Arith.Elim

/-- Specializing at independent parameters preserves a nonzero coefficient.
The resulting equation bounds the degree over any field containing them. -/
private theorem specialized_degree_le {ι E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    {t : ι → Ω} (ht : AlgebraicIndependent ℤ t)
    (hm : ∀ l, t l ∈ Set.range (algebraMap E Ω))
    {P : MvPolynomial (Option ι) ℤ} (hP : P ≠ 0) {z : Ω}
    (hz : (atTuple t P).IsRoot z) :
    Module.finrank E (adjoin E {z}) ≤ P.totalDegree := by
  choose b hb using hm
  have he : (atTuple b P).map (algebraMap E Ω) = atTuple t P := by
    ext r
    rw [Polynomial.coeff_map, coeff_atTuple, coeff_atTuple, ← aeval_algebraMap_apply,
      show algebraMap E Ω ∘ b = t from funext hb]
  have hn : atTuple t P ≠ 0 := by
    rw [atTuple_eq_map, Ne, ← Polynomial.map_zero ((aeval (R := ℤ) t).toRingHom)]
    have hp : optionEquivLeft ℤ ι P ≠ 0 := by simpa using hP
    exact fun h => hp (Polynomial.map_injective _ ht h)
  have hb' : atTuple b P ≠ 0 := fun h => hn (by rw [← he, h, Polynomial.map_zero])
  have hr : Polynomial.aeval z (atTuple b P) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, he]
    exact hz
  have ha : IsAlgebraic E z := ⟨_, hb', hr⟩
  rw [adjoin.finrank ha.isIntegral]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd E z hr) hb').trans (natDegree_atTuple b P)

/-- Exchange the last variable of a sheet equation with the missing parameter. -/
private theorem exchange_degree_le {ι F Ω : Type} [Field F] [CharZero F] [Field Ω] [Algebra F Ω]
    {t : ι → Ω} (ht : AlgebraicIndependent F t) (i : ι) {z : Ω}
    (hz : Transcendental (adjoin F (t '' {i}ᶜ)) z)
    (E : IntermediateField (adjoin F (t '' {i}ᶜ)) Ω) (hm : z ∈ E)
    {P : MvPolynomial (Option ι) ℤ} (hP : P ≠ 0) (hr : (atTuple t P).IsRoot z) :
    Module.finrank E (adjoin E {t i}) ≤ P.totalDegree := by
  classical
  let b := Function.update t i z
  have hb (l : ι) (h : l ≠ i) : b l = t l := Function.update_of_ne h _ _
  have hi : b i = z := Function.update_self _ _ _
  have hind : AlgebraicIndependent F b := by
    apply (AlgebraicIndependent.iff_transcendental_adjoin_image i).mpr
    constructor
    · rw [show (fun l : {l // l ≠ i} => b l) = (fun l : {l // l ≠ i} => t l) from
        funext (fun l => hb l l.property)]
      exact (AlgebraicIndependent.iff_transcendental_adjoin_image i |>.mp ht).1
    · rw [hi, show b '' {i}ᶜ = t '' {i}ᶜ from Set.image_congr fun l hl => hb l hl]
      exact transcendental_adjoin_iff.mp hz
  let σ := Equiv.swap (none : Option ι) (some i)
  have hs : snoc b (t i) ∘ σ = snoc t z := by
    funext l
    cases l with
    | none => simp [σ, snoc, hi]
    | some l =>
      by_cases h : l = i
      · subst l; simp [σ, snoc]
      · simp [σ, Equiv.swap_apply_def, snoc, h, hb l h]
  refine le_trans (specialized_degree_le (E := E)
    (hind.restrictScalars (Int.cast_injective (α := F))) ?_
    (mt (rename_eq_zero_iff_of_injective P σ.injective).mp hP) ?_)
    (totalDegree_rename_le σ P)
  · intro l
    by_cases h : l = i
    · rw [h, hi]; exact ⟨⟨z, hm⟩, rfl⟩
    · rw [hb l h]
      exact ⟨⟨t l, E.algebraMap_mem ⟨t l, subset_adjoin F _ ⟨l, h, rfl⟩⟩⟩, rfl⟩
  · rw [Polynomial.IsRoot, eval_atTuple, aeval_rename, hs, ← eval_atTuple]
    exact hr

end

section

open Approximation

variable {ι : Type} [Fintype ι] {x : ι → ℂ_[p]}

/-- One coordinate already lies in the base field. Count the other roots
only after the base contains all the parameters. -/
private theorem remaining_roots_degree (s : Centres x) (j : ℕ) (a : ι)
    (E : Type) [Field E] [Algebra E ℂ_[p]]
    (ht : ∀ l, s.base l ∈ Set.range (algebraMap E ℂ_[p]))
    (ha : s.point j a ∈ Set.range (algebraMap E ℂ_[p])) :
    s.family.H j * Module.finrank E (adjoin E (Set.range (s.point j))) ≤
      s.family.H j ^ Fintype.card ι := by
  classical
  let v : {l // l ≠ a} → ℂ_[p] := fun l => s.point j l
  have he : adjoin E (Set.range (s.point j)) = adjoin E (Set.range v) := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro _ ⟨l, rfl⟩
      by_cases h : l = a
      · obtain ⟨b, hb⟩ := ha
        rw [h, ← hb]
        exact IntermediateField.algebraMap_mem _ _
      · exact subset_adjoin E _ ⟨⟨l, h⟩, rfl⟩
    · exact adjoin.mono _ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨l.val, rfl⟩)
  rw [he]
  refine (Nat.mul_le_mul_left _ (tuple_degree v (s.family.H j) ?_)).trans ?_
  · choose b hb using ht
    intro l
    have hi := coordinate_algebraic s.family E b hb j (some l.val)
    have := adjoin.finiteDimensional hi.isIntegral
    have hm : v l ∈ adjoin E {s.family.w j (some l.val)} :=
      div_mem (mem_adjoin_simple_self _ _) (pow_mem (IntermediateField.natCast_mem _ _) _)
    exact (finrank_le_of_le_right (adjoin_simple_le_iff.mpr hm)).trans
      (coordinate_degree s.family E b hb j (some l.val))
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right (s.family.hH j)
      (Fintype.card_subtype_lt (p := fun l => l ≠ a) (x := a) (by simp))

set_option maxHeartbeats 400000 in
/-- Undo the normalization to exchange a nonconstant coordinate for the
missing parameter. -/
private theorem parameter_degree (s : Centres x) (F : Type) [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [Algebra F ℂ_[p]] (j : ℕ) (i : Fin s.m) (a : ι)
    (ha : Transcendental (adjoin F (s.base '' {i}ᶜ)) (s.point j a)) :
    let E := adjoin (adjoin F (s.base '' {i}ᶜ)) {s.point j a}
    Module.finrank E (adjoin E {s.base i}) ≤ s.family.H j := by
  let K := adjoin F (s.base '' {i}ᶜ)
  intro E
  have hw : Transcendental K (s.family.w j (some a)) := by
    intro h
    apply ha
    rw [Centres.point, recover, div_eq_mul_inv]
    exact h.mul ((isAlgebraic_natCast p).pow s.b).inv
  have hm : s.family.w j (some a) ∈ E := by
    have h : s.point j a ∈ E := mem_adjoin_simple_self _ _
    have h' := E.mul_mem h (pow_mem (IntermediateField.natCast_mem E p) s.b)
    rwa [Centres.point, recover, div_mul_cancel₀ _ (factor_ne p s.b)] at h'
  obtain ⟨P, hp, _, hn, hr, _⟩ := (s.family.sheet j).root (some a)
  change (OAI.NumberTheory.Transcendence.Arith.Elim.atTuple s.base P).IsRoot
    (s.family.w j (some a)) at hr
  -- The sheet uses the integer algebra induced from the completion.
  have hℤ : (inferInstance : Algebra ℤ ℂ_[p]) = Ring.toIntAlgebra ℂ_[p] :=
    Subsingleton.elim _ _
  refine (exchange_degree_le (s.independent F) i hw E hm hn ?_).trans hp
  rw [← hℤ]
  exact hr

/-- On a nonconstant slice, adjoining the parameters costs one sheet
degree, in place of the degree of the chosen root. -/
private theorem sheet_slice_degree (s : Centres x) (F : Type) [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [Algebra F ℂ_[p]] (j : ℕ) (i : Fin s.m) (a : ι)
    (ha : Transcendental (adjoin F (s.base '' {i}ᶜ)) (s.point j a)) :
    let E := adjoin (adjoin F (s.base '' {i}ᶜ)) {s.point j a}
    Module.finrank E (adjoin E (Set.range s.base ∪ Set.range (s.point j))) ≤
      s.family.H j ^ Fintype.card ι := by
  intro E
  let T := adjoin E (Set.range s.base)
  have ht : T = adjoin E {s.base i} := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro _ ⟨l, rfl⟩
      by_cases h : l = i
      · rw [h]; exact mem_adjoin_simple_self _ _
      · exact IntermediateField.algebraMap_mem _ (⟨s.base l, E.algebraMap_mem
          ⟨s.base l, subset_adjoin F _ ⟨l, h, rfl⟩⟩⟩ : E)
    · exact adjoin_simple_le_iff.mpr (subset_adjoin E _ ⟨i, rfl⟩)
  have hd : Module.finrank E T ≤ s.family.H j := by
    rw [ht]
    exact parameter_degree s F j i a ha
  rw [finrank_adjoin_union]
  refine (Nat.mul_le_mul_right _ hd).trans (remaining_roots_degree s j a T ?_ ?_)
  · exact fun l => ⟨⟨s.base l, subset_adjoin E _ ⟨l, rfl⟩⟩, rfl⟩
  · have hm : s.point j a ∈ E := mem_adjoin_simple_self _ _
    exact ⟨⟨s.point j a, T.algebraMap_mem ⟨_, hm⟩⟩, rfl⟩

end

/-- Adjoining the fixed constants after base change costs at most their
original degree, by the primitive element theorem. -/
private theorem with_constants_degree {F Ω : Type} [Field F] [CharZero F] [Field Ω] [Algebra F Ω]
    (B E : IntermediateField F Ω) [FiniteDimensional F B] (S : Set Ω) :
    Module.finrank E (adjoin E (↑(B ⊔ adjoin F S) : Set Ω)) ≤
      Module.finrank F B * Module.finrank E (adjoin E S) := by
  obtain ⟨b, hb⟩ := Field.exists_primitive_element F B
  have he : adjoin F {(b : Ω)} = B := by
    simpa only [lift_adjoin_simple, IntermediateField.lift_top] using congrArg lift hb
  have ha : IsAlgebraic F (b : Ω) :=
    mem_algebraicClosure_iff.mp (le_algebraicClosure F _ B b.property)
  rw [← he, ← adjoin_union, adjoin_adjoin_right, adjoin_union, adjoin.finrank ha.isIntegral]
  exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ (simple_degree_le ha))

omit [IsAlgClosed k] in
/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`.
Exchange a nonconstant source generator for the missing parameter in
its sheet relation, then adjoin the other roots. -/
theorem generator_slice_bound (π : Projector G p) (a : c.s) :
    ∃ C : ℕ, ∀ j i, d.sliceDegree π j i (d.model.point j (.inl (.inl a))) ≤
      C * d.model.centres.family.H j ^
        Fintype.card (((c.s ⊕ c.t) ⊕ Fin n) ⊕ d.model.params) := by
  let B : IntermediateField π.F ℂ_[p] := (π.model c).constants
  have : FiniteDimensional π.F B := (π.model c).finiteConstants
  refine ⟨Module.finrank π.F B, fun j i => ?_⟩
  let s := d.model.centres
  let K := adjoin π.F (s.base '' {i}ᶜ)
  let z := d.model.point j (.inl (.inl a))
  by_cases hz : IsAlgebraic K z
  · rw [d.sliceDegree_algebraic π j i _ hz]
    exact Nat.zero_le _
  let E := adjoin K {z}
  unfold sliceDegree arithmetic
  rw [adjoin_adjoin_left]
  exact (with_constants_degree B (E.restrictScalars π.F)
    (Set.range s.base ∪ Set.range (s.point j))).trans
    (Nat.mul_le_mul_left _ (sheet_slice_degree s π.F j i (.inl (.inl (.inl a))) hz))

end

section

open IntermediateField WeilCurves.FunctionField

/-- For the curve calculation in Proposition 11.1 (`eq:qform6`), write
the degree of a divisor as a sum over all places. -/
private theorem weighted_sum {K M : Type} [Field K] [Field M] [Algebra K M]
    (D : Divisor K M) : ∑ᶠ P, D P * (P.deg : ℤ) = D.deg :=
  finsum_eq_finsetSum_of_support_subset _ (s := D.support) fun _ h =>
    Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul h)

/-- Proposition 11.1 (`eq:qform6`). Restrict the orders of the function
field to `L`, counting each place with its residue degree. The sum of
pole parts is the polar divisor degree. -/
private theorem weighted_places {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (K L : IntermediateField F Ω) [PerfectField K] [IsFunctionField K (adjoin K (L : Set Ω))] :
    ∃ S : SlicePlaces L, ∀ (z : Ω) (hz : z ∈ L),
      ((∑ᶠ a, (S.place a).pole z : ℕ) : ℤ) =
        (Divisor.polarDivisor K (⟨z, subset_adjoin K _ hz⟩ : adjoin K (L : Set Ω))).deg := by
  classical
  let M := adjoin K (L : Set Ω)
  let lift (z : Ω) : M := if hz : z ∈ L then ⟨z, subset_adjoin K _ hz⟩ else 0
  have val {z : Ω} (hz : z ∈ L) : (lift z).val = z := by simp [lift, hz]
  have lift_ne {z : Ω} (hz : z ∈ L) (hn : z ≠ 0) : lift z ≠ 0 :=
    fun e => hn ((val hz).symm.trans (congrArg Subtype.val e))
  let place (P : Place K M) : SliceOrder L := {
    ord := fun z => P.ord (lift z) * P.deg
    constant := by
      intro a
      have h : lift (algebraMap F Ω a) = algebraMap K M (algebraMap F K a) :=
        Subtype.ext (val (L.algebraMap_mem a))
      rw [h, P.ord_algebraMap_base, zero_mul]
    mul := by
      intro x y hx hy hnx hny
      have h : lift (x * y) = lift x * lift y := Subtype.ext (by
        rw [val (L.mul_mem hx hy), IntermediateField.coe_mul, val hx, val hy])
      rw [h, P.ord_mul (lift_ne hx hnx) (lift_ne hy hny), add_mul]
    add := by
      intro x y hx hy hn
      have h : lift (x + y) = lift x + lift y := Subtype.ext (by
        rw [val (L.add_mem hx hy), IntermediateField.coe_add, val hx, val hy])
      have ne : lift x + lift y ≠ 0 := h ▸ lift_ne (L.add_mem hx hy) hn
      rw [h, ← min_mul_of_nonneg _ _ (Int.natCast_nonneg P.deg)]
      exact mul_le_mul_of_nonneg_right (P.min_le_ord_add ne) (Int.natCast_nonneg _) }
  let S : SlicePlaces L := {
    ι := Place K M
    place := place
    finite := fun z _ =>
      (Divisor.div K (lift z)).hasFiniteSupport.mul_left (fun P => (P.deg : ℤ))
    product := fun z _ _ =>
      (weighted_sum (Divisor.div K (lift z))).trans (Divisor.deg_div (lift z)) }
  refine ⟨S, fun z hz => ?_⟩
  have he : (⟨z, subset_adjoin K _ hz⟩ : M) = lift z := Subtype.ext (val hz).symm
  rw [he, ← weighted_sum]
  refine ((Nat.castAddMonoidHom ℤ).map_finsum (S.finite_pole hz)).trans (finsum_congr ?_)
  intro P
  change ((-(P.ord (lift z) * (P.deg : ℤ))).toNat : ℤ) = _
  rw [Divisor.polarDivisor_apply, max_mul_of_nonneg _ _ (Int.natCast_nonneg _), zero_mul, neg_mul]
  omega

omit [IsAlgClosed k] in
/-- Proposition 11.1 (`prop:kummer2`), `eq:qform6`, scalar degrees on one
parameter curve. The omitted parameter exhibits a one-variable function
field. The polar divisor of a nonconstant scalar has degree `sliceDegree`,
and algebraic scalars have no poles and infinite extension degree. -/
theorem slice_orders (π : Projector G p) (j : ℕ) (i : Fin d.model.centres.m) :
    ∃ P : SlicePlaces (d.arithmetic (π.model c) j),
      ∀ z ∈ d.arithmetic (π.model c) j, d.sliceDegree π j i z = ∑ᶠ a, (P.place a).pole z := by
  let t := d.model.centres.base
  let K := adjoin π.F (t '' {i}ᶜ)
  let L := d.arithmetic (π.model c) j
  let M := adjoin K (L : Set ℂ_[p])
  have ht : Transcendental K (t i) :=
    transcendental_adjoin_iff.mpr ((d.model.centres.independent π.F).transcendental_adjoin
      (s := {i}ᶜ) (by simp))
  have hm : t i ∈ L := by
    unfold L arithmetic
    rw [adjoin_adjoin_left]
    exact (show adjoin π.F _ ≤ _ from le_sup_right)
      (subset_adjoin π.F _ (.inl ⟨i, rfl⟩))
  let T : M := ⟨t i, subset_adjoin K _ hm⟩
  have : IsFunctionField K M := by
    refine ⟨T, fun h => ht (IntermediateField.isAlgebraic_iff.mp h), ?_⟩
    let E := adjoin K {t i}
    have : FiniteDimensional E (adjoin E (L : Set ℂ_[p])) := by
      apply d.finite_adjoin_arithmetic (π.model c) j (E.restrictScalars π.F)
      intro l
      by_cases hl : l = i
      · subst l
        exact isAlgebraic_algebraMap (⟨t i, mem_adjoin_simple_self K _⟩ : E)
      · exact isAlgebraic_algebraMap
          (⟨t l, E.algebraMap_mem ⟨t l, subset_adjoin π.F _ ⟨l, hl, rfl⟩⟩⟩ : E)
    apply FiniteDimensional.of_finrank_pos
    rw [finrank_over_simple]
    exact Module.finrank_pos
  obtain ⟨S, hS⟩ := weighted_places K L
  refine ⟨S, fun z hz => ?_⟩
  let Z : M := ⟨z, subset_adjoin K _ hz⟩
  apply Nat.cast_injective (R := ℤ)
  rw [hS z hz]
  by_cases ha : IsAlgebraic K Z
  · have h : Divisor.polarDivisor K Z = 0 := by
      ext P
      simp [P.ord_eq_zero_of_isAlgebraic ha]
    rw [d.sliceDegree_algebraic π j i z (IntermediateField.isAlgebraic_iff.mp ha),
      h, Divisor.deg_zero, Nat.cast_zero]
  · rw [Divisor.deg_polarDivisor ha, finrank_over_simple]
    rfl

end

/-- Proposition 11.1 (`prop:kummer2`), `eq:qform6`, restriction to curves.
Sum the local square identity and use the product formula. Varying just
the chart at the first point proves chart independence. A single linear
combination realizes all the pole maxima on each parameter curve. -/
theorem slice_charts (π : Projector G p) :
    ∃ V : Set (DegreeChart π),
      (∀ x : π.A.Point ℂ_[p], ∃ D ∈ V, ∃ g : D.C.R →ₐ[π.F] ℂ_[p], D.C.point g = x) ∧
      ∀ (j : ℕ) (i : Fin d.model.centres.m), ∃ q : d.graphFixed π j → ℕ,
        Parallelogram q ∧ ∀ D ∈ V, ∀ (g : D.C.R →ₐ[π.F] ℂ_[p]) (x : d.graphFixed π j),
          D.C.point g = x.val → IsGreatest (d.tests π j i D g) (q x) := by
  obtain ⟨V, cover, square⟩ := d.symmetric_charts π
  refine ⟨V, fun x => ?_, fun j i => ?_⟩
  · obtain ⟨X⟩ := cover x
    exact ⟨X.D, X.mem, X.g, X.point⟩
  obtain ⟨P, hP⟩ := d.slice_orders π j i
  let S (x : d.graphFixed π j) := Classical.choice (cover x.val)
  let total {x : π.A.Point ℂ_[p]} (X : ChartAt V x) := ∑ᶠ a, X.poles (P.place a)
  let q (x : d.graphFixed π j) := total (S x)
  have mem (x : d.graphFixed π j) (X : ChartAt V x.val) :=
    d.fixed_chart_mem π j X.D X.g (X.point.symm ▸ x.property)
  have finite (x : d.graphFixed π j) (X : ChartAt V x.val) :
      Function.HasFiniteSupport fun a => X.poles (P.place a) :=
    P.finite_maxPole X.g (mem x X) X.D.s
  have law (x y : d.graphFixed π j) (X : ChartAt V x.val) :
      q (x + y) + q (x - y) = 2 * (total X + q y) := by
    obtain ⟨z, hz, hn, he⟩ := square j x y X (S y) (S (x + y)) (S (x - y))
    exact sum_square (finite x X) (finite y (S y)) (finite _ (S (x + y)))
      (finite _ (S (x - y))) (P.finite z hz) (P.product z hz hn) fun a => he (P.place a)
  have hq : Parallelogram q := fun x y => law x y (S x)
  refine ⟨q, hq, ?_⟩
  intro D hD g x hg
  let X : ChartAt V x.val := ⟨D, hD, g, hg⟩
  have eq : q x = total X := by
    have := (hq x 0).symm.trans (law x 0 X)
    omega
  rw [eq]
  exact P.greatest g (mem x X) D.s (d.sliceDegree π j i) hP

section

open IntermediateField

omit [IsAlgClosed k]

-- A fixed chart coefficient may lie outside the arithmetic graph.
private structure SliceBound (π : Projector G p) (j C : ℕ) (x : ℂ_[p]) : Prop where
  alg : IsAlgebraic (d.arithmetic (π.model c) j) x
  degree : Module.finrank (d.arithmetic (π.model c) j)
    (adjoin (d.arithmetic (π.model c) j) {x}) ≤ C
  poles : ∀ i, d.sliceDegree π j i x ≤ C * d.model.centres.family.H j ^
    Fintype.card (((c.s ⊕ c.t) ⊕ Fin n) ⊕ d.model.params)

namespace SliceBound

variable {d} {π : Projector G p} {j B C : ℕ} {x y z : ℂ_[p]}

private theorem combine (hx : d.SliceBound π j B x) (hy : d.SliceBound π j C y)
    (hz : z = x + y ∨ z = x * y) : d.SliceBound π j (2 * B * C) z := by
  let L := d.arithmetic (π.model c) j
  have : FiniteDimensional L (adjoin L {x}) := adjoin.finiteDimensional hx.alg.isIntegral
  have : FiniteDimensional L (adjoin L {y}) := adjoin.finiteDimensional hy.alg.isIntegral
  have h : z ∈ adjoin L {x} ⊔ adjoin L {y} := by
    let M := adjoin L {x} ⊔ adjoin L {y}
    have h₁ : x ∈ M := (le_sup_left : adjoin L {x} ≤ M) (mem_adjoin_simple_self L x)
    have h₂ : y ∈ M := (le_sup_right : adjoin L {y} ≤ M) (mem_adjoin_simple_self L y)
    rcases hz with rfl | rfl
    · exact M.add_mem h₁ h₂
    · exact M.mul_mem h₁ h₂
  constructor
  · rcases hz with rfl | rfl
    · exact hx.alg.add hy.alg
    · exact hx.alg.mul hy.alg
  · refine (finrank_le_of_le_right (adjoin_simple_le_iff.mpr h)).trans
      ((finrank_sup_le _ _).trans ((Nat.mul_le_mul hx.degree hy.degree).trans ?_))
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by decide)
  · intro i
    refine (d.sliceDegree_add_mul_le π j i x y z hx.alg hy.alg hz).trans
      ((Nat.add_le_add (Nat.mul_le_mul hy.degree (hx.poles i))
        (Nat.mul_le_mul hx.degree (hy.poles i))).trans ?_)
    exact le_of_eq (by ring)

private theorem inv (hx : d.SliceBound π j B x) : d.SliceBound π j B x⁻¹ := by
  have he (E : Type) [Field E] [Algebra E ℂ_[p]] : adjoin E {x⁻¹} = adjoin E {x} := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self E x))
    · exact adjoin_simple_le_iff.mpr (by simpa using inv_mem (mem_adjoin_simple_self E x⁻¹))
  refine ⟨hx.alg.inv, ?_, fun i => ?_⟩
  · rw [he]; exact hx.degree
  · let K := adjoin π.F (d.model.centres.base '' {i}ᶜ)
    let δ (E : IntermediateField K ℂ_[p]) :=
      Module.finrank E (adjoin E (d.arithmetic (π.model c) j : Set ℂ_[p]))
    exact (congrArg δ (he K)).le.trans (hx.poles i)

private theorem scalar (a : π.F) : d.SliceBound π j 1 (algebraMap π.F ℂ_[p] a) := by
  let L := d.arithmetic (π.model c) j
  refine ⟨(isAlgebraic_algebraMap a).tower_top L, ?_, fun i => ?_⟩
  · exact (finrank_adjoin_simple_eq_one_iff.mpr
      (mem_bot.mpr ⟨algebraMap π.F L a, IsScalarTower.algebraMap_apply π.F L ℂ_[p] a |>.symm⟩)).le
  · rw [d.sliceDegree_algebraic π j i _ ((isAlgebraic_algebraMap a).tower_top _)]
    exact Nat.zero_le _

end SliceBound

private theorem regular_slice_bound (π : Projector G p) (r : w.chart.R) :
    ∃ B : ℕ, ∀ (j : ℕ) (q : w.chart.R →ₐ[k] ℂ_[p]),
      (∀ a : c.s, q a = d.model.point j (.inl (.inl a))) → d.SliceBound π j B (q r) := by
  have hr : r ∈ Algebra.adjoin k (c.s : Set w.chart.R) := by rw [c.gens]; trivial
  induction hr using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨B, hb⟩ := d.generator_slice_bound π ⟨a, ha⟩
    refine ⟨B + 1, fun j q hq => ?_⟩
    rw [hq ⟨a, ha⟩]
    let L := d.arithmetic (π.model c) j
    let b : L := ⟨_, d.coord_mem (π.model c) j (.inl (.inl ⟨a, ha⟩))⟩
    refine ⟨isAlgebraic_algebraMap b, ?_, fun i =>
      (hb j i).trans (Nat.mul_le_mul_right _ (Nat.le_succ B))⟩
    have he : Module.finrank L (adjoin L {(b : ℂ_[p])}) = 1 :=
      finrank_adjoin_simple_eq_one_iff.mpr (mem_bot.mpr ⟨b, rfl⟩)
    exact he.le.trans (Nat.succ_pos B)
  | algebraMap a =>
    have ha : IsAlgebraic ℚ (algebraMap k ℂ_[p] a) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algebraMap
    refine ⟨(minpoly π.F (algebraMap k ℂ_[p] a)).natDegree, fun j q _ => ?_⟩
    rw [AlgHom.commutes]
    have hf := ha.tower_top π.F
    exact ⟨hf.tower_top _, simple_degree_le hf, fun i => by
      rw [d.sliceDegree_algebraic π j i _ (hf.tower_top _)]
      exact Nat.zero_le _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨B, hb⟩ := hx
    obtain ⟨C, hc⟩ := hy
    exact ⟨2 * B * C, fun j q h => (hb j q h).combine (hc j q h) (.inl (map_add q _ _))⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨B, hb⟩ := hx
    obtain ⟨C, hc⟩ := hy
    exact ⟨2 * B * C, fun j q h => (hb j q h).combine (hc j q h) (.inr (map_mul q _ _))⟩

private theorem linear_slice_bound (π : Projector G p) {ι : Type} (b r : ι → w.chart.R)
    (s : Finset ι) :
    ∃ B : ℕ, ∀ (j : ℕ) (q : w.chart.R →ₐ[k] ℂ_[p]),
      (∀ a : c.s, q a = d.model.point j (.inl (.inl a))) →
      ∀ f : ι → π.F, d.SliceBound π j B (∑ a ∈ s, algebraMap π.F ℂ_[p] (f a) *
        (q (b a) / q (r a))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, fun j _ _ _ => ?_⟩
    rw [Finset.sum_empty, ← map_zero (algebraMap π.F ℂ_[p])]
    exact SliceBound.scalar _
  | @insert a s ha ih =>
    obtain ⟨B, hb⟩ := d.regular_slice_bound π (b a)
    obtain ⟨C, hc⟩ := d.regular_slice_bound π (r a)
    obtain ⟨D, hd⟩ := ih
    refine ⟨2 * (2 * 1 * (2 * B * C)) * D, fun j q hq f => ?_⟩
    rw [Finset.sum_insert ha, div_eq_mul_inv]
    have h := (hb j q hq).combine (hc j q hq).inv (.inr rfl)
    exact ((SliceBound.scalar (f a)).combine h (.inr rfl)).combine (hd j q hq f) (.inl rfl)

end

/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`, degree bound
for one fixed map in the prescribed affine patch. A principal neighborhood
gives fixed fractions, with a uniform bound for their linear span. -/
theorem projected_slice_bound (π : Projector G p) (v : LogBound.Projection.ring π.A ℂ_[p])
    (D : DegreeChart π) (hD : ∃ g : D.C.R →ₐ[π.F] ℂ_[p],
      D.C.point g = v.val (π.point (w.chart.point ((completion k p).comp w.f)))) :
    ∃ B : ℕ, ∀ᶠ j in atTop, ∃ g : D.C.R →ₐ[π.F] ℂ_[p],
      D.C.point g = v.val (d.projected (π.model c) j) ∧
      ∀ i, ∀ b ∈ d.tests π j i D g, b ≤ B * (d.model.centres.family.H j) ^
        Fintype.card (((c.s ⊕ c.t) ⊕ Fin n) ⊕ d.model.params) := by
  obtain ⟨b, r, he⟩ := d.projected_formula π v D hD
  obtain ⟨B, hb⟩ := d.linear_slice_bound π b r Finset.univ
  refine ⟨B, ?_⟩
  filter_upwards [he] with j hj
  obtain ⟨q, g, hq, hg, ha⟩ := hj
  refine ⟨g, hg, fun i => ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨f, rfl⟩ := Submodule.mem_span_finset'.mp hz
  have heq : g (∑ a : D.s, f a • a.val) =
      ∑ a : D.s, algebraMap π.F ℂ_[p] (f a) * (q (b a) / q (r a)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, ha]
  exact (congrArg (d.sliceDegree π j i) heq).le.trans ((hb j q hq f).poles i)

/-- Zero on all parameter curves forces descent to the algebraic constants. -/
private theorem constant_of_sum_zero (π : Projector G p) (j : ℕ)
    (q : Fin d.model.centres.m → d.graphFixed π j → ℕ)
    (x : d.graphFixed π j) (D : DegreeChart π) (g : D.C.R →ₐ[π.F] ℂ_[p])
    (hg : D.C.point g = x.val)
    (hq : ∀ i, IsGreatest (d.tests π j i D g) (q i x))
    (hz : ∑ i, q i x = 0) : Constant π x.val := by
  rw [← hg]
  apply AV.Chart.descend g D.gen
  intro r
  have hm : D.C.point g ∈ d.graphFixed π j := hg.symm ▸ x.property
  apply d.constant_of_sliceDegree_zero π j _ (d.fixed_chart_mem π j D g hm r)
  intro i
  have ht : d.sliceDegree π j i (g r) ∈ d.tests π j i D g :=
    ⟨r.val, Submodule.subset_span r.property, rfl⟩
  exact Nat.eq_zero_of_le_zero (((hq i).2 ht).trans
    ((Finset.single_le_sum (f := fun l => q l x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq hz))

/-- Bound the square root of the sum using one fixed dyadic overhead. -/
private theorem sqrt_sum_le {r H N B a : ℕ} (f : Fin r → ℕ)
    (hf : ∀ i, f i ≤ B * H ^ N) (ha : r * B ≤ 2 ^ a) :
    Real.sqrt (∑ i, f i : ℕ) ≤ (2 : ℝ) ^ ((H.log2 + 1) * N + a) := by
  have h : ∑ i, f i ≤ 2 ^ ((H.log2 + 1) * N + a) := by
    calc
      _ ≤ ∑ _i : Fin r, B * H ^ N := Finset.sum_le_sum fun i _ => hf i
      _ = r * B * H ^ N := by simp [mul_assoc]
      _ ≤ 2 ^ a * (2 ^ (H.log2 + 1)) ^ N :=
        Nat.mul_le_mul ha (Nat.pow_le_pow_left Nat.lt_log2_self.le _)
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.add_comm a]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h' : (↑(∑ i, f i) : ℝ) ≤ 2 ^ ((H.log2 + 1) * N + a) := by exact_mod_cast h
  exact h'.trans (le_self_pow₀ (one_le_pow₀ one_le_two) (by decide))

/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`, geometric
term. Sum the integral degrees on the parameter curves before taking
the square root. A nonconstant map has positive degree on some curve.
For a fixed endomorphism list only a constant exponent is added to
the subpower cost of the graph. -/
theorem geometric_weight (ci : ClassicalInputs) (π : Projector G p) :
    d.Weight π (fun _ => True) (Constant π) := by
  classical
  intro t v
  obtain ⟨V, cover, slices⟩ := d.slice_charts π
  choose D hD hbase using fun l => cover
    ((v l).val (π.point (w.chart.point ((completion k p).comp w.f))))
  choose B hb using fun l => d.projected_slice_bound π (v l) (D l) (hbase l)
  let C := ∑ l, B l
  let a := (d.model.centres.m * C).log2 + 1
  refine ⟨fun j => d.graphCost j + a, d.small_graphCost.add (d.smallIndex_const a), ?_⟩
  filter_upwards [eventually_all.mpr hb, π.model_descends d] with j hj hP
  choose q hq htest using slices j
  let Q : d.graphFixed π j → ℕ := fun x => ∑ i, q i x
  have hQ : Parallelogram Q := by
    intro x y
    unfold Q
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hq i x y
  have hz : ∀ x, Q x = 0 → Constant π x.val := by
    intro x hx
    obtain ⟨E, hE, g, hg⟩ := cover x.val
    exact d.constant_of_sum_zero π j q x E g hg (fun i => htest i E hE g x hg) hx
  refine ⟨separates Q hQ hz, fun l => ?_⟩
  let z := (v l).val (d.projected (π.model c) j)
  have hfix : z ∈ d.graphFixed π j := by
    obtain ⟨P, hP⟩ := hP
    intro σ
    dsimp only [z]
    rw [← hP]
    exact (LogBound.Projection.represented_commutes (v l).property σ.val _).trans
      (congrArg (v l).val (action_base _ _ P σ))
  obtain ⟨g, hg, hdeg⟩ := hj l
  change root Q z ≤ _
  rw [root_eq Q z hfix]
  apply sqrt_sum_le (fun i => q i ⟨z, hfix⟩) (B := C) _ Nat.lt_log2_self.le
  intro i
  have ht := htest i (D l) (hD l) g ⟨z, hfix⟩ hg
  exact (hdeg i _ ht.1).trans (Nat.mul_le_mul_right _
    (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)))

namespace HeightNorm

section Quadratic

variable {M : Type} [AddCommGroup M] {q : M → ℝ}
  (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)

include hq

private theorem at_zero : q 0 = 0 := by
  have e := hq 0 0
  simp only [add_zero, sub_zero] at e
  linarith

private theorem at_neg (x : M) : q (-x) = q x := by
  have e := hq 0 x
  rw [zero_add, zero_sub, at_zero hq] at e
  linarith

private theorem line_nat (x y : M) (m : ℕ) :
    q (m • x + y) = m ^ 2 * q x + m * (q (x + y) - q x - q y) + q y := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more m ih ih' =>
    have e := hq ((m + 1) • x + y) x
    rw [show (m + 1) • x + y + x = (m + 2) • x + y by
      rw [show m + 2 = m + 1 + 1 from rfl, succ_nsmul x (n := m + 1)]; abel,
      show (m + 1) • x + y - x = m • x + y by rw [succ_nsmul]; abel] at e
    rw [ih, ih'] at e
    push_cast at e ⊢
    linarith

private theorem line (x y : M) (m : ℤ) :
    q (m • x + y) = m ^ 2 * q x + m * (q (x + y) - q x - q y) + q y := by
  cases m with
  | ofNat n => simpa using line_nat hq x y n
  | negSucc n =>
    have e := hq y x
    have E := line_nat hq (-x) y (n + 1)
    rw [at_neg hq, add_comm (-x), ← sub_eq_add_neg,
      show q (y - x) = 2 * q y + 2 * q x - q (y + x) by linarith, add_comm y x] at E
    rw [negSucc_zsmul, ← smul_neg, E, Int.negSucc_eq]
    push_cast
    ring

private theorem scale (x : M) (m : ℤ) : q (m • x) = m ^ 2 * q x := by
  simpa [at_zero hq] using line hq x 0 m

private theorem sqrt_scale (x : M) (m : ℤ) :
    Real.sqrt (q (m • x)) = |(m : ℝ)| * Real.sqrt (q x) := by
  rw [scale hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

variable (h0 : ∀ x, 0 ≤ q x)

include h0

-- The integral quadratic polynomial is nonnegative, hence so is its real extension.
private theorem discrim_nonpos (x y : M) :
    (q (x + y) - q x - q y) ^ 2 ≤ 4 * q x * q y := by
  set a := q x
  set b := q (x + y) - q x - q y
  set c := q y
  have hz (m n : ℤ) : 0 ≤ m ^ 2 * a + m * n * b + n ^ 2 * c := by
    have e := h0 (m • x + n • y)
    rw [line hq, add_comm x, line hq y x, add_comm y x, scale hq] at e
    simp only [a, b, c]
    linarith
  have hr (r : ℝ) : 0 ≤ a * (r * r) + b * r + c := by
    refine isClosed_property (p := fun r : ℝ => 0 ≤ a * (r * r) + b * r + c)
      Rat.denseRange_cast (isClosed_le continuous_const (by fun_prop)) (fun r => ?_) r
    have hd : (0 : ℝ) < (r.den : ℝ) ^ 2 := by positivity
    have e := hz r.num r.den
    have hr : ((r : ℝ)) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
    rw [hr]
    have : a * (r.num / r.den * (r.num / r.den)) + b * (r.num / r.den) + c =
        ((r.num : ℝ) ^ 2 * a + r.num * (r.den : ℤ) * b + ((r.den : ℤ) : ℝ) ^ 2 * c) /
          (r.den : ℝ) ^ 2 := by
      field_simp
      push_cast
      ring
    rw [this]
    exact div_nonneg (by exact_mod_cast e) hd.le
  have := discrim_le_zero hr
  rw [discrim] at this
  linarith

private theorem sqrt_add_le (x y : M) :
    Real.sqrt (q (x + y)) ≤ Real.sqrt (q x) + Real.sqrt (q y) := by
  have hx := h0 x
  have hy := h0 y
  have he : q (x + y) - q x - q y ≤ 2 * Real.sqrt (q x) * Real.sqrt (q y) := by
    have hd := discrim_nonpos hq h0 x y
    calc q (x + y) - q x - q y ≤ |q (x + y) - q x - q y| := le_abs_self _
      _ = Real.sqrt ((q (x + y) - q x - q y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (4 * q x * q y) := Real.sqrt_le_sqrt hd
      _ = 2 * Real.sqrt (q x) * Real.sqrt (q y) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith

end Quadratic

/-- Points fixed by every element of the group. -/
def fixedSubgroup {Γ M : Type} [Group Γ] [AddCommGroup M] (ρ : Γ →* AddMonoid.End M) :
    AddSubgroup M where
  carrier := {x | ∀ g, ρ g x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro x y hx hy g
    rw [map_add, hx g, hy g]
  neg_mem' := by
    intro x hx g
    rw [map_neg, hx g]

variable {Γ M : Type} [Group Γ] [AddCommGroup M] {ρ : Γ →* AddMonoid.End M}

/-- A multiple of the square root of `q` on the fixed subgroup, extended by zero. -/
private def root (q : fixedSubgroup ρ → ℝ) (K : ℝ) (x : M) : ℝ := by
  classical
  exact if hx : x ∈ fixedSubgroup ρ then K * Real.sqrt (q ⟨x, hx⟩) else 0

private theorem root_eq (q : fixedSubgroup ρ → ℝ) (K : ℝ) (x : M) (hx : x ∈ fixedSubgroup ρ) :
    root q K x = K * Real.sqrt (q ⟨x, hx⟩) := by
  classical
  exact dite_eq_left hx

private theorem root_of_notMem (q : fixedSubgroup ρ → ℝ) (K : ℝ) (x : M)
    (hx : x ∉ fixedSubgroup ρ) : root q K x = 0 := by
  classical
  exact dite_eq_right hx

/-- The seminorm attached to a nonnegative function with the parallelogram law. -/
private def separates (q : fixedSubgroup ρ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (h0 : ∀ x, 0 ≤ q x)
    {P Q : M → Prop} (hs : ∀ x : fixedSubgroup ρ, P x.val → K * Real.sqrt (q x) < 1 → Q x.val) :
    Separates ρ P Q where
  val := root q K
  zero := by
    rw [root_eq q K 0 (fixedSubgroup ρ).zero_mem]
    change K * Real.sqrt (q 0) = 0
    rw [at_zero hq, Real.sqrt_zero, mul_zero]
  nonneg x hx := by
    rw [root_eq q K x hx]
    positivity
  add x y hx hy := by
    rw [root_eq q K _ ((fixedSubgroup ρ).add_mem hx hy), root_eq q K x hx, root_eq q K y hy,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left (sqrt_add_le hq h0 ⟨x, hx⟩ ⟨y, hy⟩) hK
  scale x hx m := by
    rw [root_eq q K _ ((fixedSubgroup ρ).zsmul_mem hx m), root_eq q K x hx]
    change K * Real.sqrt (q (m • ⟨x, hx⟩)) = _
    rw [sqrt_scale hq]
    ring
  short x hx hp h := by
    rw [root_eq q K x hx] at h
    exact hs ⟨x, hx⟩ hp h

end HeightNorm

open HeightNorm

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] in
/-- A fixed constant point is defined over the algebraic closure of the
target's field of definition in the fixed field. Present it in a chart
and use the fixed-field criterion on the coordinates. -/
theorem exists_point_of_fixed (π : Projector G p) (L : IntermediateField π.F ℂ_[p])
    {x : π.A.Point ℂ_[p]} (hx : ∀ g, action π.A L g x = x) (hc : Constant π x) :
    ∃ y : π.A.Point ↥(L ⊓ algebraicClosure π.F ℂ_[p]),
      π.A.map (L ⊓ algebraicClosure π.F ℂ_[p]).val y = x := by
  obtain ⟨y₀, rfl⟩ := hc
  obtain ⟨C, f, rfl⟩ := AV.exists_chart y₀
  let g := (algebraicClosure π.F ℂ_[p]).val.comp f
  rw [C.map_point] at hx ⊢
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := π.F) (A := C.R)
  refine Chart.descend g hs _ fun i => IntermediateField.mem_inf.mpr ⟨?_, (f i).property⟩
  apply (OAI.NumberTheory.Transcendence.Fields.fixed_iff_mem L (g i)).mp
  intro σ
  let τ := σ.restrictScalars π.F
  have ht : τ ∈ L.fixingSubgroup :=
    (L.mem_fixingSubgroup_iff τ).mpr fun z hz => σ.commutes ⟨z, hz⟩
  have he : π.A.map τ.toAlgHom (C.point g) = C.point g := hx ⟨τ, ht⟩
  rw [C.map_point] at he
  exact DFunLike.congr_fun (C.point_injective he) (i : C.R)

section Disjoint

variable {K₀ Ω : Type*} [Field K₀] [Field Ω] [Algebra K₀ Ω] {m n : ℕ}

/-- A polynomial relation in independent elements, with coefficients in a
linearly independent family of algebraic elements, is trivial. -/
private theorem eq_zero_of_sum_aeval_mul (K : IntermediateField K₀ Ω)
    [Algebra.IsAlgebraic K₀ K] {x : Fin m → Ω} (hx : AlgebraicIndependent K₀ x)
    {b : Fin n → K} (hb : LinearIndependent K₀ b) (P : Fin n → MvPolynomial (Fin m) K₀)
    (h : ∑ i, MvPolynomial.aeval x (P i) * (b i : Ω) = 0) (i : Fin n) : P i = 0 := by
  have hK : AlgebraicIndependent K x := hx.extendScalars K
  let Q : MvPolynomial (Fin m) K :=
    ∑ i, MvPolynomial.C (b i) * MvPolynomial.map (algebraMap K₀ K) (P i)
  have hQ : Q = 0 := by
    apply hK.eq_zero_of_aeval_eq_zero
    simp only [Q, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_map_algebraMap]
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  ext μ
  have hc := congrArg (MvPolynomial.coeff μ) hQ
  simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at hc
  refine Fintype.linearIndependent_iff.mp hb (fun i => MvPolynomial.coeff μ (P i)) ?_ i
  rw [show (0 : K) = MvPolynomial.coeff μ (0 : MvPolynomial (Fin m) K) by simp, ← hc]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]

/-- An algebraic extension is linearly disjoint from a purely transcendental one. -/
private theorem linearIndependent_adjoin (K : IntermediateField K₀ Ω)
    [Algebra.IsAlgebraic K₀ K] {x : Fin m → Ω} (hx : AlgebraicIndependent K₀ x)
    {b : Fin n → K} (hb : LinearIndependent K₀ b) :
    LinearIndependent (IntermediateField.adjoin K₀ (Set.range x)) fun i => (b i : Ω) := by
  have hden (e : IntermediateField.adjoin K₀ (Set.range x)) :
      ∃ s : Ω, s ∈ Algebra.adjoin K₀ (Set.range x) ∧ s ≠ 0 ∧
        s * e ∈ Algebra.adjoin K₀ (Set.range x) := by
    obtain ⟨r, hr, s, hs, he⟩ := IntermediateField.mem_adjoin_iff_div.mp e.property
    by_cases h0 : s = 0
    · refine ⟨1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
      rw [he, h0, div_zero, mul_zero]
      exact Subalgebra.zero_mem _
    · refine ⟨s, hs, h0, ?_⟩
      rw [he, mul_div_cancel₀ _ h0]
      exact hr
  rw [Fintype.linearIndependent_iff]
  intro g hg
  choose s hs hs0 hsg using fun i => hden (g i)
  have hD : ∏ i, s i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hs0 i
  have hDg (i) : (∏ i, s i) * g i ∈ Algebra.adjoin K₀ (Set.range x) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun j _ => hs j) (hsg i)
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hDg
  choose P hP using hDg
  have hsum : ∑ i, MvPolynomial.aeval x (P i) * (b i : Ω) = 0 := by
    have := congrArg ((∏ i, s i) * ·) hg
    simp only [Finset.mul_sum, mul_zero, Algebra.smul_def] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP i, mul_assoc]
    rfl
  intro i
  have hi := hP i
  rw [eq_zero_of_sum_aeval_mul K hx hb P hsum i, map_zero] at hi
  exact Subtype.ext ((mul_eq_zero.mp hi.symm).resolve_left hD)

/-- The degree of an algebraic extension is at most the degree of any finite
extension of a purely transcendental extension which contains it. -/
private theorem finrank_le_of_subset (K : IntermediateField K₀ Ω)
    [Algebra.IsAlgebraic K₀ K] {x : Fin m → Ω} (hx : AlgebraicIndependent K₀ x)
    (M : IntermediateField (IntermediateField.adjoin K₀ (Set.range x)) Ω)
    [FiniteDimensional (IntermediateField.adjoin K₀ (Set.range x)) M]
    (hKM : (K : Set Ω) ⊆ M) :
    FiniteDimensional K₀ K ∧
      Module.finrank K₀ K ≤ Module.finrank (IntermediateField.adjoin K₀ (Set.range x)) M := by
  have hr : Module.rank K₀ K ≤ Module.finrank (IntermediateField.adjoin K₀ (Set.range x)) M := by
    apply rank_le
    intro s hs
    let b : Fin s.card → K := fun i => s.equivFin.symm i
    have hb : LinearIndependent K₀ b := hs.comp _ s.equivFin.symm.injective
    let b' : Fin s.card → M := fun i => ⟨b i, hKM (b i).property⟩
    have hl : LinearIndependent (IntermediateField.adjoin K₀ (Set.range x)) b' :=
      LinearIndependent.of_comp M.val.toLinearMap (linearIndependent_adjoin K hx hb)
    simpa using hl.fintype_card_le_finrank
  exact ⟨Module.rank_lt_aleph0_iff.mp (hr.trans_lt Cardinal.natCast_lt_aleph0),
    Module.finrank_le_of_rank_le hr⟩

end Disjoint

/-- **Open.** Proposition 11.1 (`prop:kummer2`), the degree bound on the
field of constants needed for (11.2) `eq:qform6`. Write `E` for the field
generated by the independent parameters over the target's field `F` and `L`
for the arithmetic graph field. The algebraic closure `k_L` of `F` in `L` is
linearly disjoint from the regular extension `E/F` (Lang, *Algebra*, VIII §4).
Hence `[k_L : F] = [k_L E : E] ≤ [L : E]`. The latter is at most the degree of
the constants times `H ^ N` (`Centres.graph_degree`), and this product is at
most `2 ^ projectionCost`. -/
theorem finrank_constants_le (π : Projector G p) (j : ℕ) :
    FiniteDimensional π.F ↥(d.arithmetic (π.model c) j ⊓ algebraicClosure π.F ℂ_[p]) ∧
      Module.finrank π.F ↥(d.arithmetic (π.model c) j ⊓ algebraicClosure π.F ℂ_[p]) ≤
        2 ^ d.projectionCost (π.model c) j := by
  let π' := π.model c
  let s := d.model.centres
  let E := IntermediateField.adjoin π.F (Set.range s.base)
  let M₁ := IntermediateField.adjoin E (π'.constants : Set ℂ_[p])
  let M₂ := IntermediateField.adjoin E (Set.range (s.point j))
  have : FiniteDimensional π.F π'.constants := π'.finiteConstants
  have : Module.Free E M₁ := Module.Free.of_divisionRing E M₁
  have : Algebra.IsAlgebraic π.F π'.constants := Algebra.IsAlgebraic.of_finite π.F _
  have h₁ : Module.rank E M₁ ≤ Module.finrank π.F π'.constants := by
    rw [Module.finrank_eq_rank]
    exact IntermediateField.adjoin_rank_le_of_isAlgebraic_right E π'.constants
  have : FiniteDimensional E M₁ :=
    Module.rank_lt_aleph0_iff.mp (h₁.trans_lt Cardinal.natCast_lt_aleph0)
  have : FiniteDimensional E M₂ := s.graph_finite π.F j
  have h₂ : Module.finrank E M₂ ≤ 2 ^ d.graphCost j := by
    unfold graphCost
    rw [pow_mul]
    exact (s.graph_degree π.F j).trans
      (Nat.pow_le_pow_left (Nat.lt_log2_self (n := s.family.H j)).le _)
  have h₃ : Module.finrank π.F π'.constants ≤
      2 ^ ((Module.finrank π.F π'.constants).log2 + 1) := Nat.lt_log2_self.le
  have hM : Module.finrank E ↥(M₁ ⊔ M₂) ≤ 2 ^ d.projectionCost π' j := by
    refine (IntermediateField.finrank_sup_le M₁ M₂).trans ?_
    unfold projectionCost
    rw [add_assoc, pow_add, Nat.mul_comm (2 ^ d.graphCost j)]
    exact Nat.mul_le_mul ((Module.finrank_le_of_rank_le h₁).trans h₃) h₂
  have hL : d.arithmetic π' j ≤ (M₁ ⊔ M₂).restrictScalars π.F := by
    refine sup_le (fun z hz => ?_) (fun z hz => ?_)
    · exact (le_sup_left : M₁ ≤ M₁ ⊔ M₂) (IntermediateField.subset_adjoin E _ hz)
    · exact (le_sup_right : M₂ ≤ M₁ ⊔ M₂) hz
  have : Algebra.IsAlgebraic π.F ↥(d.arithmetic π' j ⊓ algebraicClosure π.F ℂ_[p]) :=
    ⟨fun z => IntermediateField.isAlgebraic_iff.mpr
      (mem_algebraicClosure_iff.mp (inf_le_right (a := d.arithmetic π' j) z.property))⟩
  obtain ⟨hf, hd⟩ := finrank_le_of_subset _ (s.independent π.F) (M₁ ⊔ M₂)
    fun z hz => hL (inf_le_left (b := algebraicClosure π.F ℂ_[p]) hz)
  exact ⟨hf, hd.trans hM⟩

/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`, specialization
at roots of unity. At each level take a place of `ℂ_[p]` over the specialization
of the independent parameters at roots of unity, with values in the algebraic
numbers (Chevalley's extension theorem). By the valuative criterion of properness
it gives a reduction homomorphism on all points, which fixes the constants. The
fixed endomorphisms are given by fixed formulas on fixed charts, so their values
at the projected point have height `O(H)` after reduction
(`exists_specialization`). -/
theorem specialization (π : Projector G p) {t : ℕ}
    (v : Fin t → LogBound.Projection.ring π.A ℂ_[p]) :
    ∃ (N : ℕ) (C : Fin N → AV.Chart π.A) (s : ∀ l, Finset (C l).R),
      (∀ l, Algebra.adjoin π.F (s l : Set (C l).R) = ⊤) ∧
      ∃ b : ℕ → ℕ, d.SmallIndex b ∧ ∀ᶠ j in atTop,
        ∃ σ : fixedSubgroup (action π.A (d.arithmetic (π.model c) j)) →+ π.A.Point ℂ_[p],
          (∀ x, Constant π (σ x)) ∧ (∀ x, Constant π x.val → σ x = x.val) ∧
          ∀ i (z : fixedSubgroup (action π.A (d.arithmetic (π.model c) j))),
            z.val = (v i).val (d.projected (π.model c) j) →
            ∃ (l : Fin N) (g : (C l).R →ₐ[π.F] ℂ_[p]), (C l).point g = σ z ∧
              (∀ r, IsAlgebraic ℚ (g r)) ∧
              OAI.NumberTheory.Transcendence.Arith.affineHeight (fun r : s l => g r) ≤
                2 ^ b j := by
  obtain ⟨N, C, s, hs, b, hb, h⟩ := d.exists_specialization π v
  refine ⟨N, C, s, hs, b, hb, ?_⟩
  filter_upwards [h] with j ⟨σ, hc, hid, hh⟩
  refine ⟨σ.comp (fixedSubgroup _).subtype, fun x => hc x, fun x hx => hid x hx,
    fun i z hz => ?_⟩
  obtain ⟨l, g, hg, ha, hl⟩ := hh i
  exact ⟨l, g, hg.trans (congrArg σ hz.symm), ha, hl⟩

set_option maxHeartbeats 400000 in
/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`, arithmetic
term. Take the square root of the canonical height after specialization at
a lift of the low-height point. Normalize by Masser's lower bound for
nontorsion constants. A degree bound is needed only on the field of
constants. -/
theorem arithmetic_weight (ci : ClassicalInputs) (π : Projector G p) :
    d.Weight π (Constant π) Kummer.torsion := by
  classical
  intro t v
  obtain ⟨h, hh, c₀, hc₀, κ, hm⟩ := Standard.exists_isHeight_masser π.A
  obtain ⟨N, C, s, hs, b, hb, hspec⟩ := d.specialization π v
  choose B hB using fun l => hh.le_weil (C l) (s l) (hs l)
  obtain ⟨a₀, ha₀⟩ := pow_unbounded_of_one_lt (1 / c₀) (one_lt_two (α := ℝ))
  obtain ⟨a₁, ha₁⟩ := pow_unbounded_of_one_lt (2 * ∑ l, |B l|) (one_lt_two (α := ℝ))
  let e := d.projectionCost (π.model c)
  refine ⟨fun j => e j * κ + (a₀ + a₁) + b j,
    (((d.small_projectionCost _).mul_const κ).add (d.smallIndex_const _)).add hb, ?_⟩
  filter_upwards [hspec] with j ⟨σ, hσc, hσid, hσb⟩
  let q : fixedSubgroup (action π.A (d.arithmetic (π.model c) j)) → ℝ := fun x => h (σ x)
  have hqe : ∀ x, q x = h (σ x) := fun _ => rfl
  have hq0 : ∀ x, 0 ≤ q x := fun x => hh.nonneg _ (hσc x)
  have hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y := fun x y => by
    simp only [q, map_add, map_sub]
    exact hh.parallelogram _ _ (hσc x) (hσc y)
  let M : ℝ := 2 ^ (e j * κ + a₀)
  have hM : 1 ≤ M := one_le_pow₀ one_le_two
  have bound : ∀ (z : π.A.Point ℂ_[p])
      (hz : z ∈ fixedSubgroup (action π.A (d.arithmetic (π.model c) j))) (l : Fin N)
      (g : (C l).R →ₐ[π.F] ℂ_[p]), (C l).point g = σ ⟨z, hz⟩ →
        (∀ r, IsAlgebraic ℚ (g r)) →
        OAI.NumberTheory.Transcendence.Arith.affineHeight (fun r : s l => g r) ≤ 2 ^ b j →
      root q M z ≤ 2 ^ (e j * κ + (a₀ + a₁) + b j) := by
    intro z hz l g hg halg hht
    rw [root_eq q M z hz]
    have hBl : B l ≤ ∑ l, |B l| := (le_abs_self _).trans
      (Finset.single_le_sum (fun l _ => abs_nonneg (B l)) (Finset.mem_univ l))
    have hB0 : 0 ≤ ∑ l, |B l| := Finset.sum_nonneg fun l _ => abs_nonneg (B l)
    have hA := OAI.NumberTheory.Transcendence.Arith.affineHeight_nonneg
      (fun r : s l => g r)
    have hb1 : (1 : ℝ) ≤ 2 ^ b j := one_le_pow₀ one_le_two
    have h1 : q ⟨z, hz⟩ ≤ 2 ^ (a₁ + b j) := by
      rw [hqe, ← hg]
      calc h ((C l).point g) ≤ B l * (1 + _) := hB l g halg
        _ ≤ (∑ l, |B l|) * (1 + 2 ^ b j) :=
          mul_le_mul hBl (by linarith) (by linarith) hB0
        _ ≤ (∑ l, |B l|) * (2 * 2 ^ b j) :=
          mul_le_mul_of_nonneg_left (by linarith) hB0
        _ = (2 * ∑ l, |B l|) * 2 ^ b j := by ring
        _ ≤ 2 ^ a₁ * 2 ^ b j := mul_le_mul_of_nonneg_right ha₁.le (by positivity)
        _ = 2 ^ (a₁ + b j) := (pow_add _ _ _).symm
    have h2 : Real.sqrt (q ⟨z, hz⟩) ≤ 2 ^ (a₁ + b j) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, h1.trans ?_⟩
      exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero
    calc M * Real.sqrt (q ⟨z, hz⟩) ≤ M * 2 ^ (a₁ + b j) :=
          mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hM)
      _ = 2 ^ (e j * κ + (a₀ + a₁) + b j) := by
        simp only [M, ← pow_add]
        congr 1
        ring
  refine ⟨separates q (K := M) (by positivity) hq hq0 fun ⟨x, hx⟩ hc hlt => ?_, fun i => ?_⟩
  · -- A nontorsion constant has normalized height at least one.
    by_contra hnt
    obtain ⟨y, hy⟩ := exists_point_of_fixed π (d.arithmetic (π.model c) j) hx hc
    obtain ⟨hfin, hdeg⟩ := d.finrank_constants_le π j
    have hnt' : ¬IsOfFinAddOrder
        (π.A.map (d.arithmetic (π.model c) j ⊓ algebraicClosure π.F ℂ_[p]).val y) := by
      rw [hy, isOfFinAddOrder_iff_nsmul_eq_zero]
      exact hnt
    have hmas := hm _ y hnt'
    rw [hy] at hmas
    have hqx : q ⟨x, hx⟩ = h x := by
      rw [hqe, hσid ⟨x, hx⟩ hc]
    rw [hqx] at hlt
    have hx0 : 0 ≤ h x := hh.nonneg x hc
    have hD : (Module.finrank π.F
        ↥(d.arithmetic (π.model c) j ⊓ algebraicClosure π.F ℂ_[p]) : ℝ) ^ κ ≤
          2 ^ (e j * κ) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdeg) κ
    have h1 : 1 ≤ M * h x := by
      have hc' : 1 ≤ 2 ^ a₀ * c₀ := by
        rw [one_div, inv_lt_iff_one_lt_mul₀ hc₀] at ha₀
        linarith
      calc (1 : ℝ) ≤ 2 ^ a₀ * c₀ := hc'
        _ ≤ 2 ^ a₀ * (2 ^ (e j * κ) * h x) :=
          mul_le_mul_of_nonneg_left (hmas.trans
            (mul_le_mul_of_nonneg_right hD hx0)) (by positivity)
        _ = M * h x := by simp only [M, pow_add]; ring
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    rcases le_total (h x) 1 with h' | h'
    · have hle : h x ≤ Real.sqrt (h x) := by
        calc h x = Real.sqrt (h x) * Real.sqrt (h x) := (Real.mul_self_sqrt hx0).symm
          _ ≤ Real.sqrt (h x) * 1 :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr h') (Real.sqrt_nonneg _)
          _ = Real.sqrt (h x) := mul_one _
      exact absurd (h1.trans (mul_le_mul_of_nonneg_left hle hM0)) (not_le.mpr hlt)
    · have hge : 1 ≤ Real.sqrt (h x) := Real.one_le_sqrt.mpr h'
      exact absurd (hM.trans (le_mul_of_one_le_right hM0 hge)) (not_le.mpr hlt)
  · -- The bound on the fixed list of endomorphisms.
    change root q M _ ≤ 2 ^ (e j * κ + (a₀ + a₁) + b j)
    obtain ⟨z, hz⟩ : ∃ z, (v i).val (d.projected (π.model c) j) = z := ⟨_, rfl⟩
    rw [hz]
    by_cases hx : z ∈ fixedSubgroup (action π.A (d.arithmetic (π.model c) j))
    · let w : fixedSubgroup (action π.A (d.arithmetic (π.model c) j)) := ⟨z, hx⟩
      have hw : w.val = (v i).val (d.projected (π.model c) j) := hz.symm
      have key := hσb i w
      obtain ⟨l, g, hg, halg, hht⟩ := key hw
      exact bound z hx l g hg halg hht
    · rw [root_of_notMem q M z hx]
      positivity

theorem heights (ci : ClassicalInputs) : d.Heights :=
  d.heights_of_each fun π => d.height_at_of_weights ci.logarithm.integral π
    (d.geometric_weight ci π) (d.arithmetic_weight ci π)

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared
#print axioms SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.specialization
