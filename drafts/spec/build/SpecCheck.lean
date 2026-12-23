import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Valuation.LocalSubring
import OAI.NumberTheory.ShaAV.Statement.Spec
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import SectionConjecture.LogBound.MarkedSamples.Tuple
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Degree
import SectionConjecture.LogBound.Height.Combine
import SectionConjecture.LogBound.Projection.Descent
import SectionConjecture.AbelianVarieties.ChartMap

namespace SectionConjecture

theorem ValuationSubring.exists_extend {K Ω : Type*} [Field K] [Field Ω] [IsAlgClosed Ω]
    (R : Subring K) (φ : R →+* Ω) :
    ∃ (W : ValuationSubring K) (h : R ≤ W.toSubring) (ψ : W →+* Ω),
      (∀ x : R, ψ ⟨x, h x.2⟩ = φ x) ∧ ∀ x : W, ψ x ≠ 0 → IsUnit x := by
  sorry

end SectionConjecture



/-!
# Tools for specialization at roots of unity

Roots of unity are Zariski dense in an algebraically closed field of
characteristic zero. They have height zero, and a fixed polynomial raises
the height at most linearly. An element of the fraction field of a
valuation ring with a polynomial relation whose leading coefficient is a
unit belongs to the ring.
-/

open OAI.NumberTheory.Transcendence.Arith MvPolynomial

namespace SectionConjecture.LogBound.Height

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

end SectionConjecture.LogBound.Height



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

open SectionConjecture.LogBound.Height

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

open AV Approximation SectionConjecture.LogBound.Height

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
