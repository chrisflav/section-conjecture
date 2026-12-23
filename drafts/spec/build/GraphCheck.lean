import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Valuation.LocalSubring
import SectionConjecture.LogBound.MarkedSamples.Tuple
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Degree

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
