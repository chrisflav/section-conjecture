import masser.Scaffold.S0.Embedded
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-!
# S0 API

Lemmas about the S0 definitions (`Masser.PS`, `Masser.ProjGroup`) that are not scaffold
declarations, so that they can be imported together with any scaffold module:
scaling of homogeneous polynomials, representatives, zero loci and closed sets
(`PS.isClosed_iff`), algebraic points and the group law (`ProjGroup.isAlgPt_add`), and the
fields of definition of multiples (`ProjGroup.exists_field_ratios_nsmul`).
-/

open MvPolynomial

namespace Masser

noncomputable section

/-! ## Scaling of (weighted) homogeneous polynomials -/

section Scaling

variable {σ M R : Type*} [AddCommMonoid M] [CommSemiring R]

/-- Evaluation of a weighted homogeneous polynomial at a point rescaled by a character. -/
theorem eval_mul_of_isWeightedHomogeneous {w : σ → M} {φ : MvPolynomial σ R} {m : M}
    (hφ : φ.IsWeightedHomogeneous w m) (χ : Multiplicative M →* R) (x : σ → R) :
    eval (fun i => χ (.ofAdd (w i)) * x i) φ = χ (.ofAdd m) * eval x φ := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hφ (mem_support_iff.mp hd)
  rw [← hw, Finsupp.weight_apply, Finsupp.sum, ofAdd_sum, map_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ofAdd_nsmul, map_pow]
  ring

/-- Evaluation of a homogeneous polynomial of degree `n` at `c • x`. -/
theorem eval_smul_of_isHomogeneous {φ : MvPolynomial σ R} {n : ℕ} (hφ : φ.IsHomogeneous n)
    (c : R) (x : σ → R) : eval (c • x) φ = c ^ n * eval x φ := by
  have h := eval_mul_of_isWeightedHomogeneous hφ (powersHom R c) x
  simp only [Pi.one_apply, powersHom_apply, toAdd_ofAdd, pow_one] at h
  rw [← h]
  rfl

/-- The character `(p, q) ↦ a ^ p * b ^ q` of `ℕ × ℕ`. -/
def bipow (a b : R) : Multiplicative (ℕ × ℕ) →* R where
  toFun x := a ^ x.toAdd.1 * b ^ x.toAdd.2
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add]
    ring

/-- Evaluation of a bihomogeneous polynomial of bidegree `(a, b)` at `(c • u, d • v)`. -/
theorem eval_sumElim_smul {τ υ : Type*} {φ : MvPolynomial (τ ⊕ υ) R} {a b : ℕ}
    (hφ : φ.IsWeightedHomogeneous
      (Sum.elim (fun _ => ((1 : ℕ), (0 : ℕ))) fun _ => ((0 : ℕ), (1 : ℕ))) (a, b))
    (c d : R) (u : τ → R) (v : υ → R) :
    eval (Sum.elim (c • u) (d • v)) φ = (c ^ a * d ^ b) * eval (Sum.elim u v) φ := by
  have h := eval_mul_of_isWeightedHomogeneous hφ (bipow c d) (Sum.elim u v)
  convert h using 3
  · funext i
    rcases i with i | i <;> simp [bipow]
  · simp [bipow]

end Scaling

/-! ## Representatives, zero loci and closed sets -/

namespace PS

variable {σ : Type}

theorem rep_ne_zero (x : PS σ) : x.rep ≠ 0 :=
  Projectivization.rep_nonzero (K := ℂ) (V := σ → ℂ) x

theorem mk_rep (x : PS σ) : mk x.rep x.rep_ne_zero = x :=
  Projectivization.mk_rep (K := ℂ) (V := σ → ℂ) x

theorem mk_eq_mk_iff {v w : σ → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    mk v hv = mk w hw ↔ ∃ a : ℂˣ, a • w = v :=
  Projectivization.mk_eq_mk_iff ℂ v w hv hw

theorem mk_smul {v : σ → ℂ} (hv : v ≠ 0) (a : ℂˣ) (h : a • v ≠ 0) :
    mk (a • v) h = mk v hv :=
  (mk_eq_mk_iff h hv).mpr ⟨a, rfl⟩

/-- The fixed representative of `mk v hv` is a nonzero multiple of `v`. -/
theorem exists_rep_eq_smul {x : PS σ} {v : σ → ℂ} {hv : v ≠ 0} (h : mk v hv = x) :
    ∃ a : ℂˣ, x.rep = a • v := by
  subst h
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  exact ⟨a, ha.symm⟩

/-- A homogeneous polynomial at the representative of `mk v hv` is a nonzero multiple of
its value at `v`. -/
theorem eval_rep_eq {p : MvPolynomial σ ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    {x : PS σ} {v : σ → ℂ} {hv : v ≠ 0} (h : mk v hv = x) :
    ∃ a : ℂˣ, eval x.rep p = (a : ℂ) ^ n * eval v p := by
  obtain ⟨a, ha⟩ := exists_rep_eq_smul h
  refine ⟨a, ?_⟩
  rw [ha, Units.smul_def, eval_smul_of_isHomogeneous hp]

/-- The vanishing of a homogeneous polynomial does not depend on the representative. -/
theorem eval_rep_eq_zero_iff {p : MvPolynomial σ ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    {x : PS σ} {v : σ → ℂ} {hv : v ≠ 0} (h : mk v hv = x) :
    eval x.rep p = 0 ↔ eval v p = 0 := by
  obtain ⟨a, ha⟩ := eval_rep_eq hp h
  rw [ha, mul_eq_zero, or_iff_right (pow_ne_zero _ a.ne_zero)]

theorem eval_mk_rep_eq_zero_iff {p : MvPolynomial σ ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    {v : σ → ℂ} (hv : v ≠ 0) : eval (mk v hv).rep p = 0 ↔ eval v p = 0 :=
  eval_rep_eq_zero_iff hp rfl

/-- Membership in the zero locus of homogeneous polynomials, at any representative. -/
theorem mk_mem_zeroLocus_iff {S : Set (MvPolynomial σ ℂ)}
    (hS : ∀ p ∈ S, ∃ n, p.IsHomogeneous n) {v : σ → ℂ} (hv : v ≠ 0) :
    mk v hv ∈ zeroLocus S ↔ ∀ p ∈ S, eval v p = 0 := by
  refine forall₂_congr fun p hp => ?_
  obtain ⟨n, hn⟩ := hS p hp
  exact eval_mk_rep_eq_zero_iff hn hv

theorem mem_zeroLocus_iff_of_eq {S : Set (MvPolynomial σ ℂ)}
    (hS : ∀ p ∈ S, ∃ n, p.IsHomogeneous n) {x : PS σ} {v : σ → ℂ} {hv : v ≠ 0}
    (h : mk v hv = x) : x ∈ zeroLocus S ↔ ∀ p ∈ S, eval v p = 0 := by
  subst h
  exact mk_mem_zeroLocus_iff hS hv

theorem zeroLocus_anti {S T : Set (MvPolynomial σ ℂ)} (h : S ⊆ T) :
    zeroLocus T ⊆ zeroLocus S :=
  fun _ hx p hp => hx p (h hp)

theorem compl_zeroLocus (S : Set (MvPolynomial σ ℂ)) :
    (zeroLocus S)ᶜ = {x | ∃ p ∈ S, eval x.rep p ≠ 0} := by
  ext x
  simp [zeroLocus]

theorem isOpen_setOf_eval_ne_zero {p : MvPolynomial σ ℂ} {n : ℕ} (hp : p.IsHomogeneous n) :
    IsOpen {x : PS σ | eval x.rep p ≠ 0} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, n, hp, rfl⟩

theorem isClosed_setOf_eval_eq_zero {p : MvPolynomial σ ℂ} {n : ℕ} (hp : p.IsHomogeneous n) :
    IsClosed {x : PS σ | eval x.rep p = 0} := by
  rw [← isOpen_compl_iff]
  exact isOpen_setOf_eval_ne_zero hp

/-- The zero locus of homogeneous polynomials is closed. -/
theorem isClosed_zeroLocus {S : Set (MvPolynomial σ ℂ)}
    (hS : ∀ p ∈ S, ∃ n, p.IsHomogeneous n) : IsClosed (zeroLocus S) := by
  have : zeroLocus S = ⋂ p ∈ S, {x : PS σ | eval x.rep p = 0} := by
    ext x
    simp [zeroLocus]
  rw [this]
  refine isClosed_biInter fun p hp => ?_
  obtain ⟨n, hn⟩ := hS p hp
  exact isClosed_setOf_eval_eq_zero hn

private theorem exists_of_generateOpen {U : Set (PS σ)}
    (hU : TopologicalSpace.GenerateOpen
      {U | ∃ (p : MvPolynomial σ ℂ) (n : ℕ), p.IsHomogeneous n ∧ U = {x | eval x.rep p ≠ 0}}
      U) :
    ∃ S : Set (MvPolynomial σ ℂ), (∀ p ∈ S, ∃ n, p.IsHomogeneous n) ∧ U = (zeroLocus S)ᶜ := by
  induction hU with
  | basic U hU =>
    obtain ⟨p, n, hp, rfl⟩ := hU
    refine ⟨{p}, by simpa using ⟨n, hp⟩, ?_⟩
    rw [compl_zeroLocus]
    simp
  | univ =>
    refine ⟨{1}, by simpa using ⟨0, isHomogeneous_one σ ℂ⟩, ?_⟩
    rw [compl_zeroLocus]
    simp
  | inter U V _ _ hU hV =>
    obtain ⟨S, hS, rfl⟩ := hU
    obtain ⟨T, hT, rfl⟩ := hV
    refine ⟨Set.image2 (· * ·) S T, ?_, ?_⟩
    · rintro _ ⟨p, hp, q, hq, rfl⟩
      obtain ⟨m, hm⟩ := hS p hp
      obtain ⟨n, hn⟩ := hT q hq
      exact ⟨m + n, hm.mul hn⟩
    · simp only [compl_zeroLocus]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image2]
      constructor
      · rintro ⟨⟨p, hp, hpx⟩, ⟨q, hq, hqx⟩⟩
        exact ⟨p * q, ⟨p, hp, q, hq, rfl⟩, by rw [map_mul]; exact mul_ne_zero hpx hqx⟩
      · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, h⟩
        rw [map_mul] at h
        exact ⟨⟨p, hp, left_ne_zero_of_mul h⟩, ⟨q, hq, right_ne_zero_of_mul h⟩⟩
  | sUnion 𝒰 _ h =>
    choose S hS hU using h
    refine ⟨⋃ (U : Set (PS σ)) (hU : U ∈ 𝒰), S U hU, ?_, ?_⟩
    · intro p hp
      simp only [Set.mem_iUnion] at hp
      obtain ⟨U, hU, hp⟩ := hp
      exact hS U hU p hp
    · ext x
      rw [Set.mem_sUnion, compl_zeroLocus]
      constructor
      · rintro ⟨U, hU𝒰, hx⟩
        rw [hU U hU𝒰, compl_zeroLocus] at hx
        obtain ⟨p, hp, hne⟩ := hx
        exact ⟨p, Set.mem_iUnion₂.mpr ⟨U, hU𝒰, hp⟩, hne⟩
      · rintro ⟨p, hp, hne⟩
        simp only [Set.mem_iUnion] at hp
        obtain ⟨U, hU𝒰, hp⟩ := hp
        refine ⟨U, hU𝒰, ?_⟩
        rw [hU U hU𝒰, compl_zeroLocus]
        exact ⟨p, hp, hne⟩

/-- The closed sets of the Zariski topology are exactly the zero loci of sets of
homogeneous polynomials. -/
theorem isClosed_iff {Z : Set (PS σ)} :
    IsClosed Z ↔ ∃ S : Set (MvPolynomial σ ℂ), (∀ p ∈ S, ∃ n, p.IsHomogeneous n) ∧
      Z = zeroLocus S := by
  constructor
  · intro hZ
    obtain ⟨S, hS, h⟩ := exists_of_generateOpen (isOpen_compl_iff.mpr hZ)
    exact ⟨S, hS, compl_inj_iff.mp h⟩
  · rintro ⟨S, hS, rfl⟩
    exact isClosed_zeroLocus hS

theorem CutOut.isClosed {D : ℕ} {Z : Set (PS σ)} (h : CutOut D Z) : IsClosed Z := by
  obtain ⟨S, hS, rfl⟩ := h
  exact isClosed_zeroLocus fun p hp => (hS p hp).imp fun _ h => h.2

theorem CutOut.mono {D D' : ℕ} (hD : D ≤ D') {Z : Set (PS σ)} (h : CutOut D Z) :
    CutOut D' Z := by
  obtain ⟨S, hS, rfl⟩ := h
  exact ⟨S, fun p hp => (hS p hp).imp fun _ h => ⟨h.1.trans hD, h.2⟩, rfl⟩

end PS

/-! ## Algebraic points and the group law -/

namespace ProjGroup

variable {σ : Type} [Fintype σ] (E : ProjGroup σ)

/-- Over `ℚ̄`, the sum of two algebraic points is algebraic. -/
theorem isAlgPt_add (hQ : E.IsDefinedOverQbar) {x y : E.G} (hx : PS.IsAlgPt (E.ι x))
    (hy : PS.IsAlgPt (E.ι y)) : PS.IsAlgPt (E.ι (x + y)) := by
  obtain ⟨J, _, a, b, F, hF, hhom, hex, hlaw⟩ := hQ.2.2.1
  obtain ⟨v, hv, hva, hvx⟩ := hx
  obtain ⟨w, hw, hwa, hwy⟩ := hy
  obtain ⟨c, hc⟩ := PS.exists_rep_eq_smul hvx
  obtain ⟨d, hd⟩ := PS.exists_rep_eq_smul hwy
  obtain ⟨j, hj⟩ := hex x y
  have hjxy := hlaw x y j hj
  let u : σ → ℂ := fun i => eval (Sum.elim v w) (F j i)
  have key : (fun i => eval (Sum.elim (E.ι x).rep (E.ι y).rep) (F j i)) =
      ((c : ℂ) ^ a * (d : ℂ) ^ b) • u := by
    funext i
    rw [hc, hd, Units.smul_def, Units.smul_def, eval_sumElim_smul (hhom j i)]
    rfl
  have hcd : IsUnit ((c : ℂ) ^ a * (d : ℂ) ^ b) :=
    (c.isUnit.pow a).mul (d.isUnit.pow b)
  have hu : u ≠ 0 := by
    intro h
    apply hj
    rw [key, h, smul_zero]
  refine ⟨u, hu, fun i => ?_, ?_⟩
  · have hmem : u i ∈ (algebraicClosure ℚ ℂ).toSubalgebra := by
      refine MvPolynomial.eval_mem (fun m _ => ?_) fun k => ?_
      · exact mem_algebraicClosure_iff.mpr (hF j i m)
      · rcases k with k | k
        · exact mem_algebraicClosure_iff.mpr (hva k)
        · exact mem_algebraicClosure_iff.mpr (hwa k)
    exact mem_algebraicClosure_iff.mp hmem
  · refine Eq.trans ?_ hjxy
    rw [eq_comm, PS.mk_eq_mk_iff]
    exact ⟨hcd.unit, by rw [Units.smul_def, IsUnit.unit_spec]; exact key.symm⟩

/-- Over `ℚ̄`, positive multiples of algebraic points are algebraic. -/
theorem isAlgPt_succ_nsmul (hQ : E.IsDefinedOverQbar) {x : E.G} (hx : PS.IsAlgPt (E.ι x)) :
    ∀ n : ℕ, PS.IsAlgPt (E.ι ((n + 1) • x))
  | 0 => by simpa using hx
  | n + 1 => by
    rw [succ_nsmul]
    exact E.isAlgPt_add hQ (isAlgPt_succ_nsmul hQ hx n) hx

omit [Fintype σ] in
/-- A point is the class of a vector whose entries are ratios of its coordinates. -/
theorem _root_.Masser.PS.exists_rep_eq_smul_ratios (x : PS σ) :
    ∃ (c : ℂˣ) (v : σ → ℂ), x.rep = c • v ∧ ∀ i, v i ∈ PS.ratios x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp x.rep_ne_zero
  refine ⟨Units.mk0 _ hi₀, fun i => x.rep i / x.rep i₀, ?_, fun i => ⟨i, i₀, hi₀, rfl⟩⟩
  funext i
  simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_cancel₀ _ hi₀]

omit [Fintype σ] in
/-- The ratios of `mk u` lie in any field containing the entries of `u`. -/
theorem _root_.Masser.PS.ratios_mk_subset {u : σ → ℂ} (hu : u ≠ 0) (L : IntermediateField ℚ ℂ)
    (hL : ∀ i, u i ∈ L) : PS.ratios (PS.mk u hu) ⊆ L := by
  rintro _ ⟨i, k, hk, rfl⟩
  obtain ⟨a, ha⟩ := PS.exists_rep_eq_smul (x := PS.mk u hu) rfl
  have hk' : u k ≠ 0 := by
    intro h
    apply hk
    rw [ha, Pi.smul_apply, h, smul_zero]
  rw [ha, Pi.smul_apply, Pi.smul_apply, Units.smul_def, Units.smul_def, smul_eq_mul,
    smul_eq_mul, mul_div_mul_left _ _ a.ne_zero]
  exact div_mem (hL i) (hL k)

omit [Fintype σ] in
/-- The ratios of an algebraic point are algebraic. -/
theorem _root_.Masser.PS.IsAlgPt.isAlgebraic_of_mem_ratios {x : PS σ} (hx : PS.IsAlgPt x)
    {r : ℂ} (hr : r ∈ PS.ratios x) : IsAlgebraic ℚ r := by
  obtain ⟨v, hv, hva, rfl⟩ := hx
  have h := PS.ratios_mk_subset hv (algebraicClosure ℚ ℂ)
    (fun i => mem_algebraicClosure_iff.mpr (hva i)) hr
  exact mem_algebraicClosure_iff.mp h

omit [Fintype σ] in
/-- The ratios of the coordinates of a point form a finite set. -/
theorem _root_.Masser.PS.finite_ratios [Finite σ] (x : PS σ) : (PS.ratios x).Finite :=
  (Set.finite_range fun p : σ × σ => x.rep p.1 / x.rep p.2).subset
    (by rintro _ ⟨i, k, _, rfl⟩; exact ⟨(i, k), rfl⟩)

/-- One number field `K₀` such that every field containing `K₀` and the ratios of `P`
contains the ratios of all `m P`. -/
theorem exists_field_ratios_nsmul (hE : E.IsDefinedOverQbar) :
    ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧
      ∀ L : IntermediateField ℚ ℂ, K₀ ≤ L → ∀ P : E.G, PS.ratios (E.ι P) ⊆ L →
        ∀ m : ℕ, PS.ratios (E.ι (m • P)) ⊆ L := by
  classical
  obtain ⟨-, h0, ⟨J, _, a, b, F, hF, hhom, hex, hlaw⟩, -⟩ := hE
  set S : Set ℂ := (⋃ (j : J) (i : σ), ((F j i).coeffs : Set ℂ)) ∪ PS.ratios (E.ι 0)
  have hSfin : S.Finite :=
    (Set.finite_iUnion fun j => Set.finite_iUnion fun i => (F j i).coeffs.finite_toSet).union
      (PS.finite_ratios _)
  have : Finite S := hSfin.to_subtype
  refine ⟨IntermediateField.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin ?_, ?_⟩
  · rintro r (hr | hr)
    · simp only [Set.mem_iUnion, Finset.mem_coe] at hr
      obtain ⟨j, i, hr⟩ := hr
      obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hr
      exact (hF j i m).isIntegral
    · exact (h0.isAlgebraic_of_mem_ratios hr).isIntegral
  intro L hL P hP
  have hcoeff : ∀ j i m, (F j i).coeff m ∈ L := by
    intro j i m
    by_cases hm : (F j i).coeff m = 0
    · rw [hm]
      exact zero_mem L
    · refine hL (IntermediateField.subset_adjoin ℚ S (Or.inl ?_))
      simp only [Set.mem_iUnion, Finset.mem_coe]
      exact ⟨j, i, MvPolynomial.coeff_mem_coeffs m hm⟩
  have step : ∀ x y : E.G, PS.ratios (E.ι x) ⊆ L → PS.ratios (E.ι y) ⊆ L →
      PS.ratios (E.ι (x + y)) ⊆ L := by
    intro x y hx hy
    obtain ⟨c, v, hc, hv⟩ := PS.exists_rep_eq_smul_ratios (E.ι x)
    obtain ⟨d, w, hd, hw⟩ := PS.exists_rep_eq_smul_ratios (E.ι y)
    obtain ⟨j, hj⟩ := hex x y
    have hjxy := hlaw x y j hj
    let u : σ → ℂ := fun i => MvPolynomial.eval (Sum.elim v w) (F j i)
    have key : (fun i => MvPolynomial.eval (Sum.elim (E.ι x).rep (E.ι y).rep) (F j i)) =
        ((c : ℂ) ^ a * (d : ℂ) ^ b) • u := by
      funext i
      rw [hc, hd, Units.smul_def, Units.smul_def, eval_sumElim_smul (hhom j i)]
      rfl
    have hcd : IsUnit ((c : ℂ) ^ a * (d : ℂ) ^ b) :=
      (c.isUnit.pow a).mul (d.isUnit.pow b)
    have hu : u ≠ 0 := by
      intro h
      apply hj
      rw [key, h, smul_zero]
    have hxy : PS.mk u hu = E.ι (x + y) := by
      refine Eq.trans ?_ hjxy
      rw [PS.mk_eq_mk_iff]
      exact ⟨hcd.unit⁻¹, by
        rw [key, Units.smul_def, smul_smul, IsUnit.val_inv_mul, one_smul]⟩
    rw [← hxy]
    refine PS.ratios_mk_subset hu L fun i => MvPolynomial.eval_mem (fun m _ => hcoeff j i m) ?_
    rintro (k | k)
    · exact hx (hv k)
    · exact hy (hw k)
  intro m
  induction m with
  | zero =>
    rw [zero_smul]
    exact fun r hr => hL (IntermediateField.subset_adjoin ℚ S (Or.inr hr))
  | succ m ih =>
    rw [succ_nsmul]
    exact step _ _ ih hP

end ProjGroup

end

end Masser