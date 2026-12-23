import masser.Scaffold.S6.Bezout
import proofs.S7b.Translate

/-!
# S7b. Elementary properties of Hilbert functions

For subsets of `ℙ^σ(ℂ)` (with `PS.hilbertFn`, `PS.dim`, `PS.deg` of S6a):

* `hilbertFn_le_of_ker_le`: a linear map out of the forms of degree `ν` whose kernel lies
  in `vanishing S ν` bounds `hilbertFn S ν` by the dimension of its target;
* monotonicity, subadditivity over unions, the bound `(ν + 1) ^ card σ`;
* `exists_bound`: the Hilbert function is `O((ν + 1) ^ dim S)`; `dim_mono`,
  `dim_biUnion_le`;
* `hilbertFn_le_of_pull`, `dim_le_of_pull`, `deg_le_of_pull`: comparison under a family of
  polynomial substitutions of degree `a` (used for translates);
* `deg_biUnion_le`: the degree of a finite union is at most the sum of the degrees of its
  pieces of maximal dimension.
-/

open MvPolynomial Filter

namespace Masser

noncomputable section

namespace S7b

open PS

variable {σ : Type} [Fintype σ]

instance instFiniteHomogeneousSubmodule (ν : ℕ) :
    Module.Finite ℂ (homogeneousSubmodule σ ℂ ν) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg σ ℂ ν)

omit [Fintype σ] in
theorem mem_vanishing {S : Set (PS σ)} {ν : ℕ} {p : homogeneousSubmodule σ ℂ ν} :
    p ∈ vanishing S ν ↔ ∀ x ∈ S, eval x.rep (p : MvPolynomial σ ℂ) = 0 := by
  simp [vanishing, Submodule.mem_iInf, evalLin]

omit [Fintype σ] in
theorem vanishing_anti {S T : Set (PS σ)} (h : S ⊆ T) (ν : ℕ) :
    vanishing T ν ≤ vanishing S ν :=
  fun _ hp => mem_vanishing.mpr fun x hx => mem_vanishing.mp hp x (h hx)

/-! ## Linear algebra -/

theorem hilbertFn_le_of_ker_le {S : Set (PS σ)} {ν : ℕ} {N : Type*} [AddCommGroup N]
    [Module ℂ N] [Module.Finite ℂ N] (f : homogeneousSubmodule σ ℂ ν →ₗ[ℂ] N)
    (h : LinearMap.ker f ≤ vanishing S ν) : hilbertFn S ν ≤ Module.finrank ℂ N := by
  have h1 : hilbertFn S ν ≤
      Module.finrank ℂ (homogeneousSubmodule σ ℂ ν ⧸ LinearMap.ker f) :=
    LinearMap.finrank_le_finrank_of_surjective (f := Submodule.factor h)
      (Submodule.factor_surjective h)
  rw [f.quotKerEquivRange.finrank_eq] at h1
  exact h1.trans (Submodule.finrank_le _)

theorem finsuppAntidiag_card_le [DecidableEq σ] (ν : ℕ) :
    (Finset.univ.finsuppAntidiag ν : Finset (σ →₀ ℕ)).card ≤ (ν + 1) ^ Fintype.card σ := by
  have : (Finset.univ.finsuppAntidiag ν : Finset (σ →₀ ℕ)).card ≤
      (Fintype.piFinset fun _ : σ => Finset.range (ν + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun d => ⇑d) (fun d hd => ?_)
      (fun d _ e _ h => DFunLike.coe_injective h)
    rw [Finset.mem_coe] at hd
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have := (Finset.mem_finsuppAntidiag.mp hd).1
    exact Nat.lt_succ_of_le
      (this ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  rwa [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at this

theorem finrank_homogeneousSubmodule_le (ν : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule σ ℂ ν) ≤ (ν + 1) ^ Fintype.card σ := by
  classical
  set s : Finset (σ →₀ ℕ) := Finset.univ.finsuppAntidiag ν
  set t : Finset (MvPolynomial σ ℂ) := s.image fun d => monomial d (1 : ℂ)
  have hle : homogeneousSubmodule σ ℂ ν ≤ Submodule.span ℂ (t : Set (MvPolynomial σ ℂ)) := by
    intro p hp
    rw [mem_homogeneousSubmodule] at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have : monomial d (p.coeff d) = p.coeff d • monomial d (1 : ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp only [t, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨d, ?_, rfl⟩
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    have h1 := hp (mem_support_iff.mp hd)
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  calc Module.finrank ℂ (homogeneousSubmodule σ ℂ ν)
      ≤ Module.finrank ℂ (Submodule.span ℂ (t : Set (MvPolynomial σ ℂ))) :=
        LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion hle)
          (Submodule.inclusion_injective hle)
    _ ≤ t.card := finrank_span_finset_le_card t
    _ ≤ s.card := Finset.card_image_le
    _ ≤ (ν + 1) ^ Fintype.card σ := finsuppAntidiag_card_le ν

/-! ## Basic bounds -/

theorem hilbertFn_le_pow (S : Set (PS σ)) (ν : ℕ) :
    hilbertFn S ν ≤ (ν + 1) ^ Fintype.card σ :=
  (Submodule.finrank_quotient_le _).trans (finrank_homogeneousSubmodule_le ν)

theorem hilbertFn_mono {S T : Set (PS σ)} (h : S ⊆ T) (ν : ℕ) :
    hilbertFn S ν ≤ hilbertFn T ν :=
  hilbertFn_le_of_ker_le (vanishing T ν).mkQ (by rw [Submodule.ker_mkQ]; exact vanishing_anti h ν)

theorem hilbertFn_union_le (S T : Set (PS σ)) (ν : ℕ) :
    hilbertFn (S ∪ T) ν ≤ hilbertFn S ν + hilbertFn T ν := by
  have := hilbertFn_le_of_ker_le (S := S ∪ T) ((vanishing S ν).mkQ.prod (vanishing T ν).mkQ)
    (by
      rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
      intro p hp
      rw [Submodule.mem_inf] at hp
      rw [mem_vanishing]
      rintro x (hx | hx)
      · exact mem_vanishing.mp hp.1 x hx
      · exact mem_vanishing.mp hp.2 x hx)
  rwa [Module.finrank_prod] at this

theorem hilbertFn_empty (ν : ℕ) : hilbertFn (∅ : Set (PS σ)) ν = 0 := by
  have := hilbertFn_le_of_ker_le (S := ∅)
    (0 : homogeneousSubmodule σ ℂ ν →ₗ[ℂ] (Fin 0 → ℂ))
    (fun p _ => mem_vanishing.mpr fun x hx => absurd hx (Set.notMem_empty x))
  simpa using this

theorem hilbertFn_biUnion_le {ι : Type*} (s : Finset ι) (A : ι → Set (PS σ)) (ν : ℕ) :
    hilbertFn (⋃ i ∈ s, A i) ν ≤ ∑ i ∈ s, hilbertFn (A i) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hilbertFn_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (hilbertFn_union_le _ _ ν).trans (Nat.add_le_add_left ih _)

/-! ## Dimension -/

theorem exists_bound (S : Set (PS σ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℕ, (hilbertFn S ν : ℝ) ≤ C * ((ν : ℝ) + 1) ^ dim S := by
  have hne : {d : ℕ | ∃ C : ℝ, ∀ ν : ℕ, (hilbertFn S ν : ℝ) ≤ C * ((ν : ℝ) + 1) ^ d}.Nonempty :=
    ⟨Fintype.card σ, 1, fun ν => by
      rw [one_mul]
      exact_mod_cast hilbertFn_le_pow S ν⟩
  obtain ⟨C, hC⟩ := Nat.sInf_mem hne
  refine ⟨C, ?_, hC⟩
  have := hC 0
  simp only [CharP.cast_eq_zero, zero_add, one_pow, mul_one] at this
  exact (Nat.cast_nonneg _).trans this

omit [Fintype σ] in
theorem dim_le_of_bound {S : Set (PS σ)} {d : ℕ} {C : ℝ}
    (h : ∀ ν : ℕ, (hilbertFn S ν : ℝ) ≤ C * ((ν : ℝ) + 1) ^ d) : dim S ≤ d :=
  Nat.sInf_le ⟨C, h⟩

theorem exists_bound_of_le {S : Set (PS σ)} {e : ℕ} (he : dim S ≤ e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℕ, (hilbertFn S ν : ℝ) ≤ C * ((ν : ℝ) + 1) ^ e := by
  obtain ⟨C, hC0, hC⟩ := exists_bound S
  refine ⟨C, hC0, fun ν => (hC ν).trans ?_⟩
  gcongr
  · linarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]

theorem dim_mono {S T : Set (PS σ)} (h : S ⊆ T) : dim S ≤ dim T := by
  obtain ⟨C, -, hC⟩ := exists_bound T
  exact dim_le_of_bound fun ν => (Nat.cast_le.mpr (hilbertFn_mono h ν)).trans (hC ν)

theorem dim_empty_le (e : ℕ) : dim (∅ : Set (PS σ)) ≤ e :=
  dim_le_of_bound (C := 0) fun ν => by simp [hilbertFn_empty]

theorem dim_union_le {S T : Set (PS σ)} {e : ℕ} (hS : dim S ≤ e) (hT : dim T ≤ e) :
    dim (S ∪ T) ≤ e := by
  obtain ⟨C, -, hC⟩ := exists_bound_of_le hS
  obtain ⟨C', -, hC'⟩ := exists_bound_of_le hT
  refine dim_le_of_bound (C := C + C') fun ν => ?_
  calc (hilbertFn (S ∪ T) ν : ℝ) ≤ hilbertFn S ν + hilbertFn T ν := by
        exact_mod_cast hilbertFn_union_le S T ν
    _ ≤ C * ((ν : ℝ) + 1) ^ e + C' * ((ν : ℝ) + 1) ^ e := add_le_add (hC ν) (hC' ν)
    _ = (C + C') * ((ν : ℝ) + 1) ^ e := by ring

theorem dim_biUnion_le {ι : Type*} (s : Finset ι) (A : ι → Set (PS σ)) {e : ℕ}
    (h : ∀ i ∈ s, dim (A i) ≤ e) : dim (⋃ i ∈ s, A i) ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dim_empty_le e
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact dim_union_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end S7b

end

end Masser
