# Masser's lower bound for Néron–Tate heights: roadmap

Goal: prove the six sorried standard results of task (a), with the same statements:

| target (repo `SectionConjecture/Standard/`) | scaffold proof | stage |
|---|---|---|
| `Projective.lean`: `AbVar.isProjective` | `Masser.AbVar.isProjective` | S3a |
| `WeilHeight.lean`: `exists_projectiveHeight_le` | `Masser.exists_projectiveHeight_le` | S3b |
| `NeronTateLimit.lean`: `tendsto_neronTate`, `neronTate_parallelogram`, `exists_abs_two_mul_neronTate_sub_le` | same names in `Masser` | S3e |
| `Masser.lean`: `masser` | `Masser.masser` | S9a |

The scaffold is `drafts/masser/Scaffold/` (module prefix `masser.Scaffold`). Each file holds
the exact deliverables of one stage. Theorems are `sorry` and definitions are real.
`Scaffold/S9/Final.lean` proves the six targets from the stage deliverables, with no
further `sorry`. Stages S1 and S2a/S2b are already fully proved in the scaffold.

Build: `drafts/masser/bin/build-scaffold` compiles everything in order and writes `.olean`
files to `drafts/masser/.olean`. It goes through the shared leanslot limiter.
`FROM=masser/Scaffold/S4/Box drafts/masser/bin/build-scaffold` resumes the build from a
given file. A single file: `drafts/masser/bin/mslot drafts/masser/Scaffold/X/Y.lean`.
Task (a)'s `drafts/nt/NeronTate.lean` is compiled as module `nt.NeronTate`.

## Package status (2026-12-23)

Proofs of a stage go to `drafts/masser/Proofs/<Stage>.lean`, or, for agents that cannot
write under `drafts/`, to `wt/wip/proofs/<Stage>/` in the backup worktree
(`/home/christian/.claude/jobs/761fbc8e/tmp/wt`, pushed to the fork branch `wip/masser`).
Proofs keep the scaffold's exact statements. Only the scaffold owner edits `Scaffold/`.
Proposed statement changes go through the coordinator.

| package | stage | status |
|---|---|---|
| — | S1a Schwarz | **done** (`Analysis.lean`, mirrored in `Scaffold/S1/Schwarz.lean`) |
| P1 | S1b, S1c | **done** (`Analysis.lean`; `Scaffold/S1/Interpolation.lean`, `Grid.lean`) |
| P2 | S2a, S2b | **done** (`Arithmetic.lean`; `Scaffold/S2/Liouville.lean`, `Siegel.lean`). S2b now needs `0 ≤ H`. |
| P3–P6 | S2c, S3d, S5a, S4b | assigned |
| P7 | S0 | **S0 done**: `wt/wip/proofs/S0/Embedded.lean` (current S0; API by P7, `exists_ratios_nsmul_subset` and `exists_degree_nsmul_le` proved) |
| P8 | S3b | `exists_projectiveHeight_le` (target) **proved** in `wt/wip/proofs/S3b/WeilMachine.lean`; it also disproves the old `weilHeight_mul` (`Masser.not_forall_weilHeight_mul`) |
| P9 | S6a | assigned |
| P14 | S7a | **done** (no sorry in the proof files): `wt/wip/proofs/S7/Subgroups.lean` (`gaProd` with all five obligations; `dim_gaProd_prod`, `card_le_deg_gaProd_prod` via Hilbert functions of finite unions of lines), `wt/wip/proofs/S7/Elimination.lean` (projective Nullstellensatz and main theorem of elimination, `Elim.isClosed_elim`, Mathlib only), `wt/wip/proofs/S7/Rigidity.lean` (`finite_fst_of_inter_eq_bot`: elimination along `ℙ¹ × ℙ^σ → ℙ¹`, translations at `∞`, dimension count; `eq_prod_of_infinite_fst`). Remaining `sorryAx` only through scaffold S6 `dim_inter_lt` and `hilbertFn_closure` (P9), used via `proofs.S7b` |
| P17 | S8a (after verifying S7b/S8a) | assigned; S7b/S8a verified, changes applied (below) |
| others | — | open |

Scaffold changes from the verification (2026-12-23):
1. S0: `IsLocalLaw`/`IsLocalMap` are now *complete systems*: some tuple is nonzero at
   every point, and *every* nonzero tuple represents the value. The old existential form
   allowed non-algebraic group laws (verifier's counterexample with a swap on a sparse
   set), under which S7b and S4a are false.
2. S7b's docstring: Philippon 1986 Thm 2.1 with `T = 0`; not Masser's Lemma 1.
3. S7c is proved from S7b directly. Masser's Lemma 2 and Lemma 4's Bézout count are
   dropped. S7a is now `ProjGroup.gaProd` (Segre `𝔾_a × E`, real definition) plus the
   structure lemma `eq_prod_of_infinite_fst` and the dimension/degree of `ℂ × B`. S6b
   gains `sum_deg_components_le_deg` and `card_le_deg`.
4. S5b′: `exists_independent_coords` takes the denominator `ℓ₀` as input.
5. S0 gains `exists_ratios_nsmul_subset` / `exists_degree_nsmul_le`: the ratios of `mP`
   lie in `K₀(ratios of P)` (degree comparison of S8a).
6. S3b `weilHeight_mul` now assumes `L.Generates s` and `M.Generates t` (it was false:
   all `sᵢ` may vanish at `y`).
7. S0 `IsDefinedOverQbar` also requires `ι 0` to be an algebraic point and a negation
   law with algebraic coefficients (so item 5 needs no `Aut(ℂ/ℚ̄)` argument).
8. S4a is model-based (`exists_uniformization_of_model`, interface from
   `wt/wip/proofs/S4a/Interface.lean`); `ProjGroup.HasModel` bundles the model, and
   `exists_uniformization` now takes `E.HasModel`. `masser_core` (S8a) and
   `masser_embedded` (S8c) take `hM : E.HasModel`; `exists_embedded` (S9a) returns
   `E.HasModel` (to be realised by `AGp.fromCommOver A.sch`). Poincaré (S8b) no longer needs
   to deliver models: see item 9.
9. `masser_core` (S8a) takes `hU : Nonempty (Uniformization E)` instead of `hM`; S8c derives
   it from `hM` via S4a. New `ProjGroup.restrict` (closed irreducible subgroup as a
   `ProjGroup σ`) in S8/Poincare; `poincare` now returns abelian subvarieties `Bᵢ ⊆ E` with
   `fᵢ : E →+ Bᵢ`, `∑ fᵢ = [n]`, restrictions simple and defined over `ℚ̄`, inherited
   uniformizations, and `IsAlgHom`. New interface `isAlgHom_projection` (S8b).
10. S8b `isAlgHom_projection`: `hf` is now `∀ h ∈ H, ∀ k ∈ K, f (h + k) = n • h` (the old
   `n x - f x ∈ K` determines `f` only up to divisibility).

## Proof chosen

Masser, *Small values of the quadratic part of the Néron–Tate height on an abelian
variety*, Compositio Math. 53 (1984) 153–170. A local copy is at `ref/masser1984.txt`
(numdam). The paper never uses derivatives, only values at the points `s v`, so no
multiplicity estimate is needed. Philippon's trick of `t` copies keeps the coefficients
in `ℤ`. The transcendence argument (S4–S8) is done in Masser's classical setting:
`ProjGroup` (S0) is a group variety embedded in `ℙ^σ(ℂ)` with a polynomial group law.
The last stage (S9) reaches it from `SAV.AbVar`. The core S8a uses no Néron–Tate theory.
Its only input is that the multiples `mP` have bounded height. S8c gets that bound from
`2q = h + h∘[-1] + O(1)` (S3e).

## DAG

```
S0 ──┬─────────────► S6a ─► S6b ─┬─► S7b ──────┐
     │                  │         └─► S7a ──────┼─► S7c ─┐
     │                  └─► S4a ─┬─► S4b        │        │
     │                           └─► S5b ───────┘        │
S1a ─► S1b ─► S1c ───────────────────────────────────────┤
S2a, S2b, S2c (independent) ─────────────────────────────┼─► S8a ─┐
S5a (independent) ───────────────────────────────────────┘        ├─► S8c ─┐
                                 S4a ─► S8b ──────────────────────┘        │
nt (task a) ─► S3b ─► S3c ─┐                                              ├─► S9a ─► S9b
               S3d ────────┴─► S3e ───────────────────────────────────────┘
               S3a (independent)
```

Every stage can start now against the sorried interfaces of the stages it depends on.
The arrows show where an interface change would ripple. S1b, S1c, S2a, S2b, S2c, S3d,
S4b, S5a, S6a and S3b depend only on finished or very stable interfaces. Start those first.

## Stages

Sizes are Lean lines including API. Each repo file has at most about 1500 lines, so
large stages split into several files under the given directory.

### S0. Embedded group varieties — `SectionConjecture/Masser/Embedded/` (1–2k)
Definitions (real, in `Scaffold/S0/Embedded.lean`): `PS σ` (complex projective space
with the Zariski topology), `PS.rep/mk/zeroLocus/CutOut/IsComponentOf`, `PS.IsAlgPt`,
`PS.height` (openai/math `Arith.projectiveHeight`), `PS.degree`, `PS.lin`, `IsLocalLaw`,
`IsLocalMap`, `ProjGroup` and `ProjGroup.IsAbelian/IsAlgSubgroup/DefinedIn/IsSimple/
IsDefinedOverQbar/IsAlgHom`. The laws are complete systems: every nonvanishing tuple
represents the value. Deliverables: `exists_ratios_nsmul_subset`, `exists_degree_nsmul_le`
(fields of definition of `mP`). Remaining work is API: `zeroLocus` of homogeneous
polynomials does not depend on the representative, `zeroLocus` sets are exactly the
closed sets, and algebraic points form a subgroup when the variety is over `ℚ̄`.
Ref.: Masser–Wüstholz, Invent. Math. 64 (1981) §1; Lange–Ruppert, Invent. Math. 79 (1985).

### S1. Complex analysis — `SectionConjecture/Masser/Analysis/`
- S1a `Schwarz.lean`. **Done** (`norm_le_of_zeros`, `norm_le_of_iteratedDeriv_eq_zero`).
- S1b `norm_le_of_small_values`. **Done** (Lagrange interpolation at `0..N` plus S1a).
- S1c `norm_le_of_grid`, Masser Lemma 10. **Done**, with `c = 576` (induction on `t`).
  Masser cites Waldschmidt, Astérisque 69–70 (1979), Prop. 7.2.1, which has a misprint.

### S2. Arithmetic — `SectionConjecture/Masser/Arithmetic/`
- S2a `neg_mul_height_le_log_norm`. **Done** (from `Arith.le_norm_map`).
- S2b `exists_int_solution`. **Done**, with `C = 4` and the added hypothesis `0 ≤ H`
  (without it the statement fails for empty `I`). Siegel's lemma in height form, Masser Lemma 6 /
  Anderson–Masser, Math. Z. 174 (1980), Prop. p. 32. Clear denominators with
  `Arith.exists_nat_denom`, then apply openai/math `Shared.conjugate_siegel` (built,
  fully proved, and independent of the discriminant).
- S2c `height_eval_le`, `polyHeight_add_le` (1.5–3k): Masser (3) and (2), i.e.
  Gelfond's inequality via Mathlib's Mahler measure. Ref. Bombieri–Gubler Thm 1.6.13.

### S3. Néron–Tate theory on `SAV.AbVar` — `SectionConjecture/Masser/NeronTate/`
- S3a `AbVar.isProjective` (10–20k): Mumford, *Abelian Varieties*, §6 Appl. 1 (p. 60);
  Milne Thm 7.1. Needs divisors, `O(D)` and the theorem of the square.
- S3b `exists_projectiveHeight_le`, `exists_abs_weilHeight_sub_le`, `weilHeight_mul`
  (3–6k): Hindry–Silverman Thm B.2.5(a) and B.3.2(b). Mathlib has
  `Height.logHeight_eval_le`.
- S3c `pullback_two`, `exists_abs_sym_parallelogram_le`, `exists_abs_two_nsmul_le`
  (10–25k): theorem of the cube (Mumford §5–6: rigidity, seesaw, cube; Cor. 2 and 3,
  pp. 58–59), then S3b.
- S3d `tate_limit` (0.5–1k): abstract Tate limit. Hindry–Silverman Thm B.4.1. Compare
  TauCeti `QuadraticForm/OfParallelogram` and OAI `Exponential/Heights/Canonical`.
- S3e the three `NeronTateLimit` targets (0.5k): S3d applied with S3c.

### S4. Uniformization — `SectionConjecture/Masser/Uniformization/`
- S4a `Uniformization`, `exists_uniformization`, `Uniformization.g_eq` (20–40k). This
  is the largest analytic stage. A compact connected complex Lie group is `ℂ^g/Λ`.
  Pull back `O(1)` and trivialise it on `ℂ^g` (Appell–Humbert). Growth comes from the
  factor of automorphy. Ref. Birkenhake–Lange, *Complex Abelian Varieties*, Ch. 1–3;
  Mumford §1–3; Masser 1984 §2 and Lemma 9. openai/math has only interfaces here
  (`AGp.ExpTheory`, `Theta.Algebraize`, …), not proofs.
- S4b `Uniformization.exists_small_multiple` (0.5–1k): Masser Lemma 8, box principle.

### S5. Auxiliary algebra — `SectionConjecture/Masser/Auxiliary/`
- S5a `exists_poly_of_cartesian` (0.3–0.6k): Masser Lemma 5.
- S5b′ `exists_independent_coords` (1–2k): for a given `ℓ₀` not vanishing identically,
  integer forms `ℓ₁..ℓ_g` with `ℓᵢ/ℓ₀` algebraically independent; graded Noether
  normalization with integer forms (Eisenbud Thm 13.3).

### S6. Hilbert functions and Bézout — `SectionConjecture/Masser/Bezout/`
- S6a `PS.hilbertFn/dim/deg` (real definitions) with `exists_hilbertPoly`,
  `exists_deg_eq`, `hilbertFn_closure`, `hilbertFn_le` (Chardin, Bull. SMF 117
  (1989)), `choose_le_hilbertFn`, `dim_inter_lt` (4–8k). Ref. Hartshorne I.7.
- S6b `sum_deg_components_le` (5–10k): Masser Lemma 3 = Masser–Wüstholz 1983 Ch. 2
  Thm II; Fulton Ex. 8.4.6; Heintz 1983 Thm 1. Also `sum_deg_components_le_deg`,
  `card_le_deg` (0.5–1k): additivity of degree over top-dimensional components.
These are general and reusable, with nothing specific to Masser.

### S7. Zero estimates — `SectionConjecture/Masser/ZeroEstimate/`
- S7a (2–4k): `ProjGroup.gaProd` (`𝔾_a × E` via Segre; the definition is real, its
  five structure obligations are sorried theorems), the structure lemma
  `eq_prod_of_infinite_fst` (Kolchin, Amer. J. Math. 90 (1968)), `dim_gaProd_prod`,
  `card_le_deg_gaProd_prod`. Masser's Lemma 2 is no longer needed.
- S7b `zero_estimate` (15–30k): Philippon, Bull. SMF 114 (1986), Thm 2.1, without
  multiplicities (`T = 0`). Not Masser's Lemma 1 (the progression form of Masser–Wüstholz
  1981/83). Complete proof also in Waldschmidt, *Diophantine Approximation on Linear
  Algebraic Groups*, Thm 5.1 and Ch. 8. **Main risk.**
- S7c `special_zero_estimate` (2–4k): Masser 1984 §2 Proposition, proved from S7b on
  `𝔾_a × E` with `Σ = {s(1, P) : s ≤ S₁}` and S7a (sketch in `Scaffold/S7/Special.lean`).

### S8. Masser's argument — `SectionConjecture/Masser/Main/`
- S8a `masser_core` (4–8k): Masser §4. Parameters (4)–(11); Stewart's trick (S4b);
  Lemma 11 (S2c); Lemma 12 (S2b); Lemmas 13–15 (S1c, S4a, S2a); conclusion (S5a, S7c).
- S8b `poincare` (8–15k): Poincaré complete reducibility (Mumford §19 Thm 1;
  Birkenhake–Lange Thm 5.3.7). `exists_height_map_le` (1–2k) is Masser Lemma 16.
- S8c `masser_embedded` (1–2k): Masser §5.

### S9. Bridge to the targets — `SectionConjecture/Masser/Bridge/`
- S9a `exists_embedded` (5–10k): from `A : AbVar F` with a closed immersion `A → ℙ^σ`
  to a `ProjGroup σ`, via a field embedding `F̄ → ℂ`, Lange–Ruppert addition laws, and
  invariance of heights. Then `masser` (0.5–1k glue).
- S9b `Final.lean` (done in the scaffold): the six targets.

**Total: about 100k–200k lines.** The critical path is S6 → S7b → S7c → S8a. S4a, S3a,
S3c and S8b are large but run in parallel with it.

## Interface risks

- S7b and S8a: checked by the verifier (2026-12-23). S7b is correct once the laws are
  complete systems; S8a and S9/Final are correct as stated.
- S0 `ProjGroup.negLaw`/`addLaw` use one fixed representative `rep`. That is harmless
  for bihomogeneous laws, but an API lemma should prove independence of the representative.
- S2b, S1b, S1c: the constants are explicit but generous. Weaken them if a proof needs it.