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
further `sorry`. `Scaffold/S1/Schwarz.lean` is already fully proved.

Build: `drafts/masser/bin/build-scaffold` compiles everything in order and writes `.olean`
files to `drafts/masser/.olean`. It goes through the shared leanslot limiter.
`FROM=masser/Scaffold/S4/Box drafts/masser/bin/build-scaffold` resumes the build from a
given file. A single file: `drafts/masser/bin/mslot drafts/masser/Scaffold/X/Y.lean`.
Task (a)'s `drafts/nt/NeronTate.lean` is compiled as module `nt.NeronTate`.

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
S0 ──┬─────────────► S6a ─► S6b ─► S7a ─► S7b ─┐
     │                  └─► S4a ─┬─► S4b        ├─► S7c ─┐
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
IsDefinedOverQbar/IsAlgHom`. Remaining work is API: `zeroLocus` of homogeneous
polynomials does not depend on the representative, `zeroLocus` sets are exactly the
closed sets, and algebraic points form a subgroup when the variety is over `ℚ̄`.
Ref.: Masser–Wüstholz, Invent. Math. 64 (1981) §1; Lange–Ruppert, Invent. Math. 79 (1985).

### S1. Complex analysis — `SectionConjecture/Masser/Analysis/`
- S1a `Schwarz.lean`. **Done** (`norm_le_of_zeros`, `norm_le_of_iteratedDeriv_eq_zero`).
- S1b `norm_le_of_small_values` (0.5–1k): Lagrange interpolation at `0..N` plus S1a.
- S1c `norm_le_of_grid` (1–2k), Masser Lemma 10: induction on `t` using S1a and S1b.
  Masser cites Waldschmidt, Astérisque 69–70 (1979), Prop. 7.2.1, which has a misprint.

### S2. Arithmetic — `SectionConjecture/Masser/Arithmetic/`
- S2a `neg_mul_height_le_log_norm` (0.3k): Liouville. Use `h(α⁻¹) = h(α)` and
  `Arith.Emb.abv_le`. Ref. Bombieri–Gubler, Prop. 1.5.15.
- S2b `exists_int_solution` (1–2k): Siegel's lemma in height form, Masser Lemma 6 /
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
- S5b `exists_independent_coords` (1–2k): graded Noether normalization with integer
  forms (Eisenbud Thm 13.3).

### S6. Hilbert functions and Bézout — `SectionConjecture/Masser/Bezout/`
- S6a `PS.hilbertFn/dim/deg` (real definitions) with `exists_hilbertPoly`,
  `exists_deg_eq`, `hilbertFn_closure`, `hilbertFn_le` (Chardin, Bull. SMF 117
  (1989)), `choose_le_hilbertFn`, `dim_inter_lt` (4–8k). Ref. Hartshorne I.7.
- S6b `sum_deg_components_le` (5–10k): Masser Lemma 3 = Masser–Wüstholz 1983 Ch. 2
  Thm II; Fulton Ex. 8.4.6; Heintz 1983 Thm 1.
These are general and reusable, with nothing specific to Masser.

### S7. Zero estimates — `SectionConjecture/Masser/ZeroEstimate/`
- S7a `exists_algSubgroup_between` (Masser Lemma 2; 2–4k). Still TODO, and designable
  now: `ProjGroup.gaProd` (`𝔾_a × E` via Segre, 1–2k) and Masser Lemma 4 (Kolchin,
  Amer. J. Math. 90 (1968); 2–3k).
- S7b `zero_estimate` (15–30k): Philippon, Bull. SMF 114 (1986), Thm 2.1, without
  multiplicities. Also Masser–Wüstholz, Invent. Math. 64 (1981); Waldschmidt,
  *Diophantine Approximation on Linear Algebraic Groups*, Thm 5.1 and Ch. 8. **Main risk.**
- S7c `special_zero_estimate` (2–4k): Masser 1984 §2 Proposition (pp. 159–160).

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

- S7b: the inequality is Philippon's Thm 2.1 converted to `PS.deg`/`PS.dim`, with the
  constant absorbing `deg G`. Check it against Philippon before starting, and adjust the
  scaffold statement if needed.
- S8a: the hypothesis "the heights of `mP` are `≤ c₀` for `m ≤ C D^κ`" replaces Masser's
  (12)–(13). Check that §4 uses `q` nowhere else. It appears to use it only through (13).
- S0 `ProjGroup.negLaw`/`addLaw` use one fixed representative `rep`. That is harmless
  for bihomogeneous laws, but an API lemma should prove independence of the representative.
- S2b, S1b, S1c: the constants are explicit but generous. Weaken them if a proof needs it.
