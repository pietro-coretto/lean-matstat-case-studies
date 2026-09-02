# Build-verification record

This note records verification of the revised code snapshot dated 2026-08-18.

## Verification status

The exact packaged revision was built from `code/` with the pinned toolchain and lockfile.
The commands `lake exe cache get` and `lake build` completed successfully, scheduling 8036 jobs;
the whole-library build elaborated the shared interface module, the Slutsky-packaging module, the
coverage-audit module, all five case modules, and the axiom-audit module.  The audit module is
reached because the `lean_lib` entry of `lakefile.toml` globs the root together with its
submodules; the 22 axiom-profile lines are therefore printed by the plain `lake build`.

## Toolchain and dependency pin

- Lean: `leanprover/lean4:v4.28.0`.
- Mathlib input revision: `v4.28.0`.
- Exact Mathlib commit: `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
- Transitive revisions are fixed by `lake-manifest.json`.

## Reproduction commands

```sh
lake exe cache get
lake build
```

The root module imports `statistical_interfaces`, `slutsky_packaging`, `coverage_audit` and all
five case modules; `axiom_audit` imports the root and is covered by the library glob.

## Admission census

**Zero** proof-level `sorry` tokens remain in the project sources.

No `axiom` and no `admit` declaration occurs in the project sources.

## Coverage audit

`SelectedStatisticalProblems/coverage_audit.lean` records what the pinned snapshot does and does
not provide among the ingredients the five cases use.  Claims of *presence* are recorded as
`#check`s of the declaration by name, so the build fails if one of them stops holding:
`MeasureTheory.TendstoInDistribution` and its continuous-mapping, perturbation and Slutsky
theorems; `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto` and the bounded-Lipschitz
reduction of the portmanteau theorem; `isTightMeasureSet_of_isCompact_closure`;
`ProbabilityTheory.strong_law_ae`; the sub-Gaussian MGF API with the Chernoff bound, Hoeffding's
lemma and Hoeffding's inequality for sums of independent sub-Gaussian summands.

The module also proves:

- `CoverageAudit.tendstoInDistrib_iff_tendstoInDistribution`: the identification is not always
  available, so the law-valued statements of cases 3 and 4 are strictly more general;
- `CoverageAudit.measureReal_exists_abs_ge_le` and
  `CoverageAudit.measureReal_exists_abs_sum_ge_le`: the sub-Gaussian maximal inequality behind
  the deviation hypothesis of case 5, obtained from the snapshot's Hoeffding bounds by a union
  bound.

Claims of *absence* cannot be certified by a Lean file; they are searches over the library sources
at the pinned commit that returned nothing, and they are listed, with the search terms, in the
coverage-audit section of the supplement: central limit theorems in any form and the Lévy
continuity theorem, uniform laws of large numbers and Glivenko–Cantelli, empirical-process theory
and Donsker theorems, covariance and restricted-eigenvalue concentration for random designs,
measurable selection for estimators defined by optimization, and Z-/M-estimation infrastructure.

## Certification

A successful build certifies each proved declaration from its formal hypotheses.
It does not certify the fidelity of prose-to-Lean correspondence, model-specific interpretations
absent from theorem types, or statistical inputs supplied as hypotheses -- the CLT hypothesis of
case 3, the Donsker-type hypothesis and the a.s. remainder control of case 4, and the
concentration inputs of case 5 are hypotheses of theorems, not theorems.

## Axiom audit

`SelectedStatisticalProblems/axiom_audit.lean` prints the axiom profile of the headline
declarations, of the two Slutsky-packaging lemmas, of the two formerly admitted case theorems, of
the six results of the coverage-audit module, and of the Case-3 non-implication and the two
general-parameter-space forms of the Case-3 lemmas: 22 declarations in all, printed in the log of
a plain `lake build`.  In this snapshot every one of them reports exactly

```
[propext, Classical.choice, Quot.sound]
```

and `sorryAx` occurs nowhere.
