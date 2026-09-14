<!-- Author: Pietro Coretto | Last update: 02-09-2026 -->

# FIVE PROBLEMS IN MATHEMATICAL STATISTICS, WITH THE LEAN PROOF ASSISTANT

This is the Lean 4 / Mathlib development accompanying the paper 
_Statistical Theory in the Age of Machine-Assisted Mathematics: Rethinking How Theory Is Made and Taught_
([preprint available, arXiv:2609.04481](https://arxiv.org/abs/2609.04481))
It is a self-contained, reproducible snapshot: everything needed to build is here, including the dependency lockfile.
Mathlib itself is not included; the commands below fetch it at the exact pinned revision.

**The complete guide to this code is the supplement PDF that accompanies the paper.**
It documents each file, how it maps onto the paper's argument, what a successful build does and does not certify, and how to reuse the development.
This README is only a quick start.

## CONTENTS

<pre>
.
├── <a href="lean-toolchain">lean-toolchain</a>
├── <a href="lakefile.toml">lakefile.toml</a>
├── <a href="lake-manifest.json">lake-manifest.json</a>
├── <a href="BUILD_VERIFICATION.md">BUILD_VERIFICATION.md</a>
├── <a href="LICENSE">LICENSE</a>
├── <a href="NOTICE">NOTICE</a>
├── <a href="SelectedStatisticalProblems.lean">SelectedStatisticalProblems.lean</a>
└── <a href="SelectedStatisticalProblems">SelectedStatisticalProblems/</a>
    ├── <a href="SelectedStatisticalProblems/statistical_interfaces.lean">statistical_interfaces.lean</a>
    ├── <a href="SelectedStatisticalProblems/slutsky_packaging.lean">slutsky_packaging.lean</a>
    ├── <a href="SelectedStatisticalProblems/coverage_audit.lean">coverage_audit.lean</a>
    ├── <a href="SelectedStatisticalProblems/case_01_MLE_consistency.lean">case_01_MLE_consistency.lean</a>
    ├── <a href="SelectedStatisticalProblems/case_02_score_domination.lean">case_02_score_domination.lean</a>
    ├── <a href="SelectedStatisticalProblems/case_03_asymptotic_normality.lean">case_03_asymptotic_normality.lean</a>
    ├── <a href="SelectedStatisticalProblems/case_04_hadamard_differentiability.lean">case_04_hadamard_differentiability.lean</a>
    ├── <a href="SelectedStatisticalProblems/case_05_lasso_oracle.lean">case_05_lasso_oracle.lean</a>
    └── <a href="SelectedStatisticalProblems/axiom_audit.lean">axiom_audit.lean</a>
</pre>

The library root imports the interface, packaging, coverage-audit and case modules; `axiom_audit.lean`
imports the root, and the library glob in `lakefile.toml` includes it, so `lake build` elaborates it too
and its axiom-profile lines appear in the build log.

## REQUIREMENTS

`elan`, the Lean toolchain manager, and a network connection.
Installation: 
[https://leanprover-community.github.io/get_started.html](https://leanprover-community.github.io/get_started.html)
Once installed, `elan` reads `lean-toolchain` and selects the pinned toolchain by itself.

## BUILDING

From this directory:

```sh
# 1) fetch the prebuilt Mathlib oleans for the pinned commit
#    (building Mathlib from source is impractical)
lake exe cache get

# 2) elaborate the whole library: interfaces, packaging, coverage audit, the
#    five case modules and the axiom audit, whose output is printed here
lake build
```

A single module can be elaborated on its own:

```sh
lake build SelectedStatisticalProblems.case_01_MLE_consistency
```

Do not run `lake update`.
It would regenerate the lockfile against current Mathlib and defeat the purpose of the pin.
The pinned revisions are recorded in `BUILD_VERIFICATION.md`.

To read and navigate the code, open this directory in your favorite IDE with the Lean 4 extension; after `lake exe cache get` the editor resolves Mathlib and every declaration is clickable.

## STATUS

The development builds under the pinned toolchain with Mathlib at commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
It contains **no admitted step**: the whole library elaborates with zero `sorry`.
`SelectedStatisticalProblems/coverage_audit.lean` records, in a form the kernel rechecks at every build, which of the ingredients used by the five cases the pinned snapshot already provides.
No `axiom`, no `sorry` and no `admit` declaration occurs anywhere; `#print axioms` on every headline theorem reports only Lean's standard axioms `propext`, `Classical.choice`, `Quot.sound`.
Details are in `BUILD_VERIFICATION.md` and in the supplement PDF.

## HOW TO READ THE SOURCES

The sources are written to be readable without prior exposure to Lean.
Three kinds of text alternate in each file, separated by blank lines.

- Comments.
  `/-! ... -/` opens a module or section comment: the file header and the section banners (`## A.`, `## B.`, ...).
  `/-- ... -/` is a docstring, the mathematical statement in prose of the declaration that follows it.
  `/- ... -/` holds the structured audit annotations described below.
  `-- ...` is a line comment, used inside proofs for the main steps.
  Mathematics in comments is written in LaTeX, `$...$` inline and `$$...$$` displayed; Lean identifiers are set in backticks.
- Statements.
  A declaration begins with `theorem`, `lemma` or `def`, followed by its name, its hypotheses (each in parentheses, as `(name : type)`), a colon, and the claim.
  Everything up to `:=` is the statement; the order of the hypotheses is the order of the quantifiers.
- Proofs.
  After `:= by` come the tactic steps, indented by two spaces; a proof given as a single term follows `:=` directly.
  A successful build means that the kernel has checked every proof from the listed hypotheses.

Each annotated declaration is laid out in the same order: audit block, docstring, statement, proof.

## READING THE ANNOTATIONS

The source carries four kinds of structured comment tag: `[TEXTBOOK]` records an interpretive source anchor, `[MATHLIB-DEP]` records library results relied upon, `[SORRY]` marks an admitted and therefore unverified step (no occurrence remains in this snapshot), and `[GAP]` documents an assumption or perimeter issue.
Every `[GAP]` record carries a hypothesis identifier `(id)`, a source-anchor tier `(tier)`, and three fields: `(a) missing`, what the informal argument uses without stating; `(b) omitted`, where the cited source elides it; `(c) Lean resolution`, how the formal statement handles it.
Source-anchor labels are human-audited correspondence claims, not machine-certified facts.
The supplement PDF explains the protocol and inventories every `[GAP]`.

## LICENSE

Apache-2.0. See `LICENSE` and `NOTICE`.

## CITATION

The paper is under review. Please cite the preprint version as "_<ISN>_", or use the bibtex entry  <INS>.
