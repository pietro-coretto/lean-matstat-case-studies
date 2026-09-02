import SelectedStatisticalProblems

/-!
# Axiom audit

This module makes the axiom-profile check executable.  Every declaration
listed here must print exactly `[propext, Classical.choice, Quot.sound]`; in
particular `sorryAx` must not appear anywhere.  The profile lines are printed
in the log of a plain `lake build`, since the library glob of
`lakefile.toml` covers this module.
-/

-- The headline declarations of the five cases.

#print axioms Case01.normal_mle_consistent
#print axioms Case02.normal_score_identity_via_interchange
#print axioms Case03.score_equation_expansion
#print axioms Case03.random_arg_tendsto
#print axioms Case03.pointwise_not_random_arg
#print axioms Case04.parabola_not_hadamard
#print axioms Case04.HasFDerivAt.hasHadamardDerivAt
#print axioms Case04.hadamard_delta_method_curve
#print axioms Case05.deterministic_oracle
#print axioms Case05.lasso_oracle_union_bound

-- The distributional packaging of `slutsky_packaging.lean`.

#print axioms StatisticalInterfaces.tendstoInDistrib_of_ae_tendsto_sub
#print axioms StatisticalInterfaces.tendstoInDistrib_mul_of_ae_tendsto_const

-- The final theorems of Cases 3 and 4, which consume the packaging.

#print axioms Case03.asymptotic_normality
#print axioms Case04.functional_delta_method

-- The coverage audit: identification with the pinned snapshot's own predicate,
-- the two packaging lemmas re-derived from Mathlib along it, the interface-gap
-- counterexample, and the two maximal inequalities.

#print axioms CoverageAudit.tendstoInDistrib_iff_tendstoInDistribution
#print axioms CoverageAudit.tendstoInDistrib_of_ae_tendsto_sub_via_mathlib
#print axioms CoverageAudit.tendstoInDistrib_mul_of_ae_tendsto_const_via_mathlib
#print axioms CoverageAudit.law_not_realizable_on_one_point_space
#print axioms CoverageAudit.measureReal_exists_abs_ge_le
#print axioms CoverageAudit.measureReal_exists_abs_sum_ge_le

-- The general-parameter-space forms of the two Case 3 lemmas.

#print axioms Case03.random_arg_tendsto_general
#print axioms Case03.ulln_of_pointwise_equilipschitz_general
