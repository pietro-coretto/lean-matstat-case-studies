import SelectedStatisticalProblems.statistical_interfaces
import SelectedStatisticalProblems.slutsky_packaging
import SelectedStatisticalProblems.coverage_audit
import SelectedStatisticalProblems.case_01_MLE_consistency
import SelectedStatisticalProblems.case_02_score_domination
import SelectedStatisticalProblems.case_03_asymptotic_normality
import SelectedStatisticalProblems.case_04_hadamard_differentiability
import SelectedStatisticalProblems.case_05_lasso_oracle

/-!
# `SelectedStatisticalProblems`

Library root.  It imports the shared interface module, the Slutsky packaging,
the coverage audit and the five case-study modules, so that a single
`lake build` elaborates all of them.  The shared elaboration options that
govern every module of this library are declared once, at package scope, in
the `[leanOptions]` table of `lakefile.toml`.
-/
