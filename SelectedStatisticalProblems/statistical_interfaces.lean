import Mathlib

/-!
# Shared statistical interfaces

The random-variable-level convergence-in-distribution predicate used by
Cases 3 and 4 and by `slutsky_packaging.lean`.  The predicate records the
measurability of every random variable and requires the target law to be a
probability measure, so that these obligations are carried in the type
rather than left to prose.
-/

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace StatisticalInterfaces

/-- **Convergence in distribution of real random variables**, through bounded
continuous test functions: $Z_n \to_d \nu$ if
$\int g(Z_n)\, dP \to \int g\, d\nu$ for every bounded continuous
$g : \mathbb{R} \to \mathbb{R}$.  The definition includes the
measurable-random-variable and probability-law obligations needed for its
statistical interpretation. -/

def TendstoInDistrib {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Zn : ℕ → Ω → ℝ) (ν : Measure ℝ) : Prop :=
  (∀ n, AEStronglyMeasurable (Zn n) P) ∧
    IsProbabilityMeasure ν ∧
    ∀ g : ℝ → ℝ, Continuous g → (∃ C, ∀ x, |g x| ≤ C) →
      Tendsto (fun n => ∫ ω, g (Zn n ω) ∂P) atTop
        (𝓝 (∫ x, g x ∂ν))

end StatisticalInterfaces
