import Mathlib
import SelectedStatisticalProblems.statistical_interfaces
import SelectedStatisticalProblems.slutsky_packaging

/-!
# Coverage audit against the pinned snapshot

This module makes the paper's coverage claims machine-checkable.  Every
capability the paper reports as already present in the pinned library is
`#check`ed by name below, so the build fails if one of them stops holding;
every capability reported as missing is the object of a textual census
documented in `BUILD_VERIFICATION.md` (absence is not a Lean-expressible
statement, so it is documented, not certified).  The pin is Lean `v4.28.0`
with Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

What the snapshot provides.
`Mathlib/MeasureTheory/Function/ConvergenceInDistribution.lean` defines
convergence in distribution at the level of random variables
(`MeasureTheory.TendstoInDistribution`) with the continuous mapping theorem,
the a.s.-negligible perturbation lemma and Slutsky's theorem.  The interface
`StatisticalInterfaces.TendstoInDistrib` is therefore not new mathematics:
`tendstoInDistrib_iff_tendstoInDistribution` identifies the two whenever the
limit law is the law of a random variable on the same space, and the two
`_via_mathlib` lemmas re-derive the packaging of `slutsky_packaging.lean`
along that identification.

What the two interfaces do not share.  The Mathlib predicate takes the limit
to be a random variable $Z : \Omega \to E$ on the same probability space;
the interface of this development takes it to be a measure $\nu$ on
$\mathbb{R}$.  `law_not_realizable_on_one_point_space` exhibits a
probability space and a law on $\mathbb{R}$ that is the law of no random
variable on it, so the case-study statements, whose limit is an abstract law
carried as a hypothesis, do not follow from the Mathlib results by pure
instantiation.  This change of interface, not of theorem, is the content of
`slutsky_packaging.lean`.

No declaration in this file is admitted; `[MATHLIB-DEP]` marks an imported
Mathlib ingredient.
-/

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section

namespace CoverageAudit

/-! ### Census, by name, of the pinned-snapshot results the paper relies on -/

-- [MATHLIB-DEP] convergence in distribution at the level of random variables.
#check @MeasureTheory.TendstoInDistribution

-- [MATHLIB-DEP] continuous mapping theorem.
#check @MeasureTheory.TendstoInDistribution.continuous_comp

-- [MATHLIB-DEP] perturbation lemma (in probability).
#check @MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub

-- [MATHLIB-DEP] Slutsky's theorem, joint form.
#check @MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInMeasure_const

-- [MATHLIB-DEP] Slutsky's theorem, continuous-map form.
#check @MeasureTheory.TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const

-- [MATHLIB-DEP] Slutsky's theorem, additive form.
#check @MeasureTheory.TendstoInDistribution.add_of_tendstoInMeasure_const

-- [MATHLIB-DEP] convergence in probability implies convergence in distribution.
#check @MeasureTheory.TendstoInMeasure.tendstoInDistribution

-- [MATHLIB-DEP] weak convergence of probability measures and the portmanteau
-- theorem.
#check @MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto
#check @MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto

-- [MATHLIB-DEP] converse Prokhorov / tightness.
#check @MeasureTheory.isTightMeasureSet_of_isCompact_closure

-- [MATHLIB-DEP] strong law of large numbers (used by Case 1).
#check @ProbabilityTheory.strong_law_ae

-- [MATHLIB-DEP] sub-Gaussian moment API (the base of the Case 5 hypotheses).
#check @ProbabilityTheory.HasSubgaussianMGF

-- [MATHLIB-DEP] Chernoff bound for a sub-Gaussian random variable.
#check @ProbabilityTheory.HasSubgaussianMGF.measure_ge_le

-- [MATHLIB-DEP] Hoeffding's inequality for sums of independent sub-Gaussian
-- variables.
#check @ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
#check @ProbabilityTheory.HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun

-- [MATHLIB-DEP] Hoeffding's lemma for bounded, centred random variables.
#check @ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero


/-! ### The two interfaces agree when the limit law is realized on the space -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The interface `TendstoInDistrib` and Mathlib's `TendstoInDistribution`
are the same predicate once the limit law is presented as the law of a
random variable on the same space. -/

theorem tendstoInDistrib_iff_tendstoInDistribution
    {X : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    StatisticalInterfaces.TendstoInDistrib P X (P.map Z) ↔ TendstoInDistribution X atTop Z P := by
  constructor
  · intro h
    exact ⟨fun n => (h.1 n).aemeasurable, hZ,
      StatisticalInterfaces.tendsto_probabilityMeasure_of_tendstoInDistrib h⟩
  · intro h
    refine StatisticalInterfaces.tendstoInDistrib_of_tendsto_probabilityMeasure
      (fun n => (h.forall_aemeasurable n).aestronglyMeasurable)
      (Measure.isProbabilityMeasure_map hZ) h.tendsto

/-- The perturbation lemma of `slutsky_packaging.lean`, re-derived from the
Mathlib one along the identification above.  The hypothesis that the limit
law is realized by a random variable on $\Omega$ is what the proof in
`slutsky_packaging.lean` avoids. -/

theorem tendstoInDistrib_of_ae_tendsto_sub_via_mathlib
    {X Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hXm : ∀ n, AEMeasurable (X n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω - Y n ω) atTop (𝓝 0))
    (hY : StatisticalInterfaces.TendstoInDistrib P Y (P.map Z)) :
    StatisticalInterfaces.TendstoInDistrib P X (P.map Z) := by
  rw [tendstoInDistrib_iff_tendstoInDistribution hZ] at hY ⊢
  refine tendstoInDistribution_of_tendstoInMeasure_sub (X := Y) X Z hY ?_ hXm
  refine tendstoInMeasure_of_tendsto_ae
    (fun n => ((hXm n).sub (hY.forall_aemeasurable n)).aestronglyMeasurable) ?_
  filter_upwards [hae] with ω hω
  simpa using hω

/-- Multiplicative Slutsky, re-derived from Mathlib's continuous-map
Slutsky theorem. -/

theorem tendstoInDistrib_mul_of_ae_tendsto_const_via_mathlib
    {S A : ℕ → Ω → ℝ} {Z : Ω → ℝ} {a : ℝ} (hZ : AEMeasurable Z P)
    (hAm : ∀ n, AEMeasurable (A n) P)
    (hS : StatisticalInterfaces.TendstoInDistrib P S (P.map Z))
    (hA : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 a)) :
    StatisticalInterfaces.TendstoInDistrib P (fun n ω => S n ω * A n ω)
      (P.map (fun ω => Z ω * a)) := by
  rw [tendstoInDistrib_iff_tendstoInDistribution hZ] at hS
  rw [tendstoInDistrib_iff_tendstoInDistribution (hZ.mul_const a)]
  have hAmeas : TendstoInMeasure P (fun n => A n) atTop (fun _ => a) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hAm n).aestronglyMeasurable)
      (by filter_upwards [hA] with ω hω using hω)
  exact hS.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => x.1 * x.2) (by fun_prop) hAmeas hAm


/-! ### Why the interfaces are not interchangeable -/

/-- On a one-point probability space every random variable has a Dirac law,
so the uniform law on $[0, 1]$ is the law of no random variable there.
Consequently a statement whose limit is an abstract probability measure, the
shape of the case-study theorems, is strictly more general than the
corresponding `TendstoInDistribution` statement, and cannot be obtained from
it by instantiating the limit variable. -/

theorem law_not_realizable_on_one_point_space (Z : Unit → ℝ) :
    (Measure.dirac ()).map Z ≠ (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  intro hcontra
  have hZmeas : Measurable Z := measurable_from_top
  have h1 : ((Measure.dirac ()).map Z) {Z ()} = 1 := by
    rw [Measure.map_dirac hZmeas]
    simp
  have h2 : (volume.restrict (Set.Icc (0 : ℝ) 1)) {Z ()} = 0 := by
    refine le_antisymm ?_ (zero_le _)
    calc (volume.restrict (Set.Icc (0 : ℝ) 1)) {Z ()} ≤ volume {Z ()} :=
          Measure.restrict_le_self _
      _ = 0 := Real.volume_singleton
  rw [hcontra, h2] at h1
  exact zero_ne_one h1


/-! ### The Case 5 deviation input is a union bound away from the snapshot

The deviation hypothesis of Case 5 (`hdevp`) is a maximal inequality: a tail
bound for the largest of $p$ coordinatewise sums.  The paper reports the
concentration inputs as missing infrastructure; the audit shows that only
part of that is accurate.  The pinned snapshot already has Hoeffding's
inequality for sums of independent sub-Gaussian variables, and the maximum
over a finite index set follows from it by a union bound, proved here.  What
the snapshot does not supply, and what the audit could not find under any
name, is the covariance concentration for random designs behind the
restricted-eigenvalue hypothesis (`hrep`).
-/

/-- **Maximal inequality** for a finite family of sub-Gaussian random
variables, obtained from the pinned snapshot's Chernoff bound by a union
bound:
$$ P\bigl(\exists i \in s : |X_i| \ge \varepsilon\bigr)
   \le 2|s|\, e^{-\varepsilon^2/(2c)}. $$ -/

theorem measureReal_exists_abs_ge_le {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ) (c : ℝ≥0)
    (h : ∀ i ∈ s, ProbabilityTheory.HasSubgaussianMGF (X i) c P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ∃ i ∈ s, ε ≤ |X i ω|} ≤ 2 * s.card * Real.exp (-ε ^ 2 / (2 * c)) := by
  have hsub : {ω | ∃ i ∈ s, ε ≤ |X i ω|} ⊆ ⋃ i ∈ s, ({ω | ε ≤ X i ω} ∪ {ω | ε ≤ (-X i) ω}) := by
    rintro ω ⟨i, hi, hεi⟩
    refine Set.mem_biUnion hi ?_
    rcases abs_cases (X i ω) with ⟨he, _⟩ | ⟨he, _⟩
    · exact Or.inl (by simpa [he] using hεi)
    · exact Or.inr (by simp only [Set.mem_setOf_eq, Pi.neg_apply]; linarith [hεi, he.symm])
  calc P.real {ω | ∃ i ∈ s, ε ≤ |X i ω|}
      ≤ P.real (⋃ i ∈ s, ({ω | ε ≤ X i ω} ∪ {ω | ε ≤ (-X i) ω})) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i ∈ s, P.real ({ω | ε ≤ X i ω} ∪ {ω | ε ≤ (-X i) ω}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ s, (2 * Real.exp (-ε ^ 2 / (2 * c))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        refine (measureReal_union_le _ _).trans ?_
        have h1 := (h i hi).measure_ge_le hε
        have h2 := (h i hi).neg.measure_ge_le hε
        linarith
    _ = 2 * s.card * Real.exp (-ε ^ 2 / (2 * c)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The shape consumed by the Case 5 deviation hypothesis: for $p$
coordinates, each a sum of $n$ independent sub-Gaussian summands, the
maximum obeys the bound $2p\, e^{-\varepsilon^2/(2nc)}$.  Everything used
here is in the pinned snapshot. -/

theorem measureReal_exists_abs_sum_ge_le {p n : ℕ} (V : Fin p → ℕ → Ω → ℝ) (c : ℝ≥0)
    (hindep : ∀ j, ProbabilityTheory.iIndepFun (V j) P)
    (hsub : ∀ j, ∀ i ∈ Finset.range n, ProbabilityTheory.HasSubgaussianMGF (V j i) c P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ∃ j : Fin p, ε ≤ |∑ i ∈ Finset.range n, V j i ω|} ≤
      2 * p * Real.exp (-ε ^ 2 / (2 * (n * c))) := by
  have hX : ∀ j ∈ (Finset.univ : Finset (Fin p)),
      ProbabilityTheory.HasSubgaussianMGF (fun ω => ∑ i ∈ Finset.range n, V j i ω) (n * c) P := by
    intro j _
    have := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun (hindep j) (c := fun _ => c)
      (s := Finset.range n) (hsub j)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  simpa using measureReal_exists_abs_ge_le Finset.univ
    (fun j ω => ∑ i ∈ Finset.range n, V j i ω) (n * c) hX hε

end CoverageAudit
