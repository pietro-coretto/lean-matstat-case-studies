import Mathlib
import SelectedStatisticalProblems.statistical_interfaces

/-!
# Random-variable-level Slutsky packaging

The two distributional glue steps consumed by Cases 3 and 4, proved from
the pinned Mathlib snapshot: the almost-surely-negligible perturbation lemma
`tendstoInDistrib_of_ae_tendsto_sub` (used by `Case04.functional_delta_method`)
and multiplicative Slutsky `tendstoInDistrib_mul_of_ae_tendsto_const` (used
by `Case03.asymptotic_normality`).  Both are stated for the shared interface
`StatisticalInterfaces.TendstoInDistrib`, at the level of random variables.

Route.  The interface is identified with Mathlib's weak convergence of
`ProbabilityMeasure ℝ`; the perturbation lemma then follows from the
bounded-Lipschitz reduction of the portmanteau theorem plus dominated
convergence, its in-probability form along a.e.-convergent subsequences,
and multiplicative Slutsky from the uniform tightness of a weakly
convergent sequence (converse Prokhorov) by the usual tail-split estimate.

No declaration in this file is admitted; `[MATHLIB-DEP]` marks the Mathlib
ingredients.
-/

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section

namespace StatisticalInterfaces

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### Identification with weak convergence of the laws -/

/-
[MATHLIB-DEP] MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto
-/

/-- The interface `TendstoInDistrib` implies weak convergence of the laws
$P \circ Z_n^{-1}$ in Mathlib's `ProbabilityMeasure` topology. -/

theorem tendsto_probabilityMeasure_of_tendstoInDistrib
    {Zn : ℕ → Ω → ℝ} {ν : Measure ℝ} (h : TendstoInDistrib P Zn ν) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨P.map (Zn n),
        Measure.isProbabilityMeasure_map (h.1 n).aemeasurable⟩)
      atTop (𝓝 ⟨ν, h.2.1⟩) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hmap : ∀ n, ∫ x, f x ∂(P.map (Zn n)) = ∫ ω, f (Zn n ω) ∂P := by
    intro n
    rw [integral_map (h.1 n).aemeasurable f.continuous.aestronglyMeasurable]
  simp only [ProbabilityMeasure.coe_mk, hmap]
  exact h.2.2 f f.continuous ⟨‖f‖, fun x => by simpa using f.norm_coe_le_norm x⟩

/-- Conversely, weak convergence of the laws gives the interface
`TendstoInDistrib`. -/

theorem tendstoInDistrib_of_tendsto_probabilityMeasure
    {Zn : ℕ → Ω → ℝ} {ν : Measure ℝ} (hm : ∀ n, AEStronglyMeasurable (Zn n) P)
    (hν : IsProbabilityMeasure ν)
    (h : Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨P.map (Zn n),
        Measure.isProbabilityMeasure_map (hm n).aemeasurable⟩) atTop (𝓝 ⟨ν, hν⟩)) :
    TendstoInDistrib P Zn ν := by
  refine ⟨hm, hν, ?_⟩
  rintro g hg ⟨C, hC⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h
  let f : BoundedContinuousFunction ℝ ℝ :=
    ⟨⟨g, hg⟩, ⟨2 * C, fun x y => by
      have h1 := hC x
      have h2 := hC y
      rw [Real.dist_eq]
      cases abs_cases (g x - g y) <;> cases abs_cases (g x) <;> cases abs_cases (g y) <;>
        linarith⟩⟩
  have hlim := h f
  simp only [ProbabilityMeasure.coe_mk] at hlim
  have hmap : ∀ n, ∫ x, f x ∂(P.map (Zn n)) = ∫ ω, g (Zn n ω) ∂P := by
    intro n
    show ∫ x, g x ∂(P.map (Zn n)) = _
    rw [integral_map (hm n).aemeasurable hg.aestronglyMeasurable]
  simpa [hmap] using hlim

/-! ### The perturbation lemma -/

/-
[MATHLIB-DEP] MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto
[MATHLIB-DEP] MeasureTheory.tendsto_integral_of_dominated_convergence
-/

/-- **The perturbation (Slutsky) lemma at the level of random variables.**
An almost surely negligible perturbation does not change the weak limit: if
$X_n - Y_n \to 0$ almost surely and $Y_n \to_d \nu$, then $X_n \to_d \nu$.
This is the Slutsky step consumed by `Case04.functional_delta_method`. -/

theorem tendstoInDistrib_of_ae_tendsto_sub {X Y : ℕ → Ω → ℝ} {ν : Measure ℝ}
    (hXm : ∀ n, AEStronglyMeasurable (X n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω - Y n ω) atTop (𝓝 0))
    (hY : TendstoInDistrib P Y ν) :
    TendstoInDistrib P X ν := by
  refine tendstoInDistrib_of_tendsto_probabilityMeasure hXm hY.2.1 ?_
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hCf⟩ ⟨L, hL⟩
  have hfc : Continuous f := hL.continuous
  have hbd : ∀ x, |f x| ≤ |f 0| + C := by
    intro x
    have h1 : dist (f x) (f 0) ≤ C := hCf x 0
    rw [Real.dist_eq] at h1
    cases abs_cases (f x - f 0) <;> cases abs_cases (f x) <;> cases abs_cases (f 0) <;> linarith
  have hint : ∀ (Z : ℕ → Ω → ℝ), (∀ n, AEStronglyMeasurable (Z n) P) → ∀ n,
      Integrable (fun ω => f (Z n ω)) P := by
    intro Z hZ n
    refine Integrable.mono' (integrable_const (|f 0| + C))
      (hfc.comp_aestronglyMeasurable (hZ n)) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact hbd _
  have hmap : ∀ (Z : ℕ → Ω → ℝ), (∀ n, AEStronglyMeasurable (Z n) P) → ∀ n,
      ∫ x, f x ∂(P.map (Z n)) = ∫ ω, f (Z n ω) ∂P := by
    intro Z hZ n
    rw [integral_map (hZ n).aemeasurable hfc.aestronglyMeasurable]
  have hdiff : Tendsto (fun n => ∫ ω, (f (X n ω) - f (Y n ω)) ∂P) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * (|f 0| + C)) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact (hfc.comp_aestronglyMeasurable (hXm n)).sub (hfc.comp_aestronglyMeasurable (hY.1 n))
    · intro n
      filter_upwards with ω
      have h1 := hbd (X n ω)
      have h2 := hbd (Y n ω)
      rw [Real.norm_eq_abs]
      cases abs_cases (f (X n ω) - f (Y n ω)) <;> cases abs_cases (f (X n ω)) <;>
        cases abs_cases (f (Y n ω)) <;> linarith
    · filter_upwards [hae] with ω hω
      refine squeeze_zero_norm (a := fun n => (L : ℝ) * dist (X n ω) (Y n ω)) (fun n => ?_) ?_
      · rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact hL.dist_le_mul _ _
      · have hd : Tendsto (fun n => dist (X n ω) (Y n ω)) atTop (𝓝 0) := by
          simpa [Real.dist_eq] using hω.abs
        simpa using hd.const_mul (L : ℝ)
  have hYlim : Tendsto (fun n => ∫ ω, f (Y n ω) ∂P) atTop (𝓝 (∫ x, f x ∂ν)) :=
    hY.2.2 f hfc ⟨|f 0| + C, hbd⟩
  have hsum := hYlim.add hdiff
  rw [add_zero] at hsum
  simp only [ProbabilityMeasure.coe_mk, hmap X hXm]
  refine hsum.congr (fun n => ?_)
  rw [integral_sub (hint X hXm n) (hint Y hY.1 n)]
  ring

/-! ### Tightness and multiplicative Slutsky -/

/-
[MATHLIB-DEP] MeasureTheory.isTightMeasureSet_of_isCompact_closure (converse
Prokhorov)
[MATHLIB-DEP] MeasureTheory.tendsto_measure_norm_gt_of_isTightMeasureSet
-/

/-- Weak convergence of the laws makes the sequence uniformly tight: for
every $\eta > 0$ there is a threshold $K$ with $P(|Z_n| > K) \le \eta$ for
every $n$. -/

theorem exists_uniform_tail_bound_of_tendstoInDistrib
    {Zn : ℕ → Ω → ℝ} {ν : Measure ℝ} (h : TendstoInDistrib P Zn ν) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, P {ω | K < |Zn n ω|} ≤ η := by
  set μs : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨P.map (Zn n), Measure.isProbabilityMeasure_map (h.1 n).aemeasurable⟩ with hμs
  have hconv : Tendsto μs atTop (𝓝 (⟨ν, h.2.1⟩ : ProbabilityMeasure ℝ)) :=
    tendsto_probabilityMeasure_of_tendstoInDistrib h
  have hcomp : IsCompact (insert (⟨ν, h.2.1⟩ : ProbabilityMeasure ℝ) (Set.range μs)) :=
    hconv.isCompact_insert_range
  have htight := isTightMeasureSet_of_isCompact_closure
    (S := insert (⟨ν, h.2.1⟩ : ProbabilityMeasure ℝ) (Set.range μs))
    (by rw [IsClosed.closure_eq hcomp.isClosed]; exact hcomp)
  have hlim := tendsto_measure_norm_gt_of_isTightMeasureSet htight
  rw [ENNReal.tendsto_atTop_zero] at hlim
  obtain ⟨r, hr⟩ := hlim η hη
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n => ?_⟩
  have hmem : (μs n : Measure ℝ) ∈
      {x | ∃ μ ∈ insert (⟨ν, h.2.1⟩ : ProbabilityMeasure ℝ) (Set.range μs), (μ : Measure ℝ) = x} :=
    ⟨μs n, Set.mem_insert_of_mem _ ⟨n, rfl⟩, rfl⟩
  have hle : (μs n : Measure ℝ) {x : ℝ | max r 1 < ‖x‖} ≤ η :=
    le_trans (le_iSup₂ (f := fun μ (_ : μ ∈ {x | ∃ μ ∈ insert (⟨ν, h.2.1⟩ : ProbabilityMeasure ℝ)
      (Set.range μs), (μ : Measure ℝ) = x}) => μ {x : ℝ | max r 1 < ‖x‖}) _ hmem)
      (hr (max r 1) (le_max_left _ _))
  simp only [hμs, ProbabilityMeasure.coe_mk] at hle
  rw [Measure.map_apply_of_aemeasurable (h.1 n).aemeasurable
    (measurableSet_lt measurable_const measurable_norm)] at hle
  convert hle using 2

/-- The in-probability form of the perturbation lemma: convergence in
measure of $X_n - Y_n$ to zero suffices.  Reduced to the almost-sure form
along subsequences. -/

theorem tendstoInDistrib_of_tendstoInMeasure_sub {X Y : ℕ → Ω → ℝ} {ν : Measure ℝ}
    (hXm : ∀ n, AEStronglyMeasurable (X n) P)
    (hsub : TendstoInMeasure P (fun n ω => X n ω - Y n ω) atTop 0)
    (hY : TendstoInDistrib P Y ν) :
    TendstoInDistrib P X ν := by
  refine ⟨hXm, hY.2.1, fun g hg hb => ?_⟩
  refine tendsto_of_subseq_tendsto (fun ns hns => ?_)
  have hsub' : TendstoInMeasure P (fun i ω => X (ns i) ω - Y (ns i) ω) atTop 0 :=
    fun ε hε => (hsub ε hε).comp hns
  obtain ⟨ms, hms, hae⟩ := hsub'.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hYsub : TendstoInDistrib P (fun i => Y (ns (ms i))) ν :=
    ⟨fun i => hY.1 _, hY.2.1, fun g hg hb =>
      (hY.2.2 g hg hb).comp (hns.comp hms.tendsto_atTop)⟩
  refine (tendstoInDistrib_of_ae_tendsto_sub (X := fun i => X (ns (ms i)))
    (Y := fun i => Y (ns (ms i))) (fun i => hXm _) ?_ hYsub).2.2 g hg hb
  filter_upwards [hae] with ω hω using by simpa using hω

omit [IsProbabilityMeasure P] in
/-- Continuous mapping for the scalar map $x \mapsto xc$. -/

theorem tendstoInDistrib_mul_const {Zn : ℕ → Ω → ℝ} {ν : Measure ℝ} (c : ℝ)
    (h : TendstoInDistrib P Zn ν) :
    TendstoInDistrib P (fun n ω => Zn n ω * c) (ν.map (fun x => x * c)) := by
  have hmeas : Measurable (fun x : ℝ => x * c) := by fun_prop
  refine ⟨fun n => (h.1 n).mul aestronglyMeasurable_const,
    haveI := h.2.1
    Measure.isProbabilityMeasure_map hmeas.aemeasurable, fun g hg hb => ?_⟩
  have hmap : ∫ x, g x ∂(ν.map (fun x => x * c)) = ∫ x, g (x * c) ∂ν := by
    rw [integral_map hmeas.aemeasurable hg.aestronglyMeasurable]
  rw [hmap]
  exact h.2.2 (fun x => g (x * c)) (hg.comp (continuous_id.mul continuous_const))
    (by obtain ⟨C, hC⟩ := hb; exact ⟨C, fun x => hC _⟩)

/-- **Multiplicative Slutsky at the level of random variables.** If
$S_n \to_d \nu$ and $A_n \to a$ almost surely, then $S_n A_n \to_d$ the
image of $\nu$ under $x \mapsto xa$.  This is the Slutsky step consumed by
`Case03.asymptotic_normality`. -/

theorem tendstoInDistrib_mul_of_ae_tendsto_const {S A : ℕ → Ω → ℝ} {ν : Measure ℝ} {a : ℝ}
    (hAm : ∀ n, AEStronglyMeasurable (A n) P)
    (hS : TendstoInDistrib P S ν)
    (hA : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 a)) :
    TendstoInDistrib P (fun n ω => S n ω * A n ω) (ν.map (fun x => x * a)) := by
  have hAmeas : TendstoInMeasure P A atTop (fun _ => a) :=
    tendstoInMeasure_of_tendsto_ae hAm (by filter_upwards [hA] with ω hω using hω)
  have hsub : TendstoInMeasure P (fun n ω => S n ω * A n ω - S n ω * a) atTop 0 := by
    refine tendstoInMeasure_of_ne_top (fun e he hetop => ?_)
    set δ : ℝ := e.toReal with hδdef
    have hδ : 0 < δ := ENNReal.toReal_pos he.ne' hetop
    have hedist : ∀ x y : ℝ, (e ≤ edist x y) ↔ (δ ≤ dist x y) := by
      intro x y
      rw [edist_dist, ENNReal.le_ofReal_iff_toReal_le hetop dist_nonneg]
    rw [ENNReal.tendsto_atTop_zero]
    intro η hη
    obtain ⟨K, hK0, hK⟩ := exists_uniform_tail_bound_of_tendstoInDistrib hS
      (η := η / 2) (ENNReal.half_pos hη.ne')
    have hδK : (0 : ℝ) < δ / K := div_pos hδ hK0
    have hAm' := hAmeas (ENNReal.ofReal (δ / K)) (ENNReal.ofReal_pos.2 hδK)
    rw [ENNReal.tendsto_atTop_zero] at hAm'
    obtain ⟨N, hN⟩ := hAm' (η / 2) (ENNReal.half_pos hη.ne')
    refine ⟨N, fun n hn => ?_⟩
    have hsubset : {ω | e ≤ edist (S n ω * A n ω - S n ω * a) ((0 : Ω → ℝ) ω)} ⊆
        {ω | K < |S n ω|} ∪
          {ω | ENNReal.ofReal (δ / K) ≤ edist (A n ω) ((fun _ => a : Ω → ℝ) ω)} := by
      intro ω hω
      by_contra hcon
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt, edist_dist,
        ENNReal.ofReal_le_ofReal_iff dist_nonneg, not_le] at hcon
      obtain ⟨h1, h2⟩ := hcon
      have hω' : δ ≤ |S n ω * A n ω - S n ω * a| := by
        have := (hedist (S n ω * A n ω - S n ω * a) 0).1 hω
        simpa [Real.dist_eq] using this
      rw [Real.dist_eq] at h2
      have hfac : |S n ω * A n ω - S n ω * a| = |S n ω| * |A n ω - a| := by
        rw [← abs_mul]; ring_nf
      rw [hfac] at hω'
      have hlt : |S n ω| * |A n ω - a| < δ := by
        calc |S n ω| * |A n ω - a| ≤ K * |A n ω - a| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ < K * (δ / K) := mul_lt_mul_of_pos_left h2 hK0
          _ = δ := by field_simp
      linarith
    calc P {ω | e ≤ edist (S n ω * A n ω - S n ω * a) ((0 : Ω → ℝ) ω)}
        ≤ P ({ω | K < |S n ω|} ∪
            {ω | ENNReal.ofReal (δ / K) ≤ edist (A n ω) ((fun _ => a : Ω → ℝ) ω)}) :=
          measure_mono hsubset
      _ ≤ P {ω | K < |S n ω|} +
            P {ω | ENNReal.ofReal (δ / K) ≤ edist (A n ω) ((fun _ => a : Ω → ℝ) ω)} :=
          measure_union_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add (hK n) (hN n hn)
      _ = η := ENNReal.add_halves η
  exact tendstoInDistrib_of_tendstoInMeasure_sub
    (fun n => (hS.1 n).mul (hAm n)) hsub (tendstoInDistrib_mul_const a hS)

end StatisticalInterfaces
