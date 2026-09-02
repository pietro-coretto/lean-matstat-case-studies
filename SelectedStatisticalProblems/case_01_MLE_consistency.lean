import Mathlib

/-!
# Case study 1. MLE consistency for the normal location-scale family

Consistency of the maximum likelihood estimator for the normal family with
parameter space $\Theta = \mathbb{R} \times (0, \infty)$ (mean $\mu$,
standard deviation $\sigma$), and the hypotheses that textbook statements of
Wald's consistency theorem leave implicit.  $\Theta$ is not compact, and the
per-observation log-likelihood has no integrable lower envelope on it: these
are the two hypotheses (H1.1, H1.2) that the modern Wald-type statement
requires (van der Vaart 1998, Thm 5.14; Ferguson 1996, Thm 17) and that the
normal model on $\Theta$ fails.

Contents.

* `section AbstractWald`: the argmax-consistency engine, proved from scratch
  (Mathlib has no Wald-type theorem), in a deterministic and an almost-sure
  form.  Only the reduction step is formalized; the compactness and envelope
  content that delivers uniform convergence is what the normal model fails
  to supply.
* `section SLLNFramework`: the pointwise (fixed-$\theta$) strong law for the
  empirical criterion, a thin wrapper of `ProbabilityTheory.strong_law_ae`.
* `section NormalModelFailure`: compiled certificates that H1.1 and H1.2 fail
  for the normal model.
* `section NormalMLEConsistency`: Pollard's remedy (*Asymptopia*, Ch. 2,
  Example 11): the closed-form MLE is strongly consistent by the strong law
  alone.
-/

open scoped BigOperators Real Classical Topology
open MeasureTheory ProbabilityTheory Filter

noncomputable section

namespace Case01


/-! ## A. The argmax-consistency engine (Wald's method) -/

section AbstractWald

variable {Θ : Type*} [PseudoMetricSpace Θ]

/-
[TEXTBOOK] van der Vaart (1998), Thm 5.7 (argmax theorem): with $M_n \to M$
uniformly and a well-separated maximum at $\theta_0$, any near-maximizer
$\hat\theta_n$ converges to $\theta_0$.  The method goes back to Wald (1949);
the compactness/envelope package refuted below is the modern textbook
statement (van der Vaart Thm 5.14; Ferguson Thm 17), not Wald's own 1949
hypotheses.  Mathlib has no Wald-type theorem, so the engine is proved here.
[GAP] identifiability as strict, quantitative separation.
(id) H1.4 - identifiability as strict separation.
(tier) high-confidence - van der Vaart Thm 5.7 states the separation as
$\sup_{d(\theta,\theta_0) \ge \varepsilon} M(\theta) < M(\theta_0)$.
(a) missing: the textbook identifiability $P g(\cdot,\theta) < P g(\cdot,
\theta_0)$ for $\theta \ne \theta_0$ is a strict pointwise inequality; the
proof needs a uniform gap over $\{d(\theta,\theta_0) \ge \varepsilon\}$.
(b) omitted: Wald's informal statement conflates the pointwise and the
uniform form; on a non-compact $\Theta$ they differ.
(c) Lean resolution: `hsep` quantifies the gap $\delta > 0$ explicitly.
[GAP] uniform, not pointwise, convergence of the empirical criterion.
(id) H1.5 - uniform, not pointwise, convergence of the empirical criterion.
(tier) high-confidence - uniform convergence is the explicit hypothesis of
the argmax theorem.
(a) missing: "by the LLN, $M_n(\theta) \to M(\theta)$" is pointwise; the
argmax step needs $\sup_\theta |M_n(\theta) - M(\theta)| \to 0$.
(b) omitted: textbooks pass from pointwise to uniform convergence silently;
this is where compactness and the envelope enter, through a uniform LLN.
(c) Lean resolution: `hunif` is the explicit uniform-convergence hypothesis;
obtaining it for the normal model on the non-compact $\Theta$ is exactly what
fails (`section NormalModelFailure`).
-/

/-- **Argmax consistency, deterministic form.** If $M_n \to M$ uniformly,
$M$ has a well-separated maximum at $\theta_0$ and $\hat\theta_n$ nearly
maximizes $M_n$, then $\hat\theta_n \to \theta_0$.  This is the reduction
step only: the compactness and integrable-envelope content of Wald-type
theorems, which is what delivers `hunif` in an application, is not
formalized. -/

theorem argmax_consistency_of_wellSeparated_uniform
    (M : Θ → ℝ) (Mn : ℕ → Θ → ℝ) (θ₀ : Θ) (θhat : ℕ → Θ)
    (hsep : ∀ ε > 0, ∃ δ > 0, ∀ θ, ε ≤ dist θ θ₀ → M θ + δ ≤ M θ₀)
    (hunif : ∀ η > 0, ∀ᶠ n in atTop, ∀ θ, |Mn n θ - M θ| < η)
    (hopt : ∀ n, Mn n θ₀ ≤ Mn n (θhat n)) :
    Tendsto θhat atTop (𝓝 θ₀) := by
  refine' Metric.tendsto_atTop.mpr _;
  intro ε ε_pos
  obtain ⟨δ, δ_pos, hδ⟩ := hsep ε ε_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif (δ / 2) (half_pos δ_pos));
  exact ⟨ N, fun n hn => lt_of_not_ge fun h => by linarith [ abs_lt.mp ( hN n hn ( θhat n ) ), abs_lt.mp ( hN n hn θ₀ ), hopt n, hδ ( θhat n ) h ] ⟩

/-- **Argmax consistency, almost-sure form.** With almost-sure uniform
convergence of the empirical criterion and almost-sure near-maximization,
the estimator converges to $\theta_0$ almost surely.  This is the stable
consistency conclusion that Case 3 imports as hypothesis H3.4.  As in the
deterministic form, the Wald-type route to `hunif` is not formalized. -/

theorem argmax_consistency_ae_of_wellSeparated_uniform
    {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (M : Θ → ℝ) (Mn : ℕ → Ω → Θ → ℝ) (θ₀ : Θ) (θhat : ℕ → Ω → Θ)
    (hsep : ∀ ε > 0, ∃ δ > 0, ∀ θ, ε ≤ dist θ θ₀ → M θ + δ ≤ M θ₀)
    (hunif : ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ n in atTop, ∀ θ, |Mn n ω θ - M θ| < η)
    (hopt : ∀ᵐ ω ∂P, ∀ n, Mn n ω θ₀ ≤ Mn n ω (θhat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => θhat n ω) atTop (𝓝 θ₀) := by
  filter_upwards [hunif, hopt] with ω h1 h2
  exact argmax_consistency_of_wellSeparated_uniform M (fun n => Mn n ω) θ₀ (fun n => θhat n ω)
    hsep h1 h2

end AbstractWald


/-! ## B. The iid strong-law scaffold -/

section SLLNFramework

variable {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)

/-
[MATHLIB-DEP] ProbabilityTheory.strong_law_ae (Etemadi's strong law).
[GAP] measurability of the estimator and of the empirical criterion.
(id) H1.6 - existence and measurability of $\hat\theta_n$ and of the
empirical criterion.
(tier) lean-artifact - the strong law needs the summands to be integrable
random variables; textbooks assume this silently.
(a) missing: the summands `Z i` are integrable random variables.
(b) omitted: "by the LLN" presupposes integrability and joint measurability.
(c) Lean resolution: `Integrable`, `IndepFun` and `IdentDistrib` are explicit
hypotheses of `empirical_criterion_slln`.
-/

/-- **Pointwise strong law for the empirical criterion.** For iid integrable
summands `Z i` (here $Z_i(\omega) = g(X_i(\omega), \theta)$ at a fixed
$\theta$), the empirical average converges almost surely to the population
mean:
$$ \frac{1}{n} \sum_{i<n} Z_i \to \mathbb{E}[Z_0] \quad \text{a.s.} $$ -/

theorem empirical_criterion_slln
    (Z : ℕ → Ω → ℝ)
    (hint : Integrable (Z 0) μ)
    (hindep : Pairwise (fun i j => IndepFun (Z i) (Z j) μ))
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun (n : ℕ) => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω) atTop
        (𝓝 (∫ x, Z 0 x ∂μ)) := by
  have := @ProbabilityTheory.strong_law_ae;
  simpa [ smul_eq_mul ] using this Z ‹_› ‹_› ‹_›

end SLLNFramework


/-! ## C. Failure of H1.1 and H1.2 for the normal model -/

section NormalModelFailure

/-- The per-observation normal log-likelihood with mean $\mu$ and standard
deviation $\sigma$:
$$ \ell(x; \mu, \sigma) = -\log\bigl(\sqrt{2\pi}\,\sigma\bigr)
   - \frac{(x-\mu)^2}{2\sigma^2}. $$ -/

def normalLogLik (x μ σ : ℝ) : ℝ :=
  -Real.log (Real.sqrt (2 * π) * σ) - (x - μ) ^ 2 / (2 * σ ^ 2)

/-
[TEXTBOOK] The MLE maximizes the log-likelihood over $\Theta$; the modern
Wald-type statement assumes $\Theta$ compact (van der Vaart 1998, Thm 5.14;
Ferguson 1996, Thm 17).
[GAP] compactness of the parameter set.
(id) H1.1 - compactness of $\Theta$.
(tier) high-confidence - the cited statements assume a compact $\Theta$
verbatim; Wald's own 1949 hypotheses (closed, possibly unbounded parameter
set with an integrable upper envelope) are different, and it is the textbook
package that the certificate below refutes.
(a) missing: $\Theta = \mathbb{R} \times (0, \infty)$ is not compact, so an
argmax need not exist in $\Theta$.
(b) omitted: the textbook cure "restrict to a compact subset" silently
changes the theorem being proved.
(c) Lean resolution: the theorem below shows that $\sigma \mapsto
\ell(x; x, \sigma)$ is unbounded above as $\sigma \to 0$, so its supremum
over $\Theta$ is not attained.  (For $n \ge 2$ distinct observations the
sample log-likelihood does attain its maximum at the closed form: what fails
is the package's hypotheses, not its conclusion.)
-/

/-- **Failure of H1.1.** For every $C$ there is $\sigma > 0$ with
$\ell(x; x, \sigma) > C$: at $\mu = x$ the per-observation log-likelihood is
unbounded above as $\sigma \to 0$, along the boundary of the non-compact
$\Theta$. -/

theorem normalLogLik_unbounded_above (x : ℝ) (C : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ C < normalLogLik x x σ := by
  unfold normalLogLik;
  exact ⟨ Real.exp ( -C - 1 ) / Real.sqrt ( 2 * Real.pi ), by positivity, by rw [ mul_div_cancel₀ _ ( by positivity ) ] ; norm_num ⟩

/-
[TEXTBOOK] The integrable lower envelope $P[\inf_\theta g(\cdot,\theta)] >
-\infty$ of the textbook Wald-type package (van der Vaart 1998, Thm 5.14,
moment condition; Ferguson 1996, Thm 17, envelope).
[GAP] integrable lower envelope.
(id) H1.2 - integrable lower envelope $P[\inf_\theta g(\cdot,\theta)] >
-\infty$.
(tier) high-confidence - the textbook package requires an integrable envelope
explicitly; see the note under H1.1 on Wald's own, different conditions.
(a) missing: on $\Theta = \mathbb{R} \times (0, \infty)$, $\inf_\theta
g(x,\theta) = -\infty$ for every $x$, so no integrable lower envelope exists.
(b) omitted: the envelope condition is presented as a mild technicality.
(c) Lean resolution: the theorem below shows $\ell(x; x, \sigma) \to -\infty$
as $\sigma \to \infty$, so $\inf_\theta \ell(x; \theta) = -\infty$ pointwise
and the envelope integral diverges.
-/

/-- **Failure of H1.2.** For every $C$ there is $\sigma > 0$ with
$\ell(x; x, \sigma) < C$: at $\mu = x$ the log-likelihood is unbounded below
as $\sigma \to \infty$, so $\inf_\theta \ell(x; \theta) = -\infty$ for every
$x$ and no integrable lower envelope exists. -/

theorem normalLogLik_unbounded_below (x : ℝ) (C : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ normalLogLik x x σ < C := by
  -- At $\mu = x$ the quadratic term vanishes:
  -- $\ell(x; x, \sigma) = -\log(\sqrt{2\pi}\,\sigma)$.
  simp [normalLogLik];
  exact ⟨ Real.exp ( -C + 1 ) / ( Real.sqrt 2 * Real.sqrt Real.pi ), by positivity, by rw [ mul_div_cancel₀ _ ( by positivity ) ] ; norm_num ⟩

/-- The parameter space $\Theta = \mathbb{R} \times (0, \infty)$ is not
compact: its projection on the first coordinate is all of $\mathbb{R}$.
This is H1.1 at the level of the parameter set itself. -/

theorem paramSpace_not_compact :
    ¬ IsCompact ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  intro h_compact
  have h_proj_compact : IsCompact (Set.image (fun p : ℝ × ℝ => p.1) (Set.univ ×ˢ Set.Ioi 0)) := by
    exact h_compact.image continuous_fst;
  exact absurd h_proj_compact ( by rw [ show ( fun p : ℝ × ℝ => p.1 ) '' Set.univ ×ˢ Set.Ioi 0 = Set.univ from Set.eq_univ_of_forall fun x => ⟨ ( x, 1 ), by norm_num ⟩ ] ; exact fun h => by exact absurd ( h.ne_univ ) ( by norm_num ) )

end NormalModelFailure


/-! ## D. Pollard's remedy: consistency of the closed-form MLE -/

section NormalMLEConsistency

variable {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)

/-- The sample mean $\hat\mu_n = n^{-1} \sum_{i<n} X_i$. -/

def sampleMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω

/-- The uncorrected sample second moment $n^{-1} \sum_{i<n} X_i^2$. -/

def sampleSecondMoment (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω) ^ 2

/-- The uncorrected sample variance
$\hat\sigma_n^2 = n^{-1} \sum_{i<n} X_i^2 - \hat\mu_n^2$. -/

def sampleVar (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2

/-
[TEXTBOOK] Pollard, *Asymptopia*, Ch. 2, Example 11: for the normal family
the closed-form MLE is consistent; the failed global envelope is sidestepped.
[GAP] the closed form equals the argmax; boundary behavior in $\sigma$.
(id) H1.7 - the closed form must be shown to be the argmax, including the
boundary behavior in $\sigma$.
(tier) implied - textbooks assert that the MLE *is* the sample mean and the
sample variance.
(a) missing: that $(\hat\mu_n, \hat\sigma_n)$ maximizes the likelihood (not
a saddle or a boundary point), and that $\hat\sigma_n > 0$ a.s.
(b) omitted: Pollard states the closed form without the argmax verification.
(c) Lean resolution: the closed-form estimator is taken as the definition and
its consistency is proved from the strong law.  The identification with the
argmax is left outside the formal perimeter; no compiled statement asserts
it.
-/

/-- **Strong consistency of the normal-family MLE (Pollard's Example 11).**
For iid observations with $\mathbb{E}[X_0] = \mu_0$ and
$\mathbb{E}[X_0^2] = \sigma_0^2 + \mu_0^2$, the closed-form MLE is strongly
consistent: $\hat\mu_n \to \mu_0$ and $\hat\sigma_n^2 \to \sigma_0^2$ almost
surely.  Both limits come from `empirical_criterion_slln`, sidestepping the
failed envelope condition. -/

theorem normal_mle_consistent
    (X : ℕ → Ω → ℝ) (μ₀ σ₀ : ℝ)
    (hint : Integrable (X 0) μ) (hint2 : Integrable (fun ω => (X 0 ω) ^ 2) μ)
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmean : ∫ ω, X 0 ω ∂μ = μ₀)
    (hsecond : ∫ ω, (X 0 ω) ^ 2 ∂μ = σ₀ ^ 2 + μ₀ ^ 2) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => sampleMean X n ω) atTop (𝓝 μ₀)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => sampleVar X n ω) atTop (𝓝 (σ₀ ^ 2))) := by
  have := @empirical_criterion_slln Ω m μ;
  refine' ⟨ _, _ ⟩;
  · simpa only [ ← hmean, sampleMean ] using this X ‹_› ‹_› ‹_›;
  · filter_upwards [ this X hint hindep hident,
      this ( fun i ω => X i ω ^ 2 ) hint2
        ( fun i j hij => ( hindep hij ).comp
          ( measurable_id.pow_const 2 ) ( measurable_id.pow_const 2 ) )
        ( fun i => ( hident i ).comp ( measurable_id.pow_const 2 ) ) ] with ω hω₁ hω₂
    have hlim : Tendsto (fun n => sampleVar X n ω) atTop
        (𝓝 ((∫ x, (X 0 x) ^ 2 ∂μ) - (∫ x, X 0 x ∂μ) ^ 2)) := by
      simpa only [sampleVar, sampleSecondMoment, sampleMean] using hω₂.sub (hω₁.pow 2)
    have hval : (∫ x, (X 0 x) ^ 2 ∂μ) - (∫ x, X 0 x ∂μ) ^ 2 = σ₀ ^ 2 := by
      rw [hsecond, hmean]; ring
    rwa [hval] at hlim

end NormalMLEConsistency

end Case01
