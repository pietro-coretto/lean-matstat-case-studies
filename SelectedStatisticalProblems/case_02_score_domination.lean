import Mathlib

/-!
# Case study 2. Differentiation under the integral sign in the score identities

For a parametric family of densities $f(x; \theta)$, $\theta$ in an open
set, the log-likelihood is $\ell(x; \theta) = \log f(x; \theta)$ and the
score is $s(x; \theta) = \partial_\theta \ell(x; \theta)$.  The zero-mean
score identity $\mathbb{E}_\theta[s(X; \theta)] = 0$ and the information
identity $I(\theta) = \mathbb{E}_\theta[s(X; \theta)^2] =
-\mathbb{E}_\theta[\partial_\theta^2 \ell(X; \theta)]$ both rest on the
interchange
$$ \frac{d}{d\theta} \int f(x; \theta)\, d\mu(x)
   = \int \partial_\theta f(x; \theta)\, d\mu(x). $$
This file exhibits every hypothesis the interchange needs, in particular an
explicit integrable dominating function, and maps each one to the textbook
phrase "regularity conditions".

Contents.

* `section InterchangeTheorem`: the abstract Leibniz rule with all its
  hypotheses named.
* `section NormalScoreIdentity`: the normal location family.  The score
  identity is proved through the interchange, with the dominating function
  exhibited, and independently from Gaussian moments.
* `section UniformCounterexample`: the uniform family
  $\theta^{-1} \mathbf{1}_{[0,\theta]}$, whose support depends on $\theta$:
  the pointwise derivative fails at the moving boundary and the naive
  interchange gives the wrong answer, so domination is not a technicality.
-/

open scoped BigOperators Real Classical
open MeasureTheory ProbabilityTheory Real

noncomputable section

namespace Case02


/-! ## A. The interchange theorem (differentiation under the integral) -/

section InterchangeTheorem

/-
[TEXTBOOK] Lehmann and Casella, *Theory of Point Estimation*, 2nd ed., §2.5:
"under suitable regularity conditions the operations of differentiation and
integration can be interchanged".  The classical explicit form is the
dominated-derivative condition of Casella and Berger, *Statistical
Inference*, 2nd ed., Thm 2.4.3.  The phrase "suitable regularity conditions"
is what the theorem below makes explicit.
[MATHLIB-DEP] MeasureTheory.hasDerivAt_integral_of_dominated_loc_of_lip
[GAP] the dominating function.
(id) H2.1 - existence of an integrable dominating function.
(tier) high-confidence - the domination condition appears verbatim among
the regularity hypotheses of the cited sources; only the explicit witness
`bound` is left unproduced.
(a) missing: textbooks assert the interchange "under regularity conditions"
but never produce the function `bound`.
(b) omitted: Casella and Berger Thm 2.4.3 state the dominated-derivative
hypothesis abstractly; Lehmann and Casella §2.5 do likewise.
(c) Lean resolution: `hasDerivAt_integral_of_dominated_loc_of_lip` cannot be
invoked without `bound` as an explicit term and a proof that it is
`Integrable`; `normalPDF_dom_bound` is the witness in the normal case.
-/

/-- **Differentiation under the integral sign (Leibniz rule).** For a
parameter-indexed integrand $f : \mathbb{R} \to \alpha \to \mathbb{R}$ on a
measure space $(\alpha, \mu)$, the parametric integral
$F(\theta) = \int f(\theta, x)\, d\mu(x)$ is differentiable at $\theta_0$
with $F'(\theta_0) = \int \partial_\theta f(\theta_0, x)\, d\mu(x)$,
under the hypotheses named after the classical regularity conditions:
(Meas0) $\theta \mapsto f(\theta, \cdot)$ is a.e. measurable near
$\theta_0$; (Int0) $f(\theta_0, \cdot)$ is integrable; (MeasD) the
candidate derivative $f'$ is a.e. measurable; (D1) for a.e. $x$,
$\theta \mapsto f(\theta, x)$ is differentiable at $\theta_0$ with
derivative $f'(x)$; (D2) domination: for an explicit integrable `bound` and
a neighborhood `s` of $\theta_0$, $\theta \mapsto f(\theta, x)$ is
`bound x`-Lipschitz on `s` for a.e. $x$, that is
$|f(\theta_1, x) - f(\theta_2, x)| \le \mathrm{bound}(x)\,
|\theta_1 - \theta_2|$. -/

theorem interchange_under_integral
    {α : Type*} [MeasurableSpace α] {mu : Measure α}
    (f : ℝ → α → ℝ) (f' : α → ℝ) (θ₀ : ℝ)
    (bound : α → ℝ) (s : Set ℝ)
    (hs : s ∈ nhds θ₀)
    -- (Meas0)
    (hmeas : ∀ᶠ θ in nhds θ₀, AEStronglyMeasurable (f θ) mu)
    -- (Int0)
    (hint : Integrable (f θ₀) mu)
    -- (MeasD)
    (hf'meas : AEStronglyMeasurable f' mu)
    -- (D2) domination: `bound` is the explicit local-Lipschitz dominating
    -- function
    (hlip : ∀ᵐ a ∂mu, LipschitzOnWith (Real.nnabs (bound a)) (fun θ => f θ a) s)
    (hbound : Integrable bound mu)
    -- (D1) pointwise differentiability with derivative `f'`
    (hderiv : ∀ᵐ a ∂mu, HasDerivAt (fun θ => f θ a) (f' a) θ₀) :
    Integrable f' mu ∧
      HasDerivAt (fun θ => ∫ a, f θ a ∂mu) (∫ a, f' a ∂mu) θ₀ :=
  hasDerivAt_integral_of_dominated_loc_of_lip hs hmeas hint hf'meas hlip hbound hderiv

end InterchangeTheorem


/-! ## B. The score identity for the normal location family

The variance $v = \sigma_0^2 > 0$ is known and the mean $\mu$ is the
parameter.  The density is Mathlib's `gaussianPDFReal μ v x`,
$$ f(x; \mu) = (2\pi v)^{-1/2} \exp\Bigl(-\frac{(x-\mu)^2}{2v}\Bigr), $$
the log-likelihood is $\ell(x; \mu) = \log f(x; \mu)$ and the score is
$s(x; \mu) = \partial_\mu \ell(x; \mu) = (x - \mu)/v$.
-/

section NormalScoreIdentity

variable (μ0 : ℝ) (v : NNReal)

/-- The score of the normal location family with known variance $v$:
$s(x; \mu) = (x - \mu)/v$. -/

def normalScore (μ x : ℝ) : ℝ := (x - μ) / (v : ℝ)

/-- The pointwise $\mu$-derivative of the normal density,
$\partial_\mu f(x; \mu)|_{\mu = \mu_0} = s(x; \mu_0)\, f(x; \mu_0)$: the
integrand of the right-hand side of the interchange. -/

theorem normalPDF_hasDerivAt (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (fun m => gaussianPDFReal m v x)
      (normalScore v μ0 x * gaussianPDFReal μ0 v x) μ0 := by
  have hvpos : (0:ℝ) < (v:ℝ) := by positivity
  simp only [gaussianPDFReal_def, normalScore]
  have hb : HasDerivAt (fun m : ℝ => (x - m)) (-1) μ0 := by
    simpa using (hasDerivAt_id μ0).const_sub x
  have h1 : HasDerivAt (fun m : ℝ => -(x - m) ^ 2 / (2 * (v : ℝ)))
      ((x - μ0) / (v : ℝ)) μ0 := by
    have h0 := (((hb.pow 2)).neg).div_const (2 * (v : ℝ))
    convert h0 using 1
    field_simp
    ring
  have h2 := (Real.hasDerivAt_exp _).comp μ0 h1
  have h3 := h2.const_mul ((√(2 * π * (v : ℝ)))⁻¹)
  convert h3 using 1
  ring

/-
[TEXTBOOK] The score is $\partial_\mu \log f(x; \mu)$; the pointwise
identity is verified here.
-/

/-- The score is the $\mu$-derivative of the log-density at $\mu_0$:
$\partial_\mu \log f(x; \mu)|_{\mu = \mu_0} = (x - \mu_0)/v$. -/

theorem normalScore_eq_deriv_logpdf (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (fun m => Real.log (gaussianPDFReal m v x))
      (normalScore v μ0 x) μ0 := by
  -- $\log f$ differentiates through `Real.log` since $f > 0$, giving $f'/f$.
  have hpos : gaussianPDFReal μ0 v x ≠ 0 := by rw [gaussianPDFReal_def]; positivity
  convert (normalPDF_hasDerivAt μ0 v hv x).log hpos using 1
  -- The quotient $(s f)/f$ simplifies to the score $s$.
  unfold normalScore
  field_simp

/-! ### The dominating function and the interchange-based derivation

Hypothesis (D2) of `interchange_under_integral` is discharged on the
neighborhood `Metric.ball μ0 1` of $\mu_0$.  For $m$ in that ball the
$m$-derivative of the density is $((x-m)/v)\, f(x; m)$, whose absolute value
is bounded, uniformly in $m$, by
$$ \mathrm{bound}(x) = \frac{e^{1/(2v)}}{v\sqrt{2\pi v}}\,
   (|x - \mu_0| + 1)\, e^{-(x-\mu_0)^2/(4v)}. $$
The two elementary estimates behind this, for $|m - \mu_0| < 1$, are
$|x - m| \le |x - \mu_0| + 1$ and $(x-m)^2 \ge (x-\mu_0)^2/2 - 1$, hence
$e^{-(x-m)^2/(2v)} \le e^{1/(2v)}\, e^{-(x-\mu_0)^2/(4v)}$.  The bound is
integrable because it is a polynomial times a Gaussian.
-/

/-- The explicit dominating function for the normal location family on the
unit ball around $\mu_0$. -/

def normalPDF_dom_bound (x : ℝ) : ℝ :=
  ((√(2 * π * (v:ℝ)))⁻¹ * Real.exp (1 / (2 * (v:ℝ))) / (v:ℝ)) *
    ((|x - μ0| + 1) * Real.exp (-(x - μ0) ^ 2 / (4 * (v:ℝ))))

/-
[GAP] integrability of the dominating function.
(id) H2.3 - integrability of the dominating function.
(tier) implied - the source speaks of a "dominating function", which
presupposes finiteness of its integral, but never states
$\int \mathrm{bound} < \infty$ as a separate condition.
(a) missing: that `bound` has finite integral.
(b) omitted: textbook "regularity conditions" presuppose that a dominating
function exists but never verify its integrability.
(c) Lean resolution: `bound` is a polynomial times a Gaussian; integrability
follows from `integrable_rpow_mul_exp_neg_mul_sq` and
`integrable_exp_neg_mul_sq` after the change of variables $y = x - \mu_0$.
[MATHLIB-DEP] integrable_exp_neg_mul_sq, integrable_rpow_mul_exp_neg_mul_sq
-/

/-- The dominating function `normalPDF_dom_bound` is integrable. -/

theorem normalPDF_dom_bound_integrable (hv : v ≠ 0) :
    Integrable (normalPDF_dom_bound μ0 v) := by
  have h_prod : MeasureTheory.Integrable (fun x => (|x| + 1) * Real.exp (-(x : ℝ) ^ 2 / (4 * (v : ℝ)))) MeasureTheory.volume := by
    have h_integrable : MeasureTheory.Integrable (fun x => |x| * Real.exp (-x ^ 2 / (4 * v))) MeasureTheory.volume := by
      have := @integrable_rpow_mul_exp_neg_mul_sq;
      convert this ( show 0 < ( 1 : ℝ ) / ( 4 * v ) by positivity ) ( show -1 < ( 1 : ℝ ) by norm_num ) |> fun h => h.norm using 2 ; norm_num [ div_eq_inv_mul ];
    simp_all +decide [ add_mul ];
    simpa [ div_eq_inv_mul ] using ( integrable_exp_neg_mul_sq ( by positivity ) );
  convert h_prod.comp_sub_right μ0 |> fun h => h.const_mul ( ( Real.sqrt ( 2 * Real.pi * v ) ) ⁻¹ * Real.exp ( 1 / ( 2 * v ) ) / v ) using 1

/-
[GAP] measurability of the derivative.
(id) H2.2 - joint/marginal measurability of $f$ and of the derivative.
(tier) lean-artifact - this records only the a.e.-strong-measurability
witness needed to invoke `hasDerivAt_integral_of_dominated_loc_of_lip`.
(a) missing: that $x \mapsto \partial_\theta f$ is (a.e.-strongly)
measurable.
(b) omitted: textbooks take this for granted for "smooth" families.
(c) Lean resolution: the integrand is the product of the polynomial score
and the measurable Gaussian density.
-/

/-- Measurability of the pointwise derivative integrand
$x \mapsto s(x; \mu_0)\, f(x; \mu_0)$. -/

theorem normalPDF_deriv_aemeasurable :
    AEStronglyMeasurable
      (fun x => normalScore v μ0 x * gaussianPDFReal μ0 v x) volume := by
  refine Measurable.aestronglyMeasurable ?_
  refine Measurable.mul ?_ ?_
  · exact Measurable.mul (measurable_id.sub measurable_const) measurable_const
  · fun_prop

/-- The domination / local-Lipschitz bound (D2) for the normal family: for
every $x$, the map $m \mapsto f(x; m)$ is `bound x`-Lipschitz on
`Metric.ball μ0 1`. -/

theorem normalPDF_lipschitz (hv : v ≠ 0) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      LipschitzOnWith (Real.nnabs (normalPDF_dom_bound μ0 v x))
        (fun m => gaussianPDFReal m v x) (Metric.ball μ0 1) := by
  refine' Filter.Eventually.of_forall _;
  intro x
  have h_bound : ∀ m ∈ Metric.ball μ0 1, |(x - m) / (v : ℝ) * gaussianPDFReal m v x| ≤ normalPDF_dom_bound μ0 v x := by
    intro m hm
    have h_exp : Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) ≤ Real.exp (1 / (2 * (v : ℝ))) * Real.exp (-(x - μ0) ^ 2 / (4 * (v : ℝ))) := by
      rw [ ← Real.exp_add ];
      norm_num at *;
      field_simp;
      nlinarith [ sq_nonneg ( x - 2 * m + μ0 ), abs_lt.mp ( show |m - μ0| < 1 by simpa [ dist_eq_norm ] using hm ) ];
    have h_abs : |x - m| ≤ |x - μ0| + 1 := by
      cases abs_cases ( x - m ) <;> cases abs_cases ( x - μ0 ) <;> linarith [ abs_lt.mp ( mem_ball_iff_norm.mp hm ) ];
    -- Multiply the two nonnegative estimates and reorganize the common
    -- positive prefactor $(2\pi v)^{-1/2}/v$.
    have hC : (0:ℝ) ≤ (√(2 * π * (v:ℝ)))⁻¹ / (v:ℝ) := by positivity
    have key : |x - m| * Real.exp (-(x - m) ^ 2 / (2 * (v:ℝ)))
        ≤ (|x - μ0| + 1) *
            (Real.exp (1 / (2 * (v:ℝ))) * Real.exp (-(x - μ0) ^ 2 / (4 * (v:ℝ)))) :=
      mul_le_mul h_abs h_exp (by positivity) (by positivity)
    have hLHS : |(x - m) / (v : ℝ) * gaussianPDFReal m v x|
        = (√(2 * π * (v:ℝ)))⁻¹ / (v:ℝ) *
            (|x - m| * Real.exp (-(x - m) ^ 2 / (2 * (v:ℝ)))) := by
      rw [gaussianPDFReal_def, abs_mul, abs_div, abs_mul,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (√(2 * π * (v:ℝ)))⁻¹),
        abs_of_nonneg (le_of_lt (Real.exp_pos _)),
        abs_of_pos (show (0:ℝ) < (v:ℝ) by positivity)]
      ring
    rw [hLHS]
    calc (√(2 * π * (v:ℝ)))⁻¹ / (v:ℝ)
            * (|x - m| * Real.exp (-(x - m) ^ 2 / (2 * (v:ℝ))))
        ≤ (√(2 * π * (v:ℝ)))⁻¹ / (v:ℝ)
            * ((|x - μ0| + 1) *
              (Real.exp (1 / (2 * (v:ℝ))) * Real.exp (-(x - μ0) ^ 2 / (4 * (v:ℝ))))) :=
          mul_le_mul_of_nonneg_left key hC
      _ = normalPDF_dom_bound μ0 v x := by unfold normalPDF_dom_bound; ring
  apply Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le;
  exact convex_ball _ _;
  exact fun m hm => HasDerivAt.hasDerivWithinAt ( normalPDF_hasDerivAt m v hv x );
  simp_all +decide [ ← NNReal.coe_le_coe, normalScore ];
  exact fun m hm => le_trans ( by simpa [ abs_div ] using h_bound m hm ) ( le_abs_self _ )

/-- **Score identity for the normal family, via the interchange theorem.**
Applying `interchange_under_integral` to the normal density with the
explicit dominating function `normalPDF_dom_bound` gives
$\frac{d}{d\mu} \int f(x; \mu)\, dx = \int \partial_\mu f(x; \mu)\, dx$.
Since $\int f(x; \mu)\, dx \equiv 1$ the left-hand side is $0$, and the
right-hand side is $\int s(x; \mu_0)\, f(x; \mu_0)\, dx$.  This reproduces
`normal_score_identity` through the textbook route, exercising every
regularity hypothesis. -/

theorem normal_score_identity_via_interchange (hv : v ≠ 0) :
    ∫ x, normalScore v μ0 x * gaussianPDFReal μ0 v x = 0 := by
  -- Feed the normal density and its explicit dominating function into the
  -- abstract Leibniz rule.  Every hypothesis below is one of the "regularity
  -- conditions": measurability (Meas0, MeasD), integrability of the base
  -- member (Int0), the explicit integrable domination (D2), and pointwise
  -- differentiability (D1).
  have H := interchange_under_integral
      (fun m x => gaussianPDFReal m v x)
      (fun x => normalScore v μ0 x * gaussianPDFReal μ0 v x)
      μ0 (normalPDF_dom_bound μ0 v) (Metric.ball μ0 1)
      (Metric.ball_mem_nhds μ0 one_pos)
      (Filter.Eventually.of_forall
        (fun m => (measurable_gaussianPDFReal m v).aestronglyMeasurable))
      (integrable_gaussianPDFReal μ0 v)
      (normalPDF_deriv_aemeasurable μ0 v)
      (normalPDF_lipschitz μ0 v hv)
      (normalPDF_dom_bound_integrable μ0 v hv)
      (Filter.Eventually.of_forall (fun x => normalPDF_hasDerivAt μ0 v hv x))
  -- `H.2` is the interchange at $m = \mu_0$.  The parametric integral
  -- $\int f(x; m)\, dx \equiv 1$ is constant in $m$, so its derivative is
  -- $0$; by uniqueness of the derivative the right-hand side
  -- $\int s(x; \mu_0)\, f(x; \mu_0)\, dx$ must vanish.
  have hconst : (fun m => ∫ x, gaussianPDFReal m v x) = (fun _ : ℝ => (1 : ℝ)) := by
    funext m; exact integral_gaussianPDFReal_eq_one m hv
  rw [hconst] at H
  exact H.2.unique (hasDerivAt_const μ0 1)

/-! ### The score identity, proved directly from Gaussian moments

An independent check of the same identity, using only the Gaussian first
moment and the fact that `gaussianReal` is a probability measure.  It does
not go through the interchange, and serves as the ground truth against which
the derivation above is compared.
-/

/-
[TEXTBOOK] Identity 1:
$\mathbb{E}_{\mu_0}[s(X; \mu_0)] = \int s(x; \mu_0)\, f(x; \mu_0)\, dx = 0$.
[MATHLIB-DEP] ProbabilityTheory.integral_gaussianReal_eq_integral_smul
[MATHLIB-DEP] ProbabilityTheory.integral_id_gaussianReal
[MATHLIB-DEP] ProbabilityTheory.IsGaussian.integrable_id
-/

/-- **Score identity for the normal family, direct proof.** The expected
score at the true parameter vanishes:
$\int s(x; \mu_0)\, f(x; \mu_0)\, dx = 0$. -/

theorem normal_score_identity (hv : v ≠ 0) :
    ∫ x, gaussianPDFReal μ0 v x * normalScore v μ0 x = 0 := by
  simp only [normalScore]
  have key : ∫ x, (gaussianPDFReal μ0 v x) * ((x - μ0) / (v:ℝ))
      = ∫ x, ((x - μ0) / (v:ℝ)) ∂(gaussianReal μ0 v) := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    simp [smul_eq_mul]
  rw [key]
  have hint_id : Integrable (fun x => x) (gaussianReal μ0 v) := IsGaussian.integrable_id
  have hstep : ∫ x, ((x - μ0) / (v:ℝ)) ∂(gaussianReal μ0 v)
      = (1/(v:ℝ)) * (∫ x, (x - μ0) ∂(gaussianReal μ0 v)) := by
    rw [← integral_const_mul]
    congr 1; ext x; ring
  rw [hstep]
  have hsub : ∫ x, (x - μ0) ∂(gaussianReal μ0 v) = 0 := by
    rw [integral_sub hint_id (integrable_const _)]
    simp [integral_id_gaussianReal, integral_const]
  rw [hsub]; ring

end NormalScoreIdentity


/-! ## C. A counterexample: the uniform family

The uniform family $f(x; \theta) = \theta^{-1} \mathbf{1}_{[0,\theta]}(x)$
has support depending on $\theta$.  The pointwise $\theta$-derivative fails
to exist at the moving boundary, and the naive interchange produces the wrong
answer: domination (D2), which fails here, is exactly the hypothesis that
prevents the failure.
-/

section UniformCounterexample

/-- The uniform density on $[0, \theta]$: $f(x; \theta) = \theta^{-1}$ for
$x \in [0, \theta]$, else $0$. -/

def uniformPDF (θ x : ℝ) : ℝ := if 0 ≤ x ∧ x ≤ θ then (θ : ℝ)⁻¹ else 0

/-
[TEXTBOOK] For each $\theta$, $f(\cdot; \theta)$ is a genuine density:
$\int f(x; \theta)\, dx = 1$.
-/

/-- The uniform density integrates to $1$ for every $\theta > 0$: the
parametric integral $F(\theta) = \int f(x; \theta)\, dx \equiv 1$ is
constant, so $F'(\theta) = 0$. -/

theorem uniformPDF_integral (θ : ℝ) (hθ : 0 < θ) :
    ∫ x, uniformPDF θ x = 1 := by
  unfold uniformPDF;
  rw [ show ( ∫ x : ℝ, if 0 ≤ x ∧ x ≤ θ then θ⁻¹ else 0 ) = ( ∫ x in Set.Icc 0 θ, θ⁻¹ ) by rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ] ] ; norm_num [ hθ.le, hθ.ne' ]

/-
[TEXTBOOK] "The support of $f(x; \theta)$ must not depend on $\theta$"
(Cramér's regularity condition).
[GAP] support dependence.
(id) H2.4 - support of $f(\cdot; \theta)$ independent of $\theta$.
(tier) high-confidence - support-independence is stated verbatim as the
Cramér regularity condition in the cited source.
(a) missing: the tacit assumption that the support is fixed in $\theta$.
(b) omitted: Cramér's conditions list support-independence but present it as
a mild technicality.
(c) Lean resolution: with a moving support, $\theta \mapsto f(x_0; \theta)$
is not even continuous at $\theta = x_0$ (it jumps from $0$ to $x_0^{-1}$),
so the very first hypothesis (D1) of the interchange fails.
-/

/-- At a fixed interior point $x_0 > 0$ the map $\theta \mapsto f(x_0; \theta)$
is discontinuous at $\theta = x_0$ (left limit $0$, value $x_0^{-1}$), hence
not differentiable there: the failure of (D1) caused by the moving
boundary. -/

theorem uniform_not_differentiable (x0 : ℝ) (hx0 : 0 < x0) :
    ¬ DifferentiableAt ℝ (fun θ => uniformPDF θ x0) x0 := by
  intro h_diff; have := h_diff.continuousAt.tendsto; simp_all +decide [ uniformPDF ] ;
  rw [ Metric.tendsto_nhds_nhds ] at this;
  obtain ⟨ δ, hδ, H ⟩ := this ( x0⁻¹ ) ( inv_pos.mpr hx0 ) ; have := @H ( x0 - δ / 2 ) ( abs_lt.mpr ⟨ by linarith, by linarith ⟩ ) ; split_ifs at this <;> nlinarith [ inv_pos.mpr hx0, mul_inv_cancel₀ hx0.ne', abs_lt.mp this ] ;

/-
[TEXTBOOK] The "formal" interchange integrates the interior derivative
$\partial_\theta (\theta^{-1}) = -\theta^{-2}$ over $[0, \theta]$, giving
$\int_0^\theta -\theta^{-2}\, dx = -\theta^{-1}$.
-/

/-- The naive right-hand side of the interchange: integrating the a.e.
interior derivative $\partial_\theta f(x; \theta) = -\theta^{-2}$ over the
support gives $-\theta^{-1}$. -/

theorem uniform_naive_deriv_integral (θ : ℝ) (hθ : 0 < θ) :
    ∫ _x in Set.Icc 0 θ, (-(θ : ℝ)⁻¹ ^ 2) = -(θ : ℝ)⁻¹ := by
  -- The integrand is constant, so the integral is
  -- $|[0,\theta]| \cdot (-\theta^{-2}) = -\theta^{-1}$.
  rw [setIntegral_const, measureReal_def, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hθ.le, smul_eq_mul]
  field_simp

/-
[GAP] the silent interchange.
(id) H2.5 - the interchange license itself, whose domination hypothesis
(H2.1) is violated here; secondary H2.4, since support-dependence is the
concrete driver of the failure.
(tier) high-confidence - the interchange step and its domination requirement
are part of the cited source, which omits verifying them before applying the
interchange to every family.
(a) missing: any justification that
$\frac{d}{d\theta} \int f = \int \partial_\theta f$.
(b) omitted: textbooks apply the interchange to all families uniformly.
(c) Lean resolution: here the two sides differ, $\frac{d}{d\theta} \int f = 0$
but $\int \partial_\theta f = -\theta^{-1} \ne 0$, so the interchange is
simply false without domination.
-/

/-- **The interchange fails for the uniform family.** The derivative of the
parametric integral is $0$ (since $F \equiv 1$), but the integral of the
pointwise interior derivative is $-\theta^{-1} \ne 0$. -/

theorem uniform_interchange_fails (θ : ℝ) (hθ : 0 < θ) :
    (0 : ℝ) ≠ ∫ _x in Set.Icc 0 θ, (-(θ : ℝ)⁻¹ ^ 2) := by
  rw [uniform_naive_deriv_integral θ hθ]
  have : (0:ℝ) < (θ:ℝ)⁻¹ := by positivity
  linarith

end UniformCounterexample

end Case02
