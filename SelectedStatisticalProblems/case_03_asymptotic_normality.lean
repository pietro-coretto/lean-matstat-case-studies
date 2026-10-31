import Mathlib
import SelectedStatisticalProblems.statistical_interfaces
import SelectedStatisticalProblems.slutsky_packaging

/-!
# Case study 3. Asymptotic normality of the MLE (random-argument LLN)

Asymptotic normality of the MLE through the mean-value expansion of the
score equation, and the random-argument law of large numbers that the
expansion silently requires.  Dimension one, $\Theta = \mathbb{R}$.

The central limit theorem for the normalized score is an explicit
hypothesis: at the pinned snapshot Mathlib has no central limit theorem.
The Slutsky packaging of that input is proved, from the lemmas of
`slutsky_packaging.lean`, so the file contains no admitted step.

Sources: van der Vaart (1998), §5.6 (Thm 5.41 and its proof); Ferguson
(1996), Chs. 16-18; Lehmann and Casella (1998), Ch. 6; Newey and McFadden
(1994), §§2-4.  The escalation recorded under H-NEW is defined relative to
this set.

Contents.

* `section MeanValueExpansion`: `mvt_expansion` and its use in the score
  equation, `score_equation_expansion` (H3.1, H3.7).
* `section RandomArgumentObstruction`: the shape lemma `pointwise_slln_fixed`,
  a tautological restatement of pointwise convergence with $\theta$ fixed
  outside the limit, and the compiled non-implication
  `pointwise_not_random_arg` (H-NEW).
* `section UniformLLN`: the repair.  A hand-built uniform convergence lemma
  `ulln_of_pointwise_equilipschitz` under an equi-Lipschitz envelope (H3.3)
  and the random-argument convergence lemma `random_arg_tendsto` (H3.4,
  H3.5), both also over a general parameter space.
* `section AsymptoticNormality`: the final theorem `asymptotic_normality`
  (H3.6).  The consistency input H3.4 has the shape of Case 1's conclusion
  and the zero-mean requirement H3.6 points to Case 2's score identities;
  neither composition is performed.
-/

open scoped BigOperators Real Classical Topology
open MeasureTheory ProbabilityTheory Filter Set
open StatisticalInterfaces

noncomputable section

namespace Case03


/-! ## A. The mean-value expansion (H3.1, H3.7) -/

section MeanValueExpansion

/-
[TEXTBOOK] The Taylor/mean-value expansion
$\psi(\hat\theta) - \psi(\theta_0) = \psi'(\tilde\theta)(\hat\theta -
\theta_0)$ for an intermediate point $\tilde\theta$ between $\hat\theta$ and
$\theta_0$: van der Vaart (1998), proof of Thm 5.41; Ferguson (1996), Ch. 18.
[MATHLIB-DEP] exists_hasDerivAt_eq_slope
[GAP] the segment must lie in $\Theta$.
(id) H3.1 - convexity of $\Theta$ (segment $[\hat\theta_n, \theta_0]
\subseteq \Theta$).
(tier) high-confidence - the mean value theorem requires differentiability
on the closed segment, that is, the whole segment must lie in the domain.
(a) missing: the intermediate point $\tilde\theta$, and differentiability of
$\psi$ on the entire segment $[\hat\theta, \theta_0]$, not just at
$\theta_0$.
(b) omitted: "expand around $\theta_0$" hides that $\hat\theta$ may sit
anywhere and that the segment must remain inside the parameter set.
(c) Lean resolution: `hderiv` quantifies over `Set.uIcc θ₀ θh`, the whole
unordered closed segment.
-/

/-- **Mean-value expansion.** For $\psi$ differentiable on the closed segment
between $\theta_0$ and $\theta_h$ there is an intermediate $\xi$ with
$\psi(\theta_h) - \psi(\theta_0) = \psi'(\xi)(\theta_h - \theta_0)$. -/

theorem mvt_expansion (ψ ψ' : ℝ → ℝ) (θ₀ θh : ℝ)
    (hderiv : ∀ x ∈ Set.uIcc θ₀ θh, HasDerivAt ψ (ψ' x) x) :
    ∃ ξ ∈ Set.uIcc θ₀ θh, ψ θh - ψ θ₀ = ψ' ξ * (θh - θ₀) := by
  by_cases h : θh = θ₀;
  · aesop;
  · cases' lt_or_gt_of_ne h with h h;
    · have := exists_hasDerivAt_eq_slope ψ ψ' h ( show ContinuousOn ψ ( Set.Icc θh θ₀ ) from fun x hx => ( hderiv x <| by rw [ Set.uIcc_of_ge h.le ] ; exact hx ) |> HasDerivAt.continuousAt |> ContinuousAt.continuousWithinAt ) ( fun x hx => hderiv x <| by rw [ Set.uIcc_of_ge h.le ] ; exact hx.1.le |> fun hx' => hx.2.le |> fun hx'' => ⟨ hx', hx'' ⟩ );
      obtain ⟨ c, hc₁, hc₂ ⟩ := this; exact ⟨ c, by rw [ Set.uIcc_of_ge h.le ] ; exact Set.Ioo_subset_Icc_self hc₁, by rw [ eq_div_iff ] at hc₂ <;> linarith ⟩ ;
    · have := exists_hasDerivAt_eq_slope ψ ψ' h ( show ContinuousOn ψ ( Set.Icc θ₀ θh ) from fun x hx => ( hderiv x <| by rw [ Set.uIcc_of_le h.le ] ; exact hx ) |> HasDerivAt.continuousAt |> ContinuousAt.continuousWithinAt ) ( fun x hx => hderiv x <| by rw [ Set.uIcc_of_le h.le ] ; exact Set.Ioo_subset_Icc_self hx );
      exact ⟨ this.choose, by rw [ Set.uIcc_of_le h.le ] ; exact Set.Ioo_subset_Icc_self this.choose_spec.1, by rw [ this.choose_spec.2, div_mul_cancel₀ _ ( sub_ne_zero_of_ne ‹_› ) ] ⟩

/-
[TEXTBOOK] The score equation $\psi_n(\hat\theta_n) = 0$ at the interior
maximizer: van der Vaart (1998), §5.3 and Thm 5.41; Ferguson (1996), Ch. 18.
[GAP] the estimator is an interior stationary point.
(id) H3.7 - $\hat\theta_n$ is eventually an interior stationary point, so
the score equation $\psi_n(\hat\theta_n) = 0$ holds.
(tier) high-confidence - textbooks write "$0 = \dots$" as the starting point
of the expansion without justifying interiority.
(a) missing: that $\hat\theta_n$ is interior (not on the boundary), so that
the first-order condition $\psi_n(\hat\theta_n) = 0$ is available.
(b) omitted: the derivation begins with
"$0 = n^{-1/2} \sum_i \ell'(X_i; \hat\theta_n)$" as if automatic.
(c) Lean resolution: `hscore : ψ θh = 0` is an explicit hypothesis.
-/

/-- **Score-equation expansion.** If moreover $\psi(\theta_h) = 0$ (the
score equation), then $(\theta_h - \theta_0)\, \psi'(\xi) = -\psi(\theta_0)$
for some intermediate $\xi$. -/

theorem score_equation_expansion (ψ ψ' : ℝ → ℝ) (θ₀ θh : ℝ)
    (hderiv : ∀ x ∈ Set.uIcc θ₀ θh, HasDerivAt ψ (ψ' x) x)
    (hscore : ψ θh = 0) :
    ∃ ξ ∈ Set.uIcc θ₀ θh, (θh - θ₀) * ψ' ξ = - ψ θ₀ := by
  obtain ⟨ξ, hξ, hslope⟩ := mvt_expansion ψ ψ' θ₀ θh hderiv
  refine ⟨ξ, hξ, ?_⟩
  rw [hscore] at hslope
  linarith [hslope]

end MeanValueExpansion


/-! ## B. The obstruction: a pointwise strong law has a fixed argument -/

section RandomArgumentObstruction

/-
[TEXTBOOK] "By the LLN, $n^{-1} \sum_i \ell''(X_i; \tilde\theta_n) \to
\mathbb{E}[\ell''(X; \theta_0)]$."  Written this way in the compressed
citation practice (Lehmann and Casella 1998, Ch. 6; the discussion around
van der Vaart 1998, Thm 5.41), the step plugs the random argument
$\tilde\theta_n$ into a law of large numbers whose statement is for a fixed
$\theta$.
[GAP] the pointwise strong law has a fixed argument.
(id) H-NEW - the quantifier-order obstruction of the random argument.  The
pointwise strong law has the shape
`∀ θ, ∀ᵐ ω ∂P, Tendsto (fun n => fn n ω θ) atTop (𝓝 (f θ))`: $\theta$ is
bound outside the almost-sure quantifier, so the statement cannot be
instantiated at a data-dependent sequence $\tilde\theta_n(\omega)$ to yield
`∀ᵐ ω ∂P, Tendsto (fun n => fn n ω (θ̃ n ω)) atTop (𝓝 (f θ₀))`.
(tier) potential-drift - the obstruction is not stated as a condition in the
anchored pages; it was escalated under the protocol's rule for conditions the
source does not support rather than silently retained (documented, not
assumed: no theorem depends on it as a hypothesis).  The repair is anchored:
Ferguson (1996), Chs. 16-18, and Newey and McFadden (1994, Lemma 4.3), of
which `random_arg_tendsto` is the analog.
(a) missing: acknowledgement that "the LLN" is a fixed-$\theta$ statement.
(b) omitted: the compressed citation reuses "the LLN" for a moving argument.
(c) Lean resolution: `pointwise_slln_fixed` exposes the fixed-$\theta$ shape,
`pointwise_not_random_arg` compiles the non-implication, and the correct
route needs the extra uniform-convergence input of `random_arg_tendsto`.
-/

/-- **Shape lemma.** The pointwise strong law delivers, for each fixed
$\theta$, the convergence $f_n(\theta) \to f(\theta)$.  The proof is function
application: the lemma certifies nothing by itself and only fixes the
quantifier order in checkable form.  The insufficiency of pointwise
convergence for a moving argument is compiled separately, in
`pointwise_not_random_arg`, and `random_arg_tendsto` checks one sufficient
repair. -/

theorem pointwise_slln_fixed (fn : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hpt : ∀ θ : ℝ, Tendsto (fun n => fn n θ) atTop (𝓝 (f θ))) (θ : ℝ) :
    Tendsto (fun n => fn n θ) atTop (𝓝 (f θ)) :=
  hpt θ

open Classical in
/-- **The non-implication behind H-NEW, compiled.** Pointwise convergence at
every fixed parameter does not imply convergence at a moving argument, even
when the argument converges: with $f_n(\theta) = 1$ exactly at
$\theta = 1/(n+1)$ and $0$ elsewhere, $f_n(\theta) \to 0$ for every fixed
$\theta$, while along $a_n = 1/(n+1) \to 0$ the values $f_n(a_n)$ are
constantly $1$.  The substitution performed silently by "by the law of large
numbers" is not merely unjustified by the pointwise statement: it is
unavailable from it. -/

theorem pointwise_not_random_arg :
    ∃ (fn : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (a : ℕ → ℝ),
      (∀ θ : ℝ, Tendsto (fun n => fn n θ) atTop (𝓝 (f θ))) ∧
      Tendsto a atTop (𝓝 0) ∧
      ¬ Tendsto (fun n => fn n (a n)) atTop (𝓝 (f 0)) := by
  refine ⟨fun n θ => if θ = 1 / (n + 1 : ℝ) then 1 else 0, fun _ => 0,
    fun n => 1 / (n + 1 : ℝ), ?_, tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  · intro θ
    have hev : ∀ᶠ n : ℕ in atTop, (if θ = 1 / (n + 1 : ℝ) then (1 : ℝ) else 0) = 0 := by
      rcases le_or_gt θ 0 with hθ | hθ
      · filter_upwards with n
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        rw [if_neg (by intro h; rw [h] at hθ; linarith)]
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / θ)
        filter_upwards [eventually_ge_atTop N] with n hn
        have h1 : (1 : ℝ) / θ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hlt : 1 / ((n : ℝ) + 1) < θ := by
          rw [div_lt_iff₀ hn1]
          rw [div_lt_iff₀ hθ] at h1
          nlinarith
        rw [if_neg (by intro h; rw [h] at hlt; linarith)]
    exact Tendsto.congr' (by filter_upwards [hev] with n hn using hn.symm) tendsto_const_nhds
  · intro hcon
    have h1 : (fun n : ℕ => if (1 / (n + 1 : ℝ)) = 1 / (n + 1 : ℝ) then (1 : ℝ) else 0)
        = fun _ => (1 : ℝ) := by
      funext n
      rw [if_pos rfl]
    rw [h1] at hcon
    have h2 := tendsto_nhds_unique hcon tendsto_const_nhds
    norm_num at h2

end RandomArgumentObstruction


/-! ## C. The repair: uniform convergence and random-argument convergence -/

section UniformLLN

/-
[TEXTBOOK] A uniform LLN over a compact neighborhood $U \ni \theta_0$, under
an integrable envelope: Newey and McFadden (1994), §2 (Lemma 2.4) and §4;
Ferguson (1996), Ch. 16.  Mathlib has no uniform LLN; the deterministic
equicontinuity lemma below stands in for one.
[GAP] the uniform integrable envelope.
(id) H3.3 - uniform integrable envelope
$\sup_{\theta \in U} |\ell''(x; \theta)| \le M(x)$, $\mathbb{E}[M] <
\infty$.
(tier) high-confidence - the envelope of the uniform LLN is the hypothesis
that "by the LLN" conceals; it is realized here as an equi-Lipschitz modulus
$L$, a deterministic strengthening of the envelope, recorded rather than
elided.
(a) missing: uniform control of the family in $\theta$ (equicontinuity or an
envelope).
(b) omitted: the passage from pointwise to uniform convergence is silent.
(c) Lean resolution: `hlipn` and `hlipf` supply an explicit common Lipschitz
constant $L$, from which a finite $\varepsilon$-net argument gives uniform
convergence.
-/

/-- **Hand-built uniform convergence lemma (dimension one).** A deterministic
equicontinuity statement, not itself a law of large numbers: on a compact set
$U$, if the functions $f_n$ and the limit $f$ are all $L$-Lipschitz on $U$ and
$f_n(\theta) \to f(\theta)$ for every $\theta \in U$, then $f_n \to f$
uniformly on $U$.  Applied per $\omega$ to empirical criteria, with the
strong law supplying the pointwise input, it plays the role of a uniform LLN
whose integrable envelope has been strengthened to a common Lipschitz
constant. -/

theorem ulln_of_pointwise_equilipschitz
    (fn : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (U : Set ℝ) (hU : IsCompact U)
    (L : ℝ) (hL : 0 ≤ L)
    (hlipn : ∀ n, ∀ θ ∈ U, ∀ θ' ∈ U, |fn n θ - fn n θ'| ≤ L * |θ - θ'|)
    (hlipf : ∀ θ ∈ U, ∀ θ' ∈ U, |f θ - f θ'| ≤ L * |θ - θ'|)
    (hpt : ∀ θ ∈ U, Tendsto (fun n => fn n θ) atTop (𝓝 (f θ))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ ∈ U, |fn n θ - f θ| < ε := by
  intro ε hε;
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, δ < ε / (3 * (L + 1)) := by
    exact exists_between <| by positivity;
  have h_cover : ∃ (cs : Finset ℝ), (∀ c ∈ cs, c ∈ U) ∧ (∀ θ ∈ U, ∃ c ∈ cs, |θ - c| < δ) := by
    have := hU.elim_nhds_subcover ( fun x => Metric.ball x δ ) fun x hx => Metric.ball_mem_nhds x hδ_pos;
    exact ⟨ this.choose, this.choose_spec.1, fun θ hθ => by simpa using this.choose_spec.2 hθ ⟩;
  obtain ⟨ cs, hcs₁, hcs₂ ⟩ := h_cover;
  -- For each center $c$ of the net, $|f_n(c) - f(c)| < \varepsilon/3$ for
  -- $n$ large enough.
  have h_center : ∀ᶠ n in atTop, ∀ c ∈ cs, |fn n c - f c| < ε / 3 := by
    simp +zetaDelta at *;
    choose! N hN using fun c hc => Metric.tendsto_atTop.mp ( hpt c ( hcs₁ c hc ) ) ( ε / 3 ) ( by linarith );
    exact ⟨ Finset.sup cs N, fun n hn c hc => hN c hc n ( le_trans ( Finset.le_sup hc ) hn ) ⟩;
  filter_upwards [ h_center ] with n hn θ hθ;
  obtain ⟨ c, hc₁, hc₂ ⟩ := hcs₂ θ hθ;
  rw [ lt_div_iff₀ ] at hδ <;> try linarith;
  exact abs_lt.mpr ⟨ by nlinarith [ abs_lt.mp ( hn c hc₁ ), abs_le.mp ( hlipn n θ hθ c ( hcs₁ c hc₁ ) ), abs_le.mp ( hlipf θ hθ c ( hcs₁ c hc₁ ) ), abs_lt.mp hc₂ ], by nlinarith [ abs_lt.mp ( hn c hc₁ ), abs_le.mp ( hlipn n θ hθ c ( hcs₁ c hc₁ ) ), abs_le.mp ( hlipf θ hθ c ( hcs₁ c hc₁ ) ), abs_lt.mp hc₂ ] ⟩

/-
[TEXTBOOK] Newey and McFadden (1994), Lemma 4.3: uniform convergence,
continuity and consistency give convergence of the average at the estimated
point; the same replacement is performed in Ferguson (1996), Chs. 16-18.
[GAP] continuity of the limit criterion, and consistency as an input.
(id) H3.5 - continuity of $\theta \mapsto \mathbb{E}[\ell''(X; \theta)]$ at
$\theta_0$.
(id) H3.4 - consistency $\tilde\theta_n \to \theta_0$, imported as an input
(the shape of Case 1's conclusion), not derived here.
(tier) high-confidence - continuity of the limit is required to invert the
limit, and consistency is listed explicitly in the anchored lemma.
(a) missing: $f$ continuous at $\theta_0$, plus the imported consistency
$\tilde\theta_n \to \theta_0$.
(b) omitted: the compressed "by the LLN" step assumes both without comment.
(c) Lean resolution: `hcont` and `ha` (consistency, matching the shape of
Case 1's output) are explicit hypotheses.
-/

/-- **Random-argument convergence (the resolution).** If $f_n \to f$
uniformly on a neighborhood $U$ of $\theta_0$, $f$ is continuous at
$\theta_0$ and $a_n \to \theta_0$ (consistency), then the random-argument
average converges: $f_n(a_n) \to f(\theta_0)$. -/

theorem random_arg_tendsto
    (fn : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (θ₀ : ℝ) (a : ℕ → ℝ) (U : Set ℝ)
    (hU : U ∈ 𝓝 θ₀)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ ∈ U, |fn n θ - f θ| < ε)
    (hcont : ContinuousAt f θ₀)
    (ha : Tendsto a atTop (𝓝 θ₀)) :
    Tendsto (fun n => fn n (a n)) atTop (𝓝 (f θ₀)) := by
  refine' Metric.tendsto_nhds.mpr _;
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ θ ∈ Metric.ball θ₀ δ, |f θ - f θ₀| < ε / 2 := by
    exact Metric.continuousAt_iff.mp hcont ( ε / 2 ) ( half_pos hε );
  filter_upwards [ hunif ( ε / 2 ) ( half_pos hε ), ha.eventually ( Metric.ball_mem_nhds _ hδ_pos ), ha.eventually hU ] with n hn hn' hn'' using abs_lt.mpr ⟨ by linarith [ abs_lt.mp ( hn ( a n ) hn'' ), abs_lt.mp ( hδ ( a n ) hn' ) ], by linarith [ abs_lt.mp ( hn ( a n ) hn'' ), abs_lt.mp ( hδ ( a n ) hn' ) ] ⟩

/-- Almost-sure form of `random_arg_tendsto`, the shape used to convert the
data-dependent second-derivative average $H_n = \psi_n'(\tilde\theta_n)$. -/

theorem random_arg_tendsto_ae
    {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (fn : ℕ → Ω → ℝ → ℝ) (f : ℝ → ℝ) (θ₀ : ℝ) (a : ℕ → Ω → ℝ) (U : Set ℝ)
    (hU : U ∈ 𝓝 θ₀)
    (hunif : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ ∈ U, |fn n ω θ - f θ| < ε)
    (hcont : ContinuousAt f θ₀)
    (ha : ∀ᵐ ω ∂P, Tendsto (fun n => a n ω) atTop (𝓝 θ₀)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => fn n ω (a n ω)) atTop (𝓝 (f θ₀)) := by
  filter_upwards [hunif, ha] with ω h1 h2
  exact random_arg_tendsto (fun n => fn n ω) f θ₀ (fun n => a n ω) U hU h1 hcont h2

/-! ### The same two lemmas over a general parameter space

The statements above are pinned to $\Theta = \mathbb{R}$, the scope of this
case study.  Their proofs use only the pseudo-metric of $\mathbb{R}$, not
its order or linear structure, so the general statements are recorded as
well: they are what a reusable library would export, and they show that the
cost of the repair is not a feature of dimension one.
-/

/-- `random_arg_tendsto` over an arbitrary pseudo-metric parameter space. -/

theorem random_arg_tendsto_general {X : Type*} [PseudoMetricSpace X]
    (fn : ℕ → X → ℝ) (f : X → ℝ) (θ₀ : X) (a : ℕ → X) (U : Set X)
    (hU : U ∈ 𝓝 θ₀)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ ∈ U, |fn n θ - f θ| < ε)
    (hcont : ContinuousAt f θ₀)
    (ha : Tendsto a atTop (𝓝 θ₀)) :
    Tendsto (fun n => fn n (a n)) atTop (𝓝 (f θ₀)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ θ ∈ Metric.ball θ₀ δ, |f θ - f θ₀| < ε / 2 :=
    Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  filter_upwards [hunif (ε / 2) (half_pos hε), ha.eventually (Metric.ball_mem_nhds _ hδ_pos),
    ha.eventually hU] with n hn hn' hn'' using
    abs_lt.mpr ⟨by linarith [abs_lt.mp (hn (a n) hn''), abs_lt.mp (hδ (a n) hn')],
      by linarith [abs_lt.mp (hn (a n) hn''), abs_lt.mp (hδ (a n) hn')]⟩

/-- `ulln_of_pointwise_equilipschitz` over an arbitrary pseudo-metric
parameter space. -/

theorem ulln_of_pointwise_equilipschitz_general {X : Type*} [PseudoMetricSpace X]
    (fn : ℕ → X → ℝ) (f : X → ℝ) (U : Set X) (hU : IsCompact U)
    (L : ℝ) (hL : 0 ≤ L)
    (hlipn : ∀ n, ∀ θ ∈ U, ∀ θ' ∈ U, |fn n θ - fn n θ'| ≤ L * dist θ θ')
    (hlipf : ∀ θ ∈ U, ∀ θ' ∈ U, |f θ - f θ'| ≤ L * dist θ θ')
    (hpt : ∀ θ ∈ U, Tendsto (fun n => fn n θ) atTop (𝓝 (f θ))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ ∈ U, |fn n θ - f θ| < ε := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, δ < ε / (3 * (L + 1)) := exists_between (by positivity)
  have h_cover : ∃ cs : Finset X, (∀ c ∈ cs, c ∈ U) ∧ ∀ θ ∈ U, ∃ c ∈ cs, dist θ c < δ := by
    have h := hU.elim_nhds_subcover (fun x => Metric.ball x δ)
      fun x _ => Metric.ball_mem_nhds x hδ_pos
    exact ⟨h.choose, h.choose_spec.1, fun θ hθ => by simpa using h.choose_spec.2 hθ⟩
  obtain ⟨cs, hcs₁, hcs₂⟩ := h_cover
  have h_center : ∀ᶠ n in atTop, ∀ c ∈ cs, |fn n c - f c| < ε / 3 := by
    choose! N hN using fun c hc => Metric.tendsto_atTop.mp (hpt c (hcs₁ c hc)) (ε / 3) (by linarith)
    exact eventually_atTop.2 ⟨Finset.sup cs N, fun n hn c hc =>
      hN c hc n (le_trans (Finset.le_sup hc) hn)⟩
  filter_upwards [h_center] with n hn θ hθ
  obtain ⟨c, hc₁, hc₂⟩ := hcs₂ θ hθ
  rw [lt_div_iff₀ (by positivity)] at hδ
  have e1 := hn c hc₁
  have e2 := hlipn n θ hθ c (hcs₁ c hc₁)
  have e3 := hlipf θ hθ c (hcs₁ c hc₁)
  have e5 : (0 : ℝ) ≤ dist θ c := dist_nonneg
  cases abs_cases (fn n θ - f θ) <;> cases abs_cases (fn n c - f c) <;>
    cases abs_cases (fn n θ - fn n c) <;> cases abs_cases (f θ - f c) <;> nlinarith

end UniformLLN


/-! ## D. Asymptotic normality, with the CLT as a hypothesis (H3.6) -/

section AsymptoticNormality

variable {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)

/-
[GAP] zero-mean, finite-variance score, needed even to state the CLT.
(id) H3.6 - zero mean and finite variance of the score (imported from
Case 2).
(tier) high-confidence - the CLT for the normalized score presupposes that
its mean is $0$ and that its variance $I(\theta_0)$ is finite and positive.
(a) missing: that $\mathbb{E}[\text{score}] = 0$ and
$0 < I(\theta_0) < \infty$, that is, Case 2's identities.
(b) omitted: "the CLT gives $\sqrt{n}\, \psi_n(\theta_0) \to_d N(0,
I(\theta_0))$" presupposes them.
(c) Lean resolution: `hI : 0 < I` is explicit, and `hCLT` carries the limit
law `νS` abstractly; its intended instantiation $N(0, I)$ is centered by
Case 2's identity.
[MATHLIB-DEP] StatisticalInterfaces.tendstoInDistrib_mul_of_ae_tendsto_const
and StatisticalInterfaces.tendstoInDistrib_of_ae_tendsto_sub
(`slutsky_packaging.lean`), themselves proved from the pinned Mathlib
snapshot.
-/

/-- **Asymptotic normality of the MLE (dimension one).** Let
$S_n = \sqrt{n}\, \psi_n(\theta_0)$ be the normalized score and
$H_n = \psi_n'(\tilde\theta_n)$ the second-derivative average at the
intermediate point.  Given the measurability of $S_n$, $H_n$,
$\hat\theta_n$ (without it the Bochner integrals in the conclusion would be
$0$ by convention; the debt Case 1 records as H1.6), the expansion `hexp`,
$\sqrt{n}(\hat\theta_n - \theta_0)\, H_n = -S_n$ a.s. and eventually in
$n$ (from `score_equation_expansion`: H3.1, H3.7), the random-argument
limit `hHn`, $H_n \to -I$ a.s. (from `random_arg_tendsto_ae`: H3.3, H3.4,
H3.5), and the CLT hypothesis `hCLT`, $S_n \to_d \nu_S$ (H3.6), then
$$ \sqrt{n}(\hat\theta_n - \theta_0) \to_d \nu_S(\cdot / I), $$
which for $\nu_S = N(0, I)$ is $N(0, I^{-1})$.  The combination of the a.s.
limit with the weak limit is the multiplicative Slutsky lemma and the
a.s.-perturbation lemma of `slutsky_packaging.lean`.  The hypothesis
`_hSm` is not used by the proof (`hCLT` already carries the measurability
of $S_n$); it is kept so that the statement lists the measurability of every
random object. -/

theorem asymptotic_normality
    [IsProbabilityMeasure P]
    (Sn Hn : ℕ → Ω → ℝ) (θhat : ℕ → Ω → ℝ) (θ₀ I : ℝ) (νS : Measure ℝ)
    (hI : 0 < I)
    (_hSm : ∀ n, AEStronglyMeasurable (Sn n) P)
    (hHm : ∀ n, AEStronglyMeasurable (Hn n) P)
    (hθm : ∀ n, AEStronglyMeasurable (θhat n) P)
    (hexp : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      Real.sqrt (n : ℝ) * (θhat n ω - θ₀) * Hn n ω = - Sn n ω)
    (hHn : ∀ᵐ ω ∂P, Tendsto (fun n => Hn n ω) atTop (𝓝 (-I)))
    (hCLT : TendstoInDistrib P Sn νS) :
    TendstoInDistrib P (fun n ω => Real.sqrt (n : ℝ) * (θhat n ω - θ₀))
      (νS.map (fun x => x / I)) := by
  have hIne : (-I) ≠ 0 := by intro h; simp at h; linarith
  set A : ℕ → Ω → ℝ := fun n ω => -(Hn n ω)⁻¹ with hAdef
  have hAm : ∀ n, AEStronglyMeasurable (A n) P := fun n =>
    ((hHm n).aemeasurable.inv).neg.aestronglyMeasurable
  have hA : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 I⁻¹) := by
    filter_upwards [hHn] with ω hω
    have h2 := (hω.inv₀ hIne).neg
    rwa [show -(-I)⁻¹ = I⁻¹ by field_simp] at h2
  have hmul : TendstoInDistrib P (fun n ω => Sn n ω * A n ω) (νS.map (fun x => x * I⁻¹)) :=
    StatisticalInterfaces.tendstoInDistrib_mul_of_ae_tendsto_const hAm hCLT hA
  have hmapeq : (νS.map (fun x => x * I⁻¹)) = νS.map (fun x => x / I) := by
    simp only [div_eq_mul_inv]
  rw [hmapeq] at hmul
  refine StatisticalInterfaces.tendstoInDistrib_of_ae_tendsto_sub
    (fun n => ((hθm n).sub aestronglyMeasurable_const).const_mul _) ?_ hmul
  filter_upwards [hexp, hHn] with ω hexpω hHω
  have hne : ∀ᶠ n : ℕ in atTop, Hn n ω ≠ 0 := hHω.eventually_ne hIne
  have hzero : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (n : ℝ) * (θhat n ω - θ₀) - Sn n ω * A n ω = 0 := by
    filter_upwards [hexpω, hne] with n hn hn0
    have hdiv : Real.sqrt (n : ℝ) * (θhat n ω - θ₀) = - Sn n ω / Hn n ω := by
      rw [eq_div_iff hn0]
      exact hn
    rw [hdiv, hAdef]
    field_simp
    ring
  exact Tendsto.congr' (by filter_upwards [hzero] with n hn using hn.symm) tendsto_const_nhds

end AsymptoticNormality

end Case03
