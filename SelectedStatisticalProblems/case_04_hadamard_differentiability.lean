import Mathlib
import SelectedStatisticalProblems.statistical_interfaces
import SelectedStatisticalProblems.slutsky_packaging

/-!
# Case study 4. Influence function, Hadamard versus Gâteaux differentiability

The differentiability notions behind the influence function and the
functional delta method, and the fact that the delta method needs Hadamard
(compact) differentiability, not merely Gâteaux differentiability: two
notions routinely conflated in textbook treatments.  The definitions are
consistent with Cerreia-Vioglio, Maccheroni, Marinacci, Montrucchio and
Stanca (arXiv:2403.07827), the precise informal counterpart of the affine,
one-sided von Mises notion.

Contents.

* `section Definitions`: on a normed space, `HasGateauxDerivAt` (two-sided
  directional derivative, with the candidate derivative a bare function),
  `HasVonMisesDerivAt` (affine, one-sided derivative along admissible
  directions $G - F$ inside a convex domain, the shape statistics uses) and
  `HasHadamardDerivAt` (compact derivative through convergent direction
  sequences, with the derivative a continuous linear map).  Fréchet
  differentiability is Mathlib's `HasFDerivAt`.
* `section Implications`: the chain Fréchet $\Rightarrow$ Hadamard
  $\Rightarrow$ Gâteaux $\Rightarrow$ von Mises.
* `section Counterexample`: the "moving parabola" functional on
  $\mathbb{R}^2$, Gâteaux differentiable at the origin with derivative $0$
  but not Hadamard differentiable there; both halves are compiled.
* `section DeltaMethod`: the analytic half of the delta method,
  `hadamard_delta_method_curve`, and the distributional packaging
  `functional_delta_method`, which takes a scalar CLT hypothesis and an
  almost-sure remainder hypothesis; the Slutsky step is proved from
  `slutsky_packaging.lean`, so the file contains no admitted step.
-/

open scoped BigOperators Real Classical Topology
open Filter Set
open StatisticalInterfaces

noncomputable section

namespace Case04


/-! ## A. Definitions -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-
[GAP] linearity and continuity of the directional derivative are an
assumption.
(id) H4.2 - linearity and continuity of the directional derivative.
(tier) high-confidence - the derivative of the delta method is a continuous
linear map by hypothesis, not a consequence of Gâteaux differentiability.
(a) missing: that the map direction $\mapsto$ derivative is linear and
continuous.
(b) omitted: "the functional is differentiable with influence function IF"
silently assumes that the derivative $\int \mathrm{IF}\, d(\cdot)$ is a
bounded linear functional.
(c) Lean resolution: `HasGateauxDerivAt` takes the candidate derivative as a
bare function `L : E → ℝ`, so linearity is visibly extra, whereas
`HasHadamardDerivAt` and `HasFDerivAt` take a bundled `E →L[ℝ] ℝ`, making
the added linearity and continuity explicit in the type.
-/

/-- **Gâteaux (two-sided directional) derivative.** $T$ has directional
derivative $L(h)$ in every direction $h$ at $x$.  The candidate derivative
`L : E → ℝ` is a bare function: Gâteaux differentiability does not by itself
force $L$ to be linear or continuous. -/

def HasGateauxDerivAt (T : E → ℝ) (L : E → ℝ) (x : E) : Prop :=
  ∀ h : E, Tendsto (fun t : ℝ => (T (x + t • h) - T x) / t) (𝓝[≠] (0 : ℝ)) (𝓝 (L h))

/-
[GAP] the domain is a convex set, not a vector space; the derivative is
affine.
(id) H4.1 - convex domain of distribution functions; affine, one-sided
derivative.
(tier) high-confidence - von Mises differentiability along the mixtures
$F + t(G - F)$, $t \downarrow 0$, is the actual object; the domain is a
convex set of distribution functions, not a linear space.
(a) missing: that the perturbations are admissible mixtures $F + t(G - F)$
with $t \in (0, 1]$, staying inside the convex set of distribution
functions.
(b) omitted: the textbook "$T(F + t(G - F))$" silently uses a one-sided,
affine notion.
(c) Lean resolution: `HasVonMisesDerivAt` uses the one-sided filter
`𝓝[>] 0` and admissible directions $G - F$ for $G$ in a convex set `C`.
-/

/-- **Von Mises (affine, one-sided) derivative along admissible directions.**
For $F$ in a convex set $C$, $T$ has von Mises derivative $L$ at $F$ if for
every $G \in C$ the one-sided limit along the mixture $F + t(G - F)$,
$t \downarrow 0$, equals $L(G - F)$. -/

def HasVonMisesDerivAt (T : E → ℝ) (L : E → ℝ) (F : E) (C : Set E) : Prop :=
  F ∈ C ∧ Convex ℝ C ∧
    ∀ G ∈ C, Tendsto (fun t : ℝ => (T (F + t • (G - F)) - T F) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (L (G - F)))

/-
[GAP] the ambient norm is a hypothesis.
(id) H4.3 - the choice of norm (sup-norm versus total variation) changes the
differentiability class.
(tier) implied - the source fixes a topology on distribution functions but
rarely flags that the differentiability class depends on it.
(a) missing: which norm on the space of distribution functions is used.
(b) omitted: informal treatments write $\|\cdot\|$ without specifying
sup-norm or total variation.
(c) Lean resolution: the ambient `[NormedSpace ℝ E]` fixes the norm
explicitly; Hadamard differentiability is stated relative to it.
[GAP] the Hadamard chain totalizes $T$ beyond the convex domain of H4.1.
(id) H4.8 - `HasHadamardDerivAt`, the implication chain and
`hadamard_delta_method_curve` are stated for `T : E → ℝ` on the whole
normed space `E`, not for a partial functional on the convex set `C` of
H4.1.
(tier) lean-artifact - an encoding decision, not a statistical assumption:
the sources define the delta method for statistical functionals that are
only defined on distribution functions.
(a) missing: an account of what happens off $C$: the statements require $T$
to be totalized, defined with the same derivative behavior at points
$x + t h$ that need not be distribution functions.
(b) omitted: informal treatments write $T(F + t(G - F))$ and never ask
whether the argument is a distribution function once $t$ may be negative or
larger than one.
(c) Lean resolution: the totalization is explicit in the types (and
`Tendsto ts atTop (𝓝[≠] 0)` admits sign-changing $t_n$, inadmissible on the
convex domain of H4.1: one more reason why the von Mises notion is
one-sided).  The analytic half is thus proved about an extension of the
functional, which this file does not construct.
-/

/-- **Hadamard (compact) derivative.** $T$ has Hadamard derivative $L$, a
continuous linear map, at $x$ if for every direction $h$ and all sequences
$h_n \to h$, $t_n \to 0$ with $t_n \ne 0$, the difference quotients converge
to $L(h)$.  This is the notion the delta method requires along the random
paths $F_n$. -/

def HasHadamardDerivAt (T : E → ℝ) (L : E →L[ℝ] ℝ) (x : E) : Prop :=
  ∀ (h : E) (hs : ℕ → E) (ts : ℕ → ℝ),
    Tendsto hs atTop (𝓝 h) → Tendsto ts atTop (𝓝[≠] (0 : ℝ)) →
    Tendsto (fun n => (T (x + ts n • hs n) - T x) / ts n) atTop (𝓝 (L h))

end Definitions


/-! ## B. The chain Fréchet ⟹ Hadamard ⟹ Gâteaux ⟹ von Mises -/

section Implications

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-
[TEXTBOOK] Fréchet $\Rightarrow$ Hadamard (compact) $\Rightarrow$ Gâteaux;
the converses fail: Fernholz (1983); Reeds (1976); van der Vaart (1998),
Ch. 20.
[MATHLIB-DEP] HasFDerivAt
-/

/-- **Fréchet ⟹ Hadamard.** A Fréchet differentiable functional is Hadamard
differentiable with the same derivative. -/

theorem HasFDerivAt.hasHadamardDerivAt
    (T : E → ℝ) (L : E →L[ℝ] ℝ) (x : E) (h : HasFDerivAt T L x) :
    HasHadamardDerivAt T L x := by
  intro h hs ts hhs hts;
  -- $r(v) = T(x + v) - T(x) - L(v)$ is the Fréchet remainder.
  set r : E → ℝ := fun v => T (x + v) - T x - L v
  have hr : r =o[𝓝 0] fun v => ‖v‖ := by
    have := ‹HasFDerivAt T L x›.isLittleO; simp_all +decide [ hasFDerivAt_iff_isLittleO_nhds_zero ] ;
    rw [ Asymptotics.isLittleO_iff ] at *; simp_all +decide [ Metric.eventually_nhds_iff ] ;
    exact h
  generalize_proofs at *; (
  -- The remainder along the path, $r(t_n h_n)/t_n$, tends to $0$.
  have hr_div : Filter.Tendsto (fun n => r (ts n • hs n) / ts n) Filter.atTop (nhds 0) := by
    have hr_div : Filter.Tendsto (fun n => r (ts n • hs n) / ‖ts n • hs n‖) Filter.atTop (nhds 0) := by
      have h_r : Filter.Tendsto (fun n => r (ts n • hs n) / ‖ts n • hs n‖) Filter.atTop (nhds 0) := by
        have h_seq : Filter.Tendsto (fun n => ts n • hs n) Filter.atTop (nhds 0) := by
          simpa using Filter.Tendsto.smul ( hts.mono_right inf_le_left ) hhs
        exact hr.comp_tendsto h_seq |> fun h => h.tendsto_div_nhds_zero
      generalize_proofs at *; (
      exact h_r)
    generalize_proofs at *; (
    have hr_div : Filter.Tendsto (fun n => r (ts n • hs n) / ‖ts n • hs n‖ * ‖hs n‖ * (ts n / |ts n|)) Filter.atTop (nhds 0) := by
      have hr_div : Filter.Tendsto (fun n => r (ts n • hs n) / ‖ts n • hs n‖ * ‖hs n‖) Filter.atTop (nhds 0) := by
        simpa using hr_div.mul ( hhs.norm )
      generalize_proofs at *; (
      rw [ tendsto_zero_iff_norm_tendsto_zero ] at *;
      simp_all +decide [ abs_div, abs_mul, abs_of_nonneg ];
      exact hr_div.congr' ( by filter_upwards [ hts.eventually ( self_mem_nhdsWithin ) ] with n hn; rw [ div_self ( ne_of_gt ( abs_pos.mpr hn ) ) ] ; ring ))
    generalize_proofs at *; (
    refine' hr_div.congr' _;
    filter_upwards [ hts.eventually ( self_mem_nhdsWithin ) ] with n hn ; by_cases h : ts n = 0 <;> simp +decide [ h, norm_smul, abs_mul, abs_div, div_mul_div_comm ] ; ring;
    by_cases h' : hs n = 0 <;> simp +decide [ h, h', sq, mul_assoc, mul_comm, mul_left_comm ];
    · simp +zetaDelta at *;
    · cases abs_cases ( ts n ) <;> simp +decide [ *, mul_assoc, mul_left_comm ]))
  generalize_proofs at *; (
  convert hr_div.add ( show Filter.Tendsto ( fun n => L ( ts n • hs n ) / ts n ) Filter.atTop ( nhds ( L h ) ) from ?_ ) using 2 <;> norm_num [ div_eq_inv_mul, mul_assoc, mul_left_comm, mul_comm ] ; ring!;
  · by_cases h : ts ‹_› = 0 <;> simp +decide [ h, mul_assoc, mul_left_comm, ContinuousLinearMap.map_smul ];
  · exact Filter.Tendsto.congr' ( by filter_upwards [ hts.eventually ( self_mem_nhdsWithin ) ] with n hn; aesop ) ( L.continuous.continuousAt.tendsto.comp hhs )))

/-- **Hadamard ⟹ Gâteaux.** A Hadamard differentiable functional is Gâteaux
differentiable with the same (now provably linear) derivative. -/

theorem HasHadamardDerivAt.hasGateauxDerivAt
    (T : E → ℝ) (L : E →L[ℝ] ℝ) (x : E) (h : HasHadamardDerivAt T L x) :
    HasGateauxDerivAt T (fun v => L v) x := by
  intro v;
  convert ( Filter.tendsto_iff_seq_tendsto.mpr _ ) using 1;
  · infer_instance;
  · exact fun t ht => h v ( fun _ => v ) t ( tendsto_const_nhds ) ht

/-
[GAP] Hadamard, not Gâteaux, is what the delta method needs.
(id) H4.4 - Hadamard (compact) differentiability along the random paths
$F_n$.
(tier) high-confidence - the validity of the delta method requires Hadamard
differentiability; Gâteaux is insufficient (witnessed in
`section Counterexample`).
(a) missing: that mere Gâteaux differentiability is not enough for the
expansion along random directions.
(b) omitted: "the functional is differentiable" conflates the two notions.
(c) Lean resolution: the counterexample `parabola_gateaux` /
`parabola_not_hadamard` shows that the implication Gâteaux $\Rightarrow$
Hadamard is false.
-/

/-- **Gâteaux ⟹ von Mises.** A two-sided Gâteaux differentiable functional
is von Mises differentiable on a convex domain $C$ containing $F$, since the
one-sided limit along mixtures is a restriction of the two-sided directional
limit. -/

theorem HasGateauxDerivAt.hasVonMisesDerivAt
    (T : E → ℝ) (L : E → ℝ) (F : E) (C : Set E)
    (hF : F ∈ C) (hC : Convex ℝ C)
    (h : HasGateauxDerivAt T L F) :
    HasVonMisesDerivAt T L F C := by
  refine ⟨hF, hC, ?_⟩
  intro G _
  exact (h (G - F)).mono_left
    (nhdsWithin_mono _ (by intro t ht; exact ne_of_gt ht))

end Implications


/-! ## C. Gâteaux but not Hadamard: the moving parabola -/

section Counterexample

/-- The "moving parabola" functional on $\mathbb{R}^2$: $T(a, b) = 1$ on the
punctured parabola $\{b = a^2,\ a \ne 0\}$, else $0$. -/

def parabolaFn (p : ℝ × ℝ) : ℝ := if p.1 ≠ 0 ∧ p.2 = p.1 ^ 2 then 1 else 0

/-- The functional vanishes at the origin. -/

@[simp] theorem parabolaFn_zero : parabolaFn (0, 0) = 0 := by
  simp [parabolaFn]

/-
[TEXTBOOK] The standard finite-dimensional witness that Gâteaux
$\subsetneq$ Hadamard.  Strictness of the inclusion is classical (Fernholz
1983; Reeds 1976); the moving-parabola construction itself is folklore and
no page-level anchor is claimed for it: the compiled theorems are the
certificate.
-/

/-- **Gâteaux half.** `parabolaFn` is Gâteaux differentiable at the origin
with derivative $0$: every fixed line meets the parabola at most once, so
the difference quotients vanish eventually. -/

theorem parabola_gateaux :
    HasGateauxDerivAt parabolaFn (fun _ => 0) (0 : ℝ × ℝ) := by
  intro h
  by_cases ha : h.1 = 0;
  · simp_all +decide [ parabolaFn ];
  · -- For $a \ne 0$ the point $(ta, tb)$ lies on the parabola only when
    -- $t = b/a^2$, a single value; on $\mathcal{N}[\ne] 0$ eventually
    -- $t \ne b/a^2$, because $|t| < |b/a^2|$.
    have h_eventually : ∀ᶠ t in 𝓝[≠] 0, t ≠ h.2 / h.1 ^ 2 := by
      by_cases hb : h.2 / h.1 ^ 2 = 0 <;> simp_all +decide [ eventually_nhdsWithin_iff ];
      exact Metric.eventually_nhds_iff.mpr ⟨ |h.2 / h.1 ^ 2|, abs_pos.mpr ( div_ne_zero hb ( pow_ne_zero 2 ha ) ), fun x hx hx' => by cases abs_cases ( h.2 / h.1 ^ 2 ) <;> cases lt_or_gt_of_ne hx' <;> linarith [ abs_lt.mp hx ] ⟩;
    refine' tendsto_const_nhds.congr' _;
    filter_upwards [ h_eventually ] with t ht;
    unfold parabolaFn; simp +decide [ ha ];
    grind

/-
[GAP] Gâteaux differentiability does not imply Hadamard differentiability.
(id) H4.7 - the strict gap between Gâteaux and Hadamard (the compiled
witness for the requirement recorded as H4.4).
(tier) high-confidence - this strictness is the core of the case.
(a) missing: any warning that "differentiable" must mean Hadamard here.
(b) omitted: the delta method is applied after checking only directional
(Gâteaux) derivatives.
(c) Lean resolution: `parabola_not_hadamard` proves that no Hadamard
derivative exists, while `parabola_gateaux` gives the Gâteaux derivative.
-/

/-- **Hadamard half.** `parabolaFn` is not Hadamard differentiable at the
origin: along $h_n = (1, t_n)$ with $t_n = 1/(n+1)$ the perturbation
$t_n h_n = (t_n, t_n^2)$ sits exactly on the parabola, so the difference
quotient is $1/t_n = n + 1 \to \infty$, which cannot converge to any real
$L(h)$. -/

theorem parabola_not_hadamard :
    ¬ ∃ L : (ℝ × ℝ) →L[ℝ] ℝ, HasHadamardDerivAt parabolaFn L (0 : ℝ × ℝ) := by
  rintro ⟨ L, hL ⟩;
  convert absurd ( hL ( 1, 0 ) ( fun n => ( 1, ( ( n : ℝ ) + 1 ) ⁻¹ ) ) ( fun n => ( ( n : ℝ ) + 1 ) ⁻¹ ) ?_ ?_ ) ?_ <;> norm_num;
  · exact tendsto_const_nhds.prodMk_nhds ( tendsto_inv_atTop_zero.comp ( Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop ) );
  · rw [ tendsto_nhdsWithin_iff ];
    exact ⟨ tendsto_inv_atTop_zero.comp <| Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop, Filter.Eventually.of_forall fun n => by norm_num; linarith ⟩;
  · unfold parabolaFn; norm_num [ add_eq_zero, ne_of_gt ( Nat.cast_add_one_pos _ ) ] ;
    exact fun h => not_tendsto_atTop_of_tendsto_nhds h ( Filter.tendsto_atTop_atTop.mpr fun x => ⟨ ⌈x⌉₊, fun n hn => by rw [ if_pos ( by rw [ ← mul_inv ] ; ring ) ] ; linarith [ Nat.ceil_le.mp hn ] ⟩ )

end Counterexample


/-! ## D. The delta method: analytic half and distributional packaging -/

section DeltaMethod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-
[TEXTBOOK] The von Mises expansion $T(F_n) - T(F) = \int \mathrm{IF}\,
d(F_n - F) + R_n$, with $R_n = o_P(n^{-1/2})$ under Hadamard
differentiability and Donsker's theorem: van der Vaart (1998), Ch. 20
(Thm 20.8); Fernholz (1983).
[GAP] the remainder control couples the analytic expansion to a Donsker
input.
(id) H4.5 - remainder control needs tightness or weak convergence of
$\sqrt{n}(F_n - F)$.
(tier) high-confidence - the remainder step of the delta method is exactly
this coupling of the analytic expansion with the probabilistic Donsker
input.
(a) missing: that $\sqrt{n}(F_n - F)$ converges (Donsker), which is what
forces the remainder to vanish in probability, through the almost-sure
representation argument of van der Vaart (1998), Ch. 20.
(b) omitted: "$R_n$ is negligible" is asserted without the Donsker coupling.
(c) Lean resolution: `hadamard_delta_method_curve` proves the analytic half
along deterministic curves with $t_n^{-1}(F_n - F) \to G$.  Weak convergence
does not supply such path control, and the representation argument that
bridges the two is not formalized: `functional_delta_method` takes the
almost-sure remainder control as an explicit hypothesis, so the coupling is
explicit rather than silent.
-/

/-- **Delta-method limit along a convergent rescaled curve.** If $T$ is
Hadamard differentiable at $F$ and the rescaled increments
$t_n^{-1}(F_n - F)$ converge to $G$, then the rescaled functional
increments converge: $t_n^{-1}(T(F_n) - T(F)) \to L(G)$.  With
$t_n = n^{-1/2}$ this reads $\sqrt{n}(T(F_n) - T(F)) \to L(G)$: the
von Mises remainder vanishes after scaling. -/

theorem hadamard_delta_method_curve
    (T : E → ℝ) (L : E →L[ℝ] ℝ) (F : E) (hT : HasHadamardDerivAt T L F)
    (Fn : ℕ → E) (G : E) (ts : ℕ → ℝ)
    (hts : Tendsto ts atTop (𝓝[≠] (0 : ℝ)))
    (hcurve : Tendsto (fun n => (ts n)⁻¹ • (Fn n - F)) atTop (𝓝 G)) :
    Tendsto (fun n => (ts n)⁻¹ * (T (Fn n) - T F)) atTop (𝓝 (L G)) := by
  have := hT G ( fun n => ( ts n ) ⁻¹ • ( Fn n - F ) ) ts;
  simp_all +decide [ div_eq_inv_mul, smul_smul ];
  refine' this.congr' ( by filter_upwards [ hts.eventually ( self_mem_nhdsWithin ) ] with n hn using by rw [ mul_inv_cancel₀ hn, one_smul, add_sub_cancel ] )

/-
[GAP] square-integrability of the influence function.
(id) H4.6 - square-integrability of the influence function under $F$, for
the limit variance.
(tier) implied - "asymptotic variance $\int \mathrm{IF}^2\, dF$" presupposes
that the integral is finite.
(a) missing: $\int \mathrm{IF}^2\, dF < \infty$, that is, the limit law
$\nu$ has finite variance.
(b) omitted: the limiting normal $N(0, \int \mathrm{IF}^2\, dF)$ is written
without checking it.
(c) Lean resolution: the limit law `ν` is carried abstractly as a
hypothesis; its finiteness and centeredness are where H4.6 would be
discharged.
[MATHLIB-DEP] StatisticalInterfaces.tendstoInDistrib_of_ae_tendsto_sub
(`slutsky_packaging.lean`), itself proved from the portmanteau and
bounded-Lipschitz reduction of the pinned Mathlib snapshot.
-/

/-- **Distributional packaging of the delta method (Slutsky form).** This is
the distributional glue, not the delta method itself: it does not consume
Hadamard differentiability.  Given the measurability of the random elements
$F_n$ and of the plug-in values $\omega \mapsto T(F_n(\omega))$ (the latter
is not implied by the former, since $T$ is a bare function), the almost-sure
remainder control `hRem` (an explicit hypothesis, H4.5, standing in for the
representation argument of van der Vaart 1998, Ch. 20; along deterministic
curves it is what `hadamard_delta_method_curve` proves), and the CLT
hypothesis `hDonsker` for the scalar linearized statistic
$t_n^{-1} L(F_n - F)$, the rescaled plug-in statistic
$t_n^{-1}(T(F_n) - T(F))$ converges in distribution to the same $\nu$.  The
Slutsky step is `StatisticalInterfaces.tendstoInDistrib_of_ae_tendsto_sub`.
The hypothesis `_hFm` is not used by the proof (the conclusion involves only
$\omega \mapsto T(F_n(\omega))$, whose measurability is `hTFm`); it is kept
so that the statement lists the measurability of every random object. -/

theorem functional_delta_method
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (T : E → ℝ) (L : E →L[ℝ] ℝ) (F : E)
    (Fn : ℕ → Ω → E) (ts : ℕ → ℝ) (ν : MeasureTheory.Measure ℝ)
    (_hFm : ∀ n, MeasureTheory.AEStronglyMeasurable (Fn n) P)
    (hTFm : ∀ n, MeasureTheory.AEStronglyMeasurable (fun ω => T (Fn n ω)) P)
    (hRem : ∀ᵐ ω ∂P, Tendsto
      (fun n => (ts n)⁻¹ * (T (Fn n ω) - T F) - (ts n)⁻¹ * L (Fn n ω - F))
      atTop (𝓝 0))
    (hDonsker : TendstoInDistrib P (fun n ω => (ts n)⁻¹ * L (Fn n ω - F)) ν) :
    TendstoInDistrib P (fun n ω => (ts n)⁻¹ * (T (Fn n ω) - T F)) ν :=
  StatisticalInterfaces.tendstoInDistrib_of_ae_tendsto_sub
    (fun n => ((hTFm n).sub MeasureTheory.aestronglyMeasurable_const).const_mul _) hRem hDonsker

end DeltaMethod

end Case04
