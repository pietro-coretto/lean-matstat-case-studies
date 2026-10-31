import Mathlib

/-!
# Case study 5. The LASSO oracle inequality

The oracle inequality for the LASSO estimator in high-dimensional sparse
linear regression.  The model is $Y = X\beta_0 + \varepsilon$ with
$X \in \mathbb{R}^{n \times p}$ ($p$ possibly much larger than $n$),
$\beta_0$ sparse with support $S_0$ of size $s$, and mean-zero noise
$\varepsilon$.  The LASSO estimator minimizes
$$ J(\beta) = \frac{1}{2n}\, \|Y - X\beta\|_2^2 + \lambda \|\beta\|_1. $$

The point of this case is the separation of the deterministic algebraic
argument from its probabilistic verification, which textbook presentations
routinely fuse.  In Lean the two are forced apart by the type system.

* The deterministic core (Parts A-C) takes the deviation condition (DEV) and
  the restricted-eigenvalue condition (RE) as hypotheses on fixed matrices
  and vectors, and concludes a deterministic bound on
  $\|\hat\beta - \beta_0\|_2$.
* The probabilistic coupling (Parts D-E) takes the two concentration tail
  bounds, $P(\text{DEV fails}) \le c_1 p^{-1}$ and
  $P(\text{RE fails}) \le c_2 e^{-c_3 n}$, as explicit named hypotheses
  with shared constants, and bounds the probability of the joint good event
  by a union bound, not a product: another routinely fused step.

The sub-Gaussian concentration statements that would verify (DEV) and (RE)
for a random design are not formalized: as with the CLT and Donsker inputs
of Cases 3 and 4, the two tail bounds enter Part E as hypotheses, with the
same constants $c_1, c_2, c_3$ in hypothesis and conclusion (which keeps the
statement from being vacuously satisfiable by inflating constants).  Every
declaration in this file is proved.
-/

open scoped BigOperators Real Classical
open Matrix

noncomputable section

namespace Case05

/-! ## Norm helpers

Elementary `Finset`-sum definitions of the $\ell^1$, squared $\ell^2$ and
$\ell^2$ norms are used rather than the bundled `PiLp` instances: the LASSO
argument is a sequence of scalar algebraic inequalities, and explicit sums
keep every constant visible.
-/

/-- The $\ell^1$ norm $\|v\|_1 = \sum_j |v_j|$. -/

def l1 {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ j, |v j|

/-- The squared $\ell^2$ norm $\|v\|_2^2 = \sum_j v_j^2$. -/

/-- The $\ell^2$ norm $\|v\|_2 = \bigl(\sum_j v_j^2\bigr)^{1/2}$. -/

def l2sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ j, (v j) ^ 2

def l2 {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := Real.sqrt (l2sq v)

/-- The restriction of $v$ to a coordinate set $S$ (zero outside $S$). -/

def restr {ι : Type*} [Fintype ι] (S : Finset ι) (v : ι → ℝ) : ι → ℝ :=
  fun j => if j ∈ S then v j else 0

/-- $\|v\|_1 \ge 0$. -/

lemma l1_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ l1 v := by
  apply Finset.sum_nonneg; intro j _; exact abs_nonneg (v j)

/-- $\|v\|_2^2 \ge 0$. -/

lemma l2sq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ l2sq v := by
  apply Finset.sum_nonneg; intro j _; exact pow_two_nonneg (v j)

/-- $\|v\|_2 \ge 0$. -/

lemma l2_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ l2 v := by
  apply Real.sqrt_nonneg

/-- The square of the $\ell^2$ norm is the squared $\ell^2$ norm:
`(l2 v) ^ 2 = l2sq v`. -/

lemma l2_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : (l2 v) ^ 2 = l2sq v := by
  exact Real.sq_sqrt ( l2sq_nonneg v )

/-- Splitting the $\ell^1$ norm over a coordinate set and its complement:
$\|v\|_1 = \|v_S\|_1 + \|v_{S^c}\|_1$. -/

lemma l1_split {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (v : ι → ℝ) :
    l1 v = l1 (restr S v) + l1 (restr Sᶜ v) := by
  unfold l1 restr; simp +decide [ Finset.sum_ite ] ; ring;
  rw [ ← Finset.sum_add_distrib ] ; congr ; ext x ; aesop;

/-
[MATHLIB-DEP] Finset.sum_mul_sq_le_sq_mul_sq
-/

/-- Cauchy-Schwarz on the support $S$: $\|v_S\|_1 \le \sqrt{|S|}\, \|v\|_2$. -/

lemma l1_restr_le {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (v : ι → ℝ) :
    l1 (restr S v) ≤ Real.sqrt (S.card) * l2 v := by
  -- Cauchy-Schwarz on the sum over $S$.
  have h_cauchy_schwarz : (∑ j ∈ S, |v j|)^2 ≤ S.card * ∑ j ∈ S, (v j)^2 := by
    have := Finset.sum_le_sum fun i ( hi : i ∈ S ) ↦ pow_two_nonneg ( |v i| - ( ∑ j ∈ S, |v j| ) / S.card );
    by_cases hS : S = ∅ <;> simp_all +decide [ sub_sq, Finset.sum_add_distrib, Finset.mul_sum _ _ _, Finset.sum_mul _ _ _ ];
    simp_all +decide [ ← Finset.mul_sum _ _ _, ← Finset.sum_mul ];
    nlinarith [ mul_div_cancel₀ ( ∑ i ∈ S, |v i| ) ( Nat.cast_ne_zero.mpr ( Finset.card_ne_zero_of_mem ( Classical.choose_spec ( Finset.nonempty_of_ne_empty hS ) ) ) ) ];
  -- Rewrite `l1` and `l2` as explicit sums.
  have h_rewrite : l1 (restr S v) = ∑ j ∈ S, |v j| ∧ l2 v = Real.sqrt (∑ j, (v j)^2) := by
    unfold l1 l2 restr;
    exact ⟨ by rw [ ← Finset.sum_subset ( Finset.subset_univ S ) ] <;> aesop, rfl ⟩;
  rw [ h_rewrite.1, h_rewrite.2 ];
  simpa only [ ← Real.sqrt_mul ( Nat.cast_nonneg _ ) ] using Real.le_sqrt_of_sq_le ( h_cauchy_schwarz.trans ( mul_le_mul_of_nonneg_left ( Finset.sum_le_sum_of_subset_of_nonneg ( Finset.subset_univ _ ) fun _ _ _ => sq_nonneg _ ) ( Nat.cast_nonneg _ ) ) )


/-! ## Setup: the model, the objective and the structural conditions -/

section Setup

variable {n p : ℕ}

/-- The LASSO objective
$J(\beta) = \frac{1}{2n} \|Y - X\beta\|_2^2 + \lambda \|\beta\|_1$. -/

def lassoObj (X : Matrix (Fin n) (Fin p) ℝ) (Y : Fin n → ℝ) (lam : ℝ)
    (β : Fin p → ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) * l2sq (Y - X *ᵥ β) + lam * l1 β

/-
[TEXTBOOK] Bühlmann and van de Geer, *Statistics for High-Dimensional Data*
(2011), §6.2.  The estimator is $\hat\beta = \arg\min J$.  Existence and
uniqueness of the argmin are not assumed: $\hat\beta$ is any vector
attaining the minimum, captured by the predicate `IsMinimizer`.
[GAP] measurability and existence of the argmin.
(id) H5.1 - existence and measurability of the argmin.
(tier) implied - the $\arg\min$ notation presupposes both; neither is
stated.
(a) missing: textbooks write $\hat\beta = \arg\min \dots$ and silently treat
$\hat\beta$ as a well-defined measurable function of the data.
(b) omitted: Bühlmann and van de Geer, Ch. 6, never state measurable
selection.
(c) Lean resolution: the deterministic results need only the minimality
inequality $J(\hat\beta) \le J(\beta)$ for all $\beta$, which is taken as
the hypothesis, so no existence or measurability claim enters the
deterministic part.
-/

/-- $\hat\beta$ is a minimizer of the LASSO objective:
$J(\hat\beta) \le J(\beta)$ for every $\beta$. -/

def IsMinimizer (X : Matrix (Fin n) (Fin p) ℝ) (Y : Fin n → ℝ) (lam : ℝ)
    (βhat : Fin p → ℝ) : Prop :=
  ∀ β, lassoObj X Y lam βhat ≤ lassoObj X Y lam β

/-
[GAP] the unknown support enters the deterministic statement.
(id) H5.2 - the unknown support $S_0$ is a parameter of the conditions.
(tier) implied - the sources use $S_0$ freely inside proofs and conditions.
(a) missing: the cone $\mathcal{C}(S_0)$ and the RE constant depend on the
unknown support $S_0$; textbooks use $S_0$ freely inside the proof.
(b) omitted: oracle statements in the style of Bühlmann and van de Geer,
Ch. 6, are given under a population condition, hiding the conditioning on
$S_0$.
(c) Lean resolution: $S_0$ is an explicit `Finset (Fin p)` with the sparsity
witness $\beta_{0,j} = 0$ for $j \notin S_0$.
-/

/-- Sparsity: $\beta_0$ is supported on $S_0$. -/

def SupportedOn (β₀ : Fin p → ℝ) (S₀ : Finset (Fin p)) : Prop :=
  ∀ j ∉ S₀, β₀ j = 0

/-
[TEXTBOOK] The deviation condition $\|X^\top \varepsilon / n\|_\infty \le
\lambda/2$, stated coordinatewise (equivalent to the sup-norm bound), which
is exactly the form used by Hölder's inequality.
-/

/-- The deviation condition (DEV): $\|X^\top \varepsilon / n\|_\infty \le
\lambda/2$. -/

def DevCond (X : Matrix (Fin n) (Fin p) ℝ) (ε : Fin n → ℝ) (lam : ℝ) : Prop :=
  ∀ j, |(Xᵀ *ᵥ ε) j / (n : ℝ)| ≤ lam / 2

/-- The cone $\mathcal{C}(S_0) = \{\Delta : \|\Delta_{S_0^c}\|_1 \le
3\|\Delta_{S_0}\|_1\}$. -/

def InCone (S₀ : Finset (Fin p)) (Δ : Fin p → ℝ) : Prop :=
  l1 (restr S₀ᶜ Δ) ≤ 3 * l1 (restr S₀ Δ)

/-
[GAP] the RE constant is squared.
(id) H5.3 - the normalization of the restricted-eigenvalue constant.
(tier) high-confidence - each source states its own convention explicitly;
the conventions differ across sources.
(a) missing: the normalization of the restricted-eigenvalue constant.
(b) omitted: the normalization varies across the literature (a squared
constant in Bickel, Ritov and Tsybakov 2009, a compatibility constant
$\phi_0^2$ in Bühlmann and van de Geer 2011, an un-squared eigenvalue
$\kappa$ in Wainwright 2019, Ch. 7); citing a headline bound without its
normalization silently changes the final constant.
(c) Lean resolution: the convention $\frac{1}{n}\|X\Delta\|_2^2 \ge
\kappa^2 \|\Delta\|_2^2$ on the cone is fixed and tracked through to the
conclusion (see `deterministic_oracle`).
-/

/-- The restricted-eigenvalue condition (RE) on the cone $\mathcal{C}(S_0)$:
$\frac{1}{n}\|X\Delta\|_2^2 \ge \kappa^2 \|\Delta\|_2^2$ for every
$\Delta \in \mathcal{C}(S_0)$. -/

def REcond (X : Matrix (Fin n) (Fin p) ℝ) (S₀ : Finset (Fin p)) (κ : ℝ) : Prop :=
  ∀ Δ, InCone S₀ Δ → (1 / (n : ℝ)) * l2sq (X *ᵥ Δ) ≥ κ ^ 2 * l2sq Δ

end Setup


/-! ## Part A. The basic inequality -/

section BasicInequality

variable {n p : ℕ}

/-
[TEXTBOOK] Bühlmann and van de Geer (2011), "Basic Inequality", eq. (6.3).
[GAP] purely algebraic; no probability.
(id) H5.4 - the basic inequality is deterministic.
(tier) implied - the deterministic character is visible in the sources'
proofs but not separated in their statements.
(a) missing: textbooks fold this into a chain that also uses probabilistic
facts, obscuring that it is deterministic.
(b) omitted: the derivation from minimality is compressed to one line.
(c) Lean resolution: this lemma uses only the minimality inequality and
algebra.
-/

/-- **Basic inequality.** With $\Delta = \hat\beta - \beta_0$ and
$Y = X\beta_0 + \varepsilon$,
$$ \frac{1}{2n} \|X\Delta\|_2^2 \le \lambda\bigl(\|\beta_0\|_1 -
   \|\hat\beta\|_1\bigr) + \frac{1}{n} \langle X^\top \varepsilon,
   \Delta \rangle. $$ -/

lemma basic_inequality (X : Matrix (Fin n) (Fin p) ℝ) (Y ε : Fin n → ℝ)
    (β₀ βhat : Fin p → ℝ) (lam : ℝ)
    (hmin : IsMinimizer X Y lam βhat)
    (hY : Y = X *ᵥ β₀ + ε) :
    (1 / (2 * (n : ℝ))) * l2sq (X *ᵥ (βhat - β₀))
      ≤ lam * (l1 β₀ - l1 βhat)
        + (1 / (n : ℝ)) * ((Xᵀ *ᵥ ε) ⬝ᵥ (βhat - β₀)) := by
  have := hmin β₀; simp_all +decide [ lassoObj ];
  -- Expand the squared norm of the residual.
  have h_expand : l2sq (X *ᵥ β₀ + ε - X *ᵥ βhat) = l2sq ε - 2 * (ε ⬝ᵥ (X *ᵥ (βhat - β₀))) + l2sq (X *ᵥ (βhat - β₀)) := by
    unfold l2sq; simp +decide [ Matrix.mulVec_sub, dotProduct_sub ] ; ring;
    simp +decide [ Finset.sum_add_distrib, Finset.mul_sum _ _ _, Finset.sum_mul _ _ _, dotProduct, mul_assoc, mul_comm, mul_left_comm ] ; ring;
  have h_dot : ε ⬝ᵥ (X *ᵥ (βhat - β₀)) = (Xᵀ *ᵥ ε) ⬝ᵥ (βhat - β₀) := by
    simp +decide [ Matrix.mulVec, dotProduct ];
    simpa only [ mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum _ _ _, Finset.sum_mul ] using Finset.sum_comm;
  simp_all +decide [ Matrix.mulVec_sub, dotProduct_comm ];
  grind

end BasicInequality


/-! ## Hölder bound on the noise term -/

section HolderBound

variable {n p : ℕ}

/-
[MATHLIB-DEP] Finset.abs_sum_le_sum_abs
-/

/-- Hölder bound on the noise term under (DEV):
$\frac{1}{n} \langle X^\top \varepsilon, \Delta \rangle \le
\frac{\lambda}{2} \|\Delta\|_1$. -/

lemma holder_noise (X : Matrix (Fin n) (Fin p) ℝ) (ε : Fin n → ℝ)
    (Δ : Fin p → ℝ) (lam : ℝ)
    (hdev : DevCond X ε lam) :
    (1 / (n : ℝ)) * ((Xᵀ *ᵥ ε) ⬝ᵥ Δ) ≤ (lam / 2) * l1 Δ := by
  by_cases hn : n = 0 <;> simp_all +decide [ div_eq_inv_mul, mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum _ _ _, dotProduct ];
  · subst hn; specialize hdev; simp_all +decide [ DevCond ] ;
    rcases p with ( _ | p ) <;> simp_all +decide [ Finset.sum_range_succ', l1 ];
    exact mul_nonneg ( by linarith ) ( mul_nonneg ( Finset.sum_nonneg fun _ _ => abs_nonneg _ ) ( by norm_num ) );
  · refine' le_trans ( Finset.sum_le_sum fun i _ => _ ) _;
    exact fun i => |Δ i| * ( lam / 2 );
    · have := hdev i;
      cases abs_cases ( Δ i ) <;> cases abs_cases ( ( Xᵀ *ᵥ ε ) i / n ) <;> ring_nf at * <;> nlinarith;
    · norm_num [ ← Finset.sum_mul _ _ _, l1 ] ; ring_nf ; norm_num

end HolderBound


/-! ## Part B. The cone constraint -/

section ConeConstraint

variable {n p : ℕ}

/-
[TEXTBOOK] Bühlmann and van de Geer (2011), Lemma 6.3 (the error is in the
cone).
[GAP] the factor $3$ is manufactured by $\lambda/2$.
(id) H5.5 - the origin of the cone constant $3$.
(tier) high-confidence - the constant appears in the sources' cone lemmas;
its derivation from the deviation split is visible in their proofs.
(a) missing: the precise origin of the cone constant $3$.
(b) omitted: textbooks state $\Delta \in \mathcal{C}(S_0)$ without deriving
the constant.
(c) Lean resolution: the $3$ arises as $(3/2)/(1/2)$, from the $\lambda/2$
in (DEV); a different deviation split would give a different constant.
[GAP] strict positivity $\lambda > 0$ is required, not just $\lambda \ge 0$.
(id) H5.6 - strict positivity of the tuning parameter.
(tier) implied - the sources' calibration $\lambda = A\sigma\sqrt{(\log p)/n}$
is positive, but positivity is never flagged as a condition the proof uses.
(a) missing: textbooks write $\lambda \ge 0$ or leave the sign of $\lambda$
implicit.
(b) omitted: Bühlmann and van de Geer §6.2 use a positive $\lambda$ without
flagging that $\lambda = 0$ makes the cone constraint false.
(c) Lean resolution: with $\lambda = 0$ every $\beta$ minimizes the
objective, so $\Delta$ may leave the cone; the hypothesis `0 < lam` is
forced.
-/

/-- **Cone constraint.** Under (DEV), $\Delta = \hat\beta - \beta_0 \in
\mathcal{C}(S_0)$, that is, $\|\Delta_{S_0^c}\|_1 \le 3\|\Delta_{S_0}\|_1$. -/

lemma cone_constraint (X : Matrix (Fin n) (Fin p) ℝ) (Y ε : Fin n → ℝ)
    (β₀ βhat : Fin p → ℝ) (lam : ℝ) (S₀ : Finset (Fin p))
    (hn : 0 < (n : ℝ))
    (hmin : IsMinimizer X Y lam βhat)
    (hY : Y = X *ᵥ β₀ + ε)
    (hsupp : SupportedOn β₀ S₀)
    (hdev : DevCond X ε lam)
    (hlam : 0 < lam) :
    InCone S₀ (βhat - β₀) := by
  -- From the basic inequality and the deviation condition.
  have h_ineq : 0 ≤ (lam / 2) * l1 (βhat - β₀) + lam * (l1 β₀ - l1 βhat) := by
    have := basic_inequality X Y ε β₀ βhat lam hmin hY;
    have := holder_noise X ε ( βhat - β₀ ) lam hdev; ring_nf at *; nlinarith [ ( by positivity : 0 ≤ ( n : ℝ ) ⁻¹ ), ( by positivity : 0 ≤ ( n : ℝ ) ⁻¹ * lam ), ( show 0 ≤ l2sq ( X *ᵥ ( βhat - β₀ ) ) from Finset.sum_nonneg fun _ _ => sq_nonneg _ ) ] ;
  have h_triangle : l1 (restr S₀ βhat) ≥ l1 (restr S₀ β₀) - l1 (restr S₀ (βhat - β₀)) := by
    unfold l1;
    rw [ ← Finset.sum_sub_distrib ] ; exact Finset.sum_le_sum fun i _ => by unfold restr; split_ifs <;> norm_num ; cases abs_cases ( βhat i ) <;> cases abs_cases ( β₀ i ) <;> cases abs_cases ( βhat i - β₀ i ) <;> linarith;
  have h_split : l1 (βhat - β₀) = l1 (restr S₀ (βhat - β₀)) + l1 (restr S₀ᶜ (βhat - β₀)) := by
    convert l1_split S₀ ( βhat - β₀ ) using 1
  have h_split_beta : l1 β₀ = l1 (restr S₀ β₀) := by
    exact Finset.sum_congr rfl fun i hi => by unfold restr; aesop;
  have h_split_beta_hat : l1 βhat = l1 (restr S₀ βhat) + l1 (restr S₀ᶜ βhat) := by
    convert l1_split S₀ βhat using 1
  have h_split_beta_hat_compl : l1 (restr S₀ᶜ βhat) = l1 (restr S₀ᶜ (βhat - β₀)) := by
    unfold restr; simp +decide [ hsupp ] ;
    exact Finset.sum_congr rfl fun x hx => by specialize hsupp x; aesop;
  unfold InCone at *; nlinarith;

end ConeConstraint


/-! ## Part C. The deterministic oracle inequality -/

section DeterministicOracle

variable {n p : ℕ}

/-- Support-splitting bound (deterministic; uses only the sparsity of
$\beta_0$): with $\Delta = \hat\beta - \beta_0$,
$\|\beta_0\|_1 - \|\hat\beta\|_1 \le \|\Delta_{S_0}\|_1 -
\|\Delta_{S_0^c}\|_1$. -/

lemma l1_support_bound [DecidableEq (Fin p)]
    (β₀ βhat : Fin p → ℝ) (S₀ : Finset (Fin p))
    (hsupp : SupportedOn β₀ S₀) :
    l1 β₀ - l1 βhat
      ≤ l1 (restr S₀ (βhat - β₀)) - l1 (restr S₀ᶜ (βhat - β₀)) := by
  unfold l1; simp +decide [ *, Finset.sum_ite ] ;
  rw [ ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib ];
  refine' Finset.sum_le_sum fun i _ => _ ; by_cases hi : i ∈ S₀ <;> simp_all +decide [ restr ] ;
  · grind;
  · rw [ hsupp i hi ] ; norm_num

/-
[TEXTBOOK] The $\ell^2$ / RE oracle bound: Bickel, Ritov and Tsybakov
(2009); Wainwright (2019), Ch. 7, Thm 7.13 (the $\kappa$-normalized headline
$3\lambda\sqrt{s}/\kappa$).  Bühlmann and van de Geer (2011), Thm 6.1, is
the companion prediction / $\ell^1$ oracle inequality under the
compatibility condition, with constant $4\lambda^2 s/\phi_0^2$.
[GAP] the final constant depends on the RE normalization.
(id) H5.7 - the headline constant is tied to the RE normalization.
(tier) high-confidence - each source's constant is stated under its own
normalization; carrying a headline across normalizations changes it.
(a) missing: consistency between the RE normalization and the headline
constant.
(b) omitted: headlines of the form $3\lambda\sqrt{s}/\kappa$ (Wainwright
2019, Thm 7.13) are stated under the un-squared normalization; quoting them
while normalizing RE with $\kappa^2$ (as here, and as in Bickel, Ritov and
Tsybakov) changes the constant by one power of $\kappa$.
(c) Lean resolution: under the fixed convention the honest bound is
$\|\Delta\|_2 \le 3\lambda\sqrt{s}/\kappa^2$; every constant is tracked
and the convention-dependence is exposed.
-/

/-- **Deterministic oracle inequality.** Under (DEV) and (RE), with the
convention $\frac{1}{n}\|X\Delta\|_2^2 \ge \kappa^2\|\Delta\|_2^2$,
$$ \|\hat\beta - \beta_0\|_2 \le \frac{3\lambda\sqrt{s}}{\kappa^2},
   \qquad s = |S_0|. $$ -/

theorem deterministic_oracle (X : Matrix (Fin n) (Fin p) ℝ) (Y ε : Fin n → ℝ)
    (β₀ βhat : Fin p → ℝ) (lam κ : ℝ) (S₀ : Finset (Fin p))
    (hn : 0 < (n : ℝ))
    (hκ : 0 < κ)
    (hlam : 0 < lam)
    (hmin : IsMinimizer X Y lam βhat)
    (hY : Y = X *ᵥ β₀ + ε)
    (hsupp : SupportedOn β₀ S₀)
    (hdev : DevCond X ε lam)
    (hre : REcond X S₀ κ) :
    l2 (βhat - β₀) ≤ 3 * lam * Real.sqrt (S₀.card) / κ ^ 2 := by
  -- Step 1, upper bound on the empirical quadratic form: from
  -- `basic_inequality`, `l1_support_bound` and `holder_noise`.
  have h1 : (1 / (2 * n)) * l2sq (X *ᵥ (βhat - β₀)) ≤ (3 * lam / 2) * l1 (restr S₀ (βhat - β₀)) := by
    have := basic_inequality X Y ε β₀ βhat lam hmin hY;
    have := l1_support_bound β₀ βhat S₀ hsupp;
    have := holder_noise X ε ( βhat - β₀ ) lam hdev;
    rw [ show l1 ( βhat - β₀ ) = l1 ( restr S₀ ( βhat - β₀ ) ) + l1 ( restr S₀ᶜ ( βhat - β₀ ) ) by exact l1_split S₀ ( βhat - β₀ ) ] at * ; nlinarith [ show 0 ≤ l1 ( restr S₀ ( βhat - β₀ ) ) from Finset.sum_nonneg fun _ _ => abs_nonneg _, show 0 ≤ l1 ( restr S₀ᶜ ( βhat - β₀ ) ) from Finset.sum_nonneg fun _ _ => abs_nonneg _ ];
  -- Step 2, lower bound through (RE): `cone_constraint` puts $\Delta$ in the
  -- cone, where `REcond` applies.
  have h2 : κ^2 * l2sq (βhat - β₀) ≤ 3 * lam * l1 (restr S₀ (βhat - β₀)) := by
    have := hre ( βhat - β₀ ) ( cone_constraint X Y ε β₀ βhat lam S₀ hn hmin hY hsupp hdev hlam );
    ring_nf at *; nlinarith;
  -- Step 3, Cauchy-Schwarz on the support: `l1_restr_le`.
  have h3 : l1 (restr S₀ (βhat - β₀)) ≤ Real.sqrt (S₀.card) * l2 (βhat - β₀) := by
    convert l1_restr_le S₀ ( βhat - β₀ ) using 1;
  rw [ le_div_iff₀' ( sq_pos_of_pos hκ ) ];
  by_cases h : l2 ( βhat - β₀ ) = 0 <;> simp_all +decide [ mul_assoc, mul_comm, mul_left_comm ];
  nlinarith [ show 0 < l2 ( βhat - β₀ ) from lt_of_le_of_ne ( l2_nonneg _ ) ( Ne.symm h ), show 0 ≤ lam * Real.sqrt ( S₀.card : ℝ ) by positivity, show 0 ≤ lam * l2 ( βhat - β₀ ) by exact mul_nonneg hlam.le ( l2_nonneg _ ), l2_sq ( βhat - β₀ ) ]

end DeterministicOracle


/-! ## Part D. The probabilistic interfaces

The two concentration interfaces that a probabilistic verification of (DEV)
and (RE) would supply.  They are not stated as admitted theorems: with
$n, p$ fixed, an existentially quantified constant would make such
statements vacuously satisfiable (for instance $c_1 := p$ turns the
deviation bound into $P(\cdot) \le 1$).  The two tail bounds enter Part E
as explicit hypotheses instead.  The maximal inequalities and the
covariance concentration that would discharge them are not formalized here;
`coverage_audit.lean` records how much of the first the pinned snapshot
already provides.
-/

/-
[TEXTBOOK] Deviation interface: for sub-Gaussian($\sigma$) noise and
normalized columns, with $\lambda = A\sigma\sqrt{(\log p)/n}$ and $A$ large,
a maximal inequality plus a union bound over the $p$ coordinates give
$P(\neg\text{DEV}) \le c_1 p^{-1}$: Bühlmann and van de Geer (2011), §6.2;
Wainwright (2019), Ch. 7 (proof of Thm 7.13).  Hypothesis `hdevp` of Part E.
[TEXTBOOK] RE interface: for a sub-Gaussian design whose population
covariance satisfies RE at level $2\kappa$, the empirical Gram matrix
satisfies RE at level $\kappa$ on the cone, up to
$P(\neg\text{RE}) \le c_2 e^{-c_3 n}$: Wainwright (2019), Ch. 7; see also
Bickel, Ritov and Tsybakov (2009).  Hypothesis `hrep` of Part E.
[GAP] deterministic versus probabilistic conflation.
(id) H5.8 - the exchange rate between fixed-data predicates and events.
(tier) implied - the sources state distributional hypotheses and conclude
"with high probability" without separating the two currencies.
(a) missing: the separation between the algebraic core and the
distributional verification.
(b) omitted: oracle statements in the style of Bühlmann and van de Geer,
Ch. 6, state probabilistic hypotheses and jump to the conclusion.
(c) Lean resolution: the deterministic conditions `DevCond` and `REcond`
are predicates on fixed data; in Part E they become events on a probability
space, the tail bounds become explicit hypotheses, and the coupling is
proved.
-/


/-! ## Part E. The assembled with-high-probability statement -/

section CombinedTheorem

open MeasureTheory ProbabilityTheory

variable {n p : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω]

/-
[TEXTBOOK] The assembled "with high probability" oracle statement: Bickel,
Ritov and Tsybakov (2009); Wainwright (2019), Ch. 7, Thm 7.13; the
compatibility-condition analog is Bühlmann and van de Geer (2011), Thm 6.1.
[GAP] the joint event needs a union bound, not a product.
(id) H5.9 - the probability of the joint good event.
(tier) high-confidence - the union bound is performed in the sources'
proofs; its non-product character is never remarked.
(a) missing: the probability of the intersection of the good events.
(b) omitted: textbooks assert "(DEV) holds w.h.p." and "(RE) holds w.h.p."
and then "the oracle inequality holds w.h.p." without the union bound.
(c) Lean resolution: $P(\text{good}) \ge 1 - P(\text{DEV fails}) -
P(\text{RE fails})$ by the union bound, giving $1 - c_1 p^{-1} - c_2
e^{-c_3 n}$, not the product of the two probabilities.
-/

/-- **Assembled with-high-probability oracle inequality.** On the joint good
event the deterministic oracle bound (Part C) holds pointwise, and the union
bound turns the two complementary tail bounds of Part D into
$$ P\Bigl(\|\hat\beta - \beta_0\|_2 \le \frac{3\lambda\sqrt{s}}{\kappa^2}
   \Bigr) \ge 1 - c_1 p^{-1} - c_2 e^{-c_3 n}. $$
The two tail bounds are explicit hypotheses with the same constants
$c_1, c_2, c_3$ that appear in the conclusion, exactly as the CLT and
Donsker inputs are hypotheses in Cases 3 and 4. -/

theorem lasso_oracle_union_bound
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Xω : Ω → Matrix (Fin n) (Fin p) ℝ) (εω : Ω → (Fin n → ℝ)) (Yω : Ω → (Fin n → ℝ))
    (βhatω : Ω → (Fin p → ℝ)) (β₀ : Fin p → ℝ)
    (lam κ : ℝ) (S₀ : Finset (Fin p))
    (hn : 0 < n) (hκ : 0 < κ) (hlam : 0 < lam)
    (hmodel : ∀ ω, Yω ω = (Xω ω) *ᵥ β₀ + εω ω)
    (hmin : ∀ ω, IsMinimizer (Xω ω) (Yω ω) lam (βhatω ω))
    (hsupp : SupportedOn β₀ S₀)
    (c₁ c₂ c₃ : ℝ)
    (hdevp : P {ω | ¬ DevCond (Xω ω) (εω ω) lam} ≤ ENNReal.ofReal (c₁ * (p : ℝ)⁻¹))
    (hrep  : P {ω | ¬ REcond (Xω ω) S₀ κ} ≤ ENNReal.ofReal (c₂ * Real.exp (-c₃ * (n : ℝ)))) :
    P {ω | l2 (βhatω ω - β₀) ≤ 3 * lam * Real.sqrt (S₀.card) / κ ^ 2}
      ≥ 1 - ENNReal.ofReal (c₁ * (p : ℝ)⁻¹) - ENNReal.ofReal (c₂ * Real.exp (-c₃ * (n : ℝ))) := by
  -- $T$ is the event on which the deterministic oracle inequality holds.
  set T := {ω | l2 (βhatω ω - β₀) ≤ 3 * lam * Real.sqrt (S₀.card) / κ ^ 2};
  -- Its complement is contained in the union of the two failure events.

  have hTc_subset : Tᶜ ⊆ {ω | ¬DevCond (Xω ω) (εω ω) lam} ∪ {ω | ¬REcond (Xω ω) S₀ κ} := by
    intro ω hω;
    contrapose! hω;
    simp +zetaDelta at *;
    exact deterministic_oracle ( Xω ω ) ( Yω ω ) ( εω ω ) β₀ ( βhatω ω ) lam κ S₀ ( by positivity ) hκ hlam ( hmin ω ) ( hmodel ω ) hsupp hω.1 hω.2;
  refine' le_trans _ ( show 1 - P Tᶜ ≤ P T from _ );
  · rw [ tsub_tsub ];
    exact tsub_le_tsub_left ( le_trans ( MeasureTheory.measure_mono hTc_subset ) ( MeasureTheory.measure_union_le _ _ ) |> le_trans <| add_le_add hdevp hrep ) _;
  · rw [ tsub_le_iff_right ];
    convert MeasureTheory.measure_union_le T Tᶜ using 1;
    · rw [ Set.union_compl_self, MeasureTheory.IsProbabilityMeasure.measure_univ ];
    · infer_instance

end CombinedTheorem

end Case05
