module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuncheng You, "Approximate Synchronization
   of Memristive Hopfield Neural Networks", arXiv:2506.23279, https://arxiv.org/abs/2506.23279.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2506_23279.Dissipative

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Approximate Exponential Synchronization of Memristive Hopfield Neural Networks

This module formalizes Section 3 (`Theorem 3.1`, `\label{ThM}`) of Yuncheng You,
*Approximate Synchronization of Memristive Hopfield Neural Networks* (`arXiv:2506.23279v1`):

1. **Asymptotic `limsup`, boundedness, and synchronous degree helpers**:
   `limsup_abs_le_of_exp_sq_bound`, `isBoundedUnder_abs_sub_of_exp_sq_bound`,
   `bddAbove_range_sup'_limsup_of_forall_le`, and `syncDegree_lt_of_forall_limsup_le`, converting
   exponentially decaying squared gap bounds into uniform `Filter.IsBoundedUnder`, `BddAbove`,
   `Filter.limsup`, and `syncDegree` bounds.
2. **Main theorem on approximate exponential synchronization (`Theorem 3.1`, `\label{ThM}`)**:
   `MHNNParams.mhnnGapNumerator`, `MHNNParams.mhnnSigmoidDenom`,
   `MHNNParams.mhnnThreshold` ($P^*(\varepsilon)$, `\eqref{Pve}`),
   `MHNNParams.mhnnSyncRate` ($\mu(P)$, `\eqref{rate}`),
   `MHNNParams.mhnn_interneuron_gap_deriv_ineq` (`\eqref{Ut}`),
   `MHNNParams.mhnn_interneuron_gap_sq_bound` (`\eqref{Gw}`),
   `MHNNParams.approx_exp_synchronization_mhnn_explicit`, and
   `MHNNParams.approx_exp_synchronization_mhnn` (`\eqref{aas}` and `IsApproxExpSynchronizable`).
3. **Non-degenerate witness**: `sampleMHNNParams_synchronization_witness`.

## Main declarations

- `Papers.«arxiv-2506.23279».limsup_abs_le_of_exp_sq_bound`,
  `Papers.«arxiv-2506.23279».isBoundedUnder_abs_sub_of_exp_sq_bound`,
  `Papers.«arxiv-2506.23279».bddAbove_range_sup'_limsup_of_forall_le`,
  `Papers.«arxiv-2506.23279».syncDegree_lt_of_forall_limsup_le`: reusable asymptotic gap helpers.
- `Papers.«arxiv-2506.23279».MHNNParams.mhnnThreshold`: coupling threshold $P^*(\varepsilon)$
  (`\eqref{Pve}`).
- `Papers.«arxiv-2506.23279».MHNNParams.mhnnSyncRate`: exponential convergence rate $\mu(P)$
  (`\eqref{rate}`).
- `Papers.«arxiv-2506.23279».MHNNParams.mhnn_interneuron_gap_sq_bound`: squared interneuron gap
  bound `\eqref{Gw}`.
- `Papers.«arxiv-2506.23279».MHNNParams.approx_exp_synchronization_mhnn_explicit`,
  `Papers.«arxiv-2506.23279».MHNNParams.approx_exp_synchronization_mhnn`: main approximate
  exponential synchronization theorem (`Theorem 3.1`, `\label{ThM}`).
- `Papers.«arxiv-2506.23279».sampleMHNNParams_synchronization_witness`: concrete non-degenerate
  synchronization witness on `sampleMHNNParams`.

## Source correspondence

- `Theorem 3.1` (`\label{ThM}`): `MHNNParams.mhnnThreshold` (`\eqref{Pve}`),
  `MHNNParams.mhnnSyncRate` (`\eqref{rate}`),
  `MHNNParams.mhnn_interneuron_gap_deriv_ineq` (`\eqref{Ut}`),
  `MHNNParams.mhnn_interneuron_gap_sq_bound` (`\eqref{Gw}`),
  `MHNNParams.approx_exp_synchronization_mhnn_explicit`,
  `MHNNParams.approx_exp_synchronization_mhnn` (`\eqref{aas}`).
-/

public section

open Filter Finset Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2506_23279

/-! ### 1. Asymptotic `Filter.limsup`, Boundedness, and `syncDegree` Bounds -/

/-- If $|U(t)|^2 \le e^{-\mu(t - T_0)} |U(T_0)|^2 + C_0^2$ for all $t \ge T_0$ with $\mu > 0$ and
$C_0 \ge 0$, then $\limsup_{t \to \infty} |U(t)| \le C_0$. -/
lemma limsup_abs_le_of_exp_sq_bound {U : ℝ → ℝ} {μ T₀ C₀ : ℝ}
    (hμ : 0 < μ) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ t : ℝ, T₀ ≤ t →
      |U t| ^ 2 ≤ Real.exp (-μ * (t - T₀)) * |U T₀| ^ 2 + C₀ ^ 2) :
    Filter.limsup (fun t : ℝ ↦ |U t|) Filter.atTop ≤ C₀ := by
  have h_ev_bound : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in Filter.atTop, |U t| ≤ C₀ + δ := by
    intro δ hδ
    let A : ℝ := |U T₀| ^ 2
    have hA_nonneg : 0 ≤ A := sq_nonneg _
    let target : ℝ := δ ^ 2 + 2 * C₀ * δ
    have htarget_pos : 0 < target := by positivity
    have ht_lin : Tendsto (fun t : ℝ ↦ -μ * (t - T₀)) Filter.atTop Filter.atBot := by
      have h1 : Tendsto (fun t : ℝ ↦ t - T₀) Filter.atTop Filter.atTop :=
        tendsto_atTop_add_const_right Filter.atTop (-T₀) tendsto_id
      exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ) |>.comp h1
    have ht_exp : Tendsto (fun t : ℝ ↦ Real.exp (-μ * (t - T₀)) * A) Filter.atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp ht_lin).mul_const A
    have hev_small : ∀ᶠ t in Filter.atTop, Real.exp (-μ * (t - T₀)) * A < target :=
      (tendsto_order.mp ht_exp).2 target htarget_pos
    filter_upwards [eventually_ge_atTop T₀, hev_small] with t ht hsmall
    have hsq : |U t| ^ 2 ≤ (C₀ + δ) ^ 2 := by
      have hb := hbound t ht
      dsimp only [A, target] at hsmall
      nlinarith
    have hpos : 0 ≤ C₀ + δ := by positivity
    nlinarith [abs_nonneg (U t)]
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun t : ℝ ↦ |U t|) :=
    ⟨0, Filter.Eventually.of_forall (p := fun t : ℝ ↦ |U t| ≥ 0) fun t ↦ abs_nonneg (U t)⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun t : ℝ ↦ |U t|) :=
    hbdd_below.isCoboundedUnder_le
  have hle_add : ∀ δ : ℝ, 0 < δ → Filter.limsup (fun t : ℝ ↦ |U t|) Filter.atTop ≤ C₀ + δ := by
    intro δ hδ
    exact Filter.limsup_le_of_le hcobdd (h_ev_bound δ hδ)
  by_contra hnot
  push Not at hnot
  let δ := (Filter.limsup (fun t : ℝ ↦ |U t|) Filter.atTop - C₀) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hnot)
  have h1 := hle_add δ hδ
  dsimp only [δ] at h1
  linarith

/-- If $|U(t)|^2 \le e^{-\mu(t - T_0)} |U(T_0)|^2 + C_0^2$ for all $t \ge T_0$ with $\mu > 0$ and
$C_0 \ge 0$, then $t \mapsto |U(t)|$ is eventually bounded above as $t \to \infty$. -/
lemma isBoundedUnder_abs_sub_of_exp_sq_bound {U : ℝ → ℝ} {μ T₀ C₀ : ℝ}
    (hμ : 0 < μ) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ t : ℝ, T₀ ≤ t →
      |U t| ^ 2 ≤ Real.exp (-μ * (t - T₀)) * |U T₀| ^ 2 + C₀ ^ 2) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℝ ↦ |U t|) := by
  refine ⟨|U T₀| + C₀, Filter.eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with t ht
  have hexp : Real.exp (-μ * (t - T₀)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hsq : |U t| ^ 2 ≤ (|U T₀| + C₀) ^ 2 := by
    have hb := hbound t ht
    have hU₀ : 0 ≤ |U T₀| ^ 2 := sq_nonneg _
    have hmul : Real.exp (-μ * (t - T₀)) * |U T₀| ^ 2 ≤ |U T₀| ^ 2 := by nlinarith
    have hcross : 0 ≤ 2 * |U T₀| * C₀ := by positivity
    nlinarith
  have hpos : 0 ≤ |U T₀| + C₀ := add_nonneg (abs_nonneg _) hC₀
  nlinarith [abs_nonneg (U t)]

/-- If every trajectory and neuron pair has $\limsup_{t \to \infty} |u_i(t; g^0) - u_j(t; g^0)|
\le C_0$, then the per-trajectory maximum asymptotic gaps are bounded above over $g^0 \in Z$. -/
lemma bddAbove_range_sup'_limsup_of_forall_le {Z : Type*} {m : ℕ} [Nonempty (Fin m)]
    (u : Z → ℝ → Fin m → ℝ) {C₀ : ℝ}
    (hlim : ∀ (g₀ : Z) (i j : Fin m),
      Filter.limsup (fun t : ℝ ↦ |u g₀ t i - u g₀ t j|) Filter.atTop ≤ C₀) :
    BddAbove (Set.range fun g₀ : Z ↦
      Finset.univ.sup' Finset.univ_nonempty fun ij : Fin m × Fin m ↦
        Filter.limsup (fun t : ℝ ↦ |u g₀ t ij.1 - u g₀ t ij.2|) Filter.atTop) := by
  refine ⟨C₀, ?_⟩
  rintro _ ⟨g₀, rfl⟩
  rw [Finset.sup'_le_iff]
  intro ij _
  exact hlim g₀ ij.1 ij.2

/-- If every trajectory and neuron pair has $\limsup_{t \to \infty} |u_i(t; g^0) - u_j(t; g^0)|
\le C_0$ with $C_0 < \varepsilon$, then `syncDegree u < ε`. -/
lemma syncDegree_lt_of_forall_limsup_le {Z : Type*} [Nonempty Z] {m : ℕ} [Nonempty (Fin m)]
    (u : Z → ℝ → Fin m → ℝ) {C₀ ε : ℝ} (hC₀ε : C₀ < ε)
    (hlim : ∀ (g₀ : Z) (i j : Fin m),
      Filter.limsup (fun t : ℝ ↦ |u g₀ t i - u g₀ t j|) Filter.atTop ≤ C₀) :
    syncDegree u < ε := by
  unfold syncDegree
  have h_le : sSup (Set.range fun g₀ : Z ↦
      Finset.univ.sup' Finset.univ_nonempty fun ij : Fin m × Fin m ↦
        Filter.limsup (fun t : ℝ ↦ |u g₀ t ij.1 - u g₀ t ij.2|) Filter.atTop) ≤ C₀ := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨g₀, rfl⟩
    rw [Finset.sup'_le_iff]
    intro ij _
    exact hlim g₀ ij.1 ij.2
  exact lt_of_le_of_lt h_le hC₀ε

/-! ### 2. Theorem 3.1 (`\label{ThM}`): Weak Sigmoidal Coupling Synchronization -/

namespace MHNNParams

variable {m : ℕ} (p : MHNNParams m)

/-- Heterogeneity mismatch numerator
$M_0 = m W^* \beta + a^* \sqrt{Q} + k \eta^* Q \sqrt{Q} + J^* \ge 0$ (`\eqref{Pve}`). -/
@[expose] noncomputable def mhnnGapNumerator : ℝ :=
  (m : ℝ) * p.wDiffMax * p.beta + p.aDiffMax * Real.sqrt p.mhnnQ +
    p.k * p.etaDiffMax * (p.mhnnQ * Real.sqrt p.mhnnQ) + p.jDiffMax

lemma mhnnGapNumerator_def :
    p.mhnnGapNumerator = (m : ℝ) * p.wDiffMax * p.beta + p.aDiffMax * Real.sqrt p.mhnnQ +
      p.k * p.etaDiffMax * (p.mhnnQ * Real.sqrt p.mhnnQ) + p.jDiffMax :=
  rfl

lemma mhnnGapNumerator_nonneg : 0 ≤ p.mhnnGapNumerator := by
  have := p.wDiffMax_nonneg
  have := p.beta_pos.le
  have := p.aDiffMax_nonneg
  have := p.k_pos.le
  have := p.etaDiffMax_nonneg
  have := p.mhnnQ_pos.le
  have := p.jDiffMax_nonneg
  dsimp only [mhnnGapNumerator]
  positivity

/-- Sigmoidal coupling denominator factor $E_Q = 1 + \exp(r(\sqrt{Q} + |V|)) > 0$
(`\eqref{Gb}`, `\eqref{Pve}`). -/
@[expose] noncomputable def mhnnSigmoidDenom : ℝ :=
  1 + Real.exp (p.r * (Real.sqrt p.mhnnQ + |p.V|))

lemma mhnnSigmoidDenom_def :
    p.mhnnSigmoidDenom = 1 + Real.exp (p.r * (Real.sqrt p.mhnnQ + |p.V|)) :=
  rfl

lemma mhnnSigmoidDenom_pos : 0 < p.mhnnSigmoidDenom := by
  dsimp only [mhnnSigmoidDenom]
  positivity

/-- Critical coupling threshold (`\eqref{Pve}`):
$$P^*(\varepsilon) = \frac{1}{m \varepsilon}
  \left(m W^* \beta + a^* \sqrt{Q} + k \eta^* Q \sqrt{Q} + J^*\right)
  \left(1 + \exp\left(r (\sqrt{Q} + |V|)\right)\right).$$ -/
@[expose] noncomputable def mhnnThreshold (ε : ℝ) : ℝ :=
  1 / ((m : ℝ) * ε) * (p.mhnnGapNumerator * p.mhnnSigmoidDenom)

lemma mhnnThreshold_def (ε : ℝ) :
    p.mhnnThreshold ε = 1 / ((m : ℝ) * ε) * (p.mhnnGapNumerator * p.mhnnSigmoidDenom) :=
  rfl

lemma mhnnThreshold_nonneg {ε : ℝ} (hε : 0 < ε) : 0 ≤ p.mhnnThreshold ε := by
  have hm : (0 : ℝ) < (m : ℝ) := by
    have := p.two_le_m; exact_mod_cast (by omega : 0 < m)
  have hnum := p.mhnnGapNumerator_nonneg
  have hden := p.mhnnSigmoidDenom_pos.le
  dsimp only [mhnnThreshold]
  positivity

/-- Uniform exponential convergence rate (`\eqref{rate}`):
$$\mu(P) = (a - k) + \frac{m P}{1 + \exp\left(r (\sqrt{Q} + |V|)\right)}.$$ -/
@[expose] noncomputable def mhnnSyncRate (P : ℝ) : ℝ :=
  (p.aMin - p.k) + (m : ℝ) * P / p.mhnnSigmoidDenom

lemma mhnnSyncRate_def (P : ℝ) :
    p.mhnnSyncRate P = (p.aMin - p.k) + (m : ℝ) * P / p.mhnnSigmoidDenom :=
  rfl

lemma mhnnSyncRate_pos {P : ℝ} (hP : 0 < P) : 0 < p.mhnnSyncRate P := by
  have hak := p.aMin_sub_k_pos
  have hm : (0 : ℝ) < (m : ℝ) := by
    have := p.two_le_m; exact_mod_cast (by omega : 0 < m)
  have hden := p.mhnnSigmoidDenom_pos
  dsimp only [mhnnSyncRate]
  positivity

/-- Right derivative and differential inequality `\eqref{Ut}` for the squared interneuron gap
$U_{ij}^2(t) = (u_i(t; g^0) - u_j(t; g^0))^2$ for all $t \ge 0$. -/
lemma mhnn_interneuron_gap_deriv_ineq (g₀ : MHNNState m) (i j : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    let u : ℝ → Fin m → ℝ := fun s l ↦ neuronPotential (p.mhnnSemiflow s g₀) l
    let r0 : ℝ → ℝ := fun s ↦ memductance (p.mhnnSemiflow s g₀)
    let U : ℝ → ℝ := fun s ↦ u s i - u s j
    ∃ D : ℝ,
      HasDerivWithinAt (fun s ↦ (U s) ^ 2) D (Set.Ici t) t ∧
      D ≤ 2 * (-(p.aMin - p.k) * (U t) ^ 2 +
        ((m : ℝ) * p.wDiffMax * p.beta + p.jDiffMax) * |U t| +
        p.aDiffMax * |u t j| * |U t| +
        p.k * p.etaDiffMax * (r0 t) ^ 2 * |u t i| * |U t| -
        p.P * (U t) ^ 2 * (∑ l : Fin m, sigmoid p.r p.V (u t l))) := by
  intro u r0 U
  have hsol := (p.existsUnique_globalForward_mhnn g₀).1.2 t ht
  let toFunCLM : MHNNState m →L[ℝ] (Fin m ⊕ Unit → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin m ⊕ Unit → ℝ)).toContinuousLinearMap
  have hui : HasDerivWithinAt (fun s ↦ u s i)
      (neuronPotential (p.field (p.mhnnSemiflow t g₀)) i) (Set.Ici t) t :=
    ((ContinuousLinearMap.proj (Sum.inl i)).comp toFunCLM).hasFDerivAt.comp_hasDerivWithinAt t hsol
  have huj : HasDerivWithinAt (fun s ↦ u s j)
      (neuronPotential (p.field (p.mhnnSemiflow t g₀)) j) (Set.Ici t) t :=
    ((ContinuousLinearMap.proj (Sum.inl j)).comp toFunCLM).hasFDerivAt.comp_hasDerivWithinAt t hsol
  have hU_deriv : HasDerivWithinAt U
      (neuronPotential (p.field (p.mhnnSemiflow t g₀)) i -
        neuronPotential (p.field (p.mhnnSemiflow t g₀)) j) (Set.Ici t) t :=
    hui.sub huj
  have hU2_deriv : HasDerivWithinAt (fun s ↦ (U s) ^ 2)
      (2 * U t * (neuronPotential (p.field (p.mhnnSemiflow t g₀)) i -
        neuronPotential (p.field (p.mhnnSemiflow t g₀)) j)) (Set.Ici t) t := by
    convert hU_deriv.mul hU_deriv using 1
    · ext s; simp [sq]
    · ring
  refine ⟨_, hU2_deriv, ?_⟩
  have hdiff_id : U t * (neuronPotential (p.field (p.mhnnSemiflow t g₀)) i -
      neuronPotential (p.field (p.mhnnSemiflow t g₀)) j) =
      -p.a i * (U t) ^ 2 - (p.a i - p.a j) * u t j * U t +
        (∑ l : Fin m, (p.w i l - p.w j l) * p.f l (u t l)) * U t +
        p.k * (p.eta j - p.eta i) * (r0 t) ^ 2 * u t i * U t +
        p.k * (1 - p.eta j * (r0 t) ^ 2) * (U t) ^ 2 +
        (p.J i - p.J j) * U t -
        p.P * (U t) ^ 2 * (∑ l : Fin m, sigmoid p.r p.V (u t l)) := by
    have hw_split : (∑ l : Fin m, (p.w i l - p.w j l) * p.f l (u t l)) =
        (∑ l : Fin m, p.w i l * p.f l (u t l)) - (∑ l : Fin m, p.w j l * p.f l (u t l)) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hw_split]
    simp only [neuronPotential_field, memristorWindow_apply, u, r0, U]
    ring
  have ht1 : -p.a i * (U t) ^ 2 ≤ -p.aMin * (U t) ^ 2 := by
    have := p.aMin_le i; nlinarith [sq_nonneg (U t)]
  have ht2 : -(p.a i - p.a j) * u t j * U t ≤ p.aDiffMax * |u t j| * |U t| := by
    calc -(p.a i - p.a j) * u t j * U t
      _ ≤ |-(p.a i - p.a j) * u t j * U t| := le_abs_self _
      _ = |p.a i - p.a j| * |u t j| * |U t| := by rw [abs_mul, abs_mul, abs_neg]
      _ ≤ p.aDiffMax * |u t j| * |U t| := by
        gcongr; exact p.abs_a_sub_le_aDiffMax i j
  have ht3 : (∑ l : Fin m, (p.w i l - p.w j l) * p.f l (u t l)) * U t ≤
      (m : ℝ) * p.wDiffMax * p.beta * |U t| := by
    calc (∑ l : Fin m, (p.w i l - p.w j l) * p.f l (u t l)) * U t
      _ ≤ |(∑ l : Fin m, (p.w i l - p.w j l) * p.f l (u t l)) * U t| := le_abs_self _
      _ = |∑ l : Fin m, (p.w i l - p.w j l) * p.f l (u t l)| * |U t| := abs_mul _ _
      _ ≤ (∑ l : Fin m, |(p.w i l - p.w j l) * p.f l (u t l)|) * |U t| :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg (U t))
      _ ≤ (∑ _l : Fin m, p.wDiffMax * p.beta) * |U t| := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun l _ ↦ ?_) (abs_nonneg (U t))
        rw [abs_mul]
        exact mul_le_mul (p.abs_w_sub_le_wDiffMax i j l) (p.abs_f_le l _)
          (abs_nonneg _) p.wDiffMax_nonneg
      _ = (m : ℝ) * p.wDiffMax * p.beta * |U t| := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have ht4 : p.k * (p.eta j - p.eta i) * (r0 t) ^ 2 * u t i * U t ≤
      p.k * p.etaDiffMax * (r0 t) ^ 2 * |u t i| * |U t| := by
    have hk := p.k_pos.le
    have hr2 : 0 ≤ (r0 t) ^ 2 := sq_nonneg (r0 t)
    calc p.k * (p.eta j - p.eta i) * (r0 t) ^ 2 * u t i * U t
      _ ≤ |p.k * (p.eta j - p.eta i) * (r0 t) ^ 2 * u t i * U t| := le_abs_self _
      _ = p.k * |p.eta j - p.eta i| * (r0 t) ^ 2 * |u t i| * |U t| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos p.k_pos, abs_pow, sq_abs]
      _ ≤ p.k * p.etaDiffMax * (r0 t) ^ 2 * |u t i| * |U t| := by
        gcongr; exact p.abs_eta_sub_le_etaDiffMax j i
  have ht5 : p.k * (1 - p.eta j * (r0 t) ^ 2) * (U t) ^ 2 ≤ p.k * (U t) ^ 2 := by
    have hk := p.k_pos.le
    have heta := (p.eta_pos j).le
    have hr2 : 0 ≤ (r0 t) ^ 2 := sq_nonneg (r0 t)
    have hU2 : 0 ≤ (U t) ^ 2 := sq_nonneg (U t)
    have hnonneg : 0 ≤ p.k * p.eta j * (r0 t) ^ 2 * (U t) ^ 2 := by positivity
    nlinarith
  have ht6 : (p.J i - p.J j) * U t ≤ p.jDiffMax * |U t| := by
    calc (p.J i - p.J j) * U t
      _ ≤ |(p.J i - p.J j) * U t| := le_abs_self _
      _ = |p.J i - p.J j| * |U t| := abs_mul _ _
      _ ≤ p.jDiffMax * |U t| :=
        mul_le_mul_of_nonneg_right (p.abs_J_sub_le_jDiffMax i j) (abs_nonneg (U t))
  have hhalf : U t * (neuronPotential (p.field (p.mhnnSemiflow t g₀)) i -
      neuronPotential (p.field (p.mhnnSemiflow t g₀)) j) ≤
      -(p.aMin - p.k) * (U t) ^ 2 +
        ((m : ℝ) * p.wDiffMax * p.beta + p.jDiffMax) * |U t| +
        p.aDiffMax * |u t j| * |U t| +
        p.k * p.etaDiffMax * (r0 t) ^ 2 * |u t i| * |U t| -
        p.P * (U t) ^ 2 * (∑ l : Fin m, sigmoid p.r p.V (u t l)) := by
    linarith [hdiff_id]
  nlinarith

/-- **Squared Interneuron Gap Bound (`\eqref{Gw}`)**: For any initial state $g^0$, setting
$T_0 = T_{B^*}(\|g^0\|^2) + 1 \ge 0$, for every $t \ge T_0$ and all $i, j \in \mathrm{Fin}\,m$:
$$|u_i(t; g^0) - u_j(t; g^0)|^2 \le e^{-\mu(P)(t - T_0)} |u_i(T_0; g^0) - u_j(T_0; g^0)|^2 +
  \left(\frac{M_0}{\mu(P)}\right)^2.$$ -/
theorem mhnn_interneuron_gap_sq_bound (g₀ : MHNNState m) (i j : Fin m) :
    let T₀ : ℝ := p.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1
    let C₀ : ℝ := p.mhnnGapNumerator / p.mhnnSyncRate p.P
    0 ≤ T₀ ∧ 0 ≤ C₀ ∧
    ∀ t : ℝ, T₀ ≤ t →
      |neuronPotential (p.mhnnSemiflow t g₀) i - neuronPotential (p.mhnnSemiflow t g₀) j| ^ 2 ≤
        Real.exp (-p.mhnnSyncRate p.P * (t - T₀)) *
          |neuronPotential (p.mhnnSemiflow T₀ g₀) i -
            neuronPotential (p.mhnnSemiflow T₀ g₀) j| ^ 2 + C₀ ^ 2 := by
  intro T₀ C₀
  have hT₀_nonneg : 0 ≤ T₀ := by
    dsimp only [T₀]; linarith [p.mhnnAbsorptionTime_nonneg (‖g₀‖ ^ 2)]
  have hmu_pos : 0 < p.mhnnSyncRate p.P := p.mhnnSyncRate_pos p.P_pos
  have hC₀_nonneg : 0 ≤ C₀ := div_nonneg p.mhnnGapNumerator_nonneg hmu_pos.le
  refine ⟨hT₀_nonneg, hC₀_nonneg, fun t ht ↦ ?_⟩
  let u : ℝ → Fin m → ℝ := fun s l ↦ neuronPotential (p.mhnnSemiflow s g₀) l
  let r0 : ℝ → ℝ := fun s ↦ memductance (p.mhnnSemiflow s g₀)
  let U : ℝ → ℝ := fun s ↦ u s i - u s j
  let E : ℝ → ℝ := fun s ↦ (U s) ^ 2
  have hE_eq : ∀ s : ℝ, |u s i - u s j| ^ 2 = E s := fun s ↦ sq_abs (U s)
  rw [hE_eq t, hE_eq T₀]
  have hcont_E : ContinuousOn E (Set.Icc T₀ t) := by
    have hsol_c := (p.mhnnDissipativeODE.continuousOn_sol_Icc g₀ (hT₀_nonneg.trans ht)).mono
      (Set.Icc_subset_Icc_left hT₀_nonneg)
    let toFunCLM : MHNNState m →L[ℝ] (Fin m ⊕ Unit → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin m ⊕ Unit → ℝ)).toContinuousLinearMap
    have hci : ContinuousOn (fun s ↦ u s i) (Set.Icc T₀ t) :=
      ((ContinuousLinearMap.proj (Sum.inl i)).comp toFunCLM).continuous.comp_continuousOn
        hsol_c
    have hcj : ContinuousOn (fun s ↦ u s j) (Set.Icc T₀ t) :=
      ((ContinuousLinearMap.proj (Sum.inl j)).comp toFunCLM).continuous.comp_continuousOn
        hsol_c
    exact (hci.sub hcj).pow 2
  have hex_D : ∀ s ∈ Set.Ico T₀ t,
      ∃ D : ℝ,
        HasDerivWithinAt E D (Set.Ici s) s ∧
        D + p.mhnnSyncRate p.P * E s ≤ p.mhnnGapNumerator ^ 2 / p.mhnnSyncRate p.P := by
    intro s hs
    have hs_nonneg : 0 ≤ s := hT₀_nonneg.trans hs.1
    obtain ⟨D, hDd, hDle⟩ := p.mhnn_interneuron_gap_deriv_ineq g₀ i j hs_nonneg
    refine ⟨D, hDd, ?_⟩
    have hmem_ball : p.mhnnSemiflow s g₀ ∈ p.mhnnAbsorbingBall :=
      p.mhnnSemiflow_mem_absorbingBall_of_gt (sq_nonneg ‖g₀‖)
        (fun _ hg ↦ by rw [Set.mem_singleton_iff] at hg; rw [hg])
        (by dsimp only [T₀] at hs; linarith [hs.1]) (Set.mem_singleton g₀)
    have hnorm_sq : ‖p.mhnnSemiflow s g₀‖ ^ 2 ≤ p.mhnnQ := hmem_ball
    have hu_sq_le : ∀ l : Fin m, |u s l| ^ 2 ≤ p.mhnnQ := fun l ↦ by
      rw [sq_abs]
      exact (neuronPotential_sq_le_norm_sq _ l).trans hnorm_sq
    have hu_abs_le : ∀ l : Fin m, |u s l| ≤ Real.sqrt p.mhnnQ := fun l ↦ by
      calc |u s l|
        _ = Real.sqrt (|u s l| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ Real.sqrt p.mhnnQ := Real.sqrt_le_sqrt (hu_sq_le l)
    have hr_sq_le : (r0 s) ^ 2 ≤ p.mhnnQ :=
      (memductance_sq_le_norm_sq _).trans hnorm_sq
    have hsig_lower : (m : ℝ) / p.mhnnSigmoidDenom ≤ ∑ l : Fin m, sigmoid p.r p.V (u s l) := by
      have hterm : ∀ l ∈ (Finset.univ : Finset (Fin m)),
          1 / p.mhnnSigmoidDenom ≤ sigmoid p.r p.V (u s l) := fun l _ ↦
        one_div_one_add_exp_le_sigmoid p.r_pos (hu_abs_le l)
      calc (m : ℝ) / p.mhnnSigmoidDenom
        _ = ∑ _l : Fin m, (1 / p.mhnnSigmoidDenom) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one_div]
        _ ≤ ∑ l : Fin m, sigmoid p.r p.V (u s l) := Finset.sum_le_sum hterm
    have ha_term : p.aDiffMax * |u s j| * |U s| ≤ p.aDiffMax * Real.sqrt p.mhnnQ * |U s| := by
      have := p.aDiffMax_nonneg; have := abs_nonneg (U s); have := hu_abs_le j; gcongr
    have heta_term : p.k * p.etaDiffMax * (r0 s) ^ 2 * |u s i| * |U s| ≤
        p.k * p.etaDiffMax * (p.mhnnQ * Real.sqrt p.mhnnQ) * |U s| := by
      have hk := p.k_pos.le; have heta := p.etaDiffMax_nonneg; have hQ := p.mhnnQ_pos.le
      have hr2 : 0 ≤ (r0 s) ^ 2 := sq_nonneg _; have hui := hu_abs_le i; have hU := abs_nonneg (U s)
      have hprod : (r0 s) ^ 2 * |u s i| ≤ p.mhnnQ * Real.sqrt p.mhnnQ := by gcongr
      calc p.k * p.etaDiffMax * (r0 s) ^ 2 * |u s i| * |U s|
        _ = p.k * p.etaDiffMax * ((r0 s) ^ 2 * |u s i|) * |U s| := by ring
        _ ≤ p.k * p.etaDiffMax * (p.mhnnQ * Real.sqrt p.mhnnQ) * |U s| := by gcongr
    have hP_term : p.P * (U s) ^ 2 * ((m : ℝ) / p.mhnnSigmoidDenom) ≤
        p.P * (U s) ^ 2 * (∑ l : Fin m, sigmoid p.r p.V (u s l)) := by
      have hp := p.P_pos.le; have hU2 : 0 ≤ (U s) ^ 2 := sq_nonneg _; gcongr
    have hP_comm : (m : ℝ) * p.P / p.mhnnSigmoidDenom * (U s) ^ 2 =
        p.P * (U s) ^ 2 * ((m : ℝ) / p.mhnnSigmoidDenom) := by ring
    have hD_lin : D + 2 * p.mhnnSyncRate p.P * E s ≤ 2 * p.mhnnGapNumerator * |U s| := by
      dsimp only [mhnnSyncRate, mhnnGapNumerator, E, U, u, r0] at *
      linarith
    have hyoung : 2 * p.mhnnGapNumerator * |U s| ≤
        p.mhnnSyncRate p.P * E s + p.mhnnGapNumerator ^ 2 / p.mhnnSyncRate p.P := by
      have hsq : 0 ≤ (p.mhnnSyncRate p.P * |U s| - p.mhnnGapNumerator) ^ 2 := sq_nonneg _
      have habs2 : |U s| ^ 2 = E s := sq_abs (U s)
      rw [div_eq_mul_inv]
      have hmul := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hmu_pos.le)
      have hc1 : (p.mhnnSyncRate p.P) ^ 2 * (p.mhnnSyncRate p.P)⁻¹ = p.mhnnSyncRate p.P := by
        field_simp [hmu_pos.ne']
      have hc2 : 2 * p.mhnnSyncRate p.P * p.mhnnGapNumerator * (p.mhnnSyncRate p.P)⁻¹ =
          2 * p.mhnnGapNumerator := by
        field_simp [hmu_pos.ne']
      have hexp :
          (p.mhnnSyncRate p.P * |U s| - p.mhnnGapNumerator) ^ 2 *
            (p.mhnnSyncRate p.P)⁻¹ =
          p.mhnnSyncRate p.P * E s - 2 * p.mhnnGapNumerator * |U s| +
            p.mhnnGapNumerator ^ 2 * (p.mhnnSyncRate p.P)⁻¹ := by
        rw [← habs2]
        linear_combination (|U s| ^ 2) * hc1 - |U s| * hc2
      linarith
    linarith
  classical
  have hex_D' : ∀ s : ℝ,
      ∃ D : ℝ, s ∈ Set.Ico T₀ t →
        HasDerivWithinAt E D (Set.Ici s) s ∧
        D + p.mhnnSyncRate p.P * E s ≤ p.mhnnGapNumerator ^ 2 / p.mhnnSyncRate p.P := by
    intro s
    by_cases hs : s ∈ Set.Ico T₀ t
    · obtain ⟨D, h1, h2⟩ := hex_D s hs
      exact ⟨D, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hs⟩
  choose E' hE' using hex_D'
  have hgron := ODE.gronwall_decay_of_hasDerivWithinAt hmu_pos
    (div_nonneg (sq_nonneg _) hmu_pos.le) ht hcont_E
    (fun s hs ↦ (hE' s hs).1) (fun s hs ↦ (hE' s hs).2) t ⟨ht, le_rfl⟩
  have hC₀_sq : (p.mhnnGapNumerator ^ 2 / p.mhnnSyncRate p.P) / p.mhnnSyncRate p.P = C₀ ^ 2 := by
    dsimp only [C₀]; field_simp [hmu_pos.ne']
  rwa [hC₀_sq] at hgron

/-- **Theorem 3.1 (`\label{ThM}`), Explicit Form**: for every $\varepsilon > 0$ and every
$P > P^*(\varepsilon)$ (`\eqref{Pve}`), the explicit rate $\mu(P)$ (`\eqref{rate}`) is positive,
$C_0 = M_0 / \mu(P) < \varepsilon$, $\deg_s(\mathcal{NW}) < \varepsilon$ (`\eqref{aas}`), and every
trajectory satisfies the explicit `\eqref{Gw}` exponential gap bound for all
$t \ge T_0 = T_{B^*}(\|g^0\|^2) + 1 \ge 0$. -/
theorem approx_exp_synchronization_mhnn_explicit {ε P : ℝ} (hε : 0 < ε)
    (hP : p.mhnnThreshold ε < P) :
    let pP : MHNNParams m :=
      { p with P := P, P_pos := lt_of_le_of_lt (p.mhnnThreshold_nonneg hε) hP }
    let C₀ : ℝ := p.mhnnGapNumerator / p.mhnnSyncRate P
    0 < p.mhnnSyncRate P ∧
    0 ≤ C₀ ∧
    C₀ < ε ∧
    @syncDegree (MHNNState m) m ⟨p.firstNeuron⟩
      (fun g₀ t i ↦ neuronPotential (pP.mhnnSemiflow t g₀) i) < ε ∧
    ∀ (g₀ : MHNNState m),
      0 ≤ pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1 ∧
      ∀ (t : ℝ), pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1 ≤ t → ∀ i j : Fin m,
        |neuronPotential (pP.mhnnSemiflow t g₀) i -
            neuronPotential (pP.mhnnSemiflow t g₀) j| ^ 2 ≤
          Real.exp (-p.mhnnSyncRate P * (t - (pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1))) *
            |neuronPotential (pP.mhnnSemiflow (pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1) g₀) i -
              neuronPotential (pP.mhnnSemiflow (pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1) g₀) j| ^ 2 +
            C₀ ^ 2 := by
  intro pP C₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have := p.two_le_m; exact_mod_cast (by omega : 0 < m)
  have hden_pos : 0 < p.mhnnSigmoidDenom := p.mhnnSigmoidDenom_pos
  have hP_pos : 0 < P := lt_of_le_of_lt (p.mhnnThreshold_nonneg hε) hP
  have hmu_pos : 0 < p.mhnnSyncRate P := p.mhnnSyncRate_pos hP_pos
  have hC₀_nonneg : 0 ≤ C₀ := div_nonneg p.mhnnGapNumerator_nonneg hmu_pos.le
  have hC₀_lt_ε : C₀ < ε := by
    have hP_prod : p.mhnnGapNumerator * p.mhnnSigmoidDenom < (m : ℝ) * ε * P := by
      have h1 : 1 / ((m : ℝ) * ε) * (p.mhnnGapNumerator * p.mhnnSigmoidDenom) < P := hP
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)] at h1
      linarith
    have hnum_lt : p.mhnnGapNumerator < ε * ((m : ℝ) * P / p.mhnnSigmoidDenom) := by
      rw [mul_div_assoc', lt_div_iff₀ hden_pos]
      linarith
    have hnum_lt_mu : p.mhnnGapNumerator < ε * p.mhnnSyncRate P := by
      have hak := p.aMin_sub_k_pos
      dsimp only [mhnnSyncRate]
      nlinarith
    dsimp only [C₀]
    rwa [div_lt_iff₀ hmu_pos]
  have hrate_eq : pP.mhnnSyncRate pP.P = p.mhnnSyncRate P := rfl
  have hC_eq : pP.mhnnGapNumerator / pP.mhnnSyncRate pP.P = C₀ := rfl
  have h_traj : ∀ (g₀ : MHNNState m),
      0 ≤ pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1 ∧
      ∀ (t : ℝ), pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1 ≤ t → ∀ i j : Fin m,
        |neuronPotential (pP.mhnnSemiflow t g₀) i -
            neuronPotential (pP.mhnnSemiflow t g₀) j| ^ 2 ≤
          Real.exp (-p.mhnnSyncRate P * (t - (pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1))) *
            |neuronPotential (pP.mhnnSemiflow (pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1) g₀) i -
              neuronPotential (pP.mhnnSemiflow (pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1) g₀) j| ^ 2 +
            C₀ ^ 2 := by
    intro g₀
    refine ⟨by linarith [pP.mhnnAbsorptionTime_nonneg (‖g₀‖ ^ 2)], fun t ht i j ↦ ?_⟩
    obtain ⟨_, _, hb⟩ := pP.mhnn_interneuron_gap_sq_bound g₀ i j
    have hbt := hb t ht
    rwa [hC_eq, hrate_eq] at hbt
  have _ : Nonempty (Fin m) := ⟨p.firstNeuron⟩
  have hsync_lt :
      syncDegree (fun g₀ t i ↦ neuronPotential (pP.mhnnSemiflow t g₀) i) < ε := by
    refine syncDegree_lt_of_forall_limsup_le _ hC₀_lt_ε fun g₀ i j ↦ ?_
    exact limsup_abs_le_of_exp_sq_bound
      (T₀ := pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1) hmu_pos hC₀_nonneg
      fun t ht ↦ (h_traj g₀).2 t ht i j
  exact ⟨hmu_pos, hC₀_nonneg, hC₀_lt_ε, hsync_lt, h_traj⟩

/-- **Theorem 3.1 (`\label{ThM}`)**: The memristive Hopfield neural network `\eqref{Meq}` under
Assumption `\eqref{Asp}` is approximately exponentially synchronizable: for every prescribed
gap $\varepsilon > 0$ and every coupling strength $P > P^*(\varepsilon)$ (`\eqref{Pve}`), the
exponential rate $\mu(P)$ (`\eqref{rate}`) is strictly positive, all pairwise gaps are
asymptotically bounded above, the trajectory-wise maximum asymptotic gaps are bounded above, the
synchronous degree satisfies $\deg_s(\mathcal{NW}) < \varepsilon$ (`\eqref{aas}`), and every
interneuron potential gap decays exponentially at rate $\mu(P)$ up to a uniform bound
$C_0 < \varepsilon$. -/
theorem approx_exp_synchronization_mhnn :
    @IsApproxExpSynchronizable (MHNNState m) _ ⟨p.firstNeuron⟩
      (fun (P : ℝ) (g₀ : MHNNState m) (t : ℝ) (i : Fin m) ↦
        if hP : 0 < P then
          neuronPotential ({ p with P := P, P_pos := hP }.mhnnSemiflow t g₀) i
        else neuronPotential g₀ i) := by
  intro ε hε
  refine ⟨p.mhnnThreshold ε, p.mhnnSyncRate, fun P hP_gt ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_le_of_lt (p.mhnnThreshold_nonneg hε) hP_gt
  simp only [dite_eq_left hP_pos]
  obtain ⟨hmu_pos, hC₀_nonneg, hC₀_lt_ε, hsync_lt, h_exp⟩ :=
    p.approx_exp_synchronization_mhnn_explicit hε hP_gt
  have hbdd_under : ∀ (g₀ : MHNNState m) (i j : Fin m),
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun t : ℝ ↦
          |neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnSemiflow t g₀) i -
            neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnSemiflow t g₀) j|) :=
    fun g₀ i j ↦ isBoundedUnder_abs_sub_of_exp_sq_bound hmu_pos hC₀_nonneg
      fun t ht ↦ (h_exp g₀).2 t ht i j
  have _ : Nonempty (Fin m) := ⟨p.firstNeuron⟩
  have hlim : ∀ (g₀ : MHNNState m) (i j : Fin m),
      Filter.limsup (fun t : ℝ ↦
        |neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnSemiflow t g₀) i -
          neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnSemiflow t g₀) j|)
        Filter.atTop ≤ p.mhnnGapNumerator / p.mhnnSyncRate P :=
    fun g₀ i j ↦ limsup_abs_le_of_exp_sq_bound hmu_pos hC₀_nonneg
      fun t ht ↦ (h_exp g₀).2 t ht i j
  have hbdd_above := bddAbove_range_sup'_limsup_of_forall_le _ hlim
  have h_traj : ∀ (g₀ : MHNNState m), ∃ (T₀ C₀' : ℝ), 0 ≤ T₀ ∧ 0 ≤ C₀' ∧
      ∀ t : ℝ, T₀ < t → ∀ i j : Fin m,
        |neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnSemiflow t g₀) i -
            neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnSemiflow t g₀) j| ^ 2 ≤
          Real.exp (-p.mhnnSyncRate P * (t - T₀)) *
            |neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnSemiflow T₀ g₀) i -
              neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnSemiflow T₀ g₀) j| ^ 2 +
            C₀' ^ 2 ∧
          C₀' < ε :=
    fun g₀ ↦ ⟨_, _, (h_exp g₀).1, hC₀_nonneg,
      fun t ht i j ↦ ⟨(h_exp g₀).2 t ht.le i j, hC₀_lt_ε⟩⟩
  exact ⟨hmu_pos, hbdd_under, hbdd_above, hsync_lt, h_traj⟩

end MHNNParams

/-! ### 3. Non-Degenerate Witness -/

/-- Concrete non-degenerate witness instantiating `approx_exp_synchronization_mhnn` and
`approx_exp_synchronization_mhnn_explicit` (`Theorem 3.1`, `\label{ThM}`) on
`sampleMHNNParams`. -/
theorem sampleMHNNParams_synchronization_witness :
    IsApproxExpSynchronizable
      (fun (P : ℝ) (g₀ : MHNNState 2) (t : ℝ) (i : Fin 2) ↦
        if hP : 0 < P then
          neuronPotential ({ sampleMHNNParams with P := P, P_pos := hP }.mhnnSemiflow t g₀) i
        else neuronPotential g₀ i) ∧
    0 < sampleMHNNParams.mhnnThreshold 1 ∧
    (let P := sampleMHNNParams.mhnnThreshold 1 + 1
     let pP : MHNNParams 2 :=
       { sampleMHNNParams with
           P := P
           P_pos := lt_of_le_of_lt (sampleMHNNParams.mhnnThreshold_nonneg zero_lt_one)
             (lt_add_one _) }
     let C₀ : ℝ := sampleMHNNParams.mhnnGapNumerator / sampleMHNNParams.mhnnSyncRate P
     0 < sampleMHNNParams.mhnnSyncRate P ∧
     0 ≤ C₀ ∧
     C₀ < 1 ∧
     syncDegree (fun g₀ t i ↦ neuronPotential (pP.mhnnSemiflow t g₀) i) < 1) := by
  have hthresh_pos : 0 < sampleMHNNParams.mhnnThreshold 1 := by
    have hj : (2 : ℝ) ≤ sampleMHNNParams.jDiffMax := by
      have h := sampleMHNNParams.abs_J_sub_le_jDiffMax 0 1
      simp only [sampleMHNNParams] at h
      norm_num at h
      exact h
    have hnum_pos : 0 < sampleMHNNParams.mhnnGapNumerator := by
      have := sampleMHNNParams.wDiffMax_nonneg
      have := sampleMHNNParams.beta_pos.le
      have := sampleMHNNParams.aDiffMax_nonneg
      have := sampleMHNNParams.k_pos.le
      have := sampleMHNNParams.etaDiffMax_nonneg
      have := sampleMHNNParams.mhnnQ_pos.le
      rw [MHNNParams.mhnnGapNumerator_def]
      simp only [Nat.cast_ofNat]
      have h1 : 0 ≤ 2 * sampleMHNNParams.wDiffMax * sampleMHNNParams.beta := by positivity
      have h2 : 0 ≤ sampleMHNNParams.aDiffMax * Real.sqrt sampleMHNNParams.mhnnQ := by positivity
      have h3 : 0 ≤ sampleMHNNParams.k * sampleMHNNParams.etaDiffMax *
          (sampleMHNNParams.mhnnQ * Real.sqrt sampleMHNNParams.mhnnQ) := by positivity
      linarith
    have hden_pos : 0 < sampleMHNNParams.mhnnSigmoidDenom :=
      sampleMHNNParams.mhnnSigmoidDenom_pos
    rw [MHNNParams.mhnnThreshold_def]
    positivity
  obtain ⟨hmu, hC0_nonneg, hC0_lt, hsync, _⟩ :=
    sampleMHNNParams.approx_exp_synchronization_mhnn_explicit zero_lt_one
      (lt_add_one (sampleMHNNParams.mhnnThreshold 1))
  exact ⟨sampleMHNNParams.approx_exp_synchronization_mhnn, hthresh_pos, hmu, hC0_nonneg, hC0_lt,
    hsync⟩

end Papers.arxiv_2506_23279
