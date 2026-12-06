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

public import «Papers».arxiv_2506_23279.HebbianBound
public import «Papers».arxiv_2506_23279.Synchronization

/-!
# Approximate Exponential Synchronization for Memristive Hopfield–Hebbian Neural Networks

This module formalizes Section 4, Step 2 (`Theorem 4.1`, `\label{TMH}`) of Yuncheng You,
*Approximate Synchronization of Memristive Hopfield Neural Networks* (`arXiv:2506.23279v1`),
building on the global forward semiflow (`HebbianSemiflow`) and uniform ultimate state bound
(`HebbianBound`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2506.23279».MHHNNParams.mhhnnGapNumerator`,
  `Papers.«arxiv-2506.23279».MHHNNParams.mhhnnThreshold`: coupling threshold $P^*(\varepsilon)$
  (`\eqref{Ph}`).
- `Papers.«arxiv-2506.23279».MHHNNParams.mhhnnTrueSyncRate`,
  `Papers.«arxiv-2506.23279».MHHNNParams.mhhnnPaperStatedRate`: sharp worst-case rate
  $\xi_{\mathrm{true}}(P) = a_{\min} - \frac{1}{2} k \eta_{\max}^2 + m P$ versus the printed
  `\eqref{Rte}` rate $\xi(P) = a - \frac{1}{2} k \eta + m P$.
- `Papers.«arxiv-2506.23279».MHHNNParams.mhhnn_interneuron_gap_sq_bound`: exponential bound
  `\eqref{Vt}` on pairwise interneuron potential gaps $(u_i(t) - u_j(t))^2$.
- `Papers.«arxiv-2506.23279».MHHNNParams.approx_exp_synchronization_mhhnn_explicit`,
  `Papers.«arxiv-2506.23279».MHHNNParams.approx_exp_synchronization_mhhnn`: approximate
  exponential synchronization of the memristive Hopfield–Hebbian neural network
  (`Theorem 4.1`, `\label{TMH}`, `\eqref{asd}`).
- `Papers.«arxiv-2506.23279».sampleMHHNNParams_hebbian_witness`: concrete non-degenerate
  heterogeneous witness on `sampleMHHNNParams`.

## Source correspondence

- `Theorem 4.1` (`\label{TMH}`), Step 2: `MHHNNParams.mhhnnThreshold` (`\eqref{Ph}`),
  `MHHNNParams.mhhnnTrueSyncRate`, `MHHNNParams.mhhnnPaperStatedRate` (`\eqref{Rte}`),
  `MHHNNParams.mhhnn_interneuron_gap_sq_bound` (`\eqref{Vt}`),
  `MHHNNParams.approx_exp_synchronization_mhhnn_explicit`,
  `MHHNNParams.approx_exp_synchronization_mhhnn` (`\eqref{asd}`).
-/

public section

open Filter Finset Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2506_23279

namespace MHHNNParams

variable {m : ℕ} (p : MHHNNParams m)

/-! ### Step 2 of Theorem 4.1 (`\label{TMH}`): Approximate Exponential Synchronization -/

/-- Numerator
$a^* G^{1/2} + k \eta^* G^{3/2} + 2 m \beta \sqrt{1 + \frac{\lambda_{\max}^2 \beta^4}{c_{\min}^2}}
+ J^*$ in the coupling threshold `\eqref{Ph}`. -/
@[expose] noncomputable def mhhnnGapNumerator : ℝ :=
  p.aDiffMax * Real.sqrt p.mhhnnG +
    p.k * p.etaDiffMax * (p.mhhnnG * Real.sqrt p.mhhnnG) +
    2 * (m : ℝ) * p.beta * Real.sqrt p.mhhnnWeightBoundSq +
    p.jDiffMax

lemma mhhnnGapNumerator_def :
    p.mhhnnGapNumerator =
      p.aDiffMax * Real.sqrt p.mhhnnG +
        p.k * p.etaDiffMax * (p.mhhnnG * Real.sqrt p.mhhnnG) +
        2 * (m : ℝ) * p.beta * Real.sqrt p.mhhnnWeightBoundSq +
        p.jDiffMax :=
  rfl

lemma mhhnnGapNumerator_nonneg : 0 ≤ p.mhhnnGapNumerator := by
  have ha := p.aDiffMax_nonneg; have hk := p.k_pos.le; have heta := p.etaDiffMax_nonneg
  have hG := p.mhhnnG_pos.le; have hbeta := p.beta_pos.le; have hJ := p.jDiffMax_nonneg
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  dsimp only [mhhnnGapNumerator]
  positivity

/-- Interneuron coupling threshold $P^*(\varepsilon)$ for the memristive Hopfield–Hebbian
neural network (`\eqref{Ph}`):
$$P^*(\varepsilon) = \frac{1}{m\varepsilon}\left[a^* G^{1/2} + k \eta^* G^{3/2} +
2 m \beta \sqrt{1 + \frac{\lambda_{\max}^2 \beta^4}{c_{\min}^2}} + J^*\right].$$ -/
@[expose] noncomputable def mhhnnThreshold (ε : ℝ) : ℝ :=
  (1 / ((m : ℝ) * ε)) * p.mhhnnGapNumerator

lemma mhhnnThreshold_def (ε : ℝ) :
    p.mhhnnThreshold ε = (1 / ((m : ℝ) * ε)) * p.mhhnnGapNumerator :=
  rfl

lemma mhhnnThreshold_nonneg {ε : ℝ} (hε : 0 < ε) : 0 ≤ p.mhhnnThreshold ε := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hnum := p.mhhnnGapNumerator_nonneg
  dsimp only [mhhnnThreshold]
  positivity

/-- Sharp exponential convergence rate
$\xi_{\mathrm{true}}(P) = a_{\min} - \frac{1}{2} k \eta_{\max}^2 + m P$ for mHHNN. -/
@[expose] noncomputable def mhhnnTrueSyncRate (P : ℝ) : ℝ :=
  p.aMin - (1 / 2) * p.k * p.etaMax ^ 2 + (m : ℝ) * P

lemma mhhnnTrueSyncRate_def (P : ℝ) :
    p.mhhnnTrueSyncRate P = p.aMin - (1 / 2) * p.k * p.etaMax ^ 2 + (m : ℝ) * P :=
  rfl

lemma mhhnnTrueSyncRate_pos {P : ℝ} (hP : 0 < P) : 0 < p.mhhnnTrueSyncRate P := by
  have hd := p.aMin_sub_half_k_etaMax_sq_pos
  have hm : (0 : ℝ) < (m : ℝ) := by
    have := p.two_le_m; exact_mod_cast (by omega : 0 < m)
  dsimp only [mhhnnTrueSyncRate]
  nlinarith

/-- Exponential convergence rate $\xi(P) = a - \frac{1}{2} k \eta + m P$ printed in `\eqref{Rte}`
of `Theorem 4.1` (`\label{TMH}`). -/
@[expose] noncomputable def mhhnnPaperStatedRate (P : ℝ) : ℝ :=
  p.aMin - (1 / 2) * p.k * p.etaMin + (m : ℝ) * P

lemma mhhnnPaperStatedRate_def (P : ℝ) :
    p.mhhnnPaperStatedRate P = p.aMin - (1 / 2) * p.k * p.etaMin + (m : ℝ) * P :=
  rfl

/-- Helper deriving `\eqref{Vt}` on `[Tg, ∞)` from any time `Tg ≥ 0` after which the weights and
reduced state norm satisfy `\eqref{lsp}`. -/
lemma mhhnn_interneuron_gap_sq_bound_of_ge (g₀ : MHHNNState m) {Tg : ℝ} (hTg_nonneg : 0 ≤ Tg)
    (hTg : ∀ t : ℝ, Tg ≤ t →
      (∀ i j : Fin m,
        (hebbianWeight (p.mhhnnSemiflow t g₀) i j) ^ 2 ≤ p.mhhnnWeightBoundSq) ∧
      (∑ i : Fin m, (hebbianPotential (p.mhhnnSemiflow t g₀) i) ^ 2) +
        (hebbianMemductance (p.mhhnnSemiflow t g₀)) ^ 2 ≤ p.mhhnnG)
    (i j : Fin m) :
    ∀ t : ℝ, Tg ≤ t →
      |hebbianPotential (p.mhhnnSemiflow t g₀) i -
          hebbianPotential (p.mhhnnSemiflow t g₀) j| ^ 2 ≤
        Real.exp (-p.mhhnnTrueSyncRate p.P * (t - Tg)) *
          |hebbianPotential (p.mhhnnSemiflow Tg g₀) i -
            hebbianPotential (p.mhhnnSemiflow Tg g₀) j| ^ 2 +
          (p.mhhnnGapNumerator / p.mhhnnTrueSyncRate p.P) ^ 2 := by
  intro t ht
  let u : ℝ → Fin m → ℝ := fun s ↦ hebbianPotential (p.mhhnnSemiflow s g₀)
  let w : ℝ → Fin m → Fin m → ℝ := fun s ↦ hebbianWeight (p.mhhnnSemiflow s g₀)
  let r0 : ℝ → ℝ := fun s ↦ hebbianMemductance (p.mhhnnSemiflow s g₀)
  let V : ℝ → ℝ := fun s ↦ u s i - u s j
  let E : ℝ → ℝ := fun s ↦ (V s) ^ 2
  let C₀ : ℝ := p.mhhnnGapNumerator / p.mhhnnTrueSyncRate p.P
  have hxi_pos : 0 < p.mhhnnTrueSyncRate p.P := p.mhhnnTrueSyncRate_pos p.P_pos
  have hC₀_nonneg : 0 ≤ C₀ := div_nonneg p.mhhnnGapNumerator_nonneg hxi_pos.le
  simp only [sq_abs]
  change E t ≤ Real.exp (-p.mhhnnTrueSyncRate p.P * (t - Tg)) * E Tg + C₀ ^ 2
  let toFunCLM : MHHNNState m →L[ℝ] (Fin m ⊕ (Fin m × Fin m) ⊕ Unit → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin m ⊕ (Fin m × Fin m) ⊕ Unit → ℝ)).toContinuousLinearMap
  have hcont_E : ContinuousOn E (Set.Icc Tg t) := by
    have hui : Continuous fun g : MHHNNState m ↦ hebbianPotential g i :=
      (continuous_apply (Sum.inl i)).comp
        (WithLp.linearEquiv 2 ℝ _).toContinuousLinearMap.continuous
    have huj : Continuous fun g : MHHNNState m ↦ hebbianPotential g j :=
      (continuous_apply (Sum.inl j)).comp
        (WithLp.linearEquiv 2 ℝ _).toContinuousLinearMap.continuous
    exact ((hui.sub huj).pow 2).comp_continuousOn
      ((p.continuousOn_mhhnnSemiflow_Icc g₀ (hTg_nonneg.trans ht)).mono
        (Set.Icc_subset_Icc_left hTg_nonneg))
  have hex_D : ∀ s ∈ Set.Ico Tg t,
      ∃ D : ℝ, HasDerivWithinAt E D (Set.Ici s) s ∧
        D + p.mhhnnTrueSyncRate p.P * E s ≤
          p.mhhnnGapNumerator ^ 2 / p.mhhnnTrueSyncRate p.P := by
    intro s hs
    have hy := p.hasDerivWithinAt_mhhnnSemiflow_Ici g₀ (hTg_nonneg.trans hs.1)
    have hui := ((ContinuousLinearMap.proj (Sum.inl i)).comp
      toFunCLM).hasFDerivAt.comp_hasDerivWithinAt s hy
    have huj := ((ContinuousLinearMap.proj (Sum.inl j)).comp
      toFunCLM).hasFDerivAt.comp_hasDerivWithinAt s hy
    have hV_deriv : HasDerivWithinAt V
        (hebbianPotential (p.field (p.mhhnnSemiflow s g₀)) i -
          hebbianPotential (p.field (p.mhhnnSemiflow s g₀)) j) (Set.Ici s) s :=
      hui.sub huj
    refine ⟨2 * V s * (hebbianPotential (p.field (p.mhhnnSemiflow s g₀)) i -
        hebbianPotential (p.field (p.mhhnnSemiflow s g₀)) j), ?_, ?_⟩
    · convert hV_deriv.mul hV_deriv using 1
      · ext τ; simp [E, V, sq]
      · ring
    obtain ⟨hw_sq_s, hG_s⟩ := hTg s hs.1
    have hu_abs_le : ∀ l : Fin m, |u s l| ≤ Real.sqrt p.mhhnnG := fun l ↦ by
      have hsq : |u s l| ^ 2 ≤ p.mhhnnG := by
        rw [sq_abs]
        have hle_sum : (u s l) ^ 2 ≤ ∑ k : Fin m, (u s k) ^ 2 :=
          Finset.single_le_sum (fun k _ ↦ sq_nonneg (u s k)) (Finset.mem_univ l)
        nlinarith [sq_nonneg (r0 s)]
      calc |u s l|
        _ = Real.sqrt (|u s l| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ Real.sqrt p.mhhnnG := Real.sqrt_le_sqrt hsq
    have hr_abs_le : |r0 s| ≤ Real.sqrt p.mhhnnG := by
      have hsq : |r0 s| ^ 2 ≤ p.mhhnnG := by
        rw [sq_abs]
        have hsum_nonneg : 0 ≤ ∑ k : Fin m, (u s k) ^ 2 :=
          Finset.sum_nonneg fun k _ ↦ sq_nonneg _
        linarith
      calc |r0 s|
        _ = Real.sqrt (|r0 s| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ Real.sqrt p.mhhnnG := Real.sqrt_le_sqrt hsq
    have hw_abs_le : ∀ a b : Fin m, |w s a b| ≤ Real.sqrt p.mhhnnWeightBoundSq := fun a b ↦ by
      have hsq : |w s a b| ^ 2 ≤ p.mhhnnWeightBoundSq := by
        rw [sq_abs]; exact hw_sq_s a b
      calc |w s a b|
        _ = Real.sqrt (|w s a b| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ Real.sqrt p.mhhnnWeightBoundSq := Real.sqrt_le_sqrt hsq
    have hdiff_id : V s * (hebbianPotential (p.field (p.mhhnnSemiflow s g₀)) i -
        hebbianPotential (p.field (p.mhhnnSemiflow s g₀)) j) =
        -p.a i * (V s) ^ 2 - (p.a i - p.a j) * u s j * V s +
          (∑ l : Fin m, (w s i l - w s j l) * p.f l (u s l)) * V s +
          p.k * (p.eta i - p.eta j) * r0 s * u s i * V s +
          p.k * hebbianWindow (p.eta j) (r0 s) * (V s) ^ 2 +
          (p.J i - p.J j) * V s -
          p.P * (m : ℝ) * (V s) ^ 2 := by
      have hw_split : (∑ l : Fin m, (w s i l - w s j l) * p.f l (u s l)) =
          (∑ l : Fin m, w s i l * p.f l (u s l)) - (∑ l : Fin m, w s j l * p.f l (u s l)) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      rw [hw_split]
      simp only [hebbianPotential_field, hebbianWindow_apply, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, u, w, r0, V]
      ring
    have ht1 : -p.a i * (V s) ^ 2 ≤ -p.aMin * (V s) ^ 2 := by
      have := p.aMin_le i; nlinarith [sq_nonneg (V s)]
    have ht2 : -(p.a i - p.a j) * u s j * V s ≤ p.aDiffMax * Real.sqrt p.mhhnnG * |V s| := by
      have haDiff := p.aDiffMax_nonneg
      calc -(p.a i - p.a j) * u s j * V s
        _ ≤ |-(p.a i - p.a j) * u s j * V s| := le_abs_self _
        _ = |p.a i - p.a j| * |u s j| * |V s| := by rw [abs_mul, abs_mul, abs_neg]
        _ ≤ p.aDiffMax * Real.sqrt p.mhhnnG * |V s| := by
          gcongr
          · exact p.abs_a_sub_le_aDiffMax i j
          · exact hu_abs_le j
    have ht3 : (∑ l : Fin m, (w s i l - w s j l) * p.f l (u s l)) * V s ≤
        2 * (m : ℝ) * p.beta * Real.sqrt p.mhhnnWeightBoundSq * |V s| := by
      calc (∑ l : Fin m, (w s i l - w s j l) * p.f l (u s l)) * V s
        _ ≤ |(∑ l : Fin m, (w s i l - w s j l) * p.f l (u s l)) * V s| := le_abs_self _
        _ = |∑ l : Fin m, (w s i l - w s j l) * p.f l (u s l)| * |V s| := abs_mul _ _
        _ ≤ (∑ l : Fin m, |(w s i l - w s j l) * p.f l (u s l)|) * |V s| :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg (V s))
        _ ≤ (∑ _l : Fin m, 2 * Real.sqrt p.mhhnnWeightBoundSq * p.beta) * |V s| := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun l _ ↦ ?_) (abs_nonneg (V s))
          rw [abs_mul]
          have hw_diff : |w s i l - w s j l| ≤ 2 * Real.sqrt p.mhhnnWeightBoundSq := by
            calc |w s i l - w s j l|
              _ ≤ |w s i l| + |w s j l| := abs_sub _ _
              _ ≤ Real.sqrt p.mhhnnWeightBoundSq + Real.sqrt p.mhhnnWeightBoundSq :=
                add_le_add (hw_abs_le i l) (hw_abs_le j l)
              _ = 2 * Real.sqrt p.mhhnnWeightBoundSq := by ring
          exact mul_le_mul hw_diff (p.abs_f_le l _) (abs_nonneg _) (by positivity)
        _ = 2 * (m : ℝ) * p.beta * Real.sqrt p.mhhnnWeightBoundSq * |V s| := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have ht4 : p.k * (p.eta i - p.eta j) * r0 s * u s i * V s ≤
        p.k * p.etaDiffMax * (p.mhhnnG * Real.sqrt p.mhhnnG) * |V s| := by
      have hk := p.k_pos.le; have heta := p.etaDiffMax_nonneg
      have hr := hr_abs_le; have hui := hu_abs_le i; have hV := abs_nonneg (V s)
      have hG_sq : Real.sqrt p.mhhnnG * Real.sqrt p.mhhnnG = p.mhhnnG :=
        Real.mul_self_sqrt p.mhhnnG_pos.le
      have hprod : |r0 s| * |u s i| ≤ p.mhhnnG := by
        calc |r0 s| * |u s i|
          _ ≤ Real.sqrt p.mhhnnG * Real.sqrt p.mhhnnG :=
            mul_le_mul hr hui (abs_nonneg _) (Real.sqrt_nonneg _)
          _ = p.mhhnnG := hG_sq
      calc p.k * (p.eta i - p.eta j) * r0 s * u s i * V s
        _ ≤ |p.k * (p.eta i - p.eta j) * r0 s * u s i * V s| := le_abs_self _
        _ = p.k * (|p.eta i - p.eta j| * (|r0 s| * |u s i|)) * |V s| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos p.k_pos]; ring
        _ ≤ p.k * (p.etaDiffMax * p.mhhnnG) * |V s| := by
          gcongr; exact p.abs_eta_sub_le_etaDiffMax i j
        _ ≤ p.k * p.etaDiffMax * (p.mhhnnG * Real.sqrt p.mhhnnG) * |V s| := by
          have hG1 : (1 : ℝ) ≤ Real.sqrt p.mhhnnG := by
            rw [← Real.sqrt_one]
            refine Real.sqrt_le_sqrt ?_
            have hdiv_nonneg : 0 ≤ p.mhhnnC4 / (p.mhhnnSigma * min p.mhhnnC3 1) :=
              div_nonneg p.mhhnnC4_nonneg
                (mul_nonneg p.mhhnnSigma_pos.le (le_min p.mhhnnC3_pos.le zero_le_one))
            dsimp only [mhhnnG]
            linarith
          have hG_le : p.mhhnnG ≤ p.mhhnnG * Real.sqrt p.mhhnnG :=
            le_mul_of_one_le_right p.mhhnnG_pos.le hG1
          calc p.k * (p.etaDiffMax * p.mhhnnG) * |V s|
            _ = p.k * p.etaDiffMax * p.mhhnnG * |V s| := by ring
            _ ≤ p.k * p.etaDiffMax * (p.mhhnnG * Real.sqrt p.mhhnnG) * |V s| := by gcongr
    have ht5 : p.k * hebbianWindow (p.eta j) (r0 s) * (V s) ^ 2 ≤
        (1 / 2) * p.k * p.etaMax ^ 2 * (V s) ^ 2 := by
      have hwin_le : hebbianWindow (p.eta j) (r0 s) ≤ (1 / 2) * p.etaMax ^ 2 := by
        have h1 := hebbianWindow_le_half_sq_sub_half_sq (p.eta j) (r0 s)
        have h2 : (p.eta j) ^ 2 ≤ p.etaMax ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_pos (p.eta_pos j), abs_of_pos p.etaMax_pos]
            exact p.eta_le_etaMax j)
        nlinarith [sq_nonneg (r0 s)]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hwin_le (sq_nonneg (V s))) p.k_pos.le
      linarith
    have ht6 : (p.J i - p.J j) * V s ≤ p.jDiffMax * |V s| := by
      calc (p.J i - p.J j) * V s
        _ ≤ |(p.J i - p.J j) * V s| := le_abs_self _
        _ = |p.J i - p.J j| * |V s| := abs_mul _ _
        _ ≤ p.jDiffMax * |V s| :=
          mul_le_mul_of_nonneg_right (p.abs_J_sub_le_jDiffMax i j) (abs_nonneg (V s))
    have hD_lin : 2 * V s * (hebbianPotential (p.field (p.mhhnnSemiflow s g₀)) i -
        hebbianPotential (p.field (p.mhhnnSemiflow s g₀)) j) +
        2 * p.mhhnnTrueSyncRate p.P * E s ≤ 2 * p.mhhnnGapNumerator * |V s| := by
      dsimp only [mhhnnTrueSyncRate, mhhnnGapNumerator, E]
      linarith [hdiff_id]
    have hyoung : 2 * p.mhhnnGapNumerator * |V s| ≤
        p.mhhnnTrueSyncRate p.P * E s + p.mhhnnGapNumerator ^ 2 / p.mhhnnTrueSyncRate p.P := by
      have hsq : 0 ≤ (p.mhhnnTrueSyncRate p.P * |V s| - p.mhhnnGapNumerator) ^ 2 := sq_nonneg _
      have habs2 : |V s| ^ 2 = E s := sq_abs (V s)
      rw [div_eq_mul_inv]
      have hmul := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hxi_pos.le)
      have hc1 : (p.mhhnnTrueSyncRate p.P) ^ 2 * (p.mhhnnTrueSyncRate p.P)⁻¹ =
          p.mhhnnTrueSyncRate p.P := by
        field_simp [hxi_pos.ne']
      have hc2 : 2 * p.mhhnnTrueSyncRate p.P * p.mhhnnGapNumerator *
          (p.mhhnnTrueSyncRate p.P)⁻¹ = 2 * p.mhhnnGapNumerator := by
        field_simp [hxi_pos.ne']
      have hexp :
          (p.mhhnnTrueSyncRate p.P * |V s| - p.mhhnnGapNumerator) ^ 2 *
            (p.mhhnnTrueSyncRate p.P)⁻¹ =
          p.mhhnnTrueSyncRate p.P * E s - 2 * p.mhhnnGapNumerator * |V s| +
            p.mhhnnGapNumerator ^ 2 * (p.mhhnnTrueSyncRate p.P)⁻¹ := by
        rw [← habs2]
        linear_combination (|V s| ^ 2) * hc1 - |V s| * hc2
      linarith
    linarith
  classical
  have hex_D' : ∀ s : ℝ,
      ∃ D : ℝ, s ∈ Set.Ico Tg t →
        HasDerivWithinAt E D (Set.Ici s) s ∧
        D + p.mhhnnTrueSyncRate p.P * E s ≤
          p.mhhnnGapNumerator ^ 2 / p.mhhnnTrueSyncRate p.P := by
    intro s
    by_cases hs : s ∈ Set.Ico Tg t
    · obtain ⟨D, h1, h2⟩ := hex_D s hs
      exact ⟨D, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hs⟩
  choose E' hE' using hex_D'
  have hgron := ODE.gronwall_decay_of_hasDerivWithinAt hxi_pos
    (div_nonneg (sq_nonneg _) hxi_pos.le) ht hcont_E
    (fun s hs ↦ (hE' s hs).1) (fun s hs ↦ (hE' s hs).2) t ⟨ht, le_rfl⟩
  have hC₀_sq : (p.mhhnnGapNumerator ^ 2 / p.mhhnnTrueSyncRate p.P) /
      p.mhhnnTrueSyncRate p.P = C₀ ^ 2 := by
    dsimp only [C₀]; field_simp [hxi_pos.ne']
  rwa [hC₀_sq] at hgron

/-- **Equation `\eqref{Vt}`**: For every initial state $g^0 \in \mathrm{MHHNNState}\;m$, there
exists a finite time $T_{g^0} \ge 0$ such that for all $t \ge T_{g^0}$ and every pair $i, j$,
$$(u_i(t) - u_j(t))^2 \le e^{-\xi_{\mathrm{true}}(P)(t - T_{g^0})}
(u_i(T_{g^0}) - u_j(T_{g^0}))^2 +
\left(\frac{M_{\mathrm{mhhnn}}}{\xi_{\mathrm{true}}(P)}\right)^2.$$ -/
theorem mhhnn_interneuron_gap_sq_bound (g₀ : MHHNNState m) (i j : Fin m) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ t →
        |hebbianPotential (p.mhhnnSemiflow t g₀) i -
            hebbianPotential (p.mhhnnSemiflow t g₀) j| ^ 2 ≤
          Real.exp (-p.mhhnnTrueSyncRate p.P * (t - T₀)) *
            |hebbianPotential (p.mhhnnSemiflow T₀ g₀) i -
              hebbianPotential (p.mhhnnSemiflow T₀ g₀) j| ^ 2 +
            (p.mhhnnGapNumerator / p.mhhnnTrueSyncRate p.P) ^ 2 := by
  obtain ⟨Tg, hTg_nonneg, hTg⟩ := p.mhhnn_eventually_le_G g₀
  exact ⟨Tg, hTg_nonneg, p.mhhnn_interneuron_gap_sq_bound_of_ge g₀ hTg_nonneg hTg i j⟩

/-- **Theorem 4.1 (`\label{TMH}`), Explicit Form**: for every $\varepsilon > 0$ and every
$P > P^*(\varepsilon)$ (`\eqref{Ph}`), the explicit rate $\xi_{\mathrm{true}}(P)$ is positive,
$C_0 = M_{\mathrm{mhhnn}} / \xi_{\mathrm{true}}(P) < \varepsilon$,
$\deg_s(\mathcal{NWH}) < \varepsilon$ (`\eqref{asd}`), and every trajectory satisfies the explicit
`\eqref{Vt}` exponential gap bound for all $t \ge T_{g^0} \ge 0$. -/
theorem approx_exp_synchronization_mhhnn_explicit {ε P : ℝ} (hε : 0 < ε)
    (hP : p.mhhnnThreshold ε < P) :
    let pP : MHHNNParams m :=
      { p with P := P, P_pos := lt_of_le_of_lt (p.mhhnnThreshold_nonneg hε) hP }
    let C₀ : ℝ := p.mhhnnGapNumerator / p.mhhnnTrueSyncRate P
    0 < p.mhhnnTrueSyncRate P ∧
    0 ≤ C₀ ∧
    C₀ < ε ∧
    @syncDegree (MHHNNState m) m ⟨p.firstNeuron⟩
      (fun g₀ t i ↦ hebbianPotential (pP.mhhnnSemiflow t g₀) i) < ε ∧
    ∀ (g₀ : MHHNNState m), ∃ T₀ : ℝ, 0 ≤ T₀ ∧
      ∀ (t : ℝ), T₀ ≤ t → ∀ i j : Fin m,
        |hebbianPotential (pP.mhhnnSemiflow t g₀) i -
            hebbianPotential (pP.mhhnnSemiflow t g₀) j| ^ 2 ≤
          Real.exp (-p.mhhnnTrueSyncRate P * (t - T₀)) *
            |hebbianPotential (pP.mhhnnSemiflow T₀ g₀) i -
              hebbianPotential (pP.mhhnnSemiflow T₀ g₀) j| ^ 2 +
            C₀ ^ 2 := by
  intro pP C₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have := p.two_le_m; exact_mod_cast (by omega : 0 < m)
  have hP_pos : 0 < P := lt_of_le_of_lt (p.mhhnnThreshold_nonneg hε) hP
  have hxi_pos : 0 < p.mhhnnTrueSyncRate P := p.mhhnnTrueSyncRate_pos hP_pos
  have hC₀_nonneg : 0 ≤ C₀ := div_nonneg p.mhhnnGapNumerator_nonneg hxi_pos.le
  have hC₀_lt_ε : C₀ < ε := by
    have hnum_lt : p.mhhnnGapNumerator < ε * ((m : ℝ) * P) := by
      have h1 : 1 / ((m : ℝ) * ε) * p.mhhnnGapNumerator < P := hP
      have h2 := (div_lt_iff₀ (by positivity : 0 < (m : ℝ) * ε)).mp
        (by rwa [one_div_mul_eq_div] at h1)
      linarith
    have hnum_lt_xi : p.mhhnnGapNumerator < ε * p.mhhnnTrueSyncRate P := by
      have hd := p.aMin_sub_half_k_etaMax_sq_pos
      dsimp only [mhhnnTrueSyncRate]
      nlinarith
    dsimp only [C₀]
    rwa [div_lt_iff₀ hxi_pos]
  have hrate_eq : pP.mhhnnTrueSyncRate pP.P = p.mhhnnTrueSyncRate P := rfl
  have hC_eq : pP.mhhnnGapNumerator / pP.mhhnnTrueSyncRate pP.P = C₀ := rfl
  have h_traj : ∀ (g₀ : MHHNNState m), ∃ T₀ : ℝ, 0 ≤ T₀ ∧
      ∀ (t : ℝ), T₀ ≤ t → ∀ i j : Fin m,
        |hebbianPotential (pP.mhhnnSemiflow t g₀) i -
            hebbianPotential (pP.mhhnnSemiflow t g₀) j| ^ 2 ≤
          Real.exp (-p.mhhnnTrueSyncRate P * (t - T₀)) *
            |hebbianPotential (pP.mhhnnSemiflow T₀ g₀) i -
              hebbianPotential (pP.mhhnnSemiflow T₀ g₀) j| ^ 2 +
            C₀ ^ 2 := by
    intro g₀
    obtain ⟨Tg, hTg_nonneg, hTg⟩ := pP.mhhnn_eventually_le_G g₀
    refine ⟨Tg, hTg_nonneg, fun t ht i j ↦ ?_⟩
    have hb := pP.mhhnn_interneuron_gap_sq_bound_of_ge g₀ hTg_nonneg hTg i j t ht
    rwa [hC_eq, hrate_eq] at hb
  have _ : Nonempty (Fin m) := ⟨p.firstNeuron⟩
  have hsync_lt :
      syncDegree (fun g₀ t i ↦ hebbianPotential (pP.mhhnnSemiflow t g₀) i) < ε := by
    refine syncDegree_lt_of_forall_limsup_le _ hC₀_lt_ε fun g₀ i j ↦ ?_
    obtain ⟨T₀, _, hT₀⟩ := h_traj g₀
    exact limsup_abs_le_of_exp_sq_bound hxi_pos hC₀_nonneg fun t ht ↦ hT₀ t ht i j
  exact ⟨hxi_pos, hC₀_nonneg, hC₀_lt_ε, hsync_lt, h_traj⟩

/-- **Theorem 4.1 (`\label{TMH}`)**: Under Assumption `\eqref{Ast}`, the memristive
Hopfield–Hebbian neural network `\eqref{Heq}` is approximately exponentially synchronizable. For
every $\varepsilon > 0$ and every interneuron coupling strength $P > P^*(\varepsilon)$
(`\eqref{Ph}`),
$$\deg_s(\mathcal{NWH}) = \sup_{g^0 \in Z} \max_{1 \le i < j \le m}
\limsup_{t \to \infty} |u_i(t) - u_j(t)| < \varepsilon$$
with uniform exponential convergence rate $\xi_{\mathrm{true}}(P) = a_{\min} - \frac{1}{2} k
\eta_{\max}^2 + m P > 0$. -/
theorem approx_exp_synchronization_mhhnn :
    @IsApproxExpSynchronizable (MHHNNState m) _ ⟨p.firstNeuron⟩
      (fun (P : ℝ) (g₀ : MHHNNState m) (t : ℝ) (i : Fin m) ↦
        if hP : 0 < P then
          hebbianPotential ({ p with P := P, P_pos := hP }.mhhnnSemiflow t g₀) i
        else hebbianPotential g₀ i) := by
  intro ε hε
  refine ⟨p.mhhnnThreshold ε, p.mhhnnTrueSyncRate, fun P hP_gt ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_le_of_lt (p.mhhnnThreshold_nonneg hε) hP_gt
  simp only [dite_eq_left hP_pos]
  obtain ⟨hxi_pos, hC₀_nonneg, hC₀_lt_ε, hsync_lt, h_exp⟩ :=
    p.approx_exp_synchronization_mhhnn_explicit hε hP_gt
  have hbdd_under : ∀ (g₀ : MHHNNState m) (i j : Fin m),
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun t : ℝ ↦
          |hebbianPotential ({ p with P := P, P_pos := hP_pos }.mhhnnSemiflow t g₀) i -
            hebbianPotential ({ p with P := P, P_pos := hP_pos }.mhhnnSemiflow t g₀) j|) :=
    fun g₀ i j ↦ by
      obtain ⟨T₀, _, hT₀⟩ := h_exp g₀
      exact isBoundedUnder_abs_sub_of_exp_sq_bound hxi_pos hC₀_nonneg
        fun t ht ↦ hT₀ t ht i j
  have _ : Nonempty (Fin m) := ⟨p.firstNeuron⟩
  have hlim : ∀ (g₀ : MHHNNState m) (i j : Fin m),
      Filter.limsup (fun t : ℝ ↦
        |hebbianPotential ({ p with P := P, P_pos := hP_pos }.mhhnnSemiflow t g₀) i -
          hebbianPotential ({ p with P := P, P_pos := hP_pos }.mhhnnSemiflow t g₀) j|)
        Filter.atTop ≤ p.mhhnnGapNumerator / p.mhhnnTrueSyncRate P :=
    fun g₀ i j ↦ by
      obtain ⟨T₀, _, hT₀⟩ := h_exp g₀
      exact limsup_abs_le_of_exp_sq_bound hxi_pos hC₀_nonneg
        fun t ht ↦ hT₀ t ht i j
  have hbdd_above := bddAbove_range_sup'_limsup_of_forall_le _ hlim
  have h_traj : ∀ (g₀ : MHHNNState m), ∃ (T₀ C₀' : ℝ), 0 ≤ T₀ ∧ 0 ≤ C₀' ∧
      ∀ t : ℝ, T₀ < t → ∀ i j : Fin m,
        |hebbianPotential ({ p with P := P, P_pos := hP_pos }.mhhnnSemiflow t g₀) i -
            hebbianPotential ({ p with P := P, P_pos := hP_pos }.mhhnnSemiflow t g₀) j| ^ 2 ≤
          Real.exp (-p.mhhnnTrueSyncRate P * (t - T₀)) *
            |hebbianPotential ({ p with P := P, P_pos := hP_pos }.mhhnnSemiflow T₀ g₀) i -
              hebbianPotential ({ p with P := P, P_pos := hP_pos }.mhhnnSemiflow T₀ g₀) j| ^ 2 +
            C₀' ^ 2 ∧
          C₀' < ε := by
    intro g₀
    obtain ⟨T₀, hT₀_nonneg, hT₀⟩ := h_exp g₀
    exact ⟨T₀, _, hT₀_nonneg, hC₀_nonneg, fun t ht i j ↦ ⟨hT₀ t ht.le i j, hC₀_lt_ε⟩⟩
  exact ⟨hxi_pos, hbdd_under, hbdd_above, hsync_lt, h_traj⟩

end MHHNNParams

/-! ### Non-Degenerate Witness -/

/-- Concrete non-degenerate witness instantiating `mhhnn_eventually_le_G`,
`approx_exp_synchronization_mhhnn`, and `approx_exp_synchronization_mhhnn_explicit`
(`Theorem 4.1`, `\label{TMH}`) on `sampleMHHNNParams`. -/
theorem sampleMHHNNParams_hebbian_witness :
    (∀ g₀ : MHHNNState 2,
      ∃ Tg : ℝ, 0 ≤ Tg ∧
        ∀ t : ℝ, Tg ≤ t →
          (∀ i j : Fin 2,
            (hebbianWeight (sampleMHHNNParams.mhhnnSemiflow t g₀) i j) ^ 2 ≤
              sampleMHHNNParams.mhhnnWeightBoundSq) ∧
          (∑ i : Fin 2, (hebbianPotential (sampleMHHNNParams.mhhnnSemiflow t g₀) i) ^ 2) +
            (hebbianMemductance (sampleMHHNNParams.mhhnnSemiflow t g₀)) ^ 2 ≤
              sampleMHHNNParams.mhhnnG) ∧
    IsApproxExpSynchronizable
      (fun (P : ℝ) (g₀ : MHHNNState 2) (t : ℝ) (i : Fin 2) ↦
        if hP : 0 < P then
          hebbianPotential
            ({ sampleMHHNNParams with P := P, P_pos := hP }.mhhnnSemiflow t g₀) i
        else hebbianPotential g₀ i) ∧
    0 < sampleMHHNNParams.mhhnnThreshold 1 ∧
    (let P := sampleMHHNNParams.mhhnnThreshold 1 + 1
     let pP : MHHNNParams 2 :=
       { sampleMHHNNParams with
           P := P
           P_pos := lt_of_le_of_lt (sampleMHHNNParams.mhhnnThreshold_nonneg zero_lt_one)
             (lt_add_one _) }
     let C₀ : ℝ := sampleMHHNNParams.mhhnnGapNumerator / sampleMHHNNParams.mhhnnTrueSyncRate P
     0 < sampleMHHNNParams.mhhnnTrueSyncRate P ∧
     0 ≤ C₀ ∧
     C₀ < 1 ∧
     syncDegree (fun g₀ t i ↦ hebbianPotential (pP.mhhnnSemiflow t g₀) i) < 1 ∧
     ∀ g₀ : MHHNNState 2, ∃ T₀ : ℝ, 0 ≤ T₀ ∧
       ∀ t : ℝ, T₀ ≤ t → ∀ i j : Fin 2,
         |hebbianPotential (pP.mhhnnSemiflow t g₀) i -
             hebbianPotential (pP.mhhnnSemiflow t g₀) j| ^ 2 ≤
           Real.exp (-sampleMHHNNParams.mhhnnTrueSyncRate P * (t - T₀)) *
             |hebbianPotential (pP.mhhnnSemiflow T₀ g₀) i -
               hebbianPotential (pP.mhhnnSemiflow T₀ g₀) j| ^ 2 +
             C₀ ^ 2) := by
  have hthresh_pos : 0 < sampleMHHNNParams.mhhnnThreshold 1 := by
    have hj : (2 : ℝ) ≤ sampleMHHNNParams.jDiffMax := by
      have h := sampleMHHNNParams.abs_J_sub_le_jDiffMax 0 1
      simp only [sampleMHHNNParams] at h
      norm_num at h
      exact h
    have hnum_pos : 0 < sampleMHHNNParams.mhhnnGapNumerator := by
      have := sampleMHHNNParams.aDiffMax_nonneg
      have := sampleMHHNNParams.k_pos.le
      have := sampleMHHNNParams.etaDiffMax_nonneg
      have := sampleMHHNNParams.mhhnnG_pos.le
      have := sampleMHHNNParams.beta_pos.le
      have := sampleMHHNNParams.mhhnnWeightBoundSq_pos.le
      rw [MHHNNParams.mhhnnGapNumerator_def]
      simp only [Nat.cast_ofNat]
      have h1 : 0 ≤ sampleMHHNNParams.aDiffMax * Real.sqrt sampleMHHNNParams.mhhnnG := by
        positivity
      have h2 : 0 ≤ sampleMHHNNParams.k * sampleMHHNNParams.etaDiffMax *
          (sampleMHHNNParams.mhhnnG * Real.sqrt sampleMHHNNParams.mhhnnG) := by
        positivity
      have h3 : 0 ≤ 2 * 2 * sampleMHHNNParams.beta *
          Real.sqrt sampleMHHNNParams.mhhnnWeightBoundSq := by
        positivity
      linarith
    rw [MHHNNParams.mhhnnThreshold_def]
    positivity
  obtain ⟨hxi, hC0_nonneg, hC0_lt, hsync, hexp⟩ :=
    sampleMHHNNParams.approx_exp_synchronization_mhhnn_explicit zero_lt_one
      (lt_add_one (sampleMHHNNParams.mhhnnThreshold 1))
  exact ⟨sampleMHHNNParams.mhhnn_eventually_le_G,
    sampleMHHNNParams.approx_exp_synchronization_mhhnn,
    hthresh_pos, hxi, hC0_nonneg, hC0_lt, hsync, hexp⟩

end Papers.arxiv_2506_23279
