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

public import «Papers».arxiv_2506_23279.HebbianSemiflow

/-!
# Ultimate State Bound for the Memristive Hopfield–Hebbian Neural Network

This module formalizes Section 4, Step 1 (`\eqref{ur}`, `\eqref{C4}`, `\eqref{dr}`, and
`\eqref{lsp}`) of `Theorem 4.1` (`\label{TMH}`) from Yuncheng You, *Approximate Synchronization of
Memristive Hopfield Neural Networks* (`arXiv:2506.23279v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.23279».MHHNNParams.mhhnnWeightBoundSq`: asymptotic squared synaptic weight
  bound $1 + \lambda_{\max}^2 \beta^4 / c_{\min}^2$ (`\eqref{ur}`).
- `Papers.«arxiv-2506.23279».MHHNNParams.mhhnnC4`: uniform bound constant $C_4$ (`\eqref{C4}`).
- `Papers.«arxiv-2506.23279».MHHNNParams.mhhnnSigma`: dissipation rate $\sigma$ (`\eqref{dr}`).
- `Papers.«arxiv-2506.23279».MHHNNParams.mhhnnG`: uniform ultimate state bound $G$
  (`\eqref{lsp}`).
- `Papers.«arxiv-2506.23279».MHHNNParams.mhhnnReducedEnergy`: reduced quadratic Lyapunov energy
  $V_{\mathrm{red}}(g) = \sum_{i=1}^m C_3 u_i^2 + \rho^2$ (`\eqref{ur}`).
- `Papers.«arxiv-2506.23279».MHHNNParams.mhhnn_eventually_le_G`: uniform ultimate bound
  `\eqref{lsp}` for both synaptic weights $w_{ij}(t)^2$ and the energy
  $\sum_{i=1}^m u_i(t)^2 + \rho(t)^2 \le G$.

## Source correspondence

- `Theorem 4.1` (`\label{TMH}`), Step 1: `MHHNNParams.mhhnnWeightBoundSq` (`\eqref{ur}`),
  `MHHNNParams.mhhnnC4` (`\eqref{C4}`), `MHHNNParams.mhhnnSigma` (`\eqref{dr}`),
  `MHHNNParams.mhhnnG` (`\eqref{lsp}`), `MHHNNParams.mhhnnReducedEnergy` (`\eqref{ur}`), and
  `MHHNNParams.mhhnn_eventually_le_G` (`\eqref{lsp}`).
-/

public section

namespace Papers.arxiv_2506_23279

open Finset Real Set

namespace MHHNNParams

variable {m : ℕ} (p : MHHNNParams m)

/-! ### Step 1 of Theorem 4.1 (`\label{TMH}`): Ultimate State Bound (`\eqref{lsp}`) -/

/-- Asymptotic squared synaptic weight bound $1 + \frac{\lambda_{\max}^2 \beta^4}{c_{\min}^2}$
(`\eqref{ur}`). -/
@[expose] noncomputable def mhhnnWeightBoundSq : ℝ :=
  1 + p.lamMax ^ 2 * p.beta ^ 4 / p.cMin ^ 2

lemma mhhnnWeightBoundSq_def :
    p.mhhnnWeightBoundSq = 1 + p.lamMax ^ 2 * p.beta ^ 4 / p.cMin ^ 2 :=
  rfl

lemma mhhnnWeightBoundSq_pos : 0 < p.mhhnnWeightBoundSq := by
  have hc := p.cMin_pos
  dsimp only [mhhnnWeightBoundSq]
  positivity

/-- Uniform constant
$C_4 = m \left(\frac{m \gamma_{\max}^2}{b} + \frac{b}{2}\right)
\left(J_{\max} + m \beta \sqrt{1 + \frac{\lambda_{\max}^2 \beta^4}{c_{\min}^2}}\right)^2
\left(a_{\min} - \frac{1}{2} k \eta_{\max}^2\right)^{-2} \ge 0$ (`\eqref{C4}`, with the
outer factor $m$ from summing the $m$ Young's inequality terms in `\eqref{ur}`). -/
@[expose] noncomputable def mhhnnC4 : ℝ :=
  (m : ℝ) * (((m : ℝ) * p.gammaMax ^ 2 / p.b + p.b / 2) *
    (p.jMax + (m : ℝ) * p.beta * Real.sqrt p.mhhnnWeightBoundSq) ^ 2 /
    (p.aMin - (1 / 2) * p.k * p.etaMax ^ 2) ^ 2)

lemma mhhnnC4_def :
    p.mhhnnC4 =
      (m : ℝ) * (((m : ℝ) * p.gammaMax ^ 2 / p.b + p.b / 2) *
        (p.jMax + (m : ℝ) * p.beta * Real.sqrt p.mhhnnWeightBoundSq) ^ 2 /
        (p.aMin - (1 / 2) * p.k * p.etaMax ^ 2) ^ 2) :=
  rfl

lemma mhhnnC4_nonneg : 0 ≤ p.mhhnnC4 := by
  have hb := p.b_pos; have hd := p.aMin_sub_half_k_etaMax_sq_pos
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  dsimp only [mhhnnC4]
  positivity

/-- Dissipation rate $\sigma = \frac{b}{2} \min\{1 / C_3, 1\} > 0$ (`\eqref{dr}`, matching the
$b/2$ potential dissipation rate from `\eqref{C3}`). -/
@[expose] noncomputable def mhhnnSigma : ℝ :=
  (p.b / 2) * min (1 / p.mhhnnC3) 1

lemma mhhnnSigma_def :
    p.mhhnnSigma = (p.b / 2) * min (1 / p.mhhnnC3) 1 :=
  rfl

lemma mhhnnSigma_pos : 0 < p.mhhnnSigma := by
  have hb := p.b_pos; have hC3 := p.mhhnnC3_pos
  dsimp only [mhhnnSigma]
  positivity

/-- Ultimate state bound $G = 1 + \frac{C_4}{\sigma \min\{C_3, 1\}} > 0$ (`\eqref{lsp}`). -/
@[expose] noncomputable def mhhnnG : ℝ :=
  1 + p.mhhnnC4 / (p.mhhnnSigma * min p.mhhnnC3 1)

lemma mhhnnG_def :
    p.mhhnnG = 1 + p.mhhnnC4 / (p.mhhnnSigma * min p.mhhnnC3 1) :=
  rfl

lemma mhhnnG_pos : 0 < p.mhhnnG := by
  have hC4 := p.mhhnnC4_nonneg; have hsig := p.mhhnnSigma_pos; have hC3 := p.mhhnnC3_pos
  have hmin : 0 < min p.mhhnnC3 1 := lt_min hC3 zero_lt_one
  dsimp only [mhhnnG]
  positivity

/-- Reduced Lyapunov energy $V_{\mathrm{red}}(g) = \sum_{i=1}^m C_3 u_i^2 + \rho^2$
(`\eqref{ur}`). -/
@[expose] noncomputable def mhhnnReducedEnergy (g : MHHNNState m) : ℝ :=
  (∑ i : Fin m, p.mhhnnC3 * (hebbianPotential g i) ^ 2) + (hebbianMemductance g) ^ 2

lemma mhhnnReducedEnergy_def (g : MHHNNState m) :
    p.mhhnnReducedEnergy g =
      (∑ i : Fin m, p.mhhnnC3 * (hebbianPotential g i) ^ 2) + (hebbianMemductance g) ^ 2 :=
  rfl

lemma mhhnnReducedEnergy_nonneg (g : MHHNNState m) : 0 ≤ p.mhhnnReducedEnergy g := by
  have hC3 := p.mhhnnC3_pos.le
  dsimp only [mhhnnReducedEnergy]
  positivity

/-- **Equation `\eqref{lsp}`**: For every initial state $g^0 \in \mathrm{MHHNNState}\;m$, there
exists a finite time $T_g \ge 0$ such that for all $t \ge T_g$,
$$w_{ij}(t)^2 \le 1 + \frac{\lambda_{\max}^2 \beta^4}{c_{\min}^2} \quad \text{and} \quad
\sum_{i=1}^m u_i(t)^2 + \rho(t)^2 \le G.$$ -/
private lemma mhhnn_eventually_bound_aux (g₀ : MHHNNState m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Tg : ℝ, 0 ≤ Tg ∧
      ∀ t : ℝ, Tg ≤ t →
        (∀ i j : Fin m,
          (hebbianWeight (p.mhhnnSemiflow t g₀) i j) ^ 2 ≤ p.mhhnnWeightBoundSq) ∧
        (∑ i : Fin m, (hebbianPotential (p.mhhnnSemiflow t g₀) i) ^ 2) +
          (hebbianMemductance (p.mhhnnSemiflow t g₀)) ^ 2 ≤
          δ + p.mhhnnC4 / (p.mhhnnSigma * min p.mhhnnC3 1) := by
  have _ : Nonempty (Fin m × Fin m) := ⟨(p.firstNeuron, p.firstNeuron)⟩
  let W₀Max : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun ij : Fin m × Fin m ↦ (hebbianWeight g₀ ij.1 ij.2) ^ 2
  have hW₀Max_nonneg : 0 ≤ W₀Max :=
    le_trans (sq_nonneg _)
      (Finset.le_sup' (fun ij : Fin m × Fin m ↦ (hebbianWeight g₀ ij.1 ij.2) ^ 2)
        (Finset.mem_univ (p.firstNeuron, p.firstNeuron)))
  let Tw : ℝ := max 0 ((1 / p.cMin) * Real.log (max W₀Max 1))
  have hTw_nonneg : 0 ≤ Tw := le_max_left 0 _
  have hw_bound : ∀ t : ℝ, Tw ≤ t → ∀ i j : Fin m,
      (hebbianWeight (p.mhhnnSemiflow t g₀) i j) ^ 2 ≤ p.mhhnnWeightBoundSq := by
    intro t ht i j
    have ht0 : 0 ≤ t := hTw_nonneg.trans ht
    have hb := p.mhhnn_weight_sq_bound g₀ i j ht0
    have hw₀_le : (hebbianWeight g₀ i j) ^ 2 ≤ max W₀Max 1 :=
      (Finset.le_sup' (fun ij : Fin m × Fin m ↦ (hebbianWeight g₀ ij.1 ij.2) ^ 2)
        (Finset.mem_univ (i, j))).trans (le_max_left _ _)
    have hexp_le : Real.exp (-p.cMin * t) * max W₀Max 1 ≤ 1 := by
      have hmax_pos : 0 < max W₀Max 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have ht_ge : (1 / p.cMin) * Real.log (max W₀Max 1) ≤ t := (le_max_right 0 _).trans ht
      have hlog_le : Real.log (max W₀Max 1) ≤ p.cMin * t := by
        rwa [one_div_mul_eq_div, div_le_iff₀' p.cMin_pos] at ht_ge
      have hexp : Real.exp (-p.cMin * t) ≤ (max W₀Max 1)⁻¹ := by
        have hneg : -p.cMin * t = -(p.cMin * t) := by ring
        rw [hneg, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hmax_pos,
          ← Real.exp_log hmax_pos]
        exact Real.exp_le_exp.mpr hlog_le
      calc Real.exp (-p.cMin * t) * max W₀Max 1
        _ ≤ (max W₀Max 1)⁻¹ * max W₀Max 1 := mul_le_mul_of_nonneg_right hexp hmax_pos.le
        _ = 1 := inv_mul_cancel₀ hmax_pos.ne'
    have hexp_pos : 0 ≤ Real.exp (-p.cMin * t) := (Real.exp_pos _).le
    dsimp only [mhhnnWeightBoundSq]
    nlinarith
  let V : ℝ → ℝ := fun s ↦ p.mhhnnReducedEnergy (p.mhhnnSemiflow s g₀)
  let V' : ℝ → ℝ := fun s ↦
    (∑ i : Fin m, 2 * p.mhhnnC3 * hebbianPotential (p.mhhnnSemiflow s g₀) i *
      hebbianPotential (p.field (p.mhhnnSemiflow s g₀)) i) +
    2 * hebbianMemductance (p.mhhnnSemiflow s g₀) *
      hebbianMemductance (p.field (p.mhhnnSemiflow s g₀))
  let toFunCLM : MHHNNState m →L[ℝ] (Fin m ⊕ (Fin m × Fin m) ⊕ Unit → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin m ⊕ (Fin m × Fin m) ⊕ Unit → ℝ)).toContinuousLinearMap
  have hV_deriv_ineq : ∀ {T : ℝ}, Tw ≤ T →
      V T ≤ Real.exp (-p.mhhnnSigma * (T - Tw)) * V Tw + p.mhhnnC4 / p.mhhnnSigma := by
    intro T hTwT
    have hcont : ContinuousOn V (Set.Icc Tw T) := by
      have hV_cont : Continuous p.mhhnnReducedEnergy := by
        unfold mhhnnReducedEnergy
        have hu : ∀ i : Fin m, Continuous fun g : MHHNNState m ↦ hebbianPotential g i := fun i ↦
          (continuous_apply (Sum.inl i)).comp
            (WithLp.linearEquiv 2 ℝ _).toContinuousLinearMap.continuous
        have hr : Continuous fun g : MHHNNState m ↦ hebbianMemductance g :=
          (continuous_apply (Sum.inr (Sum.inr ()))).comp
            (WithLp.linearEquiv 2 ℝ _).toContinuousLinearMap.continuous
        fun_prop
      exact hV_cont.comp_continuousOn
        ((p.continuousOn_mhhnnSemiflow_Icc g₀ (hTw_nonneg.trans hTwT)).mono
          (Set.Icc_subset_Icc_left hTw_nonneg))
    have hderiv : ∀ s ∈ Set.Ico Tw T, HasDerivWithinAt V (V' s) (Set.Ici s) s := by
      intro s hs
      have hy := p.hasDerivWithinAt_mhhnnSemiflow_Ici g₀ (hTw_nonneg.trans hs.1)
      have hu : ∀ i : Fin m, HasDerivWithinAt
          (fun τ ↦ hebbianPotential (p.mhhnnSemiflow τ g₀) i)
          (hebbianPotential (p.field (p.mhhnnSemiflow s g₀)) i) (Set.Ici s) s := fun i ↦
        ((ContinuousLinearMap.proj (Sum.inl i)).comp
          toFunCLM).hasFDerivAt.comp_hasDerivWithinAt s hy
      have hr : HasDerivWithinAt
          (fun τ ↦ hebbianMemductance (p.mhhnnSemiflow τ g₀))
          (hebbianMemductance (p.field (p.mhhnnSemiflow s g₀))) (Set.Ici s) s :=
        ((ContinuousLinearMap.proj (Sum.inr (Sum.inr ()))).comp
          toFunCLM).hasFDerivAt.comp_hasDerivWithinAt s hy
      have hsum_u : HasDerivWithinAt
          (fun τ ↦ ∑ i : Fin m, p.mhhnnC3 * (hebbianPotential (p.mhhnnSemiflow τ g₀) i) ^ 2)
          (∑ i : Fin m, 2 * p.mhhnnC3 * hebbianPotential (p.mhhnnSemiflow s g₀) i *
            hebbianPotential (p.field (p.mhhnnSemiflow s g₀)) i) (Set.Ici s) s := by
        have hfun : (fun τ ↦ ∑ i ∈ Finset.univ,
            p.mhhnnC3 * (hebbianPotential (p.mhhnnSemiflow τ g₀) i) ^ 2) =
            ∑ i ∈ Finset.univ, fun τ ↦
              p.mhhnnC3 * (hebbianPotential (p.mhhnnSemiflow τ g₀) i) ^ 2 := by
          ext τ; simp
        rw [hfun]
        refine HasDerivWithinAt.sum fun i _ ↦ ?_
        convert ((hu i).mul (hu i)).const_mul p.mhhnnC3 using 1
        · ext τ; simp [sq]
        · ring
      have hr_sq : HasDerivWithinAt (fun τ ↦ (hebbianMemductance (p.mhhnnSemiflow τ g₀)) ^ 2)
          (2 * hebbianMemductance (p.mhhnnSemiflow s g₀) *
            hebbianMemductance (p.field (p.mhhnnSemiflow s g₀))) (Set.Ici s) s := by
        convert hr.mul hr using 1
        · ext τ; simp [sq]
        · ring
      exact hsum_u.add hr_sq
    have hineq : ∀ s ∈ Set.Ico Tw T, V' s + p.mhhnnSigma * V s ≤ p.mhhnnC4 := by
      intro s hs
      let u := hebbianPotential (p.mhhnnSemiflow s g₀)
      let w := hebbianWeight (p.mhhnnSemiflow s g₀)
      let r := hebbianMemductance (p.mhhnnSemiflow s g₀)
      have hC3 := p.mhhnnC3_pos
      have hb := p.b_pos
      have hk := p.k_pos
      have hd := p.aMin_sub_half_k_etaMax_sq_pos
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have := p.two_le_m; exact_mod_cast (by omega : 0 < m)
      have hcoup_nonneg : 0 ≤ ∑ i : Fin m, u i * ∑ j : Fin m, (u i - u j) :=
        sum_mul_sum_sub_nonneg u
      let B_coeff : ℝ := p.jMax + (m : ℝ) * p.beta * Real.sqrt p.mhhnnWeightBoundSq
      have hB_nonneg : 0 ≤ B_coeff := by
        have := p.jMax_nonneg; have := p.beta_pos.le; dsimp only [B_coeff]; positivity
      have hu_i : ∀ i : Fin m,
          2 * p.mhhnnC3 * u i * (-p.a i * u i +
            (∑ j : Fin m, w i j * p.f j (u j)) +
            p.k * hebbianWindow (p.eta i) r * u i + p.J i) ≤
          -p.mhhnnC3 * (p.aMin - (1 / 2) * p.k * p.etaMax ^ 2) * (u i) ^ 2 +
            p.mhhnnC3 * B_coeff ^ 2 / (p.aMin - (1 / 2) * p.k * p.etaMax ^ 2) := by
        intro i
        have hai : -p.a i * (u i) ^ 2 ≤ -p.aMin * (u i) ^ 2 := by
          have := p.aMin_le i; nlinarith [sq_nonneg (u i)]
        have hwin_i : hebbianWindow (p.eta i) r ≤ (1 / 2) * p.etaMax ^ 2 := by
          have h1 := hebbianWindow_le_half_sq_sub_half_sq (p.eta i) r
          have h2 : (p.eta i) ^ 2 ≤ p.etaMax ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_pos (p.eta_pos i), abs_of_pos p.etaMax_pos]
              exact p.eta_le_etaMax i)
          nlinarith [sq_nonneg r]
        have hwin : p.k * hebbianWindow (p.eta i) r * (u i) ^ 2 ≤
            (1 / 2) * p.k * p.etaMax ^ 2 * (u i) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hwin_i (sq_nonneg (u i))) hk.le
          linarith
        have hlin_abs : 2 * p.mhhnnC3 * u i *
            ((∑ j : Fin m, w i j * p.f j (u j)) + p.J i) ≤
            2 * p.mhhnnC3 * B_coeff * |u i| := by
          have hsum_abs : |(∑ j : Fin m, w i j * p.f j (u j)) + p.J i| ≤ B_coeff := by
            calc |(∑ j : Fin m, w i j * p.f j (u j)) + p.J i|
              _ ≤ |∑ j : Fin m, w i j * p.f j (u j)| + |p.J i| := abs_add_le _ _
              _ ≤ (∑ j : Fin m, |w i j * p.f j (u j)|) + p.jMax :=
                add_le_add (Finset.abs_sum_le_sum_abs _ _) (p.abs_J_le_jMax i)
              _ ≤ (∑ _j : Fin m, Real.sqrt p.mhhnnWeightBoundSq * p.beta) + p.jMax := by
                gcongr with j _
                rw [abs_mul]
                have hwj_abs : |w i j| ≤ Real.sqrt p.mhhnnWeightBoundSq := by
                  have hsq_j : |w i j| ^ 2 ≤ p.mhhnnWeightBoundSq := by
                    rw [sq_abs]; exact hw_bound s hs.1 i j
                  calc |w i j|
                    _ = Real.sqrt (|w i j| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
                    _ ≤ Real.sqrt p.mhhnnWeightBoundSq := Real.sqrt_le_sqrt hsq_j
                exact mul_le_mul hwj_abs (p.abs_f_le j (u j)) (abs_nonneg _)
                  (Real.sqrt_nonneg _)
              _ = B_coeff := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  B_coeff]
                ring
          calc 2 * p.mhhnnC3 * u i * ((∑ j : Fin m, w i j * p.f j (u j)) + p.J i)
            _ ≤ |2 * p.mhhnnC3 * u i * ((∑ j : Fin m, w i j * p.f j (u j)) + p.J i)| :=
              le_abs_self _
            _ = 2 * p.mhhnnC3 * |(∑ j : Fin m, w i j * p.f j (u j)) + p.J i| * |u i| := by
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * p.mhhnnC3)]; ring
            _ ≤ 2 * p.mhhnnC3 * B_coeff * |u i| := by gcongr
        set D := p.aMin - (1 / 2) * p.k * p.etaMax ^ 2
        have hsq : 0 ≤ (D * |u i| - B_coeff) ^ 2 := sq_nonneg _
        have hu2 : |u i| ^ 2 = (u i) ^ 2 := sq_abs (u i)
        have hmul := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hd.le)
        have hc1 : D ^ 2 * D⁻¹ = D := by field_simp [hd.ne']
        have hc2 : 2 * D * B_coeff * D⁻¹ = 2 * B_coeff := by field_simp [hd.ne']
        have hexp :
            (D * |u i| - B_coeff) ^ 2 * D⁻¹ =
            D * (u i) ^ 2 + B_coeff ^ 2 * D⁻¹ - 2 * B_coeff * |u i| := by
          rw [← hu2]
          linear_combination (|u i| ^ 2) * hc1 - |u i| * hc2
        have hyoung : 2 * p.mhhnnC3 * B_coeff * |u i| ≤
            p.mhhnnC3 * D * (u i) ^ 2 + p.mhhnnC3 * B_coeff ^ 2 / D := by
          rw [div_eq_mul_inv]
          have h1 := mul_le_mul_of_nonneg_left (show 2 * B_coeff * |u i| ≤
            D * (u i) ^ 2 + B_coeff ^ 2 * D⁻¹ by linarith) hC3.le
          linarith
        have hid : 2 * p.mhhnnC3 * u i * (-p.a i * u i +
            (∑ j : Fin m, w i j * p.f j (u j)) +
            p.k * hebbianWindow (p.eta i) r * u i + p.J i) =
            2 * p.mhhnnC3 *
                (-p.a i * (u i) ^ 2 + p.k * hebbianWindow (p.eta i) r * (u i) ^ 2) +
              2 * p.mhhnnC3 * u i * ((∑ j : Fin m, w i j * p.f j (u j)) + p.J i) := by ring
        have h1 := mul_le_mul_of_nonneg_left
          (add_le_add hai hwin) (by positivity : 0 ≤ 2 * p.mhhnnC3)
        have hD_alg :
            2 * p.mhhnnC3 * (-p.aMin * (u i) ^ 2 + (1 / 2) * p.k * p.etaMax ^ 2 * (u i) ^ 2) +
              p.mhhnnC3 * D * (u i) ^ 2 = -p.mhhnnC3 * D * (u i) ^ 2 := by
          dsimp only [D]; ring
        linarith
      have hr_term : 2 * r * ((∑ i : Fin m, p.gamma i * u i) - p.b * r) ≤
          ((m : ℝ) * p.gammaMax ^ 2 / p.b) * (∑ i : Fin m, (u i) ^ 2) - p.b * r ^ 2 := by
        have hsum_eq : 2 * r * (∑ i : Fin m, p.gamma i * u i) =
            ∑ i : Fin m, 2 * p.gamma i * u i * r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hsplit : p.b * r ^ 2 = ∑ _i : Fin m, (p.b / (m : ℝ)) * r ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
        have hpair : ∑ i : Fin m, 2 * p.gamma i * u i * r ≤
            ∑ i : Fin m, (((m : ℝ) * p.gammaMax ^ 2 / p.b) * (u i) ^ 2 +
              (p.b / (m : ℝ)) * r ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsq : 0 ≤ ((m : ℝ) * p.gamma i * u i - p.b * r) ^ 2 := sq_nonneg _
          have hmul := mul_le_mul_of_nonneg_right hsq
            (inv_nonneg.mpr (by positivity : 0 ≤ (m : ℝ) * p.b))
          have hc1 : ((m : ℝ) * p.gamma i) ^ 2 * ((m : ℝ) * p.b)⁻¹ =
              (m : ℝ) * (p.gamma i) ^ 2 / p.b := by field_simp [hm_pos.ne', hb.ne']
          have hc2 : p.b ^ 2 * ((m : ℝ) * p.b)⁻¹ = p.b / (m : ℝ) := by
            field_simp [hm_pos.ne', hb.ne']
          have hc3 : 2 * ((m : ℝ) * p.gamma i) * p.b * ((m : ℝ) * p.b)⁻¹ = 2 * p.gamma i := by
            field_simp [hm_pos.ne', hb.ne']
          have hexp :
              ((m : ℝ) * p.gamma i * u i - p.b * r) ^ 2 * ((m : ℝ) * p.b)⁻¹ =
              (m : ℝ) * (p.gamma i) ^ 2 / p.b * (u i) ^ 2 + p.b / (m : ℝ) * r ^ 2 -
                2 * p.gamma i * u i * r := by
            linear_combination ((u i) ^ 2) * hc1 + (r ^ 2) * hc2 - (u i * r) * hc3
          have hgam := p.gamma_sq_le_gammaMax_sq i
          have hgam_le : (m : ℝ) * (p.gamma i) ^ 2 / p.b ≤ (m : ℝ) * p.gammaMax ^ 2 / p.b := by
            gcongr
          have hgam_mul := mul_le_mul_of_nonneg_right hgam_le (sq_nonneg (u i))
          linarith
        rw [Finset.sum_add_distrib, ← hsplit, ← Finset.mul_sum] at hpair
        linarith [show 2 * r * ((∑ i : Fin m, p.gamma i * u i) - p.b * r) =
          2 * r * (∑ i : Fin m, p.gamma i * u i) - 2 * p.b * r ^ 2 by ring]
      have h_u_decomp :
          (∑ i : Fin m,
            2 * p.mhhnnC3 * u i * hebbianPotential (p.field (p.mhhnnSemiflow s g₀)) i) =
          (∑ i : Fin m, 2 * p.mhhnnC3 * u i * (-p.a i * u i +
            (∑ j : Fin m, w i j * p.f j (u j)) +
            p.k * hebbianWindow (p.eta i) r * u i + p.J i)) -
          2 * p.mhhnnC3 * p.P * (∑ i : Fin m, u i * ∑ j : Fin m, (u i - u j)) := by
        simp only [hebbianPotential_field, u, w, r]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hcoup_drop :
          0 ≤ 2 * p.mhhnnC3 * p.P * (∑ i : Fin m, u i * ∑ j : Fin m, (u i - u j)) := by
        have := p.P_pos.le; positivity
      have hsum_u_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hu_i i
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum] at hsum_u_le
      have hC3_id : p.mhhnnC3 * (p.aMin - (1 / 2) * p.k * p.etaMax ^ 2) =
          (m : ℝ) * p.gammaMax ^ 2 / p.b + (1 / 2) * p.b :=
        div_mul_cancel₀ _ hd.ne'
      have hC4_eq :
          (m : ℝ) * (p.mhhnnC3 * B_coeff ^ 2 / (p.aMin - (1 / 2) * p.k * p.etaMax ^ 2)) =
          p.mhhnnC4 := by
        dsimp only [mhhnnC4, mhhnnC3, B_coeff]
        field_simp [hb.ne', hd.ne']
      have hV'_le : V' s ≤ -(p.b / 2) * (∑ i : Fin m, (u i) ^ 2) - p.b * r ^ 2 + p.mhhnnC4 := by
        dsimp only [V']
        rw [h_u_decomp]
        simp only [hebbianMemductance_field, u, r]
        have hcoeff : (-p.mhhnnC3 * (p.aMin - (1 / 2) * p.k * p.etaMax ^ 2)) +
            (m : ℝ) * p.gammaMax ^ 2 / p.b = -(p.b / 2) := by
          linarith
        have hcomb_u :
            (-p.mhhnnC3 * (p.aMin - (1 / 2) * p.k * p.etaMax ^ 2)) * (∑ i : Fin m, (u i) ^ 2) +
            ((m : ℝ) * p.gammaMax ^ 2 / p.b) * (∑ i : Fin m, (u i) ^ 2) =
            -(p.b / 2) * (∑ i : Fin m, (u i) ^ 2) := by
          rw [← add_mul, hcoeff]
        linarith
      have hsig_u : p.mhhnnSigma * (∑ i : Fin m, p.mhhnnC3 * (u i) ^ 2) ≤
          (p.b / 2) * (∑ i : Fin m, (u i) ^ 2) := by
        have hsig1 : p.mhhnnSigma ≤ (p.b / 2) * (1 / p.mhhnnC3) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        have hsig2 : p.mhhnnSigma * p.mhhnnC3 ≤ p.b / 2 := by
          rw [mul_one_div] at hsig1
          exact (le_div_iff₀ hC3).mp hsig1
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have : p.mhhnnSigma * (p.mhhnnC3 * (u i) ^ 2) =
            (p.mhhnnSigma * p.mhhnnC3) * (u i) ^ 2 := by
          ring
        rw [this]
        nlinarith [sq_nonneg (u i)]
      have hsig_r : p.mhhnnSigma * r ^ 2 ≤ p.b * r ^ 2 := by
        have hsig1 : p.mhhnnSigma ≤ p.b / 2 := by
          have := mul_le_mul_of_nonneg_left
            (min_le_right (1 / p.mhhnnC3) 1) (by positivity : 0 ≤ p.b / 2)
          rwa [mul_one] at this
        have hsig2 : p.mhhnnSigma ≤ p.b := by linarith
        exact mul_le_mul_of_nonneg_right hsig2 (sq_nonneg r)
      dsimp only [V, mhhnnReducedEnergy]
      linarith
    exact ODE.gronwall_decay_of_hasDerivWithinAt p.mhhnnSigma_pos p.mhhnnC4_nonneg hTwT
      hcont hderiv hineq T ⟨hTwT, le_rfl⟩
  let minC3 : ℝ := min p.mhhnnC3 1
  have hminC3_pos : 0 < minC3 := lt_min p.mhhnnC3_pos zero_lt_one
  let α : ℝ := V Tw / minC3
  have hα_nonneg : 0 ≤ α := div_nonneg (p.mhhnnReducedEnergy_nonneg _) hminC3_pos.le
  let Tg : ℝ := Tw + max 0 ((1 / p.mhhnnSigma) * Real.log (max (α / δ) 1))
  have hTg_ge_Tw : Tw ≤ Tg := by
    dsimp only [Tg]
    linarith [le_max_left (0 : ℝ) ((1 / p.mhhnnSigma) * Real.log (max (α / δ) 1))]
  refine ⟨Tg, hTw_nonneg.trans hTg_ge_Tw, fun t ht ↦ ⟨hw_bound t (hTg_ge_Tw.trans ht), ?_⟩⟩
  have hVT := hV_deriv_ineq (hTg_ge_Tw.trans ht)
  have hlow : minC3 * ((∑ i : Fin m, (hebbianPotential (p.mhhnnSemiflow t g₀) i) ^ 2) +
      (hebbianMemductance (p.mhhnnSemiflow t g₀)) ^ 2) ≤ V t := by
    dsimp only [V, mhhnnReducedEnergy, minC3]
    rw [mul_add, Finset.mul_sum]
    have hu_le :
        (∑ i : Fin m, min p.mhhnnC3 1 * (hebbianPotential (p.mhhnnSemiflow t g₀) i) ^ 2) ≤
        ∑ i : Fin m, p.mhhnnC3 * (hebbianPotential (p.mhhnnSemiflow t g₀) i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hr_le : min p.mhhnnC3 1 * (hebbianMemductance (p.mhhnnSemiflow t g₀)) ^ 2 ≤
        (hebbianMemductance (p.mhhnnSemiflow t g₀)) ^ 2 := by
      nlinarith [sq_nonneg (hebbianMemductance (p.mhhnnSemiflow t g₀)),
        min_le_right p.mhhnnC3 1]
    linarith
  have hdiv : ((∑ i : Fin m, (hebbianPotential (p.mhhnnSemiflow t g₀) i) ^ 2) +
      (hebbianMemductance (p.mhhnnSemiflow t g₀)) ^ 2) ≤
      Real.exp (-p.mhhnnSigma * (t - Tw)) * α + p.mhhnnC4 / (p.mhhnnSigma * minC3) := by
    have hmul_le : minC3 * ((∑ i : Fin m, (hebbianPotential (p.mhhnnSemiflow t g₀) i) ^ 2) +
        (hebbianMemductance (p.mhhnnSemiflow t g₀)) ^ 2) ≤
        minC3 * (Real.exp (-p.mhhnnSigma * (t - Tw)) * α +
          p.mhhnnC4 / (p.mhhnnSigma * minC3)) := by
      calc minC3 * ((∑ i : Fin m, (hebbianPotential (p.mhhnnSemiflow t g₀) i) ^ 2) +
            (hebbianMemductance (p.mhhnnSemiflow t g₀)) ^ 2)
        _ ≤ V t := hlow
        _ ≤ Real.exp (-p.mhhnnSigma * (t - Tw)) * V Tw + p.mhhnnC4 / p.mhhnnSigma := hVT
        _ = minC3 * (Real.exp (-p.mhhnnSigma * (t - Tw)) * α +
              p.mhhnnC4 / (p.mhhnnSigma * minC3)) := by
          dsimp only [α]; field_simp [hminC3_pos.ne', p.mhhnnSigma_pos.ne']
    exact le_of_mul_le_mul_left hmul_le hminC3_pos
  have hexp_le : Real.exp (-p.mhhnnSigma * (t - Tw)) * α ≤ δ := by
    have hmax_pos : 0 < max (α / δ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have ht_ge : (1 / p.mhhnnSigma) * Real.log (max (α / δ) 1) ≤ t - Tw := by
      have : max 0 ((1 / p.mhhnnSigma) * Real.log (max (α / δ) 1)) ≤ t - Tw := by
        dsimp only [Tg] at ht; linarith
      exact (le_max_right 0 _).trans this
    have hlog_le : Real.log (max (α / δ) 1) ≤ p.mhhnnSigma * (t - Tw) := by
      rwa [one_div_mul_eq_div, div_le_iff₀' p.mhhnnSigma_pos] at ht_ge
    have hexp : Real.exp (-p.mhhnnSigma * (t - Tw)) ≤ (max (α / δ) 1)⁻¹ := by
      have hneg : -p.mhhnnSigma * (t - Tw) = -(p.mhhnnSigma * (t - Tw)) := by ring
      rw [hneg, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hmax_pos, ← Real.exp_log hmax_pos]
      exact Real.exp_le_exp.mpr hlog_le
    have hα_le : α ≤ δ * max (α / δ) 1 := by
      have h1 : α / δ ≤ max (α / δ) 1 := le_max_left _ _
      have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
      rwa [mul_div_cancel₀ α hδ.ne'] at h2
    calc Real.exp (-p.mhhnnSigma * (t - Tw)) * α
      _ ≤ (max (α / δ) 1)⁻¹ * (δ * max (α / δ) 1) :=
        mul_le_mul hexp hα_le hα_nonneg (inv_nonneg.mpr hmax_pos.le)
      _ = δ := by field_simp [hmax_pos.ne']
  dsimp only [minC3] at hdiv ⊢
  linarith

/-- **Equation `\eqref{lsp}`**: For every initial state $g^0 \in \mathrm{MHHNNState}\;m$, there
exists a finite time $T_g \ge 0$ such that for all $t \ge T_g$,
$$w_{ij}(t)^2 \le 1 + \frac{\lambda_{\max}^2 \beta^4}{c_{\min}^2} \quad \text{and} \quad
\sum_{i=1}^m u_i(t)^2 + \rho(t)^2 \le G.$$ -/
theorem mhhnn_eventually_le_G (g₀ : MHHNNState m) :
    ∃ Tg : ℝ, 0 ≤ Tg ∧
      ∀ t : ℝ, Tg ≤ t →
        (∀ i j : Fin m,
          (hebbianWeight (p.mhhnnSemiflow t g₀) i j) ^ 2 ≤ p.mhhnnWeightBoundSq) ∧
        (∑ i : Fin m, (hebbianPotential (p.mhhnnSemiflow t g₀) i) ^ 2) +
          (hebbianMemductance (p.mhhnnSemiflow t g₀)) ^ 2 ≤ p.mhhnnG := by
  simpa [mhhnnG_def] using p.mhhnn_eventually_bound_aux g₀ zero_lt_one

/-- **Strict Asymptotic Ultimate Bound (`\eqref{lsp}`)**: For every initial state
$g^0 \in \mathrm{MHHNNState}\;m$, $t \mapsto \sum_{i=1}^m u_i(t)^2 + \rho(t)^2$ is eventually
bounded above as $t \to \infty$ and satisfies
$$\limsup_{t \to \infty} \left(\sum_{i=1}^m u_i(t)^2 + \rho(t)^2\right) < G.$$ -/
theorem mhhnn_limsup_lt_G (g₀ : MHHNNState m) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun t : ℝ ↦
          (∑ i : Fin m, (hebbianPotential (p.mhhnnSemiflow t g₀) i) ^ 2) +
            (hebbianMemductance (p.mhhnnSemiflow t g₀)) ^ 2) ∧
      Filter.limsup
          (fun t : ℝ ↦
            (∑ i : Fin m, (hebbianPotential (p.mhhnnSemiflow t g₀) i) ^ 2) +
              (hebbianMemductance (p.mhhnnSemiflow t g₀)) ^ 2)
          Filter.atTop < p.mhhnnG := by
  obtain ⟨Tg, _, hTg⟩ := p.mhhnn_eventually_bound_aux g₀ (by norm_num : (0 : ℝ) < 1 / 2)
  let f : ℝ → ℝ := fun t ↦
    (∑ i : Fin m, (hebbianPotential (p.mhhnnSemiflow t g₀) i) ^ 2) +
      (hebbianMemductance (p.mhhnnSemiflow t g₀)) ^ 2
  have hbound : 1 / 2 + p.mhhnnC4 / (p.mhhnnSigma * min p.mhhnnC3 1) < p.mhhnnG := by
    dsimp only [mhhnnG]; linarith
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f := by
    refine ⟨p.mhhnnG, Filter.eventually_map.mpr ?_⟩
    filter_upwards [Filter.eventually_ge_atTop Tg] with t ht
    exact (hTg t ht).2.trans hbound.le
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop f :=
    ⟨0, Filter.Eventually.of_forall (p := fun t : ℝ ↦ f t ≥ 0) fun t ↦ by
      dsimp only [f]
      positivity⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f :=
    hbdd_below.isCoboundedUnder_le
  refine ⟨hbdd, ?_⟩
  have hlim_le : Filter.limsup f Filter.atTop ≤
      1 / 2 + p.mhhnnC4 / (p.mhhnnSigma * min p.mhhnnC3 1) :=
    Filter.limsup_le_of_le hcobdd <| by
      filter_upwards [Filter.eventually_ge_atTop Tg] with t ht
      exact (hTg t ht).2
  exact lt_of_le_of_lt hlim_le hbound

end MHHNNParams

end Papers.arxiv_2506_23279
