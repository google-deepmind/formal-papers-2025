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

public import «Papers».arxiv_2506_23279.Defs
public import «Papers».arxiv_2506_23279.Lipschitz
public import PaperLib.Analysis.ODE.QuadraticLyapunovSemiflow
public import PaperLib.Dynamics.Semigroup.Defs
public import PaperLib.Dynamics.Semigroup.GlobalAttractor
public import PaperLib.Dynamics.Semigroup.OmegaLimit

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Global Dissipativity and Compact Global Attractor for mHNN

This module formalizes Section 2 of Yuncheng You, *Approximate Synchronization of Memristive
Hopfield Neural Networks* (`arXiv:2506.23279v1`):

1. **Global existence, uniqueness, and a priori dissipative bound (`Theorem 2.1`, `\label{T1}`)**:
   `MHNNParams.mhnnC1`, `MHNNParams.mhnnC2`, `MHNNParams.mhnnMu`,
   `MHNNParams.mhnnDissipativeODE`, `MHNNParams.mhnnSemiflow`,
   `MHNNParams.existsUnique_globalForward_mhnn`, `MHNNParams.isContinuousSemigroup_mhnnSemiflow`,
   `MHNNParams.mhnn_energy_decay_bound`, and `MHNNParams.mhnn_norm_sq_bound` (`\eqref{dse}`).
2. **Absorbing ball, asymptotic bound, and compact global attractor (`Theorem 2.2`, `\label{T2}`)**:
   `MHNNParams.mhnnQ` (`\eqref{K}`), `MHNNParams.mhnnAbsorbingBall` (`\eqref{Br}`),
   `MHNNParams.mhnnAbsorptionTime` (`\eqref{TB}`), `MHNNParams.mhnn_limsup_norm_sq_lt_Q`
   (`\eqref{lsp}`), `MHNNParams.isAbsorbingSet_mhnnAbsorbingBall`,
   `MHNNParams.isUltimatelyDissipative_mhnnSemiflow`,
   `MHNNParams.isAsymptoticallySmooth_mhnnSemiflow`,
   `MHNNParams.isCompactGlobalAttractor_mhnnOmegaLimit` ($\mathscr{A} = \omega(B^*)$), and
   `MHNNParams.eq_mhnnOmegaLimit_of_isCompactGlobalAttractor`.
3. **Non-degenerate witness**: `sampleMHNNParams_dissipative_witness`.

## Main declarations

- `Papers.«arxiv-2506.23279».MHNNParams.mhnnDissipativeODE`: bundled quadratic Lyapunov dissipative
  autonomous ODE structure (`ODE.DissipativeAutonomousODE`) for `p.field`.
- `Papers.«arxiv-2506.23279».MHNNParams.mhnnSemiflow`,
  `Papers.«arxiv-2506.23279».MHNNParams.existsUnique_globalForward_mhnn`: global forward solution
  semiflow of `\eqref{pb}` (`Theorem 2.1`, `\label{T1}`).
- `Papers.«arxiv-2506.23279».MHNNParams.mhnn_norm_sq_bound`: global dissipative bound `\eqref{dse}`.
- `Papers.«arxiv-2506.23279».MHNNParams.mhnn_limsup_norm_sq_lt_Q`: asymptotic norm-squared limsup
  bound `\eqref{lsp}`.
- `Papers.«arxiv-2506.23279».MHNNParams.isAbsorbingSet_mhnnAbsorbingBall`,
  `Papers.«arxiv-2506.23279».MHNNParams.isCompactGlobalAttractor_mhnnOmegaLimit`,
  `Papers.«arxiv-2506.23279».MHNNParams.eq_mhnnOmegaLimit_of_isCompactGlobalAttractor`: bounded
  absorbing ball $B^*$ and unique compact global attractor $\mathscr{A} = \omega(B^*)$
  (`Theorem 2.2`, `\label{T2}`).
- `Papers.«arxiv-2506.23279».sampleMHNNParams_dissipative_witness`: concrete non-degenerate
  dissipativity and global attractor witness on `sampleMHNNParams`.

## Source correspondence

- `Theorem 2.1` (`\label{T1}`): `MHNNParams.existsUnique_globalForward_mhnn`,
  `MHNNParams.mhnnSemiflow`, `MHNNParams.mhnn_norm_sq_bound` (`\eqref{dse}`).
- `Theorem 2.2` (`\label{T2}`): `MHNNParams.mhnnQ` (`\eqref{K}`),
  `MHNNParams.mhnn_limsup_norm_sq_lt_Q` (`\eqref{lsp}`),
  `MHNNParams.mhnnAbsorbingBall` (`\eqref{Br}`), `MHNNParams.mhnnAbsorptionTime` (`\eqref{TB}`),
  `MHNNParams.isAbsorbingSet_mhnnAbsorbingBall`,
  `MHNNParams.isCompactGlobalAttractor_mhnnOmegaLimit`,
  `MHNNParams.eq_mhnnOmegaLimit_of_isCompactGlobalAttractor`.
-/

public section

open Filter Finset Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2506_23279

/-! ### Section 2: Global Dissipativity and Compact Global Attractor of mHNN -/

namespace MHNNParams

variable {m : ℕ} (p : MHNNParams m)

/-- Scaling constant $C_1 = \frac{1}{a - k}\left(\frac{m \gamma_{\max}^2}{b} + b\right) > 0$
(`\eqref{C1}`). -/
@[expose] noncomputable def mhnnC1 : ℝ :=
  1 / (p.aMin - p.k) * ((m : ℝ) * p.gammaMax ^ 2 / p.b + p.b)

lemma mhnnC1_def : p.mhnnC1 = 1 / (p.aMin - p.k) * ((m : ℝ) * p.gammaMax ^ 2 / p.b + p.b) :=
  rfl

lemma mhnnC1_pos : 0 < p.mhnnC1 := by
  have hak := p.aMin_sub_k_pos
  have hb := p.b_pos
  have hgam := p.gammaMax_nonneg
  dsimp only [mhnnC1]
  positivity

/-- Uniform source constant
$C_2 = \left(\frac{m \gamma_{\max}^2}{b} + b\right) \frac{m (m W \beta + J)^2}{(a - k)^2} \ge 0$
(`\eqref{C2}`). -/
@[expose] noncomputable def mhnnC2 : ℝ :=
  ((m : ℝ) * p.gammaMax ^ 2 / p.b + p.b) *
    ((m : ℝ) * ((m : ℝ) * p.wMax * p.beta + p.jMax) ^ 2 / (p.aMin - p.k) ^ 2)

lemma mhnnC2_def :
    p.mhnnC2 = ((m : ℝ) * p.gammaMax ^ 2 / p.b + p.b) *
      ((m : ℝ) * ((m : ℝ) * p.wMax * p.beta + p.jMax) ^ 2 / (p.aMin - p.k) ^ 2) :=
  rfl

lemma mhnnC2_nonneg : 0 ≤ p.mhnnC2 := by
  have hak := p.aMin_sub_k_pos
  have hb := p.b_pos
  have hgam := p.gammaMax_nonneg
  dsimp only [mhnnC2]
  positivity

/-- Dissipation exponent $\mu = b \min \{1 / C_1, 1\} > 0$ (`\eqref{mu}`). -/
@[expose] noncomputable def mhnnMu : ℝ :=
  p.b * min (1 / p.mhnnC1) 1

lemma mhnnMu_def : p.mhnnMu = p.b * min (1 / p.mhnnC1) 1 := rfl

lemma mhnnMu_pos : 0 < p.mhnnMu := by
  have hb := p.b_pos
  have hc1 := p.mhnnC1_pos
  dsimp only [mhnnMu]
  positivity

/-- Absorbing ball radius squared $Q = 1 + \frac{C_2}{\mu \min \{C_1, 1\}}$ (`\eqref{K}`). -/
@[expose] noncomputable def mhnnQ : ℝ :=
  1 + p.mhnnC2 / (p.mhnnMu * min p.mhnnC1 1)

lemma mhnnQ_def : p.mhnnQ = 1 + p.mhnnC2 / (p.mhnnMu * min p.mhnnC1 1) := rfl

lemma one_le_mhnnQ : 1 ≤ p.mhnnQ := by
  have hc1 := p.mhnnC1_pos
  have hc2 := p.mhnnC2_nonneg
  have hmu := p.mhnnMu_pos
  have hmin : 0 < min p.mhnnC1 1 := lt_min hc1 zero_lt_one
  have hdiv : 0 ≤ p.mhnnC2 / (p.mhnnMu * min p.mhnnC1 1) := by positivity
  dsimp only [mhnnQ]
  linarith

lemma mhnnQ_pos : 0 < p.mhnnQ :=
  lt_of_lt_of_le zero_lt_one p.one_le_mhnnQ

/-- Scaled Lyapunov energy $V(g) = \sum_{i=1}^m C_1 u_i^2 + \rho^2$ (`\eqref{ur}`). -/
@[expose] noncomputable def mhnnEnergy (g : MHNNState m) : ℝ :=
  (∑ i : Fin m, p.mhnnC1 * (neuronPotential g i) ^ 2) + (memductance g) ^ 2

lemma mhnnEnergy_def (g : MHNNState m) :
    p.mhnnEnergy g = (∑ i : Fin m, p.mhnnC1 * (neuronPotential g i) ^ 2) + (memductance g) ^ 2 :=
  rfl

/-- Orbital derivative $\dot{V}(g)$ of `mhnnEnergy` along `p.field`. -/
@[expose] noncomputable def mhnnEnergyDeriv (g : MHNNState m) : ℝ :=
  2 * ((∑ i : Fin m, p.mhnnC1 * neuronPotential g i * neuronPotential (p.field g) i) +
    memductance g * memductance (p.field g))

lemma mhnnEnergyDeriv_def (g : MHNNState m) :
    p.mhnnEnergyDeriv g =
      2 * ((∑ i : Fin m, p.mhnnC1 * neuronPotential g i * neuronPotential (p.field g) i) +
        memductance g * memductance (p.field g)) :=
  rfl

lemma continuous_mhnnEnergy : Continuous p.mhnnEnergy := by
  unfold mhnnEnergy neuronPotential memductance
  fun_prop

lemma min_mhnnC1_one_mul_norm_sq_le_mhnnEnergy (g : MHNNState m) :
    min p.mhnnC1 1 * ‖g‖ ^ 2 ≤ p.mhnnEnergy g := by
  rw [norm_sq_mhnnState, mhnnEnergy]
  have hmin1 : min p.mhnnC1 1 ≤ p.mhnnC1 := min_le_left _ _
  have hmin2 : min p.mhnnC1 1 ≤ 1 := min_le_right _ _
  have hsum : min p.mhnnC1 1 * ∑ i : Fin m, (neuronPotential g i) ^ 2 ≤
      ∑ i : Fin m, p.mhnnC1 * (neuronPotential g i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right hmin1 (sq_nonneg _)
  have hrho : min p.mhnnC1 1 * (memductance g) ^ 2 ≤ (memductance g) ^ 2 := by
    nlinarith [sq_nonneg (memductance g)]
  linarith

lemma mhnnEnergy_le_max_mhnnC1_one_mul_norm_sq (g : MHNNState m) :
    p.mhnnEnergy g ≤ max p.mhnnC1 1 * ‖g‖ ^ 2 := by
  rw [norm_sq_mhnnState, mhnnEnergy]
  have hmax1 : p.mhnnC1 ≤ max p.mhnnC1 1 := le_max_left _ _
  have hmax2 : 1 ≤ max p.mhnnC1 1 := le_max_right _ _
  have hsum : ∑ i : Fin m, p.mhnnC1 * (neuronPotential g i) ^ 2 ≤
      max p.mhnnC1 1 * ∑ i : Fin m, (neuronPotential g i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right hmax1 (sq_nonneg _)
  have hrho : (memductance g) ^ 2 ≤ max p.mhnnC1 1 * (memductance g) ^ 2 := by
    nlinarith [sq_nonneg (memductance g)]
  linarith

/-- Chain rule for `p.mhnnEnergy` along any right-differentiable solution of `p.field`. -/
lemma hasDerivWithinAt_mhnnEnergy {y : ℝ → MHNNState m} {a b t : ℝ}
    (hderiv : ∀ s ∈ Set.Ico a b, HasDerivWithinAt y (p.field (y s)) (Set.Ici s) s)
    (ht : t ∈ Set.Ico a b) :
    HasDerivWithinAt (p.mhnnEnergy ∘ y) (p.mhnnEnergyDeriv (y t)) (Set.Ici t) t := by
  have hy := hderiv t ht
  let toFunCLM : MHNNState m →L[ℝ] (Fin m ⊕ Unit → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin m ⊕ Unit → ℝ)).toContinuousLinearMap
  have hu : ∀ i : Fin m,
      HasDerivWithinAt (fun s ↦ neuronPotential (y s) i)
        (neuronPotential (p.field (y t)) i) (Set.Ici t) t := fun i ↦
    ((ContinuousLinearMap.proj (Sum.inl i)).comp toFunCLM).hasFDerivAt.comp_hasDerivWithinAt t hy
  have hrho : HasDerivWithinAt (fun s ↦ memductance (y s))
      (memductance (p.field (y t))) (Set.Ici t) t :=
    ((ContinuousLinearMap.proj (Sum.inr ())).comp toFunCLM).hasFDerivAt.comp_hasDerivWithinAt t hy
  have hsum_fn : (fun s ↦ ∑ i ∈ Finset.univ, p.mhnnC1 * (neuronPotential (y s) i) ^ 2) =
      ∑ i ∈ Finset.univ, fun s ↦ p.mhnnC1 * (neuronPotential (y s) i) ^ 2 := by
    ext s; simp
  have hsum : HasDerivWithinAt
      (fun s ↦ ∑ i ∈ Finset.univ, p.mhnnC1 * (neuronPotential (y s) i) ^ 2)
      (∑ i ∈ Finset.univ, p.mhnnC1 * (2 * neuronPotential (y t) i *
        neuronPotential (p.field (y t)) i)) (Set.Ici t) t := by
    rw [hsum_fn]
    refine HasDerivWithinAt.sum fun i _ ↦ ?_
    convert ((hu i).pow 2).const_mul p.mhnnC1 using 1
    simp [Nat.cast_ofNat]
  have hrho_sq : HasDerivWithinAt (fun s ↦ (memductance (y s)) ^ 2)
      (2 * memductance (y t) * memductance (p.field (y t))) (Set.Ici t) t := by
    convert hrho.pow 2 using 1
    simp [Nat.cast_ofNat]
  have hderiv_eq : p.mhnnEnergyDeriv (y t) =
      (∑ i ∈ Finset.univ, p.mhnnC1 * (2 * neuronPotential (y t) i *
        neuronPotential (p.field (y t)) i)) +
        2 * memductance (y t) * memductance (p.field (y t)) := by
    unfold mhnnEnergyDeriv
    rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · ring
  rw [hderiv_eq]
  exact hsum.add hrho_sq

private lemma neuronPotential_mul_field_le (g : MHNNState m) (i : Fin m) :
    neuronPotential g i * neuronPotential (p.field g) i ≤
      -(1 / 2) * (p.aMin - p.k) * (neuronPotential g i) ^ 2 +
        ((m : ℝ) * p.wMax * p.beta + p.jMax) ^ 2 / (2 * (p.aMin - p.k)) := by
  let B0 : ℝ := (m : ℝ) * p.wMax * p.beta + p.jMax
  have hB0_nonneg : 0 ≤ B0 := by
    have := p.wMax_nonneg; have := p.beta_pos.le; have := p.jMax_nonneg; positivity
  have hak_pos : 0 < p.aMin - p.k := p.aMin_sub_k_pos
  set u := neuronPotential g i
  set r0 := memductance g
  have hsplit : u * neuronPotential (p.field g) i =
      -p.a i * u ^ 2 +
        u * (∑ j : Fin m, p.w i j * p.f j (neuronPotential g j)) +
        p.k * (1 - p.eta i * r0 ^ 2) * u ^ 2 +
        p.J i * u -
        p.P * u ^ 2 * (∑ j : Fin m, sigmoid p.r p.V (neuronPotential g j)) := by
    simp only [neuronPotential_field, memristorWindow_apply, u, r0]; ring
  rw [hsplit]
  have ht1 : -p.a i * u ^ 2 ≤ -p.aMin * u ^ 2 := by
    have := p.aMin_le i; nlinarith [sq_nonneg u]
  have ht2 : u * (∑ j : Fin m, p.w i j * p.f j (neuronPotential g j)) ≤
      (m : ℝ) * p.wMax * p.beta * |u| := by
    calc u * (∑ j : Fin m, p.w i j * p.f j (neuronPotential g j))
      _ ≤ |u * (∑ j : Fin m, p.w i j * p.f j (neuronPotential g j))| := le_abs_self _
      _ = |u| * |∑ j : Fin m, p.w i j * p.f j (neuronPotential g j)| := abs_mul _ _
      _ ≤ |u| * ∑ j : Fin m, |p.w i j * p.f j (neuronPotential g j)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg u)
      _ ≤ |u| * ∑ _j : Fin m, p.wMax * p.beta := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (abs_nonneg u)
        rw [abs_mul]
        exact mul_le_mul (p.abs_w_le_wMax i j) (p.abs_f_le j _) (abs_nonneg _) p.wMax_nonneg
      _ = (m : ℝ) * p.wMax * p.beta * |u| := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have ht3 : p.k * (1 - p.eta i * r0 ^ 2) * u ^ 2 ≤ p.k * u ^ 2 := by
    have hk := p.k_pos.le
    have heta := (p.eta_pos i).le
    have hr2 : 0 ≤ r0 ^ 2 := sq_nonneg r0
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have hprod : 0 ≤ p.k * p.eta i * r0 ^ 2 * u ^ 2 := by positivity
    have hrew : p.k * (1 - p.eta i * r0 ^ 2) * u ^ 2 =
        p.k * u ^ 2 - p.k * p.eta i * r0 ^ 2 * u ^ 2 := by ring
    linarith
  have ht4 : p.J i * u ≤ p.jMax * |u| := by
    calc p.J i * u
      _ ≤ |p.J i * u| := le_abs_self _
      _ = |p.J i| * |u| := abs_mul _ _
      _ ≤ p.jMax * |u| := mul_le_mul_of_nonneg_right (p.abs_J_le_jMax i) (abs_nonneg u)
  have ht5 : 0 ≤ p.P * u ^ 2 * (∑ j : Fin m, sigmoid p.r p.V (neuronPotential g j)) := by
    have hp := p.P_pos.le
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have hsig : 0 ≤ ∑ j : Fin m, sigmoid p.r p.V (neuronPotential g j) :=
      Finset.sum_nonneg fun j _ ↦ sigmoid_nonneg _ _ _
    positivity
  have hquad : -(p.aMin - p.k) * u ^ 2 + B0 * |u| ≤
      -(1 / 2) * (p.aMin - p.k) * u ^ 2 + B0 ^ 2 / (2 * (p.aMin - p.k)) := by
    have hsq : 0 ≤ ((p.aMin - p.k) * |u| - B0) ^ 2 := sq_nonneg _
    have habs2 : |u| ^ 2 = u ^ 2 := sq_abs u
    have hdiv : 0 ≤ ((p.aMin - p.k) * |u| - B0) ^ 2 / (2 * (p.aMin - p.k)) :=
      div_nonneg hsq (by linarith)
    have hid : ((p.aMin - p.k) * |u| - B0) ^ 2 / (2 * (p.aMin - p.k)) =
        (1 / 2) * (p.aMin - p.k) * |u| ^ 2 - B0 * |u| + B0 ^ 2 / (2 * (p.aMin - p.k)) := by
      field_simp [hak_pos.ne']
      ring
    rw [hid, habs2] at hdiv
    linarith
  dsimp only [B0] at hquad
  linarith

private lemma memductance_mul_field_le (g : MHNNState m) :
    memductance g * memductance (p.field g) ≤
      (∑ i : Fin m, (m : ℝ) * p.gammaMax ^ 2 / (2 * p.b) * (neuronPotential g i) ^ 2) -
        (p.b / 2) * (memductance g) ^ 2 := by
  set r0 := memductance g
  have hsplit : r0 * memductance (p.field g) =
      (∑ i : Fin m, p.gamma i * neuronPotential g i * r0) - p.b * r0 ^ 2 := by
    simp only [memductance_field, r0]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    · ring
  rw [hsplit]
  have hterm : ∀ i : Fin m,
      p.gamma i * neuronPotential g i * r0 ≤
        (m : ℝ) * p.gammaMax ^ 2 / (2 * p.b) * (neuronPotential g i) ^ 2 +
          (p.b / (2 * (m : ℝ))) * r0 ^ 2 := by
    intro i
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have := p.two_le_m; exact_mod_cast (by omega : 0 < m)
    have hb_pos : 0 < p.b := p.b_pos
    have hsq : 0 ≤ ((m : ℝ) * p.gamma i * neuronPotential g i - p.b * r0) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hsq
      (inv_nonneg.mpr (by positivity : 0 ≤ 2 * (m : ℝ) * p.b))
    have hgam_sq := p.gamma_sq_le_gammaMax_sq i
    have hu_nonneg : 0 ≤ (neuronPotential g i) ^ 2 := sq_nonneg _
    have hc1 : ((m : ℝ) * p.gamma i) ^ 2 * (2 * (m : ℝ) * p.b)⁻¹ =
        (m : ℝ) * (p.gamma i) ^ 2 / (2 * p.b) := by
      field_simp
    have hc2 : 2 * ((m : ℝ) * p.gamma i * neuronPotential g i) * (p.b * r0) *
        (2 * (m : ℝ) * p.b)⁻¹ = p.gamma i * neuronPotential g i * r0 := by
      field_simp
    have hc3 : p.b ^ 2 * (2 * (m : ℝ) * p.b)⁻¹ = p.b / (2 * (m : ℝ)) := by
      field_simp
    have hle_gam : (m : ℝ) * (p.gamma i) ^ 2 / (2 * p.b) * (neuronPotential g i) ^ 2 ≤
        (m : ℝ) * p.gammaMax ^ 2 / (2 * p.b) * (neuronPotential g i) ^ 2 := by
      gcongr
    nlinarith
  calc (∑ i : Fin m, p.gamma i * neuronPotential g i * r0) - p.b * r0 ^ 2
    _ ≤ (∑ i : Fin m, ((m : ℝ) * p.gammaMax ^ 2 / (2 * p.b) * (neuronPotential g i) ^ 2 +
          (p.b / (2 * (m : ℝ))) * r0 ^ 2)) - p.b * r0 ^ 2 :=
      sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ hterm i) _
    _ = (∑ i : Fin m, (m : ℝ) * p.gammaMax ^ 2 / (2 * p.b) * (neuronPotential g i) ^ 2) -
          (p.b / 2) * r0 ^ 2 := by
      have hm_ne : (m : ℝ) ≠ 0 := by
        have := p.two_le_m; exact_mod_cast (by omega : m ≠ 0)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      ring

/-- Core differential dissipation inequality `\eqref{ui}`–`\eqref{GZ}`:
$\dot{V}(g) + \mu V(g) \le C_2$. -/
lemma mhnnEnergyDeriv_decay (g : MHNNState m) :
    p.mhnnEnergyDeriv g + p.mhnnMu * p.mhnnEnergy g ≤ p.mhnnC2 := by
  let B0 : ℝ := (m : ℝ) * p.wMax * p.beta + p.jMax
  have hak_pos : 0 < p.aMin - p.k := p.aMin_sub_k_pos
  have hui : ∀ i : Fin m,
      neuronPotential g i * neuronPotential (p.field g) i ≤
        -(1 / 2) * (p.aMin - p.k) * (neuronPotential g i) ^ 2 +
          B0 ^ 2 / (2 * (p.aMin - p.k)) :=
    fun i ↦ p.neuronPotential_mul_field_le g i
  have hrho_ineq := p.memductance_mul_field_le g
  have hc1_id : p.mhnnC1 * (p.aMin - p.k) - (m : ℝ) * p.gammaMax ^ 2 / p.b = p.b := by
    dsimp only [mhnnC1]
    field_simp [hak_pos.ne', p.b_pos.ne']
    ring
  have hc2_id : p.mhnnC1 * ((m : ℝ) * B0 ^ 2 / (p.aMin - p.k)) = p.mhnnC2 := by
    dsimp only [mhnnC1, mhnnC2, B0]
    field_simp [hak_pos.ne', p.b_pos.ne']
  have hderiv_le : p.mhnnEnergyDeriv g +
      p.b * ((∑ i : Fin m, (neuronPotential g i) ^ 2) + (memductance g) ^ 2) ≤ p.mhnnC2 := by
    have hsum_u : ∑ i : Fin m, p.mhnnC1 * neuronPotential g i * neuronPotential (p.field g) i ≤
        ∑ i : Fin m, p.mhnnC1 * (-(1 / 2) * (p.aMin - p.k) * (neuronPotential g i) ^ 2 +
          B0 ^ 2 / (2 * (p.aMin - p.k))) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hui i) p.mhnnC1_pos.le
    dsimp only [mhnnEnergyDeriv]
    rw [← hc2_id]
    have halg :
        2 * ((∑ i : Fin m, p.mhnnC1 * (-(1 / 2) * (p.aMin - p.k) * (neuronPotential g i) ^ 2 +
            B0 ^ 2 / (2 * (p.aMin - p.k)))) +
          ((∑ i : Fin m, (m : ℝ) * p.gammaMax ^ 2 / (2 * p.b) * (neuronPotential g i) ^ 2) -
            (p.b / 2) * (memductance g) ^ 2)) +
          p.b * ((∑ i : Fin m, (neuronPotential g i) ^ 2) + (memductance g) ^ 2) =
        p.mhnnC1 * ((m : ℝ) * B0 ^ 2 / (p.aMin - p.k)) := by
      have hzero : p.mhnnC1 * (p.aMin - p.k) - (m : ℝ) * p.gammaMax ^ 2 / p.b - p.b = 0 :=
        sub_eq_zero.mpr hc1_id
      calc 2 * ((∑ i : Fin m, p.mhnnC1 * (-(1 / 2) * (p.aMin - p.k) * (neuronPotential g i) ^ 2 +
              B0 ^ 2 / (2 * (p.aMin - p.k)))) +
            ((∑ i : Fin m, (m : ℝ) * p.gammaMax ^ 2 / (2 * p.b) * (neuronPotential g i) ^ 2) -
              (p.b / 2) * (memductance g) ^ 2)) +
            p.b * ((∑ i : Fin m, (neuronPotential g i) ^ 2) + (memductance g) ^ 2)
        _ = p.mhnnC1 * ((m : ℝ) * B0 ^ 2 / (p.aMin - p.k)) -
              (p.mhnnC1 * (p.aMin - p.k) - (m : ℝ) * p.gammaMax ^ 2 / p.b - p.b) *
                (∑ i : Fin m, (neuronPotential g i) ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          field_simp [p.b_pos.ne', hak_pos.ne']
          ring
        _ = p.mhnnC1 * ((m : ℝ) * B0 ^ 2 / (p.aMin - p.k)) := by
          rw [hzero, zero_mul, sub_zero]
    linarith
  have hmu_le : p.mhnnMu * p.mhnnEnergy g ≤
      p.b * ((∑ i : Fin m, (neuronPotential g i) ^ 2) + (memductance g) ^ 2) := by
    have hmu1 : p.mhnnMu * p.mhnnC1 ≤ p.b := by
      dsimp only [mhnnMu]
      calc p.b * min (1 / p.mhnnC1) 1 * p.mhnnC1
        _ ≤ p.b * (1 / p.mhnnC1) * p.mhnnC1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) p.b_pos.le)
            p.mhnnC1_pos.le
        _ = p.b := by field_simp [p.mhnnC1_pos.ne']
    have hmu2 : p.mhnnMu ≤ p.b := by
      dsimp only [mhnnMu]
      calc p.b * min (1 / p.mhnnC1) 1
        _ ≤ p.b * 1 := mul_le_mul_of_nonneg_left (min_le_right _ _) p.b_pos.le
        _ = p.b := mul_one p.b
    dsimp only [mhnnEnergy]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
    · calc p.mhnnMu * (p.mhnnC1 * (neuronPotential g i) ^ 2)
        _ = (p.mhnnMu * p.mhnnC1) * (neuronPotential g i) ^ 2 := by ring
        _ ≤ p.b * (neuronPotential g i) ^ 2 := mul_le_mul_of_nonneg_right hmu1 (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right hmu2 (sq_nonneg _)
  linarith

/-- Bundled dissipative autonomous ODE package (`ODE.DissipativeAutonomousODE`) for `p.field` on
`MHNNState m`. -/
noncomputable def mhnnDissipativeODE : ODE.DissipativeAutonomousODE (MHNNState m) where
  v := p.field
  lipschitzOn_closedBall _ hR := p.exists_lipschitzOnWith_field_closedBall hR
  energy := p.mhnnEnergy
  continuous_energy := p.continuous_mhnnEnergy
  energyDeriv := p.mhnnEnergyDeriv
  cLow := min p.mhnnC1 1
  cHigh := max p.mhnnC1 1
  μ := p.mhnnMu
  C := p.mhnnC2
  cLow_pos := lt_min p.mhnnC1_pos zero_lt_one
  cHigh_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  μ_pos := p.mhnnMu_pos
  C_nonneg := p.mhnnC2_nonneg
  cLow_mul_norm_sq_le := p.min_mhnnC1_one_mul_norm_sq_le_mhnnEnergy
  energy_le_cHigh_mul_norm_sq := p.mhnnEnergy_le_max_mhnnC1_one_mul_norm_sq
  hasDerivWithinAt_energy hderiv ht := p.hasDerivWithinAt_mhnnEnergy hderiv ht
  energyDeriv_decay := p.mhnnEnergyDeriv_decay

/-- **Theorem 2.1 (`\label{T1}`), Solution Semiflow**: global forward solution map
$S(t) g^0 = g(t; g^0)$ for $t \ge 0$ of the mHNN system `\eqref{pb}`. -/
@[expose] noncomputable def mhnnSemiflow (t : ℝ) (g₀ : MHNNState m) : MHNNState m :=
  p.mhnnDissipativeODE.sol t g₀

lemma mhnnSemiflow_def (t : ℝ) (g₀ : MHNNState m) :
    p.mhnnSemiflow t g₀ = p.mhnnDissipativeODE.sol t g₀ :=
  rfl

@[simp]
lemma mhnnSemiflow_zero (g₀ : MHNNState m) : p.mhnnSemiflow 0 g₀ = g₀ :=
  p.mhnnDissipativeODE.sol_zero g₀

/-- Right differentiability of `t ↦ p.mhnnSemiflow t g₀` on `[t, ∞)` for every `t ≥ 0`. -/
lemma hasDerivWithinAt_mhnnSemiflow_Ici (g₀ : MHNNState m) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ p.mhnnSemiflow s g₀)
      (p.field (p.mhnnSemiflow t g₀)) (Set.Ici t) t :=
  p.mhnnDissipativeODE.hasDerivWithinAt_sol_Ici g₀ ht

/-- Continuity of `t ↦ p.mhnnSemiflow t g₀` on `[0, T]` for `0 ≤ T`. -/
lemma continuousOn_mhnnSemiflow_Icc (g₀ : MHNNState m) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun s ↦ p.mhnnSemiflow s g₀) (Set.Icc 0 T) :=
  p.mhnnDissipativeODE.continuousOn_sol_Icc g₀ hT

/-- **Theorem 2.1 (`\label{T1}`)**: For every initial state $g^0 \in \mathbb{R}^{m+1}$,
`t ↦ p.mhnnSemiflow t g₀` is the unique global forward solution on $[0, \infty)$ to `\eqref{pb}`. -/
theorem existsUnique_globalForward_mhnn (g₀ : MHNNState m) :
    (p.mhnnSemiflow 0 g₀ = g₀ ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (fun s ↦ p.mhnnSemiflow s g₀)
          (p.field (p.mhnnSemiflow t g₀)) (Set.Ici t) t) ∧
    ∀ (z : ℝ → MHNNState m) (T : ℝ), 0 ≤ T →
      z 0 = g₀ →
      ContinuousOn z (Set.Icc 0 T) →
      (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt z (p.field (z t)) (Set.Ici t) t) →
      Set.EqOn z (fun t ↦ p.mhnnSemiflow t g₀) (Set.Icc 0 T) :=
  ⟨⟨p.mhnnSemiflow_zero g₀, fun _ ht ↦ p.hasDerivWithinAt_mhnnSemiflow_Ici g₀ ht⟩,
    fun _ _ hT hz₀ hcont hd ↦ p.mhnnDissipativeODE.eqOn_sol_of_isSol hT hz₀ hcont hd⟩

/-- The mHNN solution semiflow `{p.mhnnSemiflow t}_{t ≥ 0}` is a continuous dynamical semigroup
on `MHNNState m`. -/
theorem isContinuousSemigroup_mhnnSemiflow :
    Dynamics.Semigroup.IsContinuousSemigroup p.mhnnSemiflow :=
  p.mhnnDissipativeODE.isContinuousSemigroup_sol

/-- Scaled Lyapunov energy decay estimate for `p.mhnnSemiflow`. -/
lemma mhnn_energy_decay_bound {t : ℝ} (ht : 0 ≤ t) (g₀ : MHNNState m) :
    p.mhnnEnergy (p.mhnnSemiflow t g₀) ≤
      Real.exp (-p.mhnnMu * t) * p.mhnnEnergy g₀ + p.mhnnC2 / p.mhnnMu :=
  p.mhnnDissipativeODE.energy_sol_le ht g₀

/-- **Global Dissipative Norm Bound (`\eqref{dse}`)**:
$$\|g(t; g^0)\|^2 \le \frac{\max\{C_1, 1\}}{\min\{C_1, 1\}} e^{-\mu t} \|g^0\|^2 +
  \frac{C_2}{\mu \min\{C_1, 1\}} \quad \text{for all } t \ge 0.$$ -/
theorem mhnn_norm_sq_bound {t : ℝ} (ht : 0 ≤ t) (g₀ : MHNNState m) :
    ‖p.mhnnSemiflow t g₀‖ ^ 2 ≤
      (max p.mhnnC1 1 / min p.mhnnC1 1) * Real.exp (-p.mhnnMu * t) * ‖g₀‖ ^ 2 +
        p.mhnnC2 / (p.mhnnMu * min p.mhnnC1 1) :=
  p.mhnnDissipativeODE.norm_sq_sol_le ht g₀

/-- **Asymptotic Norm-Squared Limsup Bound (`\eqref{lsp}`, `Theorem 2.2`)**: For every initial
state $g^0 \in \mathbb{R}^{m+1}$, `t ↦ ‖p.mhnnSemiflow t g₀‖ ^ 2` is eventually bounded above as
$t \to \infty$ and satisfies $\limsup_{t \to \infty} \|g(t; g^0)\|^2 < Q$. -/
theorem mhnn_limsup_norm_sq_lt_Q (g₀ : MHNNState m) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℝ ↦ ‖p.mhnnSemiflow t g₀‖ ^ 2) ∧
      Filter.limsup (fun t : ℝ ↦ ‖p.mhnnSemiflow t g₀‖ ^ 2) Filter.atTop < p.mhnnQ := by
  let A : ℝ := (max p.mhnnC1 1 / min p.mhnnC1 1) * ‖g₀‖ ^ 2
  let B : ℝ := p.mhnnC2 / (p.mhnnMu * min p.mhnnC1 1)
  have hmin_pos : 0 < min p.mhnnC1 1 := lt_min p.mhnnC1_pos zero_lt_one
  have hmax_pos : 0 < max p.mhnnC1 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hA_nonneg : 0 ≤ A := by dsimp only [A]; positivity
  have hbound : ∀ᶠ t in Filter.atTop,
      ‖p.mhnnSemiflow t g₀‖ ^ 2 ≤ A * Real.exp (-p.mhnnMu * t) + B := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hb := p.mhnn_norm_sq_bound ht g₀
    dsimp only [A, B]
    linarith
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun t : ℝ ↦ ‖p.mhnnSemiflow t g₀‖ ^ 2) := by
    refine ⟨A + B, Filter.eventually_map.mpr (Filter.Eventually.mono
      ((eventually_ge_atTop (0 : ℝ)).and hbound) fun t ⟨ht, hbt⟩ ↦ ?_)⟩
    have hexp : Real.exp (-p.mhnnMu * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := p.mhnnMu_pos
      nlinarith
    have hAexp : A * Real.exp (-p.mhnnMu * t) ≤ A := by nlinarith
    linarith
  refine ⟨hbdd, ?_⟩
  have ht_exp : Tendsto (fun t : ℝ ↦ A * Real.exp (-p.mhnnMu * t)) Filter.atTop (𝓝 0) :=
    Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero p.mhnnMu_pos A
  have hev_small : ∀ᶠ t in Filter.atTop, A * Real.exp (-p.mhnnMu * t) < 1 / 2 :=
    (tendsto_order.mp ht_exp).2 (1 / 2) (by norm_num)
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun t : ℝ ↦ ‖p.mhnnSemiflow t g₀‖ ^ 2) :=
    ⟨0, Filter.Eventually.of_forall
      (p := fun t : ℝ ↦ ‖p.mhnnSemiflow t g₀‖ ^ 2 ≥ 0) fun t ↦ sq_nonneg _⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun t : ℝ ↦ ‖p.mhnnSemiflow t g₀‖ ^ 2) :=
    hbdd_below.isCoboundedUnder_le
  have hlim_le : Filter.limsup (fun t : ℝ ↦ ‖p.mhnnSemiflow t g₀‖ ^ 2) Filter.atTop ≤
    B + 1 / 2 := by
    refine Filter.limsup_le_of_le hcobdd ?_
    filter_upwards [hbound, hev_small] with t ht1 ht2
    linarith
  have hB_lt_Q : B + 1 / 2 < p.mhnnQ := by
    dsimp only [B, mhnnQ]
    linarith
  exact lt_of_le_of_lt hlim_le hB_lt_Q

/-- Bounded absorbing set $B^* = \{g \in \mathbb{R}^{m+1} : \|g\|^2 \le Q\}$ (`\eqref{Br}`). -/
@[expose] noncomputable def mhnnAbsorbingBall : Set (MHNNState m) :=
  {g : MHNNState m | ‖g‖ ^ 2 ≤ p.mhnnQ}

lemma mhnnAbsorbingBall_def :
    p.mhnnAbsorbingBall = {g : MHNNState m | ‖g‖ ^ 2 ≤ p.mhnnQ} :=
  rfl

lemma mhnnAbsorbingBall_eq_closedBall :
    p.mhnnAbsorbingBall = Metric.closedBall (0 : MHNNState m) (Real.sqrt p.mhnnQ) :=
  p.mhnnDissipativeODE.absorbingBall_eq_closedBall

lemma isCompact_mhnnAbsorbingBall : IsCompact p.mhnnAbsorbingBall :=
  p.mhnnDissipativeODE.isCompact_absorbingBall

lemma isBounded_mhnnAbsorbingBall : Bornology.IsBounded p.mhnnAbsorbingBall :=
  p.mhnnDissipativeODE.isBounded_absorbingBall

/-- Absorption entry time
$T_B = \frac{1}{\mu} \log^+ \left(L \frac{\max \{C_1, 1\}}{\min \{C_1, 1\}}\right) \ge 0$
(`\eqref{TB}`). -/
@[expose] noncomputable def mhnnAbsorptionTime (L : ℝ) : ℝ :=
  (1 / p.mhnnMu) * max 0 (Real.log (L * (max p.mhnnC1 1 / min p.mhnnC1 1)))

lemma mhnnAbsorptionTime_def (L : ℝ) :
    p.mhnnAbsorptionTime L =
      (1 / p.mhnnMu) * max 0 (Real.log (L * (max p.mhnnC1 1 / min p.mhnnC1 1))) :=
  rfl

lemma mhnnAbsorptionTime_nonneg (L : ℝ) : 0 ≤ p.mhnnAbsorptionTime L :=
  p.mhnnDissipativeODE.absorptionTime_nonneg L

/-- For any bounded set $B \subseteq \{g : \|g\|^2 \le L\}$ (`L ≥ 0`), every trajectory starting in
$B$ enters $B^*$ for all $t > T_B$ (`\eqref{TB}`). -/
lemma mhnnSemiflow_mem_absorbingBall_of_gt {B : Set (MHNNState m)} {L : ℝ} (hL : 0 ≤ L)
    (hBL : ∀ g ∈ B, ‖g‖ ^ 2 ≤ L) {t : ℝ} (ht : p.mhnnAbsorptionTime L < t)
    {g₀ : MHNNState m} (hg₀ : g₀ ∈ B) :
    p.mhnnSemiflow t g₀ ∈ p.mhnnAbsorbingBall :=
  p.mhnnDissipativeODE.sol_mem_absorbingBall_of_gt hL hBL ht hg₀

/-- **Theorem 2.2 (`\label{T2}`), Part 1**: $B^*$ is a bounded absorbing set for
`p.mhnnSemiflow`. -/
theorem isAbsorbingSet_mhnnAbsorbingBall :
    Dynamics.Semigroup.IsAbsorbingSet p.mhnnSemiflow p.mhnnAbsorbingBall :=
  p.mhnnDissipativeODE.isAbsorbingSet_absorbingBall

/-- The mHNN semiflow `p.mhnnSemiflow` is ultimately dissipative. -/
theorem isUltimatelyDissipative_mhnnSemiflow :
    Dynamics.Semigroup.IsUltimatelyDissipative p.mhnnSemiflow :=
  p.mhnnDissipativeODE.isUltimatelyDissipative_sol

/-- Since `MHNNState m` is finite-dimensional and `p.mhnnAbsorbingBall` is compact and absorbing,
`p.mhnnSemiflow` is asymptotically smooth. -/
theorem isAsymptoticallySmooth_mhnnSemiflow :
    Dynamics.Semigroup.IsAsymptoticallySmooth p.mhnnSemiflow :=
  p.mhnnDissipativeODE.isAsymptoticallySmooth_sol

/-- **Theorem 2.2 (`\label{T2}`), Part 2**: The $\omega$-limit set
$\mathscr{A} = \omega(B^*)$ of the absorbing ball $B^*$ is a compact global attractor
for the mHNN semiflow `{p.mhnnSemiflow t}_{t ≥ 0}`. -/
theorem isCompactGlobalAttractor_mhnnOmegaLimit :
    Dynamics.Semigroup.IsCompactGlobalAttractor p.mhnnSemiflow
      (omegaLimit Filter.atTop p.mhnnSemiflow p.mhnnAbsorbingBall) :=
  p.mhnnDissipativeODE.isCompactGlobalAttractor_omegaLimit

/-- Uniqueness of the compact global attractor $\mathscr{A} = \omega(B^*)$ for `p.mhnnSemiflow`
(`Theorem 2.2`, `\label{T2}`). -/
theorem eq_mhnnOmegaLimit_of_isCompactGlobalAttractor {A : Set (MHNNState m)}
    (hA : Dynamics.Semigroup.IsCompactGlobalAttractor p.mhnnSemiflow A) :
    A = omegaLimit Filter.atTop p.mhnnSemiflow p.mhnnAbsorbingBall :=
  hA.eq_of_isCompactGlobalAttractor p.isCompactGlobalAttractor_mhnnOmegaLimit

end MHNNParams

/-! ### Non-Degenerate Witness -/

/-- Concrete non-degenerate witness instantiating global forward well-posedness (`Theorem 2.1`),
absorbing ball dissipativity, asymptotic norm-squared bound `\eqref{lsp}`, and compact global
attractor existence (`Theorem 2.2`) on `sampleMHNNParams`. -/
theorem sampleMHNNParams_dissipative_witness :
    (∀ g₀ : MHNNState 2,
      (sampleMHNNParams.mhnnSemiflow 0 g₀ = g₀ ∧
        ∀ t : ℝ, 0 ≤ t →
          HasDerivWithinAt (fun s ↦ sampleMHNNParams.mhnnSemiflow s g₀)
            (sampleMHNNParams.field (sampleMHNNParams.mhnnSemiflow t g₀)) (Set.Ici t) t) ∧
      ∀ (z : ℝ → MHNNState 2) (T : ℝ), 0 ≤ T →
        z 0 = g₀ →
        ContinuousOn z (Set.Icc 0 T) →
        (∀ t ∈ Set.Ico 0 T,
          HasDerivWithinAt z (sampleMHNNParams.field (z t)) (Set.Ici t) t) →
        Set.EqOn z (fun t ↦ sampleMHNNParams.mhnnSemiflow t g₀) (Set.Icc 0 T)) ∧
    Dynamics.Semigroup.IsAbsorbingSet
      sampleMHNNParams.mhnnSemiflow sampleMHNNParams.mhnnAbsorbingBall ∧
    (∀ g₀ : MHNNState 2,
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun t : ℝ ↦ ‖sampleMHNNParams.mhnnSemiflow t g₀‖ ^ 2) ∧
      Filter.limsup (fun t : ℝ ↦ ‖sampleMHNNParams.mhnnSemiflow t g₀‖ ^ 2) Filter.atTop <
        sampleMHNNParams.mhnnQ) ∧
    Dynamics.Semigroup.IsCompactGlobalAttractor sampleMHNNParams.mhnnSemiflow
      (omegaLimit Filter.atTop sampleMHNNParams.mhnnSemiflow
        sampleMHNNParams.mhnnAbsorbingBall) :=
  ⟨sampleMHNNParams.existsUnique_globalForward_mhnn,
    sampleMHNNParams.isAbsorbingSet_mhnnAbsorbingBall,
    sampleMHNNParams.mhnn_limsup_norm_sq_lt_Q,
    sampleMHNNParams.isCompactGlobalAttractor_mhnnOmegaLimit⟩

end Papers.arxiv_2506_23279
