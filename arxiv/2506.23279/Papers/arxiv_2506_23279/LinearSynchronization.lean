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

public import «Papers».arxiv_2506_23279.Synchronization

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Approximate Exponential Synchronization of Linearly Coupled mHNN

This module formalizes Section 3 (`Corollary 3.2`, `\label{wP}`) and `\eqref{lcp}` of
Yuncheng You, *Approximate Synchronization of Memristive Hopfield Neural Networks*
(`arXiv:2506.23279v1`):

1. **Symmetric linear coupling quadratic identity (`\eqref{lcp}`)**:
   `sum_sub_mul_left_eq_half_sum_sq` and `sum_sub_mul_left_nonneg`.
2. **Global forward semiflow for `MHNNParams.linearCouplingField`**:
   `MHNNParams.mhnnLinearEnergyDeriv`, `MHNNParams.mhnnLinearEnergyDeriv_decay`,
   `MHNNParams.mhnnLinearDissipativeODE`, `MHNNParams.mhnnLinearSemiflow`,
   `MHNNParams.mhnnLinearSemiflow_zero`, and `MHNNParams.existsUnique_globalForward_mhnnLinear`.
3. **Approximate exponential synchronization (`Corollary 3.2`, `\label{wP}`)**:
   `MHNNParams.mhnnLinearThreshold` ($P^*(\varepsilon)$, `\eqref{wP}`),
   `MHNNParams.mhnnLinearSyncRate` ($\mu_{\mathrm{sharp}}(P) = (a - k) + m P$),
   `MHNNParams.mhnnLinearConservativeRate` ($\mu(P) = a - k + P$, `\eqref{wP}`),
   `MHNNParams.mhnn_linear_interneuron_gap_sq_bound`,
   `MHNNParams.mhnn_linear_interneuron_gap_sq_bound_conservative`,
   `MHNNParams.approx_exp_synchronization_mhnn_linear_explicit`,
   `MHNNParams.approx_exp_synchronization_mhnn_linear`, and
   `MHNNParams.approx_exp_synchronization_mhnn_linear_conservative`.
4. **Non-degenerate witness**: `sampleMHNNParams_linearSynchronization_witness`.

## Source correspondence

- `\eqref{lcp}`: `sum_sub_mul_left_eq_half_sum_sq`, `sum_sub_mul_left_nonneg`.
- `Corollary 3.2` (`\label{wP}`): `MHNNParams.mhnnLinearThreshold` (`\eqref{wP}`),
  `MHNNParams.mhnnLinearSyncRate`, `MHNNParams.mhnnLinearConservativeRate` (`\eqref{wP}`),
  `MHNNParams.mhnn_linear_interneuron_gap_sq_bound`,
  `MHNNParams.mhnn_linear_interneuron_gap_sq_bound_conservative`,
  `MHNNParams.approx_exp_synchronization_mhnn_linear_explicit`,
  `MHNNParams.approx_exp_synchronization_mhnn_linear`,
  `MHNNParams.approx_exp_synchronization_mhnn_linear_conservative`.
-/

public section

open Filter Finset Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2506_23279

/-! ### 1. Symmetric Linear Coupling Quadratic Identity (`\eqref{lcp}`) -/

/-- Symmetric linear coupling quadratic identity (`\eqref{lcp}`):
$$\sum_{i} \sum_{j} (u_i - u_j) u_i = \frac{1}{2} \sum_{i} \sum_{j} (u_i - u_j)^2.$$ -/
lemma sum_sub_mul_left_eq_half_sum_sq {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, (u i - u j) * u i =
      (1 / 2) * ∑ i : ι, ∑ j : ι, (u i - u j) ^ 2 := by
  have hswap : (∑ i : ι, ∑ j : ι, (u i - u j) * u i) =
      ∑ i : ι, ∑ j : ι, (u j - u i) * u j :=
    Finset.sum_comm
  have hadd : (∑ i : ι, ∑ j : ι, (u i - u j) * u i) +
      (∑ i : ι, ∑ j : ι, (u j - u i) * u j) =
      ∑ i : ι, ∑ j : ι, (u i - u j) ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Nonnegativity of the symmetric linear coupling sum
$\sum_{i} \sum_{j} (u_i - u_j) u_i \ge 0$ (`\eqref{lcp}`). -/
lemma sum_sub_mul_left_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, (u i - u j) * u i := by
  rw [sum_sub_mul_left_eq_half_sum_sq]
  have hsq : 0 ≤ ∑ i : ι, ∑ j : ι, (u i - u j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  positivity

/-! ### 2. Global Dissipative Semiflow for Linear Synaptic Coupling -/

namespace MHNNParams

variable {m : ℕ} (p : MHNNParams m)

/-- Orbital derivative $\dot{V}_{\mathrm{lin}}(g)$ of `p.mhnnEnergy` along
`p.linearCouplingField`. -/
@[expose] noncomputable def mhnnLinearEnergyDeriv (g : MHNNState m) : ℝ :=
  2 * ((∑ i : Fin m, p.mhnnC1 * neuronPotential g i *
      neuronPotential (p.linearCouplingField g) i) +
    memductance g * memductance (p.linearCouplingField g))

lemma mhnnLinearEnergyDeriv_def (g : MHNNState m) :
    p.mhnnLinearEnergyDeriv g =
      2 * ((∑ i : Fin m, p.mhnnC1 * neuronPotential g i *
          neuronPotential (p.linearCouplingField g) i) +
        memductance g * memductance (p.linearCouplingField g)) :=
  rfl

private lemma hasDerivWithinAt_mhnnLinearEnergy {y : ℝ → MHNNState m} {a b t : ℝ}
    (hderiv : ∀ s ∈ Set.Ico a b,
      HasDerivWithinAt y (p.linearCouplingField (y s)) (Set.Ici s) s)
    (ht : t ∈ Set.Ico a b) :
    HasDerivWithinAt (p.mhnnEnergy ∘ y) (p.mhnnLinearEnergyDeriv (y t)) (Set.Ici t) t := by
  have hy := hderiv t ht
  let toFunCLM : MHNNState m →L[ℝ] (Fin m ⊕ Unit → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin m ⊕ Unit → ℝ)).toContinuousLinearMap
  have hu : ∀ i : Fin m,
      HasDerivWithinAt (fun s ↦ neuronPotential (y s) i)
        (neuronPotential (p.linearCouplingField (y t)) i) (Set.Ici t) t := fun i ↦
    ((ContinuousLinearMap.proj (Sum.inl i)).comp toFunCLM).hasFDerivAt.comp_hasDerivWithinAt t hy
  have hrho : HasDerivWithinAt (fun s ↦ memductance (y s))
      (memductance (p.linearCouplingField (y t))) (Set.Ici t) t :=
    ((ContinuousLinearMap.proj (Sum.inr ())).comp toFunCLM).hasFDerivAt.comp_hasDerivWithinAt t hy
  have hsum_fn : (fun s ↦ ∑ i ∈ Finset.univ, p.mhnnC1 * (neuronPotential (y s) i) ^ 2) =
      ∑ i ∈ Finset.univ, fun s ↦ p.mhnnC1 * (neuronPotential (y s) i) ^ 2 := by
    ext s; simp
  have hsum : HasDerivWithinAt
      (fun s ↦ ∑ i ∈ Finset.univ, p.mhnnC1 * (neuronPotential (y s) i) ^ 2)
      (∑ i ∈ Finset.univ, p.mhnnC1 * (2 * neuronPotential (y t) i *
        neuronPotential (p.linearCouplingField (y t)) i)) (Set.Ici t) t := by
    rw [hsum_fn]; refine HasDerivWithinAt.sum fun i _ ↦ ?_
    convert ((hu i).pow 2).const_mul p.mhnnC1 using 1; simp [Nat.cast_ofNat]
  have hrho_sq : HasDerivWithinAt (fun s ↦ (memductance (y s)) ^ 2)
      (2 * memductance (y t) * memductance (p.linearCouplingField (y t))) (Set.Ici t) t := by
    convert hrho.pow 2 using 1; simp [Nat.cast_ofNat]
  have hderiv_eq : p.mhnnLinearEnergyDeriv (y t) =
      (∑ i ∈ Finset.univ, p.mhnnC1 * (2 * neuronPotential (y t) i *
        neuronPotential (p.linearCouplingField (y t)) i)) +
        2 * memductance (y t) * memductance (p.linearCouplingField (y t)) := by
    unfold mhnnLinearEnergyDeriv; rw [mul_add, Finset.mul_sum]
    congr 1; · refine Finset.sum_congr rfl fun i _ ↦ by ring
    · ring
  rw [hderiv_eq]; exact hsum.add hrho_sq

/-- Core differential dissipation inequality for `p.linearCouplingField` via `\eqref{lcp}`:
$\dot{V}_{\mathrm{lin}}(g) + \mu V(g) \le C_2$. -/
lemma mhnnLinearEnergyDeriv_decay (g : MHNNState m) :
    p.mhnnLinearEnergyDeriv g + p.mhnnMu * p.mhnnEnergy g ≤ p.mhnnC2 := by
  let coupSum : ℝ :=
    ∑ i : Fin m, ∑ j : Fin m, (neuronPotential g i - neuronPotential g j) * neuronPotential g i
  have hcoup_eq : coupSum =
      (1 / 2) * ∑ i : Fin m, ∑ j : Fin m, (neuronPotential g i - neuronPotential g j) ^ 2 :=
    sum_sub_mul_left_eq_half_sum_sq (neuronPotential g)
  let K : ℝ := 2 * (p.mhnnC1 * ∑ i : Fin m,
    (neuronPotential g i) ^ 2 * (∑ j : Fin m, sigmoid p.r p.V (neuronPotential g j)))
  have hK_nonneg : 0 ≤ K := by
    have := p.mhnnC1_pos.le
    have hsum : 0 ≤ ∑ i : Fin m,
        (neuronPotential g i) ^ 2 * (∑ j : Fin m, sigmoid p.r p.V (neuronPotential g j)) :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ sigmoid_nonneg _ _ _)
    positivity
  let S : ℝ := p.mhnnLinearEnergyDeriv g + 2 * p.mhnnC1 * p.P * coupSum +
    p.mhnnMu * p.mhnnEnergy g
  have hS_eps : ∀ ε : ℝ, 0 < ε → S ≤ p.mhnnC2 + ε * K := by
    intro ε hε
    let pε : MHNNParams m := { p with P := ε, P_pos := hε }
    have hdecay := pε.mhnnEnergyDeriv_decay g
    have hterm : ∀ i : Fin m,
        p.mhnnC1 * neuronPotential g i * neuronPotential (p.linearCouplingField g) i +
          p.mhnnC1 * p.P *
            (∑ j : Fin m, (neuronPotential g i - neuronPotential g j) * neuronPotential g i) =
        p.mhnnC1 * neuronPotential g i * neuronPotential (pε.field g) i +
          ε * (p.mhnnC1 * ((neuronPotential g i) ^ 2 *
            (∑ j : Fin m, sigmoid p.r p.V (neuronPotential g j)))) := by
      intro i
      rw [(Finset.sum_mul _ _ _).symm]
      simp only [neuronPotential_linearCouplingField, neuronPotential_field, pε]; ring
    have hc1_eq : pε.mhnnC1 = p.mhnnC1 := rfl
    have hid_sum :
        (∑ i : Fin m, p.mhnnC1 * neuronPotential g i *
            neuronPotential (p.linearCouplingField g) i) +
          p.mhnnC1 * p.P * coupSum =
        (∑ i : Fin m, pε.mhnnC1 * neuronPotential g i * neuronPotential (pε.field g) i) +
          ε * (p.mhnnC1 * ∑ i : Fin m,
            (neuronPotential g i) ^ 2 * (∑ j : Fin m, sigmoid p.r p.V (neuronPotential g j))) := by
      dsimp only [coupSum]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc1_eq]
    have hS_eq : S = (pε.mhnnEnergyDeriv g + pε.mhnnMu * pε.mhnnEnergy g) + ε * K := by
      have hmem : memductance (p.linearCouplingField g) = memductance (pε.field g) := rfl
      have hmu_eq : pε.mhnnMu * pε.mhnnEnergy g = p.mhnnMu * p.mhnnEnergy g := rfl
      dsimp only [S, mhnnLinearEnergyDeriv, MHNNParams.mhnnEnergyDeriv, K]
      rw [hmem, hmu_eq]; linear_combination 2 * hid_sum
    have hc2_eq : pε.mhnnC2 = p.mhnnC2 := rfl
    rw [hc2_eq] at hdecay; linarith
  have hS_le : S ≤ p.mhnnC2 := by
    by_contra hnot
    push Not at hnot
    let ε : ℝ := (S - p.mhnnC2) / (2 * (K + 1))
    have h1 := hS_eps ε (by positivity)
    have h2 : ε * K ≤ (S - p.mhnnC2) / 2 := by
      calc ε * K = ((S - p.mhnnC2) / 2) * (K / (K + 1)) := by
            dsimp only [ε]; field_simp [show (K + 1) ≠ 0 by positivity]
        _ ≤ ((S - p.mhnnC2) / 2) * 1 := by
            gcongr; rw [div_le_one (by positivity)]; linarith
        _ = (S - p.mhnnC2) / 2 := mul_one _
    linarith
  have hcoup_drop : 0 ≤ 2 * p.mhnnC1 * p.P * coupSum := by
    have := p.mhnnC1_pos.le; have := p.P_pos.le
    rw [hcoup_eq]
    have hsq : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (neuronPotential g i - neuronPotential g j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    positivity
  dsimp only [S] at hS_le; linarith

/-- Bundled dissipative autonomous ODE package (`ODE.DissipativeAutonomousODE`) for
`p.linearCouplingField` on `MHNNState m`. -/
noncomputable def mhnnLinearDissipativeODE : ODE.DissipativeAutonomousODE (MHNNState m) where
  v := p.linearCouplingField
  lipschitzOn_closedBall _ hR := p.exists_lipschitzOnWith_linearCouplingField_closedBall hR
  energy := p.mhnnEnergy
  continuous_energy := p.continuous_mhnnEnergy
  energyDeriv := p.mhnnLinearEnergyDeriv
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
  hasDerivWithinAt_energy hderiv ht := p.hasDerivWithinAt_mhnnLinearEnergy hderiv ht
  energyDeriv_decay := p.mhnnLinearEnergyDeriv_decay

/-- Global forward solution semiflow $S_{\mathrm{lin}}(t) g^0$ for $t \ge 0$ of the linearly
coupled mHNN system (`Corollary 3.2`). -/
@[expose] noncomputable def mhnnLinearSemiflow (t : ℝ) (g₀ : MHNNState m) : MHNNState m :=
  p.mhnnLinearDissipativeODE.sol t g₀

lemma mhnnLinearSemiflow_def (t : ℝ) (g₀ : MHNNState m) :
    p.mhnnLinearSemiflow t g₀ = p.mhnnLinearDissipativeODE.sol t g₀ :=
  rfl

@[simp]
lemma mhnnLinearSemiflow_zero (g₀ : MHNNState m) : p.mhnnLinearSemiflow 0 g₀ = g₀ :=
  p.mhnnLinearDissipativeODE.sol_zero g₀

private lemma hasDerivWithinAt_mhnnLinearSemiflow_Ici (g₀ : MHNNState m) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ p.mhnnLinearSemiflow s g₀)
      (p.linearCouplingField (p.mhnnLinearSemiflow t g₀)) (Set.Ici t) t :=
  p.mhnnLinearDissipativeODE.hasDerivWithinAt_sol_Ici g₀ ht

private lemma continuousOn_mhnnLinearSemiflow_Icc (g₀ : MHNNState m) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun s ↦ p.mhnnLinearSemiflow s g₀) (Set.Icc 0 T) :=
  p.mhnnLinearDissipativeODE.continuousOn_sol_Icc g₀ hT

private lemma mhnnLinearSemiflow_mem_absorbingBall_of_gt {B : Set (MHNNState m)} {L : ℝ}
    (hL : 0 ≤ L) (hBL : ∀ g ∈ B, ‖g‖ ^ 2 ≤ L) {t : ℝ} (ht : p.mhnnAbsorptionTime L < t)
    {g₀ : MHNNState m} (hg₀ : g₀ ∈ B) :
    p.mhnnLinearSemiflow t g₀ ∈ p.mhnnAbsorbingBall :=
  p.mhnnLinearDissipativeODE.sol_mem_absorbingBall_of_gt hL hBL ht hg₀

/-- Global forward well-posedness for the linearly coupled mHNN system (`Corollary 3.2`):
for every initial state $g^0 \in \mathbb{R}^{m+1}$, `t ↦ p.mhnnLinearSemiflow t g₀` is the
unique global forward solution on $[0, \infty)$ to `p.linearCouplingField`. -/
theorem existsUnique_globalForward_mhnnLinear (g₀ : MHNNState m) :
    (p.mhnnLinearSemiflow 0 g₀ = g₀ ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (fun s ↦ p.mhnnLinearSemiflow s g₀)
          (p.linearCouplingField (p.mhnnLinearSemiflow t g₀)) (Set.Ici t) t) ∧
    ∀ (z : ℝ → MHNNState m) (T : ℝ), 0 ≤ T →
      z 0 = g₀ →
      ContinuousOn z (Set.Icc 0 T) →
      (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt z (p.linearCouplingField (z t)) (Set.Ici t) t) →
      Set.EqOn z (fun t ↦ p.mhnnLinearSemiflow t g₀) (Set.Icc 0 T) :=
  ⟨⟨p.mhnnLinearSemiflow_zero g₀, fun _ ht ↦ p.hasDerivWithinAt_mhnnLinearSemiflow_Ici g₀ ht⟩,
    fun _ _ hT hz₀ hcont hd ↦ p.mhnnLinearDissipativeODE.eqOn_sol_of_isSol hT hz₀ hcont hd⟩

/-! ### 3. Corollary 3.2 (`\label{wP}`): Linear Synaptic Coupling Synchronization -/

/-- Critical linear coupling threshold (`\eqref{wP}`, `Corollary 3.2`):
$$P^*(\varepsilon) = \frac{1}{m \varepsilon}
  \left(m W^* \beta + a^* \sqrt{Q} + k \eta^* Q \sqrt{Q} + J^*\right).$$ -/
@[expose] noncomputable def mhnnLinearThreshold (ε : ℝ) : ℝ :=
  1 / ((m : ℝ) * ε) * p.mhnnGapNumerator

lemma mhnnLinearThreshold_def (ε : ℝ) :
    p.mhnnLinearThreshold ε = 1 / ((m : ℝ) * ε) * p.mhnnGapNumerator :=
  rfl

lemma mhnnLinearThreshold_nonneg {ε : ℝ} (hε : 0 < ε) : 0 ≤ p.mhnnLinearThreshold ε := by
  have hm : (0 : ℝ) < (m : ℝ) := by
    have := p.two_le_m; exact_mod_cast (by omega : 0 < m)
  have hnum := p.mhnnGapNumerator_nonneg
  dsimp only [mhnnLinearThreshold]
  positivity

/-- Sharp uniform exponential convergence rate $\mu_{\mathrm{sharp}}(P) = (a - k) + m P$ for
linear synaptic coupling. -/
@[expose] noncomputable def mhnnLinearSyncRate (P : ℝ) : ℝ :=
  (p.aMin - p.k) + (m : ℝ) * P

lemma mhnnLinearSyncRate_def (P : ℝ) :
    p.mhnnLinearSyncRate P = (p.aMin - p.k) + (m : ℝ) * P :=
  rfl

lemma mhnnLinearSyncRate_pos {P : ℝ} (hP : 0 < P) : 0 < p.mhnnLinearSyncRate P := by
  have hak := p.aMin_sub_k_pos
  have hm : (0 : ℝ) < (m : ℝ) := by
    have := p.two_le_m; exact_mod_cast (by omega : 0 < m)
  dsimp only [mhnnLinearSyncRate]
  positivity

/-- Conservative uniform exponential convergence rate $\mu(P) = a - k + P$ stated in
`Corollary 3.2` (`\eqref{wP}`). -/
@[expose] noncomputable def mhnnLinearConservativeRate (P : ℝ) : ℝ :=
  (p.aMin - p.k) + P

lemma mhnnLinearConservativeRate_def (P : ℝ) :
    p.mhnnLinearConservativeRate P = (p.aMin - p.k) + P :=
  rfl

lemma mhnnLinearConservativeRate_pos {P : ℝ} (hP : 0 < P) :
    0 < p.mhnnLinearConservativeRate P := by
  have hak := p.aMin_sub_k_pos
  dsimp only [mhnnLinearConservativeRate]
  positivity

/-- Since $m \ge 2$ and $P > 0$, the conservative rate $a - k + P$ in `\eqref{wP}` is bounded
above by the sharp rate $(a - k) + m P$. -/
lemma mhnnLinearConservativeRate_le_mhnnLinearSyncRate {P : ℝ} (hP : 0 < P) :
    p.mhnnLinearConservativeRate P ≤ p.mhnnLinearSyncRate P := by
  have hm : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast p.two_le_m
  dsimp only [mhnnLinearConservativeRate, mhnnLinearSyncRate]
  nlinarith

private lemma mhnn_linear_interneuron_gap_deriv_ineq (g₀ : MHNNState m) (i j : Fin m)
    {t : ℝ} (ht : 0 ≤ t) :
    let u : ℝ → Fin m → ℝ := fun s l ↦ neuronPotential (p.mhnnLinearSemiflow s g₀) l
    let r0 : ℝ → ℝ := fun s ↦ memductance (p.mhnnLinearSemiflow s g₀)
    let U : ℝ → ℝ := fun s ↦ u s i - u s j
    ∃ D : ℝ,
      HasDerivWithinAt (fun s ↦ (U s) ^ 2) D (Set.Ici t) t ∧
      D ≤ 2 * (-(p.mhnnLinearSyncRate p.P) * (U t) ^ 2 +
        ((m : ℝ) * p.wDiffMax * p.beta + p.jDiffMax) * |U t| +
        p.aDiffMax * |u t j| * |U t| +
        p.k * p.etaDiffMax * (r0 t) ^ 2 * |u t i| * |U t|) := by
  intro u r0 U
  have hsol := p.hasDerivWithinAt_mhnnLinearSemiflow_Ici g₀ ht
  let toFunCLM : MHNNState m →L[ℝ] (Fin m ⊕ Unit → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin m ⊕ Unit → ℝ)).toContinuousLinearMap
  have hui : HasDerivWithinAt (fun s ↦ u s i)
      (neuronPotential (p.linearCouplingField (p.mhnnLinearSemiflow t g₀)) i) (Set.Ici t) t :=
    ((ContinuousLinearMap.proj (Sum.inl i)).comp toFunCLM).hasFDerivAt.comp_hasDerivWithinAt t hsol
  have huj : HasDerivWithinAt (fun s ↦ u s j)
      (neuronPotential (p.linearCouplingField (p.mhnnLinearSemiflow t g₀)) j) (Set.Ici t) t :=
    ((ContinuousLinearMap.proj (Sum.inl j)).comp toFunCLM).hasFDerivAt.comp_hasDerivWithinAt t hsol
  have hU_deriv : HasDerivWithinAt U
      (neuronPotential (p.linearCouplingField (p.mhnnLinearSemiflow t g₀)) i -
        neuronPotential (p.linearCouplingField (p.mhnnLinearSemiflow t g₀)) j) (Set.Ici t) t :=
    hui.sub huj
  have hU2_deriv : HasDerivWithinAt (fun s ↦ (U s) ^ 2)
      (2 * U t * (neuronPotential (p.linearCouplingField (p.mhnnLinearSemiflow t g₀)) i -
        neuronPotential (p.linearCouplingField (p.mhnnLinearSemiflow t g₀)) j)) (Set.Ici t) t := by
    convert hU_deriv.mul hU_deriv using 1; · ext s; simp [sq]
    · ring
  refine ⟨_, hU2_deriv, ?_⟩
  have hdiff_id : U t * (neuronPotential (p.linearCouplingField (p.mhnnLinearSemiflow t g₀)) i -
      neuronPotential (p.linearCouplingField (p.mhnnLinearSemiflow t g₀)) j) =
      -p.a i * (U t) ^ 2 - (p.a i - p.a j) * u t j * U t +
        (∑ l : Fin m, (p.w i l - p.w j l) * p.f l (u t l)) * U t +
        p.k * (p.eta j - p.eta i) * (r0 t) ^ 2 * u t i * U t +
        p.k * (1 - p.eta j * (r0 t) ^ 2) * (U t) ^ 2 +
        (p.J i - p.J j) * U t - (m : ℝ) * p.P * (U t) ^ 2 := by
    have hw_split : (∑ l : Fin m, (p.w i l - p.w j l) * p.f l (u t l)) =
        (∑ l : Fin m, p.w i l * p.f l (u t l)) - (∑ l : Fin m, p.w j l * p.f l (u t l)) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hw_split]
    simp only [neuronPotential_linearCouplingField, memristorWindow_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, u, r0, U]
    ring
  have ht1 : -p.a i * (U t) ^ 2 ≤ -p.aMin * (U t) ^ 2 := by
    have := p.aMin_le i; nlinarith [sq_nonneg (U t)]
  have ht2 : -(p.a i - p.a j) * u t j * U t ≤ p.aDiffMax * |u t j| * |U t| := by
    calc -(p.a i - p.a j) * u t j * U t ≤ |-(p.a i - p.a j) * u t j * U t| := le_abs_self _
      _ = |p.a i - p.a j| * |u t j| * |U t| := by rw [abs_mul, abs_mul, abs_neg]
      _ ≤ p.aDiffMax * |u t j| * |U t| := by gcongr; exact p.abs_a_sub_le_aDiffMax i j
  have ht3 : (∑ l : Fin m, (p.w i l - p.w j l) * p.f l (u t l)) * U t ≤
      (m : ℝ) * p.wDiffMax * p.beta * |U t| := by
    calc (∑ l : Fin m, (p.w i l - p.w j l) * p.f l (u t l)) * U t
      _ ≤ |∑ l : Fin m, (p.w i l - p.w j l) * p.f l (u t l)| * |U t| :=
        (le_abs_self _).trans (abs_mul _ _).le
      _ ≤ (∑ l : Fin m, |(p.w i l - p.w j l) * p.f l (u t l)|) * |U t| :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg (U t))
      _ ≤ (∑ _l : Fin m, p.wDiffMax * p.beta) * |U t| := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun l _ ↦ ?_) (abs_nonneg (U t))
        rw [abs_mul]
        exact mul_le_mul (p.abs_w_sub_le_wDiffMax i j l) (p.abs_f_le l _)
          (abs_nonneg _) p.wDiffMax_nonneg
      _ = (m : ℝ) * p.wDiffMax * p.beta * |U t| := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have ht4 : p.k * (p.eta j - p.eta i) * (r0 t) ^ 2 * u t i * U t ≤
      p.k * p.etaDiffMax * (r0 t) ^ 2 * |u t i| * |U t| := by
    have hk := p.k_pos.le; have hr2 : 0 ≤ (r0 t) ^ 2 := sq_nonneg (r0 t)
    calc p.k * (p.eta j - p.eta i) * (r0 t) ^ 2 * u t i * U t
      _ ≤ |p.k * (p.eta j - p.eta i) * (r0 t) ^ 2 * u t i * U t| := le_abs_self _
      _ = p.k * |p.eta j - p.eta i| * (r0 t) ^ 2 * |u t i| * |U t| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos p.k_pos, abs_pow, sq_abs]
      _ ≤ p.k * p.etaDiffMax * (r0 t) ^ 2 * |u t i| * |U t| := by
        gcongr; exact p.abs_eta_sub_le_etaDiffMax j i
  have ht5 : p.k * (1 - p.eta j * (r0 t) ^ 2) * (U t) ^ 2 ≤ p.k * (U t) ^ 2 := by
    have := p.k_pos.le; have := (p.eta_pos j).le
    have : 0 ≤ p.k * p.eta j * (r0 t) ^ 2 * (U t) ^ 2 := by positivity
    nlinarith
  have ht6 : (p.J i - p.J j) * U t ≤ p.jDiffMax * |U t| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (p.abs_J_sub_le_jDiffMax i j) (abs_nonneg (U t))))
  have hhalf : U t * (neuronPotential (p.linearCouplingField (p.mhnnLinearSemiflow t g₀)) i -
      neuronPotential (p.linearCouplingField (p.mhnnLinearSemiflow t g₀)) j) ≤
      -(p.mhnnLinearSyncRate p.P) * (U t) ^ 2 +
        ((m : ℝ) * p.wDiffMax * p.beta + p.jDiffMax) * |U t| +
        p.aDiffMax * |u t j| * |U t| +
        p.k * p.etaDiffMax * (r0 t) ^ 2 * |u t i| * |U t| := by
    dsimp only [mhnnLinearSyncRate]; linarith [hdiff_id]
  nlinarith

/-- **Squared Interneuron Gap Bound for Linear Coupling (`Corollary 3.2`)**: for any initial state
$g^0$, setting $T_0 = T_{B^*}(\|g^0\|^2) + 1 \ge 0$, for every $t \ge T_0$ and all
$i, j \in \mathrm{Fin}\,m$:
$$|u_i(t; g^0) - u_j(t; g^0)|^2 \le e^{-\mu_{\mathrm{sharp}}(P)(t - T_0)}
  |u_i(T_0; g^0) - u_j(T_0; g^0)|^2 + \left(\frac{M_0}{\mu_{\mathrm{sharp}}(P)}\right)^2.$$ -/
theorem mhnn_linear_interneuron_gap_sq_bound (g₀ : MHNNState m) (i j : Fin m) :
    let T₀ : ℝ := p.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1
    let C₀ : ℝ := p.mhnnGapNumerator / p.mhnnLinearSyncRate p.P
    0 ≤ T₀ ∧ 0 ≤ C₀ ∧
    ∀ t : ℝ, T₀ ≤ t →
      |neuronPotential (p.mhnnLinearSemiflow t g₀) i -
          neuronPotential (p.mhnnLinearSemiflow t g₀) j| ^ 2 ≤
        Real.exp (-p.mhnnLinearSyncRate p.P * (t - T₀)) *
          |neuronPotential (p.mhnnLinearSemiflow T₀ g₀) i -
            neuronPotential (p.mhnnLinearSemiflow T₀ g₀) j| ^ 2 + C₀ ^ 2 := by
  intro T₀ C₀
  have hT₀_nonneg : 0 ≤ T₀ := by
    dsimp only [T₀]; linarith [p.mhnnAbsorptionTime_nonneg (‖g₀‖ ^ 2)]
  have hmu_pos : 0 < p.mhnnLinearSyncRate p.P := p.mhnnLinearSyncRate_pos p.P_pos
  have hC₀_nonneg : 0 ≤ C₀ := div_nonneg p.mhnnGapNumerator_nonneg hmu_pos.le
  refine ⟨hT₀_nonneg, hC₀_nonneg, fun t ht ↦ ?_⟩
  let u : ℝ → Fin m → ℝ := fun s l ↦ neuronPotential (p.mhnnLinearSemiflow s g₀) l
  let r0 : ℝ → ℝ := fun s ↦ memductance (p.mhnnLinearSemiflow s g₀)
  let U : ℝ → ℝ := fun s ↦ u s i - u s j
  let E : ℝ → ℝ := fun s ↦ (U s) ^ 2
  have hE_eq : ∀ s : ℝ, |u s i - u s j| ^ 2 = E s := fun s ↦ sq_abs (U s)
  rw [hE_eq t, hE_eq T₀]
  have hcont_E : ContinuousOn E (Set.Icc T₀ t) := by
    have hsol_c := (p.continuousOn_mhnnLinearSemiflow_Icc g₀ (hT₀_nonneg.trans ht)).mono
      (Set.Icc_subset_Icc_left hT₀_nonneg)
    let toFunCLM : MHNNState m →L[ℝ] (Fin m ⊕ Unit → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin m ⊕ Unit → ℝ)).toContinuousLinearMap
    have hci : ContinuousOn (fun s ↦ u s i) (Set.Icc T₀ t) :=
      ((ContinuousLinearMap.proj (Sum.inl i)).comp toFunCLM).continuous.comp_continuousOn hsol_c
    have hcj : ContinuousOn (fun s ↦ u s j) (Set.Icc T₀ t) :=
      ((ContinuousLinearMap.proj (Sum.inl j)).comp toFunCLM).continuous.comp_continuousOn hsol_c
    exact (hci.sub hcj).pow 2
  have hex_D : ∀ s ∈ Set.Ico T₀ t,
      ∃ D : ℝ, HasDerivWithinAt E D (Set.Ici s) s ∧
        D + p.mhnnLinearSyncRate p.P * E s ≤
          p.mhnnGapNumerator ^ 2 / p.mhnnLinearSyncRate p.P := by
    intro s hs
    obtain ⟨D, hDd, hDle⟩ :=
      p.mhnn_linear_interneuron_gap_deriv_ineq g₀ i j (hT₀_nonneg.trans hs.1)
    refine ⟨D, hDd, ?_⟩
    have hnorm_sq : ‖p.mhnnLinearSemiflow s g₀‖ ^ 2 ≤ p.mhnnQ :=
      p.mhnnLinearSemiflow_mem_absorbingBall_of_gt (sq_nonneg ‖g₀‖)
        (fun _ hg ↦ by rw [Set.mem_singleton_iff] at hg; rw [hg])
        (by dsimp only [T₀] at hs; linarith [hs.1]) (Set.mem_singleton g₀)
    have hu_abs_le : ∀ l : Fin m, |u s l| ≤ Real.sqrt p.mhnnQ := fun l ↦ by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
      exact Real.sqrt_le_sqrt ((neuronPotential_sq_le_norm_sq _ l).trans hnorm_sq)
    have hr_sq_le : (r0 s) ^ 2 ≤ p.mhnnQ := (memductance_sq_le_norm_sq _).trans hnorm_sq
    have ha_term : p.aDiffMax * |u s j| * |U s| ≤ p.aDiffMax * Real.sqrt p.mhnnQ * |U s| := by
      have := p.aDiffMax_nonneg; have := abs_nonneg (U s); have := hu_abs_le j; gcongr
    have heta_term : p.k * p.etaDiffMax * (r0 s) ^ 2 * |u s i| * |U s| ≤
        p.k * p.etaDiffMax * (p.mhnnQ * Real.sqrt p.mhnnQ) * |U s| := by
      have := p.k_pos.le; have := p.etaDiffMax_nonneg; have := p.mhnnQ_pos.le
      have := sq_nonneg (r0 s); have := hu_abs_le i; have := abs_nonneg (U s)
      have hprod : (r0 s) ^ 2 * |u s i| ≤ p.mhnnQ * Real.sqrt p.mhnnQ := by gcongr
      calc p.k * p.etaDiffMax * (r0 s) ^ 2 * |u s i| * |U s|
        _ = p.k * p.etaDiffMax * ((r0 s) ^ 2 * |u s i|) * |U s| := by ring
        _ ≤ p.k * p.etaDiffMax * (p.mhnnQ * Real.sqrt p.mhnnQ) * |U s| := by gcongr
    have hD_lin : D + 2 * p.mhnnLinearSyncRate p.P * E s ≤ 2 * p.mhnnGapNumerator * |U s| := by
      dsimp only [mhnnGapNumerator, E, U, u, r0] at *; linarith
    have hyoung : 2 * p.mhnnGapNumerator * |U s| ≤
        p.mhnnLinearSyncRate p.P * E s + p.mhnnGapNumerator ^ 2 / p.mhnnLinearSyncRate p.P := by
      have hsq : 0 ≤ (p.mhnnLinearSyncRate p.P * |U s| - p.mhnnGapNumerator) ^ 2 := sq_nonneg _
      have habs2 : |U s| ^ 2 = E s := sq_abs (U s)
      rw [div_eq_mul_inv]
      have hmul := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hmu_pos.le)
      have hc1 : (p.mhnnLinearSyncRate p.P) ^ 2 * (p.mhnnLinearSyncRate p.P)⁻¹ =
          p.mhnnLinearSyncRate p.P := by field_simp [hmu_pos.ne']
      have hc2 : 2 * p.mhnnLinearSyncRate p.P * p.mhnnGapNumerator * (p.mhnnLinearSyncRate p.P)⁻¹ =
          2 * p.mhnnGapNumerator := by field_simp [hmu_pos.ne']
      have hexp :
          (p.mhnnLinearSyncRate p.P * |U s| - p.mhnnGapNumerator) ^ 2 *
            (p.mhnnLinearSyncRate p.P)⁻¹ =
          p.mhnnLinearSyncRate p.P * E s - 2 * p.mhnnGapNumerator * |U s| +
            p.mhnnGapNumerator ^ 2 * (p.mhnnLinearSyncRate p.P)⁻¹ := by
        rw [← habs2]; linear_combination (|U s| ^ 2) * hc1 - |U s| * hc2
      linarith
    linarith
  classical
  have hex_D' : ∀ s : ℝ, ∃ D : ℝ, s ∈ Set.Ico T₀ t →
      HasDerivWithinAt E D (Set.Ici s) s ∧
      D + p.mhnnLinearSyncRate p.P * E s ≤ p.mhnnGapNumerator ^ 2 / p.mhnnLinearSyncRate p.P := by
    intro s
    by_cases hs : s ∈ Set.Ico T₀ t
    · obtain ⟨D, h1, h2⟩ := hex_D s hs; exact ⟨D, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hs⟩
  choose E' hE' using hex_D'
  have hgron := ODE.gronwall_decay_of_hasDerivWithinAt hmu_pos
    (div_nonneg (sq_nonneg _) hmu_pos.le) ht hcont_E
    (fun s hs ↦ (hE' s hs).1) (fun s hs ↦ (hE' s hs).2) t ⟨ht, le_rfl⟩
  have hC₀_sq :
      (p.mhnnGapNumerator ^ 2 / p.mhnnLinearSyncRate p.P) / p.mhnnLinearSyncRate p.P = C₀ ^ 2 := by
    dsimp only [C₀]; field_simp [hmu_pos.ne']
  rwa [hC₀_sq] at hgron

/-- **Conservative Squared Interneuron Gap Bound (`Corollary 3.2`, `\eqref{wP}`)**:
for every $t \ge T_0$, the exponential decay also holds with the conservative rate
$\mu(P) = a - k + P \le (a - k) + m P$. -/
theorem mhnn_linear_interneuron_gap_sq_bound_conservative (g₀ : MHNNState m) (i j : Fin m) :
    let T₀ : ℝ := p.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1
    let C₀ : ℝ := p.mhnnGapNumerator / p.mhnnLinearSyncRate p.P
    0 ≤ T₀ ∧ 0 ≤ C₀ ∧
    ∀ t : ℝ, T₀ ≤ t →
      |neuronPotential (p.mhnnLinearSemiflow t g₀) i -
          neuronPotential (p.mhnnLinearSemiflow t g₀) j| ^ 2 ≤
        Real.exp (-p.mhnnLinearConservativeRate p.P * (t - T₀)) *
          |neuronPotential (p.mhnnLinearSemiflow T₀ g₀) i -
            neuronPotential (p.mhnnLinearSemiflow T₀ g₀) j| ^ 2 + C₀ ^ 2 := by
  intro T₀ C₀
  obtain ⟨hT₀, hC₀, hb⟩ := p.mhnn_linear_interneuron_gap_sq_bound g₀ i j
  refine ⟨hT₀, hC₀, fun t ht ↦ ?_⟩
  have hrate : p.mhnnLinearConservativeRate p.P ≤ p.mhnnLinearSyncRate p.P :=
    p.mhnnLinearConservativeRate_le_mhnnLinearSyncRate p.P_pos
  have hexp :
      Real.exp (-p.mhnnLinearSyncRate p.P * (t - T₀)) ≤
        Real.exp (-p.mhnnLinearConservativeRate p.P * (t - T₀)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hsq :
      0 ≤ |neuronPotential (p.mhnnLinearSemiflow T₀ g₀) i -
        neuronPotential (p.mhnnLinearSemiflow T₀ g₀) j| ^ 2 :=
    sq_nonneg _
  exact (hb t ht).trans (by gcongr)

/-- **Corollary 3.2 (`\label{wP}`), Explicit Form**: for every $\varepsilon > 0$ and every
$P > P^*(\varepsilon)$ (`\eqref{wP}`), both the sharp rate $\mu_{\mathrm{sharp}}(P) = (a - k) + m P$
and the conservative rate $\mu(P) = a - k + P$ are positive,
$C_0 = M_0 / \mu_{\mathrm{sharp}}(P) < \varepsilon$, $\deg_s(\mathcal{NW}) < \varepsilon$, and
every trajectory satisfies the explicit exponential gap bound for all
$t \ge T_0 = T_{B^*}(\|g^0\|^2) + 1 \ge 0$. -/
theorem approx_exp_synchronization_mhnn_linear_explicit {ε P : ℝ} (hε : 0 < ε)
    (hP : p.mhnnLinearThreshold ε < P) :
    let pP : MHNNParams m :=
      { p with P := P, P_pos := lt_of_le_of_lt (p.mhnnLinearThreshold_nonneg hε) hP }
    let C₀ : ℝ := p.mhnnGapNumerator / p.mhnnLinearSyncRate P
    0 < p.mhnnLinearSyncRate P ∧
    0 < p.mhnnLinearConservativeRate P ∧
    0 ≤ C₀ ∧
    C₀ < ε ∧
    @syncDegree (MHNNState m) m ⟨p.firstNeuron⟩
      (fun g₀ t i ↦ neuronPotential (pP.mhnnLinearSemiflow t g₀) i) < ε ∧
    ∀ (g₀ : MHNNState m),
      0 ≤ pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1 ∧
      ∀ (t : ℝ), pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1 ≤ t → ∀ i j : Fin m,
        |neuronPotential (pP.mhnnLinearSemiflow t g₀) i -
            neuronPotential (pP.mhnnLinearSemiflow t g₀) j| ^ 2 ≤
          Real.exp (-p.mhnnLinearSyncRate P * (t - (pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1))) *
            |neuronPotential (pP.mhnnLinearSemiflow (pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1) g₀) i -
              neuronPotential (pP.mhnnLinearSemiflow (pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) +
                1) g₀) j| ^ 2 +
            C₀ ^ 2 := by
  intro pP C₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have := p.two_le_m; exact_mod_cast (by omega : 0 < m)
  have hP_pos : 0 < P := lt_of_le_of_lt (p.mhnnLinearThreshold_nonneg hε) hP
  have hmu_pos : 0 < p.mhnnLinearSyncRate P := p.mhnnLinearSyncRate_pos hP_pos
  have hcons_pos : 0 < p.mhnnLinearConservativeRate P := p.mhnnLinearConservativeRate_pos hP_pos
  have hC₀_nonneg : 0 ≤ C₀ := div_nonneg p.mhnnGapNumerator_nonneg hmu_pos.le
  have hC₀_lt_ε : C₀ < ε := by
    have hnum_lt : p.mhnnGapNumerator < ε * ((m : ℝ) * P) := by
      have h1 : 1 / ((m : ℝ) * ε) * p.mhnnGapNumerator < P := hP
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)] at h1
      linarith
    have hnum_lt_mu : p.mhnnGapNumerator < ε * p.mhnnLinearSyncRate P := by
      have hak := p.aMin_sub_k_pos
      dsimp only [mhnnLinearSyncRate]
      nlinarith
    dsimp only [C₀]
    rwa [div_lt_iff₀ hmu_pos]
  have hrate_eq : pP.mhnnLinearSyncRate pP.P = p.mhnnLinearSyncRate P := rfl
  have hC_eq : pP.mhnnGapNumerator / pP.mhnnLinearSyncRate pP.P = C₀ := rfl
  have h_traj : ∀ (g₀ : MHNNState m),
      0 ≤ pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1 ∧
      ∀ (t : ℝ), pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1 ≤ t → ∀ i j : Fin m,
        |neuronPotential (pP.mhnnLinearSemiflow t g₀) i -
            neuronPotential (pP.mhnnLinearSemiflow t g₀) j| ^ 2 ≤
          Real.exp (-p.mhnnLinearSyncRate P * (t - (pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1))) *
            |neuronPotential (pP.mhnnLinearSemiflow (pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1) g₀) i -
              neuronPotential (pP.mhnnLinearSemiflow (pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) +
                1) g₀) j| ^ 2 +
            C₀ ^ 2 := by
    intro g₀
    refine ⟨by linarith [pP.mhnnAbsorptionTime_nonneg (‖g₀‖ ^ 2)], fun t ht i j ↦ ?_⟩
    obtain ⟨_, _, hb⟩ := pP.mhnn_linear_interneuron_gap_sq_bound g₀ i j
    have hbt := hb t ht
    rwa [hC_eq, hrate_eq] at hbt
  have _ : Nonempty (Fin m) := ⟨p.firstNeuron⟩
  have hsync_lt :
      syncDegree (fun g₀ t i ↦ neuronPotential (pP.mhnnLinearSemiflow t g₀) i) < ε := by
    refine syncDegree_lt_of_forall_limsup_le _ hC₀_lt_ε fun g₀ i j ↦ ?_
    exact limsup_abs_le_of_exp_sq_bound
      (T₀ := pP.mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1) hmu_pos hC₀_nonneg
      fun t ht ↦ (h_traj g₀).2 t ht i j
  exact ⟨hmu_pos, hcons_pos, hC₀_nonneg, hC₀_lt_ε, hsync_lt, h_traj⟩

private lemma approx_exp_synchronization_mhnn_linear_of_rate (μ : ℝ → ℝ)
    (hμ_pos : ∀ {P : ℝ}, 0 < P → 0 < μ P)
    (hμ_le : ∀ {P : ℝ}, 0 < P → μ P ≤ p.mhnnLinearSyncRate P) :
    @IsApproxExpSynchronizable (MHNNState m) _ ⟨p.firstNeuron⟩
      (fun (P : ℝ) (g₀ : MHNNState m) (t : ℝ) (i : Fin m) ↦
        if hP : 0 < P then
          neuronPotential ({ p with P := P, P_pos := hP }.mhnnLinearSemiflow t g₀) i
        else neuronPotential g₀ i) := by
  intro ε hε
  refine ⟨p.mhnnLinearThreshold ε, μ, fun P hP_gt ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_le_of_lt (p.mhnnLinearThreshold_nonneg hε) hP_gt
  simp only [dite_eq_left hP_pos]
  obtain ⟨hmu_pos, _, hC₀_nonneg, hC₀_lt_ε, hsync_lt, h_exp⟩ :=
    p.approx_exp_synchronization_mhnn_linear_explicit hε hP_gt
  have hbdd_under : ∀ (g₀ : MHNNState m) (i j : Fin m),
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun t : ℝ ↦
          |neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnLinearSemiflow t g₀) i -
            neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnLinearSemiflow t g₀) j|) :=
    fun g₀ i j ↦ isBoundedUnder_abs_sub_of_exp_sq_bound hmu_pos hC₀_nonneg
      fun t ht ↦ (h_exp g₀).2 t ht i j
  have _ : Nonempty (Fin m) := ⟨p.firstNeuron⟩
  have hlim : ∀ (g₀ : MHNNState m) (i j : Fin m),
      Filter.limsup (fun t : ℝ ↦
        |neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnLinearSemiflow t g₀) i -
          neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnLinearSemiflow t g₀) j|)
        Filter.atTop ≤ p.mhnnGapNumerator / p.mhnnLinearSyncRate P :=
    fun g₀ i j ↦ limsup_abs_le_of_exp_sq_bound hmu_pos hC₀_nonneg
      fun t ht ↦ (h_exp g₀).2 t ht i j
  have hbdd_above := bddAbove_range_sup'_limsup_of_forall_le _ hlim
  have hrate : μ P ≤ p.mhnnLinearSyncRate P := hμ_le hP_pos
  have h_traj : ∀ (g₀ : MHNNState m), ∃ (T₀ C₀' : ℝ), 0 ≤ T₀ ∧ 0 ≤ C₀' ∧
      ∀ t : ℝ, T₀ < t → ∀ i j : Fin m,
        |neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnLinearSemiflow t g₀) i -
            neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnLinearSemiflow t g₀) j| ^ 2 ≤
          Real.exp (-μ P * (t - T₀)) *
            |neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnLinearSemiflow T₀ g₀) i -
              neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnLinearSemiflow T₀ g₀) j| ^ 2 +
            C₀' ^ 2 ∧
          C₀' < ε := by
    intro g₀
    refine ⟨_, _, (h_exp g₀).1, hC₀_nonneg, fun t ht i j ↦ ?_⟩
    let T₀ : ℝ :=
      ({ p with P := P, P_pos := hP_pos } : MHNNParams m).mhnnAbsorptionTime (‖g₀‖ ^ 2) + 1
    have hexp : Real.exp (-p.mhnnLinearSyncRate P * (t - T₀)) ≤ Real.exp (-μ P * (t - T₀)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hsq :
        0 ≤ |neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnLinearSemiflow T₀ g₀) i -
          neuronPotential ({ p with P := P, P_pos := hP_pos }.mhnnLinearSemiflow T₀ g₀) j| ^ 2 :=
      sq_nonneg _
    exact ⟨((h_exp g₀).2 t ht.le i j).trans (by gcongr), hC₀_lt_ε⟩
  exact ⟨hμ_pos hP_pos, hbdd_under, hbdd_above, hsync_lt, h_traj⟩

/-- **Corollary 3.2 (`\label{wP}`)**: With linear synaptic coupling
$-P \sum_{j=1}^m (u_i - u_j)$, the memristive Hopfield neural network is approximately
exponentially synchronizable with threshold $P^*(\varepsilon) = M_0 / (m \varepsilon)$
(`\eqref{wP}`) and sharp exponential convergence rate $\mu_{\mathrm{sharp}}(P) = (a - k) + m P$. -/
theorem approx_exp_synchronization_mhnn_linear :
    @IsApproxExpSynchronizable (MHNNState m) _ ⟨p.firstNeuron⟩
      (fun (P : ℝ) (g₀ : MHNNState m) (t : ℝ) (i : Fin m) ↦
        if hP : 0 < P then
          neuronPotential ({ p with P := P, P_pos := hP }.mhnnLinearSemiflow t g₀) i
        else neuronPotential g₀ i) :=
  p.approx_exp_synchronization_mhnn_linear_of_rate p.mhnnLinearSyncRate
    p.mhnnLinearSyncRate_pos (fun _ ↦ le_rfl)

/-- **Corollary 3.2 (`\label{wP}`), Conservative Rate Form**: `IsApproxExpSynchronizable` also
holds with the conservative exponential convergence rate $\mu(P) = a - k + P$ printed in
`\eqref{wP}`. -/
theorem approx_exp_synchronization_mhnn_linear_conservative :
    @IsApproxExpSynchronizable (MHNNState m) _ ⟨p.firstNeuron⟩
      (fun (P : ℝ) (g₀ : MHNNState m) (t : ℝ) (i : Fin m) ↦
        if hP : 0 < P then
          neuronPotential ({ p with P := P, P_pos := hP }.mhnnLinearSemiflow t g₀) i
        else neuronPotential g₀ i) :=
  p.approx_exp_synchronization_mhnn_linear_of_rate p.mhnnLinearConservativeRate
    p.mhnnLinearConservativeRate_pos p.mhnnLinearConservativeRate_le_mhnnLinearSyncRate

end MHNNParams

/-! ### 4. Non-Degenerate Witness -/

/-- Concrete non-degenerate witness instantiating `approx_exp_synchronization_mhnn_linear`,
`approx_exp_synchronization_mhnn_linear_conservative`, and
`approx_exp_synchronization_mhnn_linear_explicit` (`Corollary 3.2`, `\label{wP}`) on
`sampleMHNNParams`. -/
theorem sampleMHNNParams_linearSynchronization_witness :
    IsApproxExpSynchronizable
      (fun (P : ℝ) (g₀ : MHNNState 2) (t : ℝ) (i : Fin 2) ↦
        if hP : 0 < P then
          neuronPotential
            ({ sampleMHNNParams with P := P, P_pos := hP }.mhnnLinearSemiflow t g₀) i
        else neuronPotential g₀ i) ∧
    0 < sampleMHNNParams.mhnnLinearThreshold 1 ∧
    (let P := sampleMHNNParams.mhnnLinearThreshold 1 + 1
     let pP : MHNNParams 2 :=
       { sampleMHNNParams with
           P := P
           P_pos := lt_of_le_of_lt (sampleMHNNParams.mhnnLinearThreshold_nonneg zero_lt_one)
             (lt_add_one _) }
     let C₀ : ℝ := sampleMHNNParams.mhnnGapNumerator / sampleMHNNParams.mhnnLinearSyncRate P
     0 < sampleMHNNParams.mhnnLinearSyncRate P ∧
     0 < sampleMHNNParams.mhnnLinearConservativeRate P ∧
     0 ≤ C₀ ∧
     C₀ < 1 ∧
     syncDegree (fun g₀ t i ↦ neuronPotential (pP.mhnnLinearSemiflow t g₀) i) < 1) := by
  have hthresh_pos : 0 < sampleMHNNParams.mhnnLinearThreshold 1 := by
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
    rw [MHNNParams.mhnnLinearThreshold_def]
    positivity
  obtain ⟨hmu, hcons, hC0_nonneg, hC0_lt, hsync, _⟩ :=
    sampleMHNNParams.approx_exp_synchronization_mhnn_linear_explicit zero_lt_one
      (lt_add_one (sampleMHNNParams.mhnnLinearThreshold 1))
  exact ⟨sampleMHNNParams.approx_exp_synchronization_mhnn_linear, hthresh_pos, hmu, hcons,
    hC0_nonneg, hC0_lt, hsync⟩

end Papers.arxiv_2506_23279
