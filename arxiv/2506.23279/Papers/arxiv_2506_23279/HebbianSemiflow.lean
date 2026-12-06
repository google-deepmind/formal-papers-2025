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

public import «Papers».arxiv_2506_23279.HebbianDefs
public import «Papers».arxiv_2506_23279.HebbianLipschitz
public import «Papers».arxiv_2506_23279.Dissipative
public import PaperLib.Analysis.ODE.QuadraticLyapunovSemiflow
public import PaperLib.Dynamics.Semigroup.Defs

/-!
# Global Forward Semiflow and Synaptic Weight Decay for mHHNN

This module formalizes Section 4.1 (global forward well-posedness) and the synaptic weight
decay estimate `\eqref{wt}` from Section 4 (`Theorem 4.1`, `\label{TMH}`) of Yuncheng You,
*Approximate Synchronization of Memristive Hopfield Neural Networks* (`arXiv:2506.23279v1`),
under standard Lean axioms:

1. **Full quadratic Lyapunov framework for mHHNN**:
   `MHHNNParams.mhhnnC3` (`\eqref{C3}`), `MHHNNParams.mhhnnCw`, `MHHNNParams.mhhnnFullEnergy`,
   `MHHNNParams.mhhnnFullEnergyDeriv`, `MHHNNParams.mhhnnFullMu`, `MHHNNParams.mhhnnFullC`,
   and the differential decay estimate `MHHNNParams.mhhnnFullEnergyDeriv_decay`.
2. **Global forward semiflow (`\eqref{Heq}`)**:
   `MHHNNParams.mhhnnDissipativeODE`, `MHHNNParams.mhhnnSemiflow`,
   `MHHNNParams.existsUnique_globalForward_mhhnn`, and
   `MHHNNParams.isContinuousSemigroup_mhhnnSemiflow`.
3. **Synaptic weight decay (`\eqref{wt}`)**:
   `MHHNNParams.mhhnn_weight_sq_bound`.

## Main declarations

- `Papers.«arxiv-2506.23279».MHHNNParams.mhhnnC3`,
  `Papers.«arxiv-2506.23279».MHHNNParams.mhhnnCw`: quadratic Lyapunov scaling weights.
- `Papers.«arxiv-2506.23279».MHHNNParams.mhhnnDissipativeODE`,
  `Papers.«arxiv-2506.23279».MHHNNParams.mhhnnSemiflow`: dissipative autonomous ODE package and
  global forward semiflow of `\eqref{Heq}`.
- `Papers.«arxiv-2506.23279».MHHNNParams.existsUnique_globalForward_mhhnn`,
  `Papers.«arxiv-2506.23279».MHHNNParams.isContinuousSemigroup_mhhnnSemiflow`: global existence,
  uniqueness, and continuous dynamical semigroup property.
- `Papers.«arxiv-2506.23279».MHHNNParams.mhhnn_weight_sq_bound`: exponential bound `\eqref{wt}` on
  dynamic Hebbian synaptic weights $w_{ij}(t)^2$.

## Source correspondence

- Section 4.1 / `\eqref{Heq}`: `MHHNNParams.mhhnnDissipativeODE`, `MHHNNParams.mhhnnSemiflow`,
  `MHHNNParams.existsUnique_globalForward_mhhnn`,
  `MHHNNParams.isContinuousSemigroup_mhhnnSemiflow`.
- `Theorem 4.1` (`\label{TMH}`): `MHHNNParams.mhhnnC3` (`\eqref{C3}`),
  `MHHNNParams.mhhnn_weight_sq_bound` (`\eqref{wt}`).
-/

public section

namespace Papers.arxiv_2506_23279

open Filter Finset Metric Real Set
open scoped NNReal Topology

namespace MHHNNParams

variable {m : ℕ} (p : MHHNNParams m)

/-! ### 1. Global Forward Semiflow for the Memristive Hopfield–Hebbian Network -/

/-- Scaling constant
$C_3 = \frac{m \gamma_{\max}^2 / b + \frac{1}{2} b}{a_{\min} - \frac{1}{2} k \eta_{\max}^2} > 0$
(`\eqref{C3}`). -/
@[expose] noncomputable def mhhnnC3 : ℝ :=
  ((m : ℝ) * p.gammaMax ^ 2 / p.b + (1 / 2) * p.b) / (p.aMin - (1 / 2) * p.k * p.etaMax ^ 2)

lemma mhhnnC3_def :
    p.mhhnnC3 =
      ((m : ℝ) * p.gammaMax ^ 2 / p.b + (1 / 2) * p.b) /
        (p.aMin - (1 / 2) * p.k * p.etaMax ^ 2) :=
  rfl

lemma mhhnnC3_pos : 0 < p.mhhnnC3 := by
  have hb := p.b_pos
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hg : 0 ≤ p.gammaMax ^ 2 := sq_nonneg _
  have hd := p.aMin_sub_half_k_etaMax_sq_pos
  dsimp only [mhhnnC3]
  positivity

/-- Auxiliary synaptic weight Lyapunov coefficient
$C_w = \frac{4 m C_3^2 \beta^2}{b c_{\min}} + 1 > 0$. -/
@[expose] noncomputable def mhhnnCw : ℝ :=
  4 * (m : ℝ) * p.mhhnnC3 ^ 2 * p.beta ^ 2 / (p.b * p.cMin) + 1

lemma mhhnnCw_def :
    p.mhhnnCw = 4 * (m : ℝ) * p.mhhnnC3 ^ 2 * p.beta ^ 2 / (p.b * p.cMin) + 1 :=
  rfl

lemma mhhnnCw_pos : 0 < p.mhhnnCw := by
  have hb := p.b_pos; have hc := p.cMin_pos
  have hC3 := p.mhhnnC3_pos; have hbeta := p.beta_pos
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  dsimp only [mhhnnCw]
  positivity

/-- Full quadratic Lyapunov energy
$V_{\mathrm{full}}(g) = \sum_{i=1}^m C_3 u_i^2 + \sum_{i,j=1}^m C_w w_{ij}^2 + \rho^2$
on `MHHNNState m`. -/
@[expose] noncomputable def mhhnnFullEnergy (g : MHHNNState m) : ℝ :=
  (∑ i : Fin m, p.mhhnnC3 * (hebbianPotential g i) ^ 2) +
    (∑ i : Fin m, ∑ j : Fin m, p.mhhnnCw * (hebbianWeight g i j) ^ 2) +
    (hebbianMemductance g) ^ 2

/-- Formal orbital derivative of `p.mhhnnFullEnergy` along `p.field`. -/
@[expose] noncomputable def mhhnnFullEnergyDeriv (g : MHHNNState m) : ℝ :=
  (∑ i : Fin m, 2 * p.mhhnnC3 * hebbianPotential g i * hebbianPotential (p.field g) i) +
    (∑ i : Fin m, ∑ j : Fin m,
      2 * p.mhhnnCw * hebbianWeight g i j * hebbianWeight (p.field g) i j) +
    2 * hebbianMemductance g * hebbianMemductance (p.field g)

lemma mhhnnFullEnergyDeriv_def (g : MHHNNState m) :
    p.mhhnnFullEnergyDeriv g =
      (∑ i : Fin m, 2 * p.mhhnnC3 * hebbianPotential g i * hebbianPotential (p.field g) i) +
        (∑ i : Fin m, ∑ j : Fin m,
          2 * p.mhhnnCw * hebbianWeight g i j * hebbianWeight (p.field g) i j) +
        2 * hebbianMemductance g * hebbianMemductance (p.field g) :=
  rfl

/-- Global dissipation exponent
$\mu_{\mathrm{full}} = \min\{b / (2 C_3), c_{\min} / C_w, b\} > 0$. -/
@[expose] noncomputable def mhhnnFullMu : ℝ :=
  min (p.b / (2 * p.mhhnnC3)) (min (p.cMin / p.mhhnnCw) p.b)

lemma mhhnnFullMu_def :
    p.mhhnnFullMu = min (p.b / (2 * p.mhhnnC3)) (min (p.cMin / p.mhhnnCw) p.b) :=
  rfl

lemma mhhnnFullMu_pos : 0 < p.mhhnnFullMu := by
  have hb := p.b_pos; have hC3 := p.mhhnnC3_pos
  have hc := p.cMin_pos; have hCw := p.mhhnnCw_pos
  dsimp only [mhhnnFullMu]
  positivity

/-- Global inhomogeneous energy bound
$C_{\mathrm{full}} = m \frac{4 C_3^2 J_{\max}^2}{b} +
m^2 \frac{2 C_w^2 \lambda_{\max}^2 \beta^4}{c_{\min}}$. -/
@[expose] noncomputable def mhhnnFullC : ℝ :=
  (m : ℝ) * (4 * p.mhhnnC3 ^ 2 * p.jMax ^ 2 / p.b) +
    (m : ℝ) ^ 2 * (2 * p.mhhnnCw ^ 2 * p.lamMax ^ 2 * p.beta ^ 4 / p.cMin)

lemma mhhnnFullC_def :
    p.mhhnnFullC =
      (m : ℝ) * (4 * p.mhhnnC3 ^ 2 * p.jMax ^ 2 / p.b) +
        (m : ℝ) ^ 2 * (2 * p.mhhnnCw ^ 2 * p.lamMax ^ 2 * p.beta ^ 4 / p.cMin) :=
  rfl

lemma mhhnnFullC_nonneg : 0 ≤ p.mhhnnFullC := by
  have hb := p.b_pos; have hc := p.cMin_pos
  have hC3 := p.mhhnnC3_pos; have hCw := p.mhhnnCw_pos
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hJ : 0 ≤ p.jMax ^ 2 := sq_nonneg _
  have hlam : 0 ≤ p.lamMax ^ 2 := sq_nonneg _
  have hbeta := p.beta_pos
  dsimp only [mhhnnFullC]
  positivity

lemma continuous_mhhnnFullEnergy : Continuous p.mhhnnFullEnergy := by
  unfold mhhnnFullEnergy
  have hu : ∀ i : Fin m, Continuous fun g : MHHNNState m ↦ hebbianPotential g i := fun i ↦
    (continuous_apply (Sum.inl i)).comp
      (WithLp.linearEquiv 2 ℝ _).toContinuousLinearMap.continuous
  have hw : ∀ i j : Fin m, Continuous fun g : MHHNNState m ↦ hebbianWeight g i j := fun i j ↦
    (continuous_apply (Sum.inr (Sum.inl (i, j)))).comp
      (WithLp.linearEquiv 2 ℝ _).toContinuousLinearMap.continuous
  have hr : Continuous fun g : MHHNNState m ↦ hebbianMemductance g :=
    (continuous_apply (Sum.inr (Sum.inr ()))).comp
      (WithLp.linearEquiv 2 ℝ _).toContinuousLinearMap.continuous
  fun_prop

lemma mhhnnFullEnergy_bounds (g : MHHNNState m) :
    min (min p.mhhnnC3 p.mhhnnCw) 1 * ‖g‖ ^ 2 ≤ p.mhhnnFullEnergy g ∧
      p.mhhnnFullEnergy g ≤ max (max p.mhhnnC3 p.mhhnnCw) 1 * ‖g‖ ^ 2 := by
  rw [norm_sq_mhhnnState]
  dsimp only [mhhnnFullEnergy]
  set cLow := min (min p.mhhnnC3 p.mhhnnCw) 1
  set cHigh := max (max p.mhhnnC3 p.mhhnnCw) 1
  have hcLow_C3 : cLow ≤ p.mhhnnC3 := (min_le_left _ _).trans (min_le_left _ _)
  have hcLow_Cw : cLow ≤ p.mhhnnCw := (min_le_left _ _).trans (min_le_right _ _)
  have hcLow_1 : cLow ≤ 1 := min_le_right _ _
  have hcHigh_C3 : p.mhhnnC3 ≤ cHigh := (le_max_left _ _).trans (le_max_left _ _)
  have hcHigh_Cw : p.mhhnnCw ≤ cHigh := (le_max_right _ _).trans (le_max_left _ _)
  have hcHigh_1 : 1 ≤ cHigh := le_max_right _ _
  have hu_low : cLow * (∑ i : Fin m, (hebbianPotential g i) ^ 2) ≤
      ∑ i : Fin m, p.mhhnnC3 * (hebbianPotential g i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right hcLow_C3 (sq_nonneg _)
  have hw_low : cLow * (∑ i : Fin m, ∑ j : Fin m, (hebbianWeight g i j) ^ 2) ≤
      ∑ i : Fin m, ∑ j : Fin m, p.mhhnnCw * (hebbianWeight g i j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right hcLow_Cw (sq_nonneg _)
  have hr_low : cLow * (hebbianMemductance g) ^ 2 ≤ (hebbianMemductance g) ^ 2 := by
    nlinarith [sq_nonneg (hebbianMemductance g)]
  have hu_high : (∑ i : Fin m, p.mhhnnC3 * (hebbianPotential g i) ^ 2) ≤
      cHigh * (∑ i : Fin m, (hebbianPotential g i) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right hcHigh_C3 (sq_nonneg _)
  have hw_high : (∑ i : Fin m, ∑ j : Fin m, p.mhhnnCw * (hebbianWeight g i j) ^ 2) ≤
      cHigh * (∑ i : Fin m, ∑ j : Fin m, (hebbianWeight g i j) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right hcHigh_Cw (sq_nonneg _)
  have hr_high : (hebbianMemductance g) ^ 2 ≤ cHigh * (hebbianMemductance g) ^ 2 := by
    nlinarith [sq_nonneg (hebbianMemductance g)]
  exact ⟨by linarith, by linarith⟩

lemma hasDerivWithinAt_mhhnnFullEnergy {y : ℝ → MHHNNState m} {a b t : ℝ}
    (hderiv : ∀ s ∈ Set.Ico a b, HasDerivWithinAt y (p.field (y s)) (Set.Ici s) s)
    (ht : t ∈ Set.Ico a b) :
    HasDerivWithinAt (p.mhhnnFullEnergy ∘ y) (p.mhhnnFullEnergyDeriv (y t)) (Set.Ici t) t := by
  have hy := hderiv t ht
  let toFunCLM : MHHNNState m →L[ℝ] (Fin m ⊕ (Fin m × Fin m) ⊕ Unit → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin m ⊕ (Fin m × Fin m) ⊕ Unit → ℝ)).toContinuousLinearMap
  have hu : ∀ i : Fin m, HasDerivWithinAt (fun s ↦ hebbianPotential (y s) i)
      (hebbianPotential (p.field (y t)) i) (Set.Ici t) t := fun i ↦
    ((ContinuousLinearMap.proj (Sum.inl i)).comp toFunCLM).hasFDerivAt.comp_hasDerivWithinAt t hy
  have hw : ∀ i j : Fin m, HasDerivWithinAt (fun s ↦ hebbianWeight (y s) i j)
      (hebbianWeight (p.field (y t)) i j) (Set.Ici t) t := fun i j ↦
    ((ContinuousLinearMap.proj (Sum.inr (Sum.inl (i, j)))).comp
      toFunCLM).hasFDerivAt.comp_hasDerivWithinAt t hy
  have hr : HasDerivWithinAt (fun s ↦ hebbianMemductance (y s))
      (hebbianMemductance (p.field (y t))) (Set.Ici t) t :=
    ((ContinuousLinearMap.proj (Sum.inr (Sum.inr ()))).comp
      toFunCLM).hasFDerivAt.comp_hasDerivWithinAt t hy
  have hsum_u : HasDerivWithinAt
      (fun s ↦ ∑ i : Fin m, p.mhhnnC3 * (hebbianPotential (y s) i) ^ 2)
      (∑ i : Fin m, 2 * p.mhhnnC3 * hebbianPotential (y t) i *
        hebbianPotential (p.field (y t)) i) (Set.Ici t) t := by
    have hfun : (fun s ↦ ∑ i ∈ Finset.univ, p.mhhnnC3 * (hebbianPotential (y s) i) ^ 2) =
        ∑ i ∈ Finset.univ, fun s ↦ p.mhhnnC3 * (hebbianPotential (y s) i) ^ 2 := by
      ext s; simp
    rw [hfun]
    refine HasDerivWithinAt.sum fun i _ ↦ ?_
    convert ((hu i).mul (hu i)).const_mul p.mhhnnC3 using 1
    · ext s; simp [sq]
    · ring
  have hsum_w : HasDerivWithinAt
      (fun s ↦ ∑ i : Fin m, ∑ j : Fin m, p.mhhnnCw * (hebbianWeight (y s) i j) ^ 2)
      (∑ i : Fin m, ∑ j : Fin m,
        2 * p.mhhnnCw * hebbianWeight (y t) i j * hebbianWeight (p.field (y t)) i j)
      (Set.Ici t) t := by
    have hfun1 : (fun s ↦ ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
        p.mhhnnCw * (hebbianWeight (y s) i j) ^ 2) =
        ∑ i ∈ Finset.univ, fun s ↦ ∑ j ∈ Finset.univ,
          p.mhhnnCw * (hebbianWeight (y s) i j) ^ 2 := by
      ext s; simp
    rw [hfun1]
    refine HasDerivWithinAt.sum fun i _ ↦ ?_
    have hfun2 : (fun s ↦ ∑ j ∈ Finset.univ, p.mhhnnCw * (hebbianWeight (y s) i j) ^ 2) =
        ∑ j ∈ Finset.univ, fun s ↦ p.mhhnnCw * (hebbianWeight (y s) i j) ^ 2 := by
      ext s; simp
    rw [hfun2]
    refine HasDerivWithinAt.sum fun j _ ↦ ?_
    convert ((hw i j).mul (hw i j)).const_mul p.mhhnnCw using 1
    · ext s; simp [sq]
    · ring
  have hr_sq : HasDerivWithinAt (fun s ↦ (hebbianMemductance (y s)) ^ 2)
      (2 * hebbianMemductance (y t) * hebbianMemductance (p.field (y t))) (Set.Ici t) t := by
    convert hr.mul hr using 1
    · ext s; simp [sq]
    · ring
  exact (hsum_u.add hsum_w).add hr_sq

/-- Nonnegativity of the symmetric difference coupling sum
$\sum_{i=1}^m u_i \sum_{j=1}^m (u_i - u_j) = \frac{1}{2} \sum_{i,j=1}^m (u_i - u_j)^2 \ge 0$. -/
lemma sum_mul_sum_sub_nonneg {m : ℕ} (u : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, u i * ∑ j : Fin m, (u i - u j) := by
  have hswap : (∑ i : Fin m, ∑ j : Fin m, u i * (u i - u j)) =
      ∑ i : Fin m, ∑ j : Fin m, u j * (u j - u i) := by
    rw [Finset.sum_comm]
  have h2 : 2 * (∑ i : Fin m, u i * ∑ j : Fin m, (u i - u j)) =
      ∑ i : Fin m, ∑ j : Fin m, (u i - u j) ^ 2 := by
    have h1 : (∑ i : Fin m, ∑ j : Fin m, u i * (u i - u j)) +
        (∑ i : Fin m, ∑ j : Fin m, u j * (u j - u i)) =
        ∑ i : Fin m, ∑ j : Fin m, (u i - u j) ^ 2 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hdist : (∑ i : Fin m, u i * ∑ j : Fin m, (u i - u j)) =
        ∑ i : Fin m, ∑ j : Fin m, u i * (u i - u j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    linarith
  have hsq : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (u i - u j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  linarith

lemma mhhnnFullEnergyDeriv_decay (g : MHHNNState m) :
    p.mhhnnFullEnergyDeriv g + p.mhhnnFullMu * p.mhhnnFullEnergy g ≤ p.mhhnnFullC := by
  let u := hebbianPotential g
  let w := hebbianWeight g
  let r := hebbianMemductance g
  have hC3 := p.mhhnnC3_pos
  have hCw := p.mhhnnCw_pos
  have hb := p.b_pos
  have hc := p.cMin_pos
  have hk := p.k_pos
  have hbeta := p.beta_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have := p.two_le_m; exact_mod_cast (by omega : 0 < m)
  have hcoup_nonneg : 0 ≤ ∑ i : Fin m, u i * ∑ j : Fin m, (u i - u j) :=
    sum_mul_sum_sub_nonneg u
  have hC3_id : p.mhhnnC3 * (p.aMin - (1 / 2) * p.k * p.etaMax ^ 2) =
      (m : ℝ) * p.gammaMax ^ 2 / p.b + (1 / 2) * p.b :=
    div_mul_cancel₀ _ p.aMin_sub_half_k_etaMax_sq_pos.ne'
  have hu_term : ∀ i : Fin m,
      2 * p.mhhnnC3 * u i * (-p.a i * u i +
        (∑ j : Fin m, w i j * p.f j (u j)) +
        p.k * hebbianWindow (p.eta i) r * u i + p.J i) ≤
      (-2 * p.mhhnnC3 * (p.aMin - (1 / 2) * p.k * p.etaMax ^ 2) + p.b / 2) * (u i) ^ 2 +
        (∑ j : Fin m, (4 * (m : ℝ) * p.mhhnnC3 ^ 2 * p.beta ^ 2 / p.b) * (w i j) ^ 2) +
        4 * p.mhhnnC3 ^ 2 * p.jMax ^ 2 / p.b := by
    intro i
    have hai : -p.a i * (u i) ^ 2 ≤ -p.aMin * (u i) ^ 2 := by
      have := p.aMin_le i; nlinarith [sq_nonneg (u i)]
    have hwin_i : hebbianWindow (p.eta i) r ≤ (1 / 2) * p.etaMax ^ 2 := by
      have h1 := hebbianWindow_le_half_sq_sub_half_sq (p.eta i) r
      have h2 : (p.eta i) ^ 2 ≤ p.etaMax ^ 2 :=
        sq_le_sq.mpr
          (by rw [abs_of_pos (p.eta_pos i), abs_of_pos p.etaMax_pos]; exact p.eta_le_etaMax i)
      nlinarith [sq_nonneg r]
    have hwin : p.k * hebbianWindow (p.eta i) r * (u i) ^ 2 ≤
        (1 / 2) * p.k * p.etaMax ^ 2 * (u i) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hwin_i (sq_nonneg (u i))) hk.le
      linarith
    have hsyn : 2 * p.mhhnnC3 * u i * (∑ j : Fin m, w i j * p.f j (u j)) ≤
        (p.b / 4) * (u i) ^ 2 +
          ∑ j : Fin m, (4 * (m : ℝ) * p.mhhnnC3 ^ 2 * p.beta ^ 2 / p.b) * (w i j) ^ 2 := by
      have hsum_eq : 2 * p.mhhnnC3 * u i * (∑ j : Fin m, w i j * p.f j (u j)) =
          ∑ j : Fin m, 2 * p.mhhnnC3 * u i * (w i j * p.f j (u j)) := by
        rw [Finset.mul_sum]
      rw [hsum_eq]
      have hsplit : (p.b / 4) * (u i) ^ 2 =
          ∑ _j : Fin m, (p.b / (4 * (m : ℝ))) * (u i) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']
      rw [hsplit, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hf_abs : |p.f j (u j)| ≤ p.beta := p.abs_f_le j (u j)
      have hprod : 2 * p.mhhnnC3 * u i * (w i j * p.f j (u j)) ≤
          2 * p.mhhnnC3 * p.beta * |u i| * |w i j| := by
        calc 2 * p.mhhnnC3 * u i * (w i j * p.f j (u j))
          _ ≤ |2 * p.mhhnnC3 * u i * (w i j * p.f j (u j))| := le_abs_self _
          _ = 2 * p.mhhnnC3 * (|u i| * (|w i j| * |p.f j (u j)|)) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hC3, abs_mul]
            ring
          _ ≤ 2 * p.mhhnnC3 * (|u i| * (|w i j| * p.beta)) := by gcongr
          _ = 2 * p.mhhnnC3 * p.beta * |u i| * |w i j| := by ring
      have hsq : 0 ≤ (p.b * |u i| - 4 * (m : ℝ) * p.mhhnnC3 * p.beta * |w i j|) ^ 2 := sq_nonneg _
      have hu2 : |u i| ^ 2 = (u i) ^ 2 := sq_abs (u i)
      have hw2 : |w i j| ^ 2 = (w i j) ^ 2 := sq_abs (w i j)
      have hmul := mul_le_mul_of_nonneg_right hsq
        (inv_nonneg.mpr (by positivity : 0 ≤ 4 * (m : ℝ) * p.b))
      have hc1 : p.b ^ 2 * (4 * (m : ℝ) * p.b)⁻¹ = p.b / (4 * (m : ℝ)) := by
        field_simp [hm_pos.ne', hb.ne']
      have hc2 : (4 * (m : ℝ) * p.mhhnnC3 * p.beta) ^ 2 * (4 * (m : ℝ) * p.b)⁻¹ =
          4 * (m : ℝ) * p.mhhnnC3 ^ 2 * p.beta ^ 2 / p.b := by
        field_simp [hm_pos.ne', hb.ne']
      have hc3 : 2 * p.b * (4 * (m : ℝ) * p.mhhnnC3 * p.beta) * (4 * (m : ℝ) * p.b)⁻¹ =
          2 * p.mhhnnC3 * p.beta := by
        field_simp [hm_pos.ne', hb.ne']
      have hexp :
          (p.b * |u i| - 4 * (m : ℝ) * p.mhhnnC3 * p.beta * |w i j|) ^ 2 *
            (4 * (m : ℝ) * p.b)⁻¹ =
          p.b / (4 * (m : ℝ)) * (u i) ^ 2 +
            4 * (m : ℝ) * p.mhhnnC3 ^ 2 * p.beta ^ 2 / p.b * (w i j) ^ 2 -
            2 * p.mhhnnC3 * p.beta * |u i| * |w i j| := by
        rw [← hu2, ← hw2]
        linear_combination (|u i| ^ 2) * hc1 + (|w i j| ^ 2) * hc2 - (|u i| * |w i j|) * hc3
      linarith
    have hJ : 2 * p.mhhnnC3 * p.J i * u i ≤
        (p.b / 4) * (u i) ^ 2 + 4 * p.mhhnnC3 ^ 2 * p.jMax ^ 2 / p.b := by
      have hJabs : 2 * p.mhhnnC3 * p.J i * u i ≤ 2 * p.mhhnnC3 * p.jMax * |u i| := by
        calc 2 * p.mhhnnC3 * p.J i * u i
          _ ≤ |2 * p.mhhnnC3 * p.J i * u i| := le_abs_self _
          _ = 2 * p.mhhnnC3 * |p.J i| * |u i| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * p.mhhnnC3)]
          _ ≤ 2 * p.mhhnnC3 * p.jMax * |u i| := by gcongr; exact p.abs_J_le_jMax i
      have hsq : 0 ≤ (p.b * |u i| - 4 * p.mhhnnC3 * p.jMax) ^ 2 := sq_nonneg _
      have hu2 : |u i| ^ 2 = (u i) ^ 2 := sq_abs (u i)
      have hmul := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (by positivity : 0 ≤ 4 * p.b))
      have hc1 : p.b ^ 2 * (4 * p.b)⁻¹ = p.b / 4 := by field_simp [hb.ne']
      have hc2 : (4 * p.mhhnnC3 * p.jMax) ^ 2 * (4 * p.b)⁻¹ =
          4 * p.mhhnnC3 ^ 2 * p.jMax ^ 2 / p.b := by field_simp [hb.ne']
      have hc3 : 2 * p.b * (4 * p.mhhnnC3 * p.jMax) * (4 * p.b)⁻¹ =
          2 * p.mhhnnC3 * p.jMax := by field_simp [hb.ne']
      have hexp :
          (p.b * |u i| - 4 * p.mhhnnC3 * p.jMax) ^ 2 * (4 * p.b)⁻¹ =
          p.b / 4 * (u i) ^ 2 + 4 * p.mhhnnC3 ^ 2 * p.jMax ^ 2 / p.b -
            2 * p.mhhnnC3 * p.jMax * |u i| := by
        rw [← hu2]
        linear_combination (|u i| ^ 2) * hc1 + hc2 - |u i| * hc3
      linarith
    have hid : 2 * p.mhhnnC3 * u i * (-p.a i * u i +
        (∑ j : Fin m, w i j * p.f j (u j)) +
        p.k * hebbianWindow (p.eta i) r * u i + p.J i) =
        2 * p.mhhnnC3 * (-p.a i * (u i) ^ 2 + p.k * hebbianWindow (p.eta i) r * (u i) ^ 2) +
          2 * p.mhhnnC3 * u i * (∑ j : Fin m, w i j * p.f j (u j)) +
          2 * p.mhhnnC3 * p.J i * u i := by ring
    have hc3_nonneg : 0 ≤ 2 * p.mhhnnC3 := by positivity
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hai hwin) hc3_nonneg
    linarith
  have hw_term : ∀ i j : Fin m,
      2 * p.mhhnnCw * w i j * (-p.c i j * w i j + p.lam i j * p.f i (u i) * p.f j (u j)) ≤
      -2 * p.cMin * p.mhhnnCw * (w i j) ^ 2 +
        2 * p.mhhnnCw * p.lamMax * p.beta ^ 2 * |w i j| := by
    intro i j
    have hcij : -p.c i j * (w i j) ^ 2 ≤ -p.cMin * (w i j) ^ 2 := by
      have := p.cMin_le i j; nlinarith [sq_nonneg (w i j)]
    have hlam : 2 * p.mhhnnCw * w i j * (p.lam i j * p.f i (u i) * p.f j (u j)) ≤
        2 * p.mhhnnCw * p.lamMax * p.beta ^ 2 * |w i j| := by
      have hlam_nonneg := p.lamMax_nonneg
      calc 2 * p.mhhnnCw * w i j * (p.lam i j * p.f i (u i) * p.f j (u j))
        _ ≤ |2 * p.mhhnnCw * w i j * (p.lam i j * p.f i (u i) * p.f j (u j))| := le_abs_self _
        _ = 2 * p.mhhnnCw * (|p.lam i j| * (|p.f i (u i)| * |p.f j (u j)|)) * |w i j| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hCw, abs_mul, abs_mul]
          ring
        _ ≤ 2 * p.mhhnnCw * (p.lamMax * (p.beta * p.beta)) * |w i j| := by
          gcongr
          · exact p.abs_lam_le_lamMax i j
          · exact p.abs_f_le i (u i)
          · exact p.abs_f_le j (u j)
        _ = 2 * p.mhhnnCw * p.lamMax * p.beta ^ 2 * |w i j| := by ring
    have hid : 2 * p.mhhnnCw * w i j * (-p.c i j * w i j + p.lam i j * p.f i (u i) * p.f j (u j)) =
        2 * p.mhhnnCw * (-p.c i j * (w i j) ^ 2) +
          2 * p.mhhnnCw * w i j * (p.lam i j * p.f i (u i) * p.f j (u j)) := by ring
    have h1 := mul_le_mul_of_nonneg_left hcij (by positivity : 0 ≤ 2 * p.mhhnnCw)
    linarith
  have hw_quad : ∀ i j : Fin m,
      2 * p.mhhnnCw * w i j * (-p.c i j * w i j + p.lam i j * p.f i (u i) * p.f j (u j)) +
        (4 * (m : ℝ) * p.mhhnnC3 ^ 2 * p.beta ^ 2 / p.b) * (w i j) ^ 2 ≤
      -p.cMin * (w i j) ^ 2 + 2 * p.mhhnnCw ^ 2 * p.lamMax ^ 2 * p.beta ^ 4 / p.cMin := by
    intro i j
    have h1 := hw_term i j
    have hCw_id : p.mhhnnCw * p.cMin = 4 * (m : ℝ) * p.mhhnnC3 ^ 2 * p.beta ^ 2 / p.b + p.cMin := by
      dsimp only [mhhnnCw]
      field_simp [hb.ne', hc.ne']
    have hsq : 0 ≤ (p.cMin * |w i j| - 2 * p.mhhnnCw * p.lamMax * p.beta ^ 2) ^ 2 := sq_nonneg _
    have hw2 : |w i j| ^ 2 = (w i j) ^ 2 := sq_abs (w i j)
    have hmul := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (by positivity : 0 ≤ 2 * p.cMin))
    have hc1 : p.cMin ^ 2 * (2 * p.cMin)⁻¹ = (1 / 2) * p.cMin := by field_simp [hc.ne']
    have hc2 : (2 * p.mhhnnCw * p.lamMax * p.beta ^ 2) ^ 2 * (2 * p.cMin)⁻¹ =
        2 * p.mhhnnCw ^ 2 * p.lamMax ^ 2 * p.beta ^ 4 / p.cMin := by field_simp [hc.ne']
    have hc3 : 2 * p.cMin * (2 * p.mhhnnCw * p.lamMax * p.beta ^ 2) * (2 * p.cMin)⁻¹ =
        2 * p.mhhnnCw * p.lamMax * p.beta ^ 2 := by field_simp [hc.ne']
    have hexp :
        (p.cMin * |w i j| - 2 * p.mhhnnCw * p.lamMax * p.beta ^ 2) ^ 2 * (2 * p.cMin)⁻¹ =
        (1 / 2) * p.cMin * (w i j) ^ 2 +
          2 * p.mhhnnCw ^ 2 * p.lamMax ^ 2 * p.beta ^ 4 / p.cMin -
          2 * p.mhhnnCw * p.lamMax * p.beta ^ 2 * |w i j| := by
      rw [← hw2]
      linear_combination (|w i j| ^ 2) * hc1 + hc2 - |w i j| * hc3
    have h_w_alg :
        -2 * p.cMin * p.mhhnnCw * (w i j) ^ 2 +
          (4 * (m : ℝ) * p.mhhnnC3 ^ 2 * p.beta ^ 2 / p.b) * (w i j) ^ 2 +
          (1 / 2) * p.cMin * (w i j) ^ 2 ≤ -p.cMin * (w i j) ^ 2 := by
      have heq :
          -2 * p.cMin * p.mhhnnCw * (w i j) ^ 2 +
            (4 * (m : ℝ) * p.mhhnnC3 ^ 2 * p.beta ^ 2 / p.b) * (w i j) ^ 2 +
            (1 / 2) * p.cMin * (w i j) ^ 2 =
          -p.cMin * (w i j) ^ 2 -
            (4 * (m : ℝ) * p.mhhnnC3 ^ 2 * p.beta ^ 2 / p.b + (1 / 2) * p.cMin) * (w i j) ^ 2 := by
        linear_combination -2 * (w i j) ^ 2 * hCw_id
      have hrem : 0 ≤
          (4 * (m : ℝ) * p.mhhnnC3 ^ 2 * p.beta ^ 2 / p.b + (1 / 2) * p.cMin) * (w i j) ^ 2 := by
        have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        positivity
      linarith
    linarith
  have hr_term : 2 * r * ((∑ i : Fin m, p.gamma i * u i) - p.b * r) ≤
      (∑ i : Fin m, ((m : ℝ) * p.gammaMax ^ 2 / p.b) * (u i) ^ 2) - p.b * r ^ 2 := by
    have hsum_eq : 2 * r * (∑ i : Fin m, p.gamma i * u i) =
        ∑ i : Fin m, 2 * p.gamma i * u i * r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsplit : p.b * r ^ 2 = ∑ _i : Fin m, (p.b / (m : ℝ)) * r ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    have hpair : ∑ i : Fin m, 2 * p.gamma i * u i * r ≤
        ∑ i : Fin m, (((m : ℝ) * p.gammaMax ^ 2 / p.b) * (u i) ^ 2 + (p.b / (m : ℝ)) * r ^ 2) := by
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
    rw [Finset.sum_add_distrib, ← hsplit] at hpair
    linarith [show 2 * r * ((∑ i : Fin m, p.gamma i * u i) - p.b * r) =
      2 * r * (∑ i : Fin m, p.gamma i * u i) - 2 * p.b * r ^ 2 by ring]
  have hderiv_bound : p.mhhnnFullEnergyDeriv g ≤
      -(p.b / 2) * (∑ i : Fin m, (u i) ^ 2) - p.cMin * (∑ i : Fin m, ∑ j : Fin m, (w i j) ^ 2) -
        p.b * r ^ 2 + p.mhhnnFullC := by
    have h_u_decomp :
        (∑ i : Fin m, 2 * p.mhhnnC3 * u i * hebbianPotential (p.field g) i) =
        (∑ i : Fin m, 2 * p.mhhnnC3 * u i * (-p.a i * u i +
          (∑ j : Fin m, w i j * p.f j (u j)) +
          p.k * hebbianWindow (p.eta i) r * u i + p.J i)) -
        2 * p.mhhnnC3 * p.P * (∑ i : Fin m, u i * ∑ j : Fin m, (u i - u j)) := by
      simp only [hebbianPotential_field, u, w, r]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hcoup_drop : 0 ≤ 2 * p.mhhnnC3 * p.P * (∑ i : Fin m, u i * ∑ j : Fin m, (u i - u j)) := by
      have hP := p.P_pos.le; positivity
    have hsum_u_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hu_term i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum_u_le
    have hsum_w_le :
        (∑ i : Fin m, ∑ j : Fin m,
          2 * p.mhhnnCw * w i j * hebbianWeight (p.field g) i j) +
        (∑ i : Fin m, ∑ j : Fin m,
          (4 * (m : ℝ) * p.mhhnnC3 ^ 2 * p.beta ^ 2 / p.b) * (w i j) ^ 2) ≤
        -p.cMin * (∑ i : Fin m, ∑ j : Fin m, (w i j) ^ 2) +
          (m : ℝ) ^ 2 * (2 * p.mhhnnCw ^ 2 * p.lamMax ^ 2 * p.beta ^ 4 / p.cMin) := by
      have hcomb := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hw_quad i j
      simp only [hebbianWeight_field, u, w, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum] at hcomb ⊢
      linarith [show (m : ℝ) *
          ((m : ℝ) * (2 * p.mhhnnCw ^ 2 * p.lamMax ^ 2 * p.beta ^ 4 / p.cMin)) =
        (m : ℝ) ^ 2 * (2 * p.mhhnnCw ^ 2 * p.lamMax ^ 2 * p.beta ^ 4 / p.cMin) by ring]
    dsimp only [mhhnnFullEnergyDeriv, mhhnnFullC]
    rw [h_u_decomp]
    simp only [hebbianMemductance_field, u, w, r]
    have hcoeff : (-2 * p.mhhnnC3 * (p.aMin - (1 / 2) * p.k * p.etaMax ^ 2) + p.b / 2) +
        (m : ℝ) * p.gammaMax ^ 2 / p.b ≤ -(p.b / 2) := by
      have hnonneg : 0 ≤ (m : ℝ) * p.gammaMax ^ 2 / p.b := by
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; positivity
      linarith
    have hsum_combine :
        (-2 * p.mhhnnC3 * (p.aMin - (1 / 2) * p.k * p.etaMax ^ 2) + p.b / 2) *
          (∑ i : Fin m, (u i) ^ 2) +
        ((m : ℝ) * p.gammaMax ^ 2 / p.b) * (∑ i : Fin m, (u i) ^ 2) ≤
        -(p.b / 2) * (∑ i : Fin m, (u i) ^ 2) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hcoeff
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i))
    have hgam_sum : (∑ i : Fin m, ((m : ℝ) * p.gammaMax ^ 2 / p.b) * (u i) ^ 2) =
        ((m : ℝ) * p.gammaMax ^ 2 / p.b) * (∑ i : Fin m, (u i) ^ 2) := by
      rw [Finset.mul_sum]
    rw [hgam_sum] at hr_term
    simp only [← Finset.mul_sum] at hsum_w_le
    dsimp only [u, w, r] at hsum_u_le hsum_w_le hsum_combine hr_term hcoup_drop
    linarith
  have hmu_u : p.mhhnnFullMu * (∑ i : Fin m, p.mhhnnC3 * (u i) ^ 2) ≤
      (p.b / 2) * (∑ i : Fin m, (u i) ^ 2) := by
    have hmu1 : p.mhhnnFullMu ≤ p.b / (2 * p.mhhnnC3) := min_le_left _ _
    have hmu2 : p.mhhnnFullMu * p.mhhnnC3 ≤ p.b / 2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * p.mhhnnC3)).mp hmu1
      linarith
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have : p.mhhnnFullMu * (p.mhhnnC3 * (u i) ^ 2) = (p.mhhnnFullMu * p.mhhnnC3) * (u i) ^ 2 := by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hmu2 (sq_nonneg _)
  have hmu_w : p.mhhnnFullMu * (∑ i : Fin m, ∑ j : Fin m, p.mhhnnCw * (w i j) ^ 2) ≤
      p.cMin * (∑ i : Fin m, ∑ j : Fin m, (w i j) ^ 2) := by
    have hmu1 : p.mhhnnFullMu ≤ p.cMin / p.mhhnnCw := (min_le_right _ _).trans (min_le_left _ _)
    have hmu2 : p.mhhnnFullMu * p.mhhnnCw ≤ p.cMin := (le_div_iff₀ hCw).mp hmu1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have : p.mhhnnFullMu * (p.mhhnnCw * (w i j) ^ 2) =
        (p.mhhnnFullMu * p.mhhnnCw) * (w i j) ^ 2 := by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hmu2 (sq_nonneg _)
  have hmu_r : p.mhhnnFullMu * r ^ 2 ≤ p.b * r ^ 2 :=
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _)
  dsimp only [mhhnnFullEnergy]
  linarith

/-- Global dissipative ODE structure for the memristive Hopfield–Hebbian neural network
`\eqref{Heq}`. -/
noncomputable def mhhnnDissipativeODE : ODE.DissipativeAutonomousODE (MHHNNState m) where
  v := p.field
  lipschitzOn_closedBall _ hR := p.exists_lipschitzOnWith_field_closedBall hR
  energy := p.mhhnnFullEnergy
  continuous_energy := p.continuous_mhhnnFullEnergy
  energyDeriv := p.mhhnnFullEnergyDeriv
  cLow := min (min p.mhhnnC3 p.mhhnnCw) 1
  cHigh := max (max p.mhhnnC3 p.mhhnnCw) 1
  μ := p.mhhnnFullMu
  C := p.mhhnnFullC
  cLow_pos := lt_min (lt_min p.mhhnnC3_pos p.mhhnnCw_pos) zero_lt_one
  cHigh_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  μ_pos := p.mhhnnFullMu_pos
  C_nonneg := p.mhhnnFullC_nonneg
  cLow_mul_norm_sq_le g := (p.mhhnnFullEnergy_bounds g).1
  energy_le_cHigh_mul_norm_sq g := (p.mhhnnFullEnergy_bounds g).2
  hasDerivWithinAt_energy hderiv ht := p.hasDerivWithinAt_mhhnnFullEnergy hderiv ht
  energyDeriv_decay g := p.mhhnnFullEnergyDeriv_decay g

/-- Global forward solution semiflow `{S(t)}_{t ≥ 0}` of the memristive Hopfield–Hebbian
neural network `\eqref{Heq}`. -/
@[expose] noncomputable def mhhnnSemiflow (t : ℝ) (g₀ : MHHNNState m) : MHHNNState m :=
  p.mhhnnDissipativeODE.sol t g₀

lemma mhhnnSemiflow_def (t : ℝ) (g₀ : MHHNNState m) :
    p.mhhnnSemiflow t g₀ = p.mhhnnDissipativeODE.sol t g₀ :=
  rfl

lemma mhhnnSemiflow_zero (g₀ : MHHNNState m) : p.mhhnnSemiflow 0 g₀ = g₀ :=
  p.mhhnnDissipativeODE.sol_zero g₀

lemma hasDerivWithinAt_mhhnnSemiflow_Ici (g₀ : MHHNNState m) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ p.mhhnnSemiflow s g₀)
      (p.field (p.mhhnnSemiflow t g₀)) (Set.Ici t) t := by
  dsimp only [mhhnnSemiflow, mhhnnDissipativeODE]
  exact p.mhhnnDissipativeODE.hasDerivWithinAt_sol_Ici g₀ ht

lemma continuousOn_mhhnnSemiflow_Icc (g₀ : MHHNNState m) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun s ↦ p.mhhnnSemiflow s g₀) (Set.Icc 0 T) :=
  p.mhhnnDissipativeODE.continuousOn_sol_Icc g₀ hT

/-- Global existence and uniqueness of forward solutions for the memristive Hopfield–Hebbian
neural network `\eqref{Heq}`. -/
theorem existsUnique_globalForward_mhhnn (g₀ : MHHNNState m) :
    (p.mhhnnSemiflow 0 g₀ = g₀ ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (fun s ↦ p.mhhnnSemiflow s g₀)
          (p.field (p.mhhnnSemiflow t g₀)) (Set.Ici t) t) ∧
    ∀ (z : ℝ → MHHNNState m) (T : ℝ), 0 ≤ T →
      z 0 = g₀ →
      ContinuousOn z (Set.Icc 0 T) →
      (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt z (p.field (z t)) (Set.Ici t) t) →
      Set.EqOn z (fun t ↦ p.mhhnnSemiflow t g₀) (Set.Icc 0 T) :=
  ⟨⟨p.mhhnnSemiflow_zero g₀, fun _ ht ↦ p.hasDerivWithinAt_mhhnnSemiflow_Ici g₀ ht⟩,
    fun _ _ hT hz₀ hcont hd ↦ p.mhhnnDissipativeODE.eqOn_sol_of_isSol hT hz₀ hcont hd⟩

/-- `{p.mhhnnSemiflow t}_{t ≥ 0}` forms a continuous dynamical semigroup on `MHHNNState m`. -/
theorem isContinuousSemigroup_mhhnnSemiflow :
    Dynamics.Semigroup.IsContinuousSemigroup p.mhhnnSemiflow :=
  p.mhhnnDissipativeODE.isContinuousSemigroup_sol

/-! ### 2. Step 1 of Theorem 4.1: Synaptic Weight Decay (`\eqref{wt}`) -/

/-- **Equation `\eqref{wt}`**: Every dynamic Hebbian synaptic weight $w_{ij}(t)$ satisfies
$$w_{ij}(t)^2 \le e^{-c_{\min} t} w_{ij}(0)^2 + \frac{\lambda_{\max}^2 \beta^4}{c_{\min}^2}
\quad \text{for all } t \ge 0.$$ -/
theorem mhhnn_weight_sq_bound (g₀ : MHHNNState m) (i j : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    (hebbianWeight (p.mhhnnSemiflow t g₀) i j) ^ 2 ≤
      Real.exp (-p.cMin * t) * (hebbianWeight g₀ i j) ^ 2 +
        p.lamMax ^ 2 * p.beta ^ 4 / p.cMin ^ 2 := by
  let W : ℝ → ℝ := fun s ↦ (hebbianWeight (p.mhhnnSemiflow s g₀) i j) ^ 2
  let W' : ℝ → ℝ := fun s ↦
    2 * hebbianWeight (p.mhhnnSemiflow s g₀) i j *
      hebbianWeight (p.field (p.mhhnnSemiflow s g₀)) i j
  let toFunCLM : MHHNNState m →L[ℝ] (Fin m ⊕ (Fin m × Fin m) ⊕ Unit → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin m ⊕ (Fin m × Fin m) ⊕ Unit → ℝ)).toContinuousLinearMap
  have hcont : ContinuousOn W (Set.Icc 0 t) := by
    have hw : Continuous fun g : MHHNNState m ↦ hebbianWeight g i j :=
      (continuous_apply (Sum.inr (Sum.inl (i, j)))).comp
        (WithLp.linearEquiv 2 ℝ _).toContinuousLinearMap.continuous
    exact (hw.pow 2).comp_continuousOn (p.continuousOn_mhhnnSemiflow_Icc g₀ ht)
  have hderiv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt W (W' s) (Set.Ici s) s := by
    intro s hs
    have hy := p.hasDerivWithinAt_mhhnnSemiflow_Ici g₀ hs.1
    have hw := ((ContinuousLinearMap.proj (Sum.inr (Sum.inl (i, j)))).comp
      toFunCLM).hasFDerivAt.comp_hasDerivWithinAt s hy
    convert hw.mul hw using 1
    · ext s; dsimp only [W, hebbianWeight, toFunCLM]; simp [sq]
    · simp [W', hebbianWeight, toFunCLM]; ring
  have hineq : ∀ s ∈ Set.Ico 0 t,
      W' s + p.cMin * W s ≤ p.lamMax ^ 2 * p.beta ^ 4 / p.cMin := by
    intro s _
    let w := hebbianWeight (p.mhhnnSemiflow s g₀) i j
    let u := hebbianPotential (p.mhhnnSemiflow s g₀)
    have hc := p.cMin_pos
    have hcij : -p.c i j * w ^ 2 ≤ -p.cMin * w ^ 2 := by
      have := p.cMin_le i j; nlinarith [sq_nonneg w]
    have hlam : 2 * w * (p.lam i j * p.f i (u i) * p.f j (u j)) ≤
        2 * p.lamMax * p.beta ^ 2 * |w| := by
      have hlam_nonneg := p.lamMax_nonneg
      have hbeta := p.beta_pos.le
      calc 2 * w * (p.lam i j * p.f i (u i) * p.f j (u j))
        _ ≤ |2 * w * (p.lam i j * p.f i (u i) * p.f j (u j))| := le_abs_self _
        _ = 2 * (|p.lam i j| * (|p.f i (u i)| * |p.f j (u j)|)) * |w| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_mul]; ring
        _ ≤ 2 * (p.lamMax * (p.beta * p.beta)) * |w| := by
          gcongr
          · exact p.abs_lam_le_lamMax i j
          · exact p.abs_f_le i (u i)
          · exact p.abs_f_le j (u j)
        _ = 2 * p.lamMax * p.beta ^ 2 * |w| := by ring
    have hsq : 0 ≤ (p.cMin * |w| - p.lamMax * p.beta ^ 2) ^ 2 := sq_nonneg _
    have hw2 : |w| ^ 2 = w ^ 2 := sq_abs w
    have hmul := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hc.le)
    have hc1 : p.cMin ^ 2 * p.cMin⁻¹ = p.cMin := by field_simp [hc.ne']
    have hc2 : (p.lamMax * p.beta ^ 2) ^ 2 * p.cMin⁻¹ =
        p.lamMax ^ 2 * p.beta ^ 4 / p.cMin := by field_simp [hc.ne']
    have hc3 : 2 * p.cMin * (p.lamMax * p.beta ^ 2) * p.cMin⁻¹ =
        2 * p.lamMax * p.beta ^ 2 := by field_simp [hc.ne']
    have hexp :
        (p.cMin * |w| - p.lamMax * p.beta ^ 2) ^ 2 * p.cMin⁻¹ =
        p.cMin * w ^ 2 + p.lamMax ^ 2 * p.beta ^ 4 / p.cMin -
          2 * p.lamMax * p.beta ^ 2 * |w| := by
      rw [← hw2]
      linear_combination (|w| ^ 2) * hc1 + hc2 - |w| * hc3
    dsimp only [W', W]
    simp only [hebbianWeight_field]
    change 2 * w * (-p.c i j * w + p.lam i j * p.f i (u i) * p.f j (u j)) +
      p.cMin * w ^ 2 ≤ p.lamMax ^ 2 * p.beta ^ 4 / p.cMin
    linarith
  have hC_w_nonneg : 0 ≤ p.lamMax ^ 2 * p.beta ^ 4 / p.cMin := by
    have := p.cMin_pos.le; positivity
  have hgron := ODE.gronwall_decay_of_hasDerivWithinAt p.cMin_pos
    hC_w_nonneg ht hcont hderiv hineq t ⟨ht, le_rfl⟩
  have hdiv : (p.lamMax ^ 2 * p.beta ^ 4 / p.cMin) / p.cMin =
      p.lamMax ^ 2 * p.beta ^ 4 / p.cMin ^ 2 := by
    field_simp [p.cMin_pos.ne']
  dsimp only [W] at hgron
  rw [p.mhhnnSemiflow_zero g₀, sub_zero, hdiv] at hgron
  exact hgron

end MHHNNParams

end Papers.arxiv_2506_23279
