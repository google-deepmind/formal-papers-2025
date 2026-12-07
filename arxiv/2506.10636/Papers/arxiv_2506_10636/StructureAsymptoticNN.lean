module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Chen, Giacomo Dimarco, Lorenzo
   Pareschi, "Structure and asymptotic preserving deep neural surrogates for uncertainty
   quantification in multiscale kinetic equations", arXiv:2506.10636 (v2),
   https://arxiv.org/abs/2506.10636. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import Papers.arxiv_2506_10636.MixedNorms
public import Papers.arxiv_2506_10636.MaxwellianMoments

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Structure and Asymptotic Preserving Neural Networks (SAPNNs) and Benchmarks

Formalizes the physics-informed neural network (PINN) architecture and loss, the homogeneous and
non-homogeneous structure and asymptotic preserving neural network (SAPNN) frameworks, the
asymptotic-preserving $\varepsilon \to 0$ reduction to the Euler loss, and the numerical benchmark
initial distributions from Sections 4 and 5 of Wei Chen, Giacomo Dimarco, and Lorenzo Pareschi,
*Structure and asymptotic preserving deep neural surrogates for uncertainty quantification in
multiscale kinetic equations* (`arXiv:2506.10636v2`).

## Main declarations

* `Papers.arxiv_2506_10636.feedForwardNetEval`, `Papers.arxiv_2506_10636.pinnCompositeLoss`:
  multi-layer feed-forward neural network evaluation with layerwise activations and linear output
  layer, and composite empirical + PDE + boundary PINN loss (Section 4.1).
* `Papers.arxiv_2506_10636.sapnnDensity`, `Papers.arxiv_2506_10636.sapnnLogCorrection`,
  `Papers.arxiv_2506_10636.sapnnDensity_pos`,
  `Papers.arxiv_2506_10636.sapnnDensity_sapnnLogCorrection`,
  `Papers.arxiv_2506_10636.sapnnLogCorrection_sapnnDensity`,
  `Papers.arxiv_2506_10636.hasDerivAt_sapnnDensity_bgk_iff`,
  `Papers.arxiv_2506_10636.tendsto_sapnnDensity_zero`,
  `Papers.arxiv_2506_10636.sapnnHomResidualLoss`,
  `Papers.arxiv_2506_10636.sapnnHomMomentLoss`,
  `Papers.arxiv_2506_10636.sapnnHomTotalLoss`:
  homogeneous SAPNN exponential reparametrization $f = M \exp(g)$, strict positivity, mutual
  inversion, exact ODE equivalence `hkinetic` $\leftrightarrow$ `hg`, vanishing
  log-correction limit, and 4-term SAPNN loss (Section 4.2.1).
* `Papers.arxiv_2506_10636.nonhom_bgk_log_maxwellian_iff`,
  `Papers.arxiv_2506_10636.nonhom_bgk_exp_iff`,
  `Papers.arxiv_2506_10636.nonhom_bgk_paper_rhs_counterexample`,
  `Papers.arxiv_2506_10636.softplus`, `Papers.arxiv_2506_10636.softplus_pos`,
  `Papers.arxiv_2506_10636.sapnnNonhomTotalLoss`,
  `Papers.arxiv_2506_10636.tendsto_sapnnNonhomTotalLoss_ap`:
  non-homogeneous logarithmic BGK equivalence `complexg`, exact vs. simplified exponential
  BGK transformation, softplus positivity, 5-term non-homogeneous SAPNN loss, and asymptotic
  $\varepsilon \to 0$ reduction to the Euler conservation loss (Section 4.2.2, Fig. `fg:AP`).
* `Papers.arxiv_2506_10636.gaussLobattoExpectation`,
  `Papers.arxiv_2506_10636.entropicCalibrationCost`,
  `Papers.arxiv_2506_10636.twoBumpsInitial`, `Papers.arxiv_2506_10636.sodInitial`,
  `Papers.arxiv_2506_10636.laxInitial`,
  `Papers.arxiv_2506_10636.doubleRarefactionInitial`:
  Gauss-Lobatto reference expectation, entropic calibration cost $\mathcal{J}(\mu)$, and strict
  positivity and exact total velocity mass for all four benchmark initial distributions
  (Section 5).

## Source correspondence

* `ex_article.tex`, Section 4.1 (lines 501–555): `feedForwardNetEval`, `pinnCompositeLoss`.
* `ex_article.tex`, Section 4.2.1, eqs. `gf`, `hkinetic`, `hg`, Fig. `SANNH` (lines 566–755):
  `sapnnDensity`, `sapnnLogCorrection`, `sapnnDensity_pos`,
  `sapnnDensity_sapnnLogCorrection`, `sapnnLogCorrection_sapnnDensity`,
  `hasDerivAt_sapnnDensity_bgk_iff`, `tendsto_sapnnDensity_zero`, `sapnnHomResidualLoss`,
  `sapnnHomBoundaryLoss`, `sapnnHomDataLoss`, `sapnnHomMomentLoss`, `sapnnHomTotalLoss`,
  `sapnnHomParametricNet`.
* `ex_article.tex`, Section 4.2.2, eq. `complexg`, Figs. `fg:AP`, `SANNNH` (lines 765–1039):
  `nonhom_bgk_log_maxwellian_iff`, `nonhom_bgk_exp_iff`,
  `nonhom_bgk_paper_rhs_counterexample`, `softplus`, `softplus_pos`, `sapnnNonhomMomentLoss`,
  `sapnnNonhomKineticResidualLoss`, `sapnnNonhomMacroResidualLoss`, `sapnnNonhomBoundaryLoss`,
  `sapnnNonhomDataLoss`, `sapnnNonhomTotalLoss`, `tendsto_sapnnNonhomTotalLoss_ap`,
  `sapnnNonhomAsymptoticLoss_equilibrium_eq`.
* `ex_article.tex`, Section 5, eq. `fGL` and Examples `exam1`–`exam4` (lines 1042–1390):
  `gaussLobattoExpectation`, `entropicCalibrationCost`, `twoBumpsInitial`, `sodInitial`,
  `laxInitial`, `doubleRarefactionInitial`.

## Formalization notes

* `ex_article.tex`, Section 4.2.2 (lines 858, 877): under $f = \exp(g)$, substituting into the
  non-homogeneous BGK equation $\partial_t f + v \cdot \nabla_x f = (\mu / \varepsilon)(M - f)$
  divides by $\exp(g)$ to yield
  $\partial_t g + v \cdot \nabla_x g = (\mu / \varepsilon)(M \exp(-g) - 1)$
  (`nonhom_bgk_exp_iff`), rather than $(\mu / \varepsilon)(\exp(-g) - 1)$ as written on lines 858
  and 877 (`nonhom_bgk_paper_rhs_counterexample`). We propagate this repaired Maxwellian factor
  $M$ into `sapnnNonhomKineticResidualLoss`, `sapnnNonhomTotalLoss`, `sapnnNonhomAsymptoticLoss`,
  `tendsto_sapnnNonhomTotalLoss_ap`, and `sapnnNonhomAsymptoticLoss_equilibrium_eq`, so the
  $\varepsilon \to 0$ equilibrium penalty vanishes at $\exp(g^{NN}_\theta) = M$. See
  `README.md#formalization-notes`.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2506_10636

section PINN

/-- Multi-layer feed-forward neural network evaluation (`ex_article.tex`, Section 4.1,
lines 535–542): given layer dimensions $m_0, \dots, m_L$, weights
$W^{(\ell)} \in \mathbb{R}^{m_\ell \times m_{\ell-1}}$, biases $b^{(\ell)} \in \mathbb{R}^{m_\ell}$,
and hidden activation functions $\sigma_\ell : \mathbb{R} \to \mathbb{R}$ ($\ell < L$), evaluates
$q^{(\ell)} = \sigma_\ell(W^{(\ell)} q^{(\ell-1)} + b^{(\ell)})$ for $\ell < L$ and outputs
$W^{(L)} q^{(L-1)} + b^{(L)}$ linearly at the final layer. -/
@[expose] def feedForwardNetEval : {L : ℕ} → (m : Fin (L + 1) → ℕ) →
    ((l : Fin L) → Matrix (Fin (m l.succ)) (Fin (m l.castSucc)) ℝ) →
    ((l : Fin L) → Fin (m l.succ) → ℝ) →
    (Fin L → ℝ → ℝ) →
    (Fin (m 0) → ℝ) → (Fin (m (Fin.last L)) → ℝ)
  | 0, _, _, _, _, q0 => q0
  | k + 1, m, W, b, σ, q0 =>
    let z : Fin (m 1) → ℝ := (W 0).mulVec q0 + b 0
    let q1 : Fin (m 1) → ℝ := if k = 0 then z else fun i ↦ σ 0 (z i)
    feedForwardNetEval (fun j ↦ m j.succ) (fun l ↦ W l.succ)
      (fun l ↦ b l.succ) (fun l ↦ σ l.succ) q1

@[simp]
lemma feedForwardNetEval_zero (m : Fin 1 → ℕ)
    (W : (l : Fin 0) → Matrix (Fin (m l.succ)) (Fin (m l.castSucc)) ℝ)
    (b : (l : Fin 0) → Fin (m l.succ) → ℝ)
    (σ : Fin 0 → ℝ → ℝ) (q0 : Fin (m 0) → ℝ) :
    feedForwardNetEval m W b σ q0 = q0 := rfl

@[simp]
lemma feedForwardNetEval_one (m : Fin 2 → ℕ)
    (W : (l : Fin 1) → Matrix (Fin (m l.succ)) (Fin (m l.castSucc)) ℝ)
    (b : (l : Fin 1) → Fin (m l.succ) → ℝ)
    (σ : Fin 1 → ℝ → ℝ) (q0 : Fin (m 0) → ℝ) :
    feedForwardNetEval m W b σ q0 = (W 0).mulVec q0 + b 0 := rfl

lemma feedForwardNetEval_succ_succ {k : ℕ} (m : Fin (k + 3) → ℕ)
    (W : (l : Fin (k + 2)) → Matrix (Fin (m l.succ)) (Fin (m l.castSucc)) ℝ)
    (b : (l : Fin (k + 2)) → Fin (m l.succ) → ℝ)
    (σ : Fin (k + 2) → ℝ → ℝ) (q0 : Fin (m 0) → ℝ) :
    feedForwardNetEval m W b σ q0 =
      feedForwardNetEval (fun j ↦ m j.succ) (fun l ↦ W l.succ)
        (fun l ↦ b l.succ) (fun l ↦ σ l.succ)
        (fun i ↦ σ 0 (((W 0).mulVec q0 + b 0) i)) := rfl

/-- Continuity of `feedForwardNetEval` when every hidden layer activation function is continuous. -/
theorem continuous_feedForwardNetEval : {L : ℕ} → (m : Fin (L + 1) → ℕ) →
    (W : (l : Fin L) → Matrix (Fin (m l.succ)) (Fin (m l.castSucc)) ℝ) →
    (b : (l : Fin L) → Fin (m l.succ) → ℝ) →
    (σ : Fin L → ℝ → ℝ) →
    (hσ : ∀ l : Fin L, Continuous (σ l)) →
    Continuous (feedForwardNetEval m W b σ)
  | 0, _, _, _, _, _ => continuous_id
  | k + 1, m, W, b, σ, hσ => by
    have h_aff : Continuous (fun q0 : Fin (m 0) → ℝ ↦ (W 0).mulVec q0 + b 0) :=
      (Matrix.mulVecLin (W 0)).toContinuousLinearMap.continuous.add continuous_const
    have h_step : Continuous (fun q0 : Fin (m 0) → ℝ ↦
        if k = 0 then (W 0).mulVec q0 + b 0
        else fun i ↦ σ 0 (((W 0).mulVec q0 + b 0) i)) := by
      split_ifs
      · exact h_aff
      · refine continuous_pi fun i ↦ (hσ 0).comp ((continuous_apply i).comp h_aff)
    exact (continuous_feedForwardNetEval (fun j ↦ m j.succ) (fun l ↦ W l.succ)
      (fun l ↦ b l.succ) (fun l ↦ σ l.succ) (fun l ↦ hσ l.succ)).comp h_step

/-- Composite physics-informed neural network (PINN) empirical + PDE + boundary loss
(`ex_article.tex`, Section 4.1, lines 546–555):
$\mathcal{L}_{\mathrm{PINN}} =
\frac{1}{N}\sum_{i=1}^N \lVert u_\theta(x_i) - u_{\mathrm{obs}, i}\rVert^2
+ \lambda \left(\frac{1}{N_f}\sum_{j=1}^{N_f} \lVert \mathcal{F}[u_\theta](x_j)\rVert^2
+ \frac{1}{N_b}\sum_{k=1}^{N_b} \lVert \mathcal{B}[u_\theta](x_k)\rVert^2\right)$. -/
@[expose]
noncomputable def pinnCompositeLoss {X Y_obs Y_pde Y_bc : Type*}
    [Sub Y_obs] [Norm Y_obs] [Norm Y_pde] [Norm Y_bc]
    {N Nf Nb : ℕ}
    (u_θ : X → Y_obs) (u_obs : Fin N → Y_obs) (x_data : Fin N → X)
    (pdeRes : X → Y_pde) (x_pde : Fin Nf → X)
    (bcRes : X → Y_bc) (x_bc : Fin Nb → X)
    (lam : ℝ) : ℝ :=
  ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖u_θ (x_data i) - u_obs i‖ ^ 2) +
    lam * (((Nf : ℝ)⁻¹ * ∑ j : Fin Nf, ‖pdeRes (x_pde j)‖ ^ 2) +
      ((Nb : ℝ)⁻¹ * ∑ k : Fin Nb, ‖bcRes (x_bc k)‖ ^ 2))

lemma pinnCompositeLoss_def {X Y_obs Y_pde Y_bc : Type*}
    [Sub Y_obs] [Norm Y_obs] [Norm Y_pde] [Norm Y_bc]
    {N Nf Nb : ℕ} :
    pinnCompositeLoss (X := X) (Y_obs := Y_obs) (Y_pde := Y_pde) (Y_bc := Y_bc)
      (N := N) (Nf := Nf) (Nb := Nb) =
      fun u_θ u_obs x_data pdeRes x_pde bcRes x_bc lam ↦
        ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖u_θ (x_data i) - u_obs i‖ ^ 2) +
          lam * (((Nf : ℝ)⁻¹ * ∑ j : Fin Nf, ‖pdeRes (x_pde j)‖ ^ 2) +
            ((Nb : ℝ)⁻¹ * ∑ k : Fin Nb, ‖bcRes (x_bc k)‖ ^ 2)) := rfl

@[simp]
lemma pinnCompositeLoss_apply {X Y_obs Y_pde Y_bc : Type*}
    [Sub Y_obs] [Norm Y_obs] [Norm Y_pde] [Norm Y_bc]
    {N Nf Nb : ℕ}
    (u_θ : X → Y_obs) (u_obs : Fin N → Y_obs) (x_data : Fin N → X)
    (pdeRes : X → Y_pde) (x_pde : Fin Nf → X)
    (bcRes : X → Y_bc) (x_bc : Fin Nb → X)
    (lam : ℝ) :
    pinnCompositeLoss u_θ u_obs x_data pdeRes x_pde bcRes x_bc lam =
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖u_θ (x_data i) - u_obs i‖ ^ 2) +
        lam * (((Nf : ℝ)⁻¹ * ∑ j : Fin Nf, ‖pdeRes (x_pde j)‖ ^ 2) +
          ((Nb : ℝ)⁻¹ * ∑ k : Fin Nb, ‖bcRes (x_bc k)‖ ^ 2)) := rfl

/-- Nonnegativity of `pinnCompositeLoss` for $\lambda \ge 0$. -/
theorem pinnCompositeLoss_nonneg {X Y_obs Y_pde Y_bc : Type*}
    [Sub Y_obs] [Norm Y_obs] [Norm Y_pde] [Norm Y_bc]
    {N Nf Nb : ℕ}
    (u_θ : X → Y_obs) (u_obs : Fin N → Y_obs) (x_data : Fin N → X)
    (pdeRes : X → Y_pde) (x_pde : Fin Nf → X)
    (bcRes : X → Y_bc) (x_bc : Fin Nb → X)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ pinnCompositeLoss u_θ u_obs x_data pdeRes x_pde bcRes x_bc lam := by
  rw [pinnCompositeLoss_apply]
  have h1 : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u_θ (x_data i) - u_obs i‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ (Nf : ℝ)⁻¹ * ∑ j : Fin Nf, ‖pdeRes (x_pde j)‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg Nf)) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h3 : 0 ≤ (Nb : ℝ)⁻¹ * ∑ k : Fin Nb, ‖bcRes (x_bc k)‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg Nb)) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact add_nonneg h1 (mul_nonneg hlam (add_nonneg h2 h3))

end PINN

section HomogeneousSAPNN

/-- Exponential SAPNN density reparametrization $f(v) = M(v) \exp(g(v))$
(`ex_article.tex`, eq. `gf`, line 579). -/
@[expose] noncomputable def sapnnDensity {V : Type*} (M g : V → ℝ) (v : V) : ℝ :=
  M v * Real.exp (g v)

lemma sapnnDensity_def {V : Type*} (M g : V → ℝ) :
    sapnnDensity M g = fun v ↦ M v * Real.exp (g v) := rfl

@[simp]
lemma sapnnDensity_apply {V : Type*} (M g : V → ℝ) (v : V) :
    sapnnDensity M g v = M v * Real.exp (g v) := rfl

/-- Logarithmic correction $g(v) = \log(f(v) / M(v))$ relative to equilibrium $M$
(`ex_article.tex`, eq. `gf`, line 579). -/
@[expose] noncomputable def sapnnLogCorrection {V : Type*} (M f : V → ℝ) (v : V) : ℝ :=
  Real.log (f v / M v)

lemma sapnnLogCorrection_def {V : Type*} (M f : V → ℝ) :
    sapnnLogCorrection M f = fun v ↦ Real.log (f v / M v) := rfl

@[simp]
lemma sapnnLogCorrection_apply {V : Type*} (M f : V → ℝ) (v : V) :
    sapnnLogCorrection M f v = Real.log (f v / M v) := rfl

/-- Strict positivity of `sapnnDensity M g` whenever $M(v) > 0$ (`ex_article.tex`, line 583). -/
theorem sapnnDensity_pos {V : Type*} {M g : V → ℝ} (hM : ∀ v, 0 < M v) (v : V) :
    0 < sapnnDensity M g v := by
  rw [sapnnDensity_apply]
  exact mul_pos (hM v) (Real.exp_pos (g v))

/-- Right-inverse identity $M \exp(\log(f / M)) = f$ for strictly positive $M, f > 0$
(`ex_article.tex`, eq. `gf`, line 579). -/
theorem sapnnDensity_sapnnLogCorrection {V : Type*} {M f : V → ℝ}
    (hM : ∀ v, 0 < M v) (hf : ∀ v, 0 < f v) :
    sapnnDensity M (sapnnLogCorrection M f) = f := by
  ext v
  rw [sapnnDensity_apply, sapnnLogCorrection_apply,
    Real.exp_log (div_pos (hf v) (hM v)), mul_div_cancel₀ _ (hM v).ne']

/-- Left-inverse identity $\log((M \exp(g)) / M) = g$ for $M(v) \ne 0$
(`ex_article.tex`, eq. `gf`, line 579). -/
theorem sapnnLogCorrection_sapnnDensity {V : Type*} {M g : V → ℝ}
    (hM : ∀ v, M v ≠ 0) :
    sapnnLogCorrection M (sapnnDensity M g) = g := by
  ext v
  rw [sapnnLogCorrection_apply, sapnnDensity_apply,
    mul_div_cancel_left₀ _ (hM v), Real.log_exp]

/-- Exact ODE equivalence between the spatially homogeneous BGK equation
$\partial_t f = (\mu / \varepsilon)(M - f)$ (Eq. (4.1), `hkinetic`, line 570) and the
log-correction equation $\partial_t g = (\mu / \varepsilon)(\exp(-g) - 1)$ (Eq. (4.3), `hg`, line
591) for $f(t, v) = M(v) \exp(g(t, v))$ with $M(v) \ne 0$. -/
theorem hasDerivAt_sapnnDensity_bgk_iff {V : Type*} {M : V → ℝ} {g : ℝ → V → ℝ}
    {μ ε t₀ g' : ℝ} (v : V) (hM : M v ≠ 0)
    (hg : HasDerivAt (fun t ↦ g t v) g' t₀) :
    HasDerivAt (fun t ↦ sapnnDensity M (g t) v)
      (bgkCollisionOperator (μ / ε) M (sapnnDensity M (g t₀)) v) t₀ ↔
    HasDerivAt (fun t ↦ g t v) ((μ / ε) * (Real.exp (-g t₀ v) - 1)) t₀ := by
  have h_exp : HasDerivAt (fun t ↦ Real.exp (g t v)) (Real.exp (g t₀ v) * g') t₀ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (g t₀ v)).comp t₀ hg
  have h_dens : HasDerivAt (fun t ↦ sapnnDensity M (g t) v)
      (M v * (Real.exp (g t₀ v) * g')) t₀ := by
    simpa [sapnnDensity_def] using h_exp.const_mul (M v)
  have h_rhs_id : bgkCollisionOperator (μ / ε) M (sapnnDensity M (g t₀)) v =
      M v * (Real.exp (g t₀ v) * ((μ / ε) * (Real.exp (-g t₀ v) - 1))) := by
    simp only [bgkCollisionOperator_apply, sapnnDensity_apply]
    have hexp_cancel : Real.exp (g t₀ v) * Real.exp (-g t₀ v) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (μ / ε) * (M v - M v * Real.exp (g t₀ v))
        = (μ / ε) * (M v * 1 - M v * Real.exp (g t₀ v)) := by ring
      _ = (μ / ε) * (M v * (Real.exp (g t₀ v) * Real.exp (-g t₀ v)) -
            M v * Real.exp (g t₀ v)) := by rw [hexp_cancel]
      _ = M v * (Real.exp (g t₀ v) * ((μ / ε) * (Real.exp (-g t₀ v) - 1))) := by ring
  constructor
  · intro hf_deriv
    have h_eq : M v * (Real.exp (g t₀ v) * g') =
        M v * (Real.exp (g t₀ v) * ((μ / ε) * (Real.exp (-g t₀ v) - 1))) := by
      rw [← h_rhs_id]
      exact h_dens.unique hf_deriv
    have hg' : g' = (μ / ε) * (Real.exp (-g t₀ v) - 1) :=
      mul_left_cancel₀ (Real.exp_ne_zero _) (mul_left_cancel₀ hM h_eq)
    rwa [hg'] at hg
  · intro hg_rhs
    have hg' : g' = (μ / ε) * (Real.exp (-g t₀ v) - 1) := hg.unique hg_rhs
    rw [h_rhs_id, ← hg']
    exact h_dens

/-- Vanishing log-correction limit $M(v) \exp(g(v)) \to M(v)$ as $g(v) \to 0$
(`ex_article.tex`, lines 593–598). -/
theorem tendsto_sapnnDensity_zero {α V : Type*} {l : Filter α} {M : V → ℝ}
    {g : α → V → ℝ} (v : V) (hg : Tendsto (fun a ↦ g a v) l (nhds 0)) :
    Tendsto (fun a ↦ sapnnDensity M (g a) v) l (nhds (M v)) := by
  have h1 : Tendsto (fun a ↦ M v * Real.exp (g a v)) l (nhds (M v * Real.exp 0)) :=
    tendsto_const_nhds.mul ((Real.continuous_exp.tendsto 0).comp hg)
  simpa [sapnnDensity_apply, Real.exp_zero, mul_one] using h1

/-- Homogeneous SAPNN PDE residual loss $\mathcal{L}^\varepsilon_r(\theta)$
(`ex_article.tex`, line 607):
$\sum_{n=1}^{N_r} \lvert \varepsilon \partial_t g^{NN}_\theta(v^n_r, t^n_r) -
\mu(\exp(-g^{NN}_\theta(v^n_r, t^n_r)) - 1) \rvert^2$. -/
@[expose] noncomputable def sapnnHomResidualLoss {V : Type*} {Nr : ℕ}
    (ε μ : ℝ) (g_nn dt_g_nn : V → ℝ → ℝ) (pts : Fin Nr → V × ℝ) : ℝ :=
  ∑ n : Fin Nr,
    (ε * dt_g_nn (pts n).1 (pts n).2 - μ * (Real.exp (-g_nn (pts n).1 (pts n).2) - 1)) ^ 2

lemma sapnnHomResidualLoss_def {V : Type*} {Nr : ℕ} :
    sapnnHomResidualLoss (V := V) (Nr := Nr) =
      fun ε μ g_nn dt_g_nn pts ↦ ∑ n : Fin Nr,
        (ε * dt_g_nn (pts n).1 (pts n).2 -
          μ * (Real.exp (-g_nn (pts n).1 (pts n).2) - 1)) ^ 2 := rfl

@[simp]
lemma sapnnHomResidualLoss_apply {V : Type*} {Nr : ℕ}
    (ε μ : ℝ) (g_nn dt_g_nn : V → ℝ → ℝ) (pts : Fin Nr → V × ℝ) :
    sapnnHomResidualLoss ε μ g_nn dt_g_nn pts =
      ∑ n : Fin Nr,
        (ε * dt_g_nn (pts n).1 (pts n).2 -
          μ * (Real.exp (-g_nn (pts n).1 (pts n).2) - 1)) ^ 2 := rfl

/-- Homogeneous SAPNN initial/boundary loss $\mathcal{L}_b(\theta)$
(`ex_article.tex`, line 614). -/
@[expose] noncomputable def sapnnHomBoundaryLoss {V : Type*} {Nb : ℕ}
    (M : V → ℝ) (g_nn : V → ℝ → ℝ) (f_ref : V → ℝ → ℝ) (pts : Fin Nb → V × ℝ) : ℝ :=
  ∑ k : Fin Nb,
    (sapnnDensity M (fun v ↦ g_nn v (pts k).2) (pts k).1 - f_ref (pts k).1 (pts k).2) ^ 2

lemma sapnnHomBoundaryLoss_def {V : Type*} {Nb : ℕ} :
    sapnnHomBoundaryLoss (V := V) (Nb := Nb) =
      fun M g_nn f_ref pts ↦ ∑ k : Fin Nb,
        (sapnnDensity M (fun v ↦ g_nn v (pts k).2) (pts k).1 -
          f_ref (pts k).1 (pts k).2) ^ 2 := rfl

@[simp]
lemma sapnnHomBoundaryLoss_apply {V : Type*} {Nb : ℕ}
    (M : V → ℝ) (g_nn : V → ℝ → ℝ) (f_ref : V → ℝ → ℝ) (pts : Fin Nb → V × ℝ) :
    sapnnHomBoundaryLoss M g_nn f_ref pts =
      ∑ k : Fin Nb,
        (sapnnDensity M (fun v ↦ g_nn v (pts k).2) (pts k).1 -
          f_ref (pts k).1 (pts k).2) ^ 2 := rfl

/-- Homogeneous SAPNN empirical data loss $\mathcal{L}_d(\theta)$
(`ex_article.tex`, line 615). -/
@[expose] noncomputable def sapnnHomDataLoss {V : Type*} {Nd : ℕ}
    (M : V → ℝ) (g_nn : V → ℝ → ℝ) (f_data : Fin Nd → ℝ) (pts : Fin Nd → V × ℝ) : ℝ :=
  ∑ i : Fin Nd,
    (sapnnDensity M (fun v ↦ g_nn v (pts i).2) (pts i).1 - f_data i) ^ 2

lemma sapnnHomDataLoss_def {V : Type*} {Nd : ℕ} :
    sapnnHomDataLoss (V := V) (Nd := Nd) =
      fun M g_nn f_data pts ↦ ∑ i : Fin Nd,
        (sapnnDensity M (fun v ↦ g_nn v (pts i).2) (pts i).1 - f_data i) ^ 2 := rfl

@[simp]
lemma sapnnHomDataLoss_apply {V : Type*} {Nd : ℕ}
    (M : V → ℝ) (g_nn : V → ℝ → ℝ) (f_data : Fin Nd → ℝ) (pts : Fin Nd → V × ℝ) :
    sapnnHomDataLoss M g_nn f_data pts =
      ∑ i : Fin Nd,
        (sapnnDensity M (fun v ↦ g_nn v (pts i).2) (pts i).1 - f_data i) ^ 2 := rfl

/-- Homogeneous SAPNN macroscopic moment conservation loss $\mathcal{L}_m(\theta)$
(`ex_article.tex`, lines 622–623) enforcing discrete conservation of mass $\rho_0$, momentum
$\rho_0 u_0$, and total energy $E_0$ with quadrature weights $\omega^*_l$. -/
@[expose] noncomputable def sapnnHomMomentLoss {dv Nm : ℕ} (Nj : Fin Nm → ℕ)
    (ω_quad : (j : Fin Nm) → Fin (Nj j) → ℝ)
    (M : EuclideanSpace ℝ (Fin dv) → ℝ)
    (g_nn : EuclideanSpace ℝ (Fin dv) → ℝ → ℝ)
    (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin dv)) (E₀ : ℝ)
    (v_m : (j : Fin Nm) → Fin (Nj j) → EuclideanSpace ℝ (Fin dv))
    (t_m : Fin Nm → ℝ) : ℝ :=
  ∑ j : Fin Nm,
    ((ρ₀ - ∑ l : Fin (Nj j),
        ω_quad j l * sapnnDensity M (fun v ↦ g_nn v (t_m j)) (v_m j l)) ^ 2 +
      ‖ρ₀ • u₀ - ∑ l : Fin (Nj j),
        (ω_quad j l * sapnnDensity M (fun v ↦ g_nn v (t_m j)) (v_m j l)) • v_m j l‖ ^ 2 +
      (E₀ - ∑ l : Fin (Nj j),
        ω_quad j l * ((1 / 2 : ℝ) * ‖v_m j l‖ ^ 2) *
          sapnnDensity M (fun v ↦ g_nn v (t_m j)) (v_m j l)) ^ 2)

lemma sapnnHomMomentLoss_def {dv Nm : ℕ} (Nj : Fin Nm → ℕ) :
    sapnnHomMomentLoss (dv := dv) Nj =
      fun ω_quad M g_nn ρ₀ u₀ E₀ v_m t_m ↦ ∑ j : Fin Nm,
        ((ρ₀ - ∑ l : Fin (Nj j),
            ω_quad j l * sapnnDensity M (fun v ↦ g_nn v (t_m j)) (v_m j l)) ^ 2 +
          ‖ρ₀ • u₀ - ∑ l : Fin (Nj j),
            (ω_quad j l * sapnnDensity M (fun v ↦ g_nn v (t_m j)) (v_m j l)) • v_m j l‖ ^ 2 +
          (E₀ - ∑ l : Fin (Nj j),
            ω_quad j l * ((1 / 2 : ℝ) * ‖v_m j l‖ ^ 2) *
              sapnnDensity M (fun v ↦ g_nn v (t_m j)) (v_m j l)) ^ 2) := rfl

@[simp]
lemma sapnnHomMomentLoss_apply {dv Nm : ℕ} (Nj : Fin Nm → ℕ)
    (ω_quad : (j : Fin Nm) → Fin (Nj j) → ℝ)
    (M : EuclideanSpace ℝ (Fin dv) → ℝ)
    (g_nn : EuclideanSpace ℝ (Fin dv) → ℝ → ℝ)
    (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin dv)) (E₀ : ℝ)
    (v_m : (j : Fin Nm) → Fin (Nj j) → EuclideanSpace ℝ (Fin dv))
    (t_m : Fin Nm → ℝ) :
    sapnnHomMomentLoss Nj ω_quad M g_nn ρ₀ u₀ E₀ v_m t_m =
      ∑ j : Fin Nm,
        ((ρ₀ - ∑ l : Fin (Nj j),
            ω_quad j l * sapnnDensity M (fun v ↦ g_nn v (t_m j)) (v_m j l)) ^ 2 +
          ‖ρ₀ • u₀ - ∑ l : Fin (Nj j),
            (ω_quad j l * sapnnDensity M (fun v ↦ g_nn v (t_m j)) (v_m j l)) • v_m j l‖ ^ 2 +
          (E₀ - ∑ l : Fin (Nj j),
            ω_quad j l * ((1 / 2 : ℝ) * ‖v_m j l‖ ^ 2) *
              sapnnDensity M (fun v ↦ g_nn v (t_m j)) (v_m j l)) ^ 2) := rfl

/-- Total 4-term homogeneous SAPNN loss
$\mathcal{L}^\varepsilon(\theta) = \omega_m \mathcal{L}_m + \omega_r \mathcal{L}^\varepsilon_r +
\omega_b \mathcal{L}_b + \omega_d \mathcal{L}_d$ (`ex_article.tex`, Eq. (4.4), line 632). -/
@[expose] noncomputable def sapnnHomTotalLoss {dv Nr Nb Nd Nm : ℕ} (Nj : Fin Nm → ℕ)
    (ω_m ω_r ω_b ω_d ε μ : ℝ)
    (ω_quad : (j : Fin Nm) → Fin (Nj j) → ℝ)
    (M : EuclideanSpace ℝ (Fin dv) → ℝ)
    (g_nn dt_g_nn : EuclideanSpace ℝ (Fin dv) → ℝ → ℝ)
    (f_ref : EuclideanSpace ℝ (Fin dv) → ℝ → ℝ)
    (f_data : Fin Nd → ℝ)
    (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin dv)) (E₀ : ℝ)
    (pts_r : Fin Nr → EuclideanSpace ℝ (Fin dv) × ℝ)
    (pts_b : Fin Nb → EuclideanSpace ℝ (Fin dv) × ℝ)
    (pts_d : Fin Nd → EuclideanSpace ℝ (Fin dv) × ℝ)
    (v_m : (j : Fin Nm) → Fin (Nj j) → EuclideanSpace ℝ (Fin dv))
    (t_m : Fin Nm → ℝ) : ℝ :=
  ω_m * sapnnHomMomentLoss Nj ω_quad M g_nn ρ₀ u₀ E₀ v_m t_m +
    ω_r * sapnnHomResidualLoss ε μ g_nn dt_g_nn pts_r +
    ω_b * sapnnHomBoundaryLoss M g_nn f_ref pts_b +
    ω_d * sapnnHomDataLoss M g_nn f_data pts_d

lemma sapnnHomTotalLoss_def {dv Nr Nb Nd Nm : ℕ} (Nj : Fin Nm → ℕ) :
    sapnnHomTotalLoss (dv := dv) (Nr := Nr) (Nb := Nb) (Nd := Nd) Nj =
      fun ω_m ω_r ω_b ω_d ε μ ω_quad M g_nn dt_g_nn f_ref f_data ρ₀ u₀ E₀
        pts_r pts_b pts_d v_m t_m ↦
        ω_m * sapnnHomMomentLoss Nj ω_quad M g_nn ρ₀ u₀ E₀ v_m t_m +
          ω_r * sapnnHomResidualLoss ε μ g_nn dt_g_nn pts_r +
          ω_b * sapnnHomBoundaryLoss M g_nn f_ref pts_b +
          ω_d * sapnnHomDataLoss M g_nn f_data pts_d := rfl

@[simp]
lemma sapnnHomTotalLoss_apply {dv Nr Nb Nd Nm : ℕ} (Nj : Fin Nm → ℕ)
    (ω_m ω_r ω_b ω_d ε μ : ℝ)
    (ω_quad : (j : Fin Nm) → Fin (Nj j) → ℝ)
    (M : EuclideanSpace ℝ (Fin dv) → ℝ)
    (g_nn dt_g_nn : EuclideanSpace ℝ (Fin dv) → ℝ → ℝ)
    (f_ref : EuclideanSpace ℝ (Fin dv) → ℝ → ℝ)
    (f_data : Fin Nd → ℝ)
    (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin dv)) (E₀ : ℝ)
    (pts_r : Fin Nr → EuclideanSpace ℝ (Fin dv) × ℝ)
    (pts_b : Fin Nb → EuclideanSpace ℝ (Fin dv) × ℝ)
    (pts_d : Fin Nd → EuclideanSpace ℝ (Fin dv) × ℝ)
    (v_m : (j : Fin Nm) → Fin (Nj j) → EuclideanSpace ℝ (Fin dv))
    (t_m : Fin Nm → ℝ) :
    sapnnHomTotalLoss Nj ω_m ω_r ω_b ω_d ε μ ω_quad M g_nn dt_g_nn f_ref f_data
      ρ₀ u₀ E₀ pts_r pts_b pts_d v_m t_m =
      ω_m * sapnnHomMomentLoss Nj ω_quad M g_nn ρ₀ u₀ E₀ v_m t_m +
        ω_r * sapnnHomResidualLoss ε μ g_nn dt_g_nn pts_r +
        ω_b * sapnnHomBoundaryLoss M g_nn f_ref pts_b +
        ω_d * sapnnHomDataLoss M g_nn f_data pts_d := rfl

/-- Nonnegativity of `sapnnHomTotalLoss` for nonnegative loss weights. -/
theorem sapnnHomTotalLoss_nonneg {dv Nr Nb Nd Nm : ℕ} (Nj : Fin Nm → ℕ)
    {ω_m ω_r ω_b ω_d : ℝ}
    (hω_m : 0 ≤ ω_m) (hω_r : 0 ≤ ω_r) (hω_b : 0 ≤ ω_b) (hω_d : 0 ≤ ω_d)
    (ε μ : ℝ)
    (ω_quad : (j : Fin Nm) → Fin (Nj j) → ℝ)
    (M : EuclideanSpace ℝ (Fin dv) → ℝ)
    (g_nn dt_g_nn : EuclideanSpace ℝ (Fin dv) → ℝ → ℝ)
    (f_ref : EuclideanSpace ℝ (Fin dv) → ℝ → ℝ)
    (f_data : Fin Nd → ℝ)
    (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin dv)) (E₀ : ℝ)
    (pts_r : Fin Nr → EuclideanSpace ℝ (Fin dv) × ℝ)
    (pts_b : Fin Nb → EuclideanSpace ℝ (Fin dv) × ℝ)
    (pts_d : Fin Nd → EuclideanSpace ℝ (Fin dv) × ℝ)
    (v_m : (j : Fin Nm) → Fin (Nj j) → EuclideanSpace ℝ (Fin dv))
    (t_m : Fin Nm → ℝ) :
    0 ≤ sapnnHomTotalLoss Nj ω_m ω_r ω_b ω_d ε μ ω_quad M g_nn dt_g_nn f_ref f_data
      ρ₀ u₀ E₀ pts_r pts_b pts_d v_m t_m := by
  rw [sapnnHomTotalLoss_apply]
  have hm : 0 ≤ sapnnHomMomentLoss Nj ω_quad M g_nn ρ₀ u₀ E₀ v_m t_m :=
    sum_nonneg fun _ _ ↦ add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hr : 0 ≤ sapnnHomResidualLoss ε μ g_nn dt_g_nn pts_r :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ sapnnHomBoundaryLoss M g_nn f_ref pts_b :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd : 0 ≤ sapnnHomDataLoss M g_nn f_data pts_d :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hω_m hm) (mul_nonneg hω_r hr))
    (mul_nonneg hω_b hb)) (mul_nonneg hω_d hd)

/-- Parametric homogeneous SAPNN evaluation taking initial log-correction $g_0$ and time $t$ as
network inputs (`ex_article.tex`, line 635, Fig. `SANNH`). -/
@[expose] def sapnnHomParametricNet {L : ℕ} (m : Fin (L + 1) → ℕ)
    (hm0 : m 0 = 2) (hmL : m (Fin.last L) = 1)
    (W : (l : Fin L) → Matrix (Fin (m l.succ)) (Fin (m l.castSucc)) ℝ)
    (b : (l : Fin L) → Fin (m l.succ) → ℝ)
    (σ : Fin L → ℝ → ℝ) (g₀ t : ℝ) : ℝ :=
  feedForwardNetEval m W b σ (fun i ↦ ![g₀, t] (i.cast hm0)) (⟨0, by omega⟩)

lemma sapnnHomParametricNet_def {L : ℕ} (m : Fin (L + 1) → ℕ)
    (hm0 : m 0 = 2) (hmL : m (Fin.last L) = 1)
    (W : (l : Fin L) → Matrix (Fin (m l.succ)) (Fin (m l.castSucc)) ℝ)
    (b : (l : Fin L) → Fin (m l.succ) → ℝ)
    (σ : Fin L → ℝ → ℝ) :
    sapnnHomParametricNet m hm0 hmL W b σ =
      fun g₀ t ↦ feedForwardNetEval m W b σ
        (fun i ↦ ![g₀, t] (i.cast hm0)) (⟨0, by omega⟩) := rfl

@[simp]
lemma sapnnHomParametricNet_apply {L : ℕ} (m : Fin (L + 1) → ℕ)
    (hm0 : m 0 = 2) (hmL : m (Fin.last L) = 1)
    (W : (l : Fin L) → Matrix (Fin (m l.succ)) (Fin (m l.castSucc)) ℝ)
    (b : (l : Fin L) → Fin (m l.succ) → ℝ)
    (σ : Fin L → ℝ → ℝ) (g₀ t : ℝ) :
    sapnnHomParametricNet m hm0 hmL W b σ g₀ t =
      feedForwardNetEval m W b σ (fun i ↦ ![g₀, t] (i.cast hm0)) (⟨0, by omega⟩) := rfl

end HomogeneousSAPNN

section NonhomogeneousSAPNN

/-- Product-exponential derivative rule underlying the non-homogeneous substitution
$f(t, x, v) = M(t, x, v) \exp(g(t, x, v))$: if $M$ has derivative $dM$ and $g$ has derivative
$dg$ at $t_0$, then $t \mapsto M(t) \exp(g(t))$ has derivative $(dM + M(t_0) dg) \exp(g(t_0))$. -/
theorem hasDerivAt_mul_exp {M g : ℝ → ℝ} {dM dg t₀ : ℝ}
    (hM : HasDerivAt M dM t₀) (hg : HasDerivAt g dg t₀) :
    HasDerivAt (fun t ↦ M t * Real.exp (g t)) ((dM + M t₀ * dg) * Real.exp (g t₀)) t₀ := by
  have h_exp : HasDerivAt (fun t ↦ Real.exp (g t)) (Real.exp (g t₀) * dg) t₀ :=
    (Real.hasDerivAt_exp (g t₀)).comp t₀ hg
  have h_prod := hM.mul h_exp
  have h_alg : dM * Real.exp (g t₀) + M t₀ * (Real.exp (g t₀) * dg) =
      (dM + M t₀ * dg) * Real.exp (g t₀) := by ring
  rwa [h_alg] at h_prod

/-- Exact non-homogeneous logarithmic BGK equivalence (`ex_article.tex`, eq. `complexg`,
lines 840–847): for $f = M \exp(g)$ with $M > 0$, the non-homogeneous BGK equation
$\partial_t f + v \cdot \nabla_x f = \frac{\mu}{\varepsilon}(M - f)$ is equivalent both to
$M(\partial_t g + v \cdot \nabla_x g) + \partial_t M + v \cdot \nabla_x M =
\frac{\mu}{\varepsilon} M (\exp(-g) - 1)$ and to its divided-by-$M$ logarithmic form
$\partial_t g + v \cdot \nabla_x g + M^{-1} \partial_t M + v \cdot (M^{-1} \nabla_x M) =
\frac{\mu}{\varepsilon}(\exp(-g) - 1)$. -/
theorem nonhom_bgk_log_maxwellian_iff {d : ℕ}
    {M_val dt_M g_val dt_g μ ε : ℝ}
    {v grad_M grad_g : EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M_val) :
    let f_val := M_val * Real.exp g_val
    let dt_f := (dt_M + M_val * dt_g) * Real.exp g_val
    let grad_f := Real.exp g_val • (grad_M + M_val • grad_g)
    (dt_f + ⟪v, grad_f⟫_ℝ = (μ / ε) * (M_val - f_val) ↔
      M_val * (dt_g + ⟪v, grad_g⟫_ℝ) + dt_M + ⟪v, grad_M⟫_ℝ =
        (μ / ε) * M_val * (Real.exp (-g_val) - 1)) ∧
    (M_val * (dt_g + ⟪v, grad_g⟫_ℝ) + dt_M + ⟪v, grad_M⟫_ℝ =
        (μ / ε) * M_val * (Real.exp (-g_val) - 1) ↔
      dt_g + ⟪v, grad_g⟫_ℝ + M_val⁻¹ * dt_M + ⟪v, M_val⁻¹ • grad_M⟫_ℝ =
        (μ / ε) * (Real.exp (-g_val) - 1)) := by
  dsimp only
  have hexp_ne : Real.exp g_val ≠ 0 := Real.exp_ne_zero g_val
  have hexp_cancel : Real.exp g_val * Real.exp (-g_val) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_lhs_expand :
      (dt_M + M_val * dt_g) * Real.exp g_val +
        ⟪v, Real.exp g_val • (grad_M + M_val • grad_g)⟫_ℝ =
      (M_val * (dt_g + ⟪v, grad_g⟫_ℝ) + dt_M + ⟪v, grad_M⟫_ℝ) * Real.exp g_val := by
    rw [inner_smul_right, inner_add_right, inner_smul_right]
    ring
  have h_rhs_expand :
      (μ / ε) * (M_val - M_val * Real.exp g_val) =
      ((μ / ε) * M_val * (Real.exp (-g_val) - 1)) * Real.exp g_val := by
    calc (μ / ε) * (M_val - M_val * Real.exp g_val)
        = (μ / ε) * (M_val * 1 - M_val * Real.exp g_val) := by ring
      _ = (μ / ε) * (M_val * (Real.exp (g_val) * Real.exp (-g_val)) -
            M_val * Real.exp g_val) := by rw [hexp_cancel]
      _ = ((μ / ε) * M_val * (Real.exp (-g_val) - 1)) * Real.exp g_val := by ring
  refine ⟨?_, ?_⟩
  · rw [h_lhs_expand, h_rhs_expand]
    exact mul_left_inj' hexp_ne
  · have h_div :
        M_val * (dt_g + ⟪v, grad_g⟫_ℝ) + dt_M + ⟪v, grad_M⟫_ℝ =
          M_val * (dt_g + ⟪v, grad_g⟫_ℝ + M_val⁻¹ * dt_M + ⟪v, M_val⁻¹ • grad_M⟫_ℝ) := by
      rw [inner_smul_right]
      have h1 : M_val * (M_val⁻¹ * dt_M) = dt_M := by
        rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
      have h2 : M_val * (M_val⁻¹ * ⟪v, grad_M⟫_ℝ) = ⟪v, grad_M⟫_ℝ := by
        rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
      calc M_val * (dt_g + ⟪v, grad_g⟫_ℝ) + dt_M + ⟪v, grad_M⟫_ℝ
          = M_val * (dt_g + ⟪v, grad_g⟫_ℝ) + M_val * (M_val⁻¹ * dt_M) +
              M_val * (M_val⁻¹ * ⟪v, grad_M⟫_ℝ) := by rw [h1, h2]
        _ = M_val * (dt_g + ⟪v, grad_g⟫_ℝ + M_val⁻¹ * dt_M + M_val⁻¹ * ⟪v, grad_M⟫_ℝ) := by
              ring
    have h_rhs : (μ / ε) * M_val * (Real.exp (-g_val) - 1) =
        M_val * ((μ / ε) * (Real.exp (-g_val) - 1)) := by ring
    rw [h_div, h_rhs]
    exact mul_right_inj' hM.ne'

/-- Exact simplified exponential equivalence for $f = \exp(g)$ (`ex_article.tex`, line 855):
$\partial_t f + v \cdot \nabla_x f = \frac{\mu}{\varepsilon}(M - f) \iff
\partial_t g + v \cdot \nabla_x g = \frac{\mu}{\varepsilon}(M \exp(-g) - 1)$. -/
theorem nonhom_bgk_exp_iff {d : ℕ}
    {M_val g_val dt_g μ ε : ℝ}
    {v grad_g : EuclideanSpace ℝ (Fin d)} :
    let f_val := Real.exp g_val
    let dt_f := dt_g * Real.exp g_val
    let grad_f := Real.exp g_val • grad_g
    dt_f + ⟪v, grad_f⟫_ℝ = (μ / ε) * (M_val - f_val) ↔
      dt_g + ⟪v, grad_g⟫_ℝ = (μ / ε) * (M_val * Real.exp (-g_val) - 1) := by
  dsimp only
  have hexp_ne : Real.exp g_val ≠ 0 := Real.exp_ne_zero g_val
  have hexp_cancel : Real.exp g_val * Real.exp (-g_val) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_lhs : dt_g * Real.exp g_val + ⟪v, Real.exp g_val • grad_g⟫_ℝ =
      (dt_g + ⟪v, grad_g⟫_ℝ) * Real.exp g_val := by
    rw [inner_smul_right]; ring
  have h_rhs : (μ / ε) * (M_val - Real.exp g_val) =
      ((μ / ε) * (M_val * Real.exp (-g_val) - 1)) * Real.exp g_val := by
    calc (μ / ε) * (M_val - Real.exp g_val)
        = (μ / ε) * (M_val * 1 - Real.exp g_val) := by ring
      _ = (μ / ε) * (M_val * (Real.exp g_val * Real.exp (-g_val)) - Real.exp g_val) := by
            rw [hexp_cancel]
      _ = ((μ / ε) * (M_val * Real.exp (-g_val) - 1)) * Real.exp g_val := by ring
  rw [h_lhs, h_rhs]
  exact mul_left_inj' hexp_ne

/-- Counterexample showing that the simplified RHS $\frac{\mu}{\varepsilon}(\exp(-g) - 1)$
written in `ex_article.tex` (lines 858, 877) differs from the exact transformed BGK RHS
$\frac{\mu}{\varepsilon}(M \exp(-g) - 1)$ whenever $M \ne 1$ and $\mu, \varepsilon > 0$. -/
theorem nonhom_bgk_paper_rhs_counterexample {M_val g_val μ ε : ℝ}
    (hM : M_val ≠ 1) (hμ : 0 < μ) (hε : 0 < ε) :
    (μ / ε) * (Real.exp (-g_val) - 1) ≠ (μ / ε) * (M_val * Real.exp (-g_val) - 1) := by
  intro h_eq
  have h_diff : (μ / ε) * (M_val - 1) * Real.exp (-g_val) = 0 := by
    calc (μ / ε) * (M_val - 1) * Real.exp (-g_val)
        = (μ / ε) * (M_val * Real.exp (-g_val) - 1) -
            (μ / ε) * (Real.exp (-g_val) - 1) := by ring
      _ = 0 := by rw [h_eq, sub_self]
  have h_ne : (μ / ε) * (M_val - 1) * Real.exp (-g_val) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_pos hμ hε).ne' (sub_ne_zero.mpr hM)) (Real.exp_ne_zero _)
  exact h_ne h_diff

/-- Softplus activation $\mathrm{softplus}(x) = \log(1 + \exp(x))$ ensuring strict positivity of
predicted density and temperature (`ex_article.tex`, lines 861–864). -/
@[expose] noncomputable def softplus (x : ℝ) : ℝ :=
  Real.softplus x

lemma softplus_def : softplus = fun x ↦ Real.log (1 + Real.exp x) :=
  funext Real.softplus_def

@[simp]
lemma softplus_apply (x : ℝ) : softplus x = Real.log (1 + Real.exp x) :=
  Real.softplus_def x

/-- Strict positivity $\mathrm{softplus}(x) = \log(1 + \exp(x)) > 0$ for all $x \in \mathbb{R}$
(`ex_article.tex`, lines 861–864). -/
theorem softplus_pos (x : ℝ) : 0 < softplus x :=
  Real.softplus_pos x

/-- Non-homogeneous SAPNN moment consistency loss $\mathcal{L}_m(\theta)$
(`ex_article.tex`, line 876) with velocity quadrature weights $\omega^*_l$. -/
@[expose] noncomputable def sapnnNonhomMomentLoss {P : Type*} {Nm Nl : ℕ}
    (ω_quad : Fin Nl → ℝ) (U_nn : Fin 3 → P → ℝ) (f_nn : Fin Nl → P → ℝ)
    (φ : Fin 3 → Fin Nl → ℝ) (pts : Fin Nm → P) : ℝ :=
  ∑ h : Fin 3, ∑ j : Fin Nm,
    (U_nn h (pts j) - ∑ l : Fin Nl, ω_quad l * f_nn l (pts j) * φ h l) ^ 2

lemma sapnnNonhomMomentLoss_def {P : Type*} {Nm Nl : ℕ} :
    sapnnNonhomMomentLoss (P := P) (Nm := Nm) (Nl := Nl) =
      fun ω_quad U_nn f_nn φ pts ↦ ∑ h : Fin 3, ∑ j : Fin Nm,
        (U_nn h (pts j) - ∑ l : Fin Nl, ω_quad l * f_nn l (pts j) * φ h l) ^ 2 := rfl

@[simp]
lemma sapnnNonhomMomentLoss_apply {P : Type*} {Nm Nl : ℕ}
    (ω_quad : Fin Nl → ℝ) (U_nn : Fin 3 → P → ℝ) (f_nn : Fin Nl → P → ℝ)
    (φ : Fin 3 → Fin Nl → ℝ) (pts : Fin Nm → P) :
    sapnnNonhomMomentLoss ω_quad U_nn f_nn φ pts =
      ∑ h : Fin 3, ∑ j : Fin Nm,
        (U_nn h (pts j) - ∑ l : Fin Nl, ω_quad l * f_nn l (pts j) * φ h l) ^ 2 := rfl

/-- Non-homogeneous SAPNN kinetic PDE residual loss $\mathcal{L}^\varepsilon_{r1}(\theta)$
(`ex_article.tex`, line 877), incorporating the exact Maxwellian factor $M[U^{NN}_\theta]$ from
`nonhom_bgk_exp_iff` so the relaxation term vanishes iff $\exp(g^{NN}_\theta) = M$. -/
@[expose] noncomputable def sapnnNonhomKineticResidualLoss {P : Type*} {dx Nr1 Nl : ℕ}
    (ε μ : ℝ) (v_grid : Fin Nl → EuclideanSpace ℝ (Fin dx))
    (M_nn g_nn dt_g_nn : Fin Nl → P → ℝ)
    (dx_g_nn : Fin Nl → P → EuclideanSpace ℝ (Fin dx))
    (pts : Fin Nr1 → P) : ℝ :=
  ∑ n1 : Fin Nr1, ∑ l : Fin Nl,
    (ε * (dt_g_nn l (pts n1) + ⟪v_grid l, dx_g_nn l (pts n1)⟫_ℝ) -
      μ * (M_nn l (pts n1) * Real.exp (-g_nn l (pts n1)) - 1)) ^ 2

lemma sapnnNonhomKineticResidualLoss_def {P : Type*} {dx Nr1 Nl : ℕ} :
    sapnnNonhomKineticResidualLoss (P := P) (dx := dx) (Nr1 := Nr1) (Nl := Nl) =
      fun ε μ v_grid M_nn g_nn dt_g_nn dx_g_nn pts ↦
        ∑ n1 : Fin Nr1, ∑ l : Fin Nl,
          (ε * (dt_g_nn l (pts n1) + ⟪v_grid l, dx_g_nn l (pts n1)⟫_ℝ) -
            μ * (M_nn l (pts n1) * Real.exp (-g_nn l (pts n1)) - 1)) ^ 2 := rfl

@[simp]
lemma sapnnNonhomKineticResidualLoss_apply {P : Type*} {dx Nr1 Nl : ℕ}
    (ε μ : ℝ) (v_grid : Fin Nl → EuclideanSpace ℝ (Fin dx))
    (M_nn g_nn dt_g_nn : Fin Nl → P → ℝ)
    (dx_g_nn : Fin Nl → P → EuclideanSpace ℝ (Fin dx))
    (pts : Fin Nr1 → P) :
    sapnnNonhomKineticResidualLoss ε μ v_grid M_nn g_nn dt_g_nn dx_g_nn pts =
      ∑ n1 : Fin Nr1, ∑ l : Fin Nl,
        (ε * (dt_g_nn l (pts n1) + ⟪v_grid l, dx_g_nn l (pts n1)⟫_ℝ) -
          μ * (M_nn l (pts n1) * Real.exp (-g_nn l (pts n1)) - 1)) ^ 2 := rfl

/-- Non-homogeneous SAPNN macroscopic conservation residual loss $\mathcal{L}_{r2}(\theta)$
(`ex_article.tex`, line 878). -/
@[expose] noncomputable def sapnnNonhomMacroResidualLoss {P : Type*} {Nr2 : ℕ}
    (dt_U_nn div_F_nn : Fin 3 → P → ℝ) (pts : Fin Nr2 → P) : ℝ :=
  ∑ h : Fin 3, ∑ n2 : Fin Nr2,
    (dt_U_nn h (pts n2) + div_F_nn h (pts n2)) ^ 2

lemma sapnnNonhomMacroResidualLoss_def {P : Type*} {Nr2 : ℕ} :
    sapnnNonhomMacroResidualLoss (P := P) (Nr2 := Nr2) =
      fun dt_U_nn div_F_nn pts ↦ ∑ h : Fin 3, ∑ n2 : Fin Nr2,
        (dt_U_nn h (pts n2) + div_F_nn h (pts n2)) ^ 2 := rfl

@[simp]
lemma sapnnNonhomMacroResidualLoss_apply {P : Type*} {Nr2 : ℕ}
    (dt_U_nn div_F_nn : Fin 3 → P → ℝ) (pts : Fin Nr2 → P) :
    sapnnNonhomMacroResidualLoss dt_U_nn div_F_nn pts =
      ∑ h : Fin 3, ∑ n2 : Fin Nr2,
        (dt_U_nn h (pts n2) + div_F_nn h (pts n2)) ^ 2 := rfl

/-- Non-homogeneous SAPNN boundary/initial condition loss $\mathcal{L}_b(\theta)$
(`ex_article.tex`, line 879). -/
@[expose] noncomputable def sapnnNonhomBoundaryLoss {P : Type*} {Nb Nl : ℕ}
    (f_nn f_ref : Fin Nl → P → ℝ) (U_nn U_ref : Fin 3 → P → ℝ)
    (pts : Fin Nb → P) : ℝ :=
  ∑ k : Fin Nb,
    (∑ l : Fin Nl, (f_nn l (pts k) - f_ref l (pts k)) ^ 2 +
      ∑ h : Fin 3, (U_nn h (pts k) - U_ref h (pts k)) ^ 2)

lemma sapnnNonhomBoundaryLoss_def {P : Type*} {Nb Nl : ℕ} :
    sapnnNonhomBoundaryLoss (P := P) (Nb := Nb) (Nl := Nl) =
      fun f_nn f_ref U_nn U_ref pts ↦ ∑ k : Fin Nb,
        (∑ l : Fin Nl, (f_nn l (pts k) - f_ref l (pts k)) ^ 2 +
          ∑ h : Fin 3, (U_nn h (pts k) - U_ref h (pts k)) ^ 2) := rfl

@[simp]
lemma sapnnNonhomBoundaryLoss_apply {P : Type*} {Nb Nl : ℕ}
    (f_nn f_ref : Fin Nl → P → ℝ) (U_nn U_ref : Fin 3 → P → ℝ)
    (pts : Fin Nb → P) :
    sapnnNonhomBoundaryLoss f_nn f_ref U_nn U_ref pts =
      ∑ k : Fin Nb,
        (∑ l : Fin Nl, (f_nn l (pts k) - f_ref l (pts k)) ^ 2 +
          ∑ h : Fin 3, (U_nn h (pts k) - U_ref h (pts k)) ^ 2) := rfl

/-- Non-homogeneous SAPNN empirical training data loss $\mathcal{L}_d(\theta)$
(`ex_article.tex`, line 880). -/
@[expose] noncomputable def sapnnNonhomDataLoss {P : Type*} {Nd Nl : ℕ}
    (f_nn f_data : Fin Nl → P → ℝ) (U_nn U_data : Fin 3 → P → ℝ)
    (pts : Fin Nd → P) : ℝ :=
  ∑ i : Fin Nd,
    (∑ l : Fin Nl, (f_nn l (pts i) - f_data l (pts i)) ^ 2 +
      ∑ h : Fin 3, (U_nn h (pts i) - U_data h (pts i)) ^ 2)

lemma sapnnNonhomDataLoss_def {P : Type*} {Nd Nl : ℕ} :
    sapnnNonhomDataLoss (P := P) (Nd := Nd) (Nl := Nl) =
      fun f_nn f_data U_nn U_data pts ↦ ∑ i : Fin Nd,
        (∑ l : Fin Nl, (f_nn l (pts i) - f_data l (pts i)) ^ 2 +
          ∑ h : Fin 3, (U_nn h (pts i) - U_data h (pts i)) ^ 2) := rfl

@[simp]
lemma sapnnNonhomDataLoss_apply {P : Type*} {Nd Nl : ℕ}
    (f_nn f_data : Fin Nl → P → ℝ) (U_nn U_data : Fin 3 → P → ℝ)
    (pts : Fin Nd → P) :
    sapnnNonhomDataLoss f_nn f_data U_nn U_data pts =
      ∑ i : Fin Nd,
        (∑ l : Fin Nl, (f_nn l (pts i) - f_data l (pts i)) ^ 2 +
          ∑ h : Fin 3, (U_nn h (pts i) - U_data h (pts i)) ^ 2) := rfl

/-- Total 5-term non-homogeneous SAPNN empirical risk
$\mathcal{L}^\varepsilon(\theta) = \omega_m \mathcal{L}_m + \omega_{r1} \mathcal{L}^\varepsilon_{r1}
+ \omega_{r2} \mathcal{L}_{r2} + \omega_b \mathcal{L}_b + \omega_d \mathcal{L}_d$
(`ex_article.tex`, Eq. (4.6), line 871). -/
@[expose] noncomputable def sapnnNonhomTotalLoss {P : Type*} {dx Nm Nr1 Nr2 Nb Nd Nl : ℕ}
    (ω_m ω_r1 ω_r2 ω_b ω_d ε μ : ℝ)
    (ω_quad : Fin Nl → ℝ)
    (v_grid : Fin Nl → EuclideanSpace ℝ (Fin dx))
    (φ : Fin 3 → Fin Nl → ℝ)
    (M_nn g_nn dt_g_nn : Fin Nl → P → ℝ)
    (dx_g_nn : Fin Nl → P → EuclideanSpace ℝ (Fin dx))
    (f_nn f_ref f_data : Fin Nl → P → ℝ)
    (U_nn dt_U_nn div_F_nn U_ref U_data : Fin 3 → P → ℝ)
    (pts_m : Fin Nm → P) (pts_r1 : Fin Nr1 → P)
    (pts_r2 : Fin Nr2 → P) (pts_b : Fin Nb → P) (pts_d : Fin Nd → P) : ℝ :=
  ω_m * sapnnNonhomMomentLoss ω_quad U_nn f_nn φ pts_m +
    ω_r1 * sapnnNonhomKineticResidualLoss ε μ v_grid M_nn g_nn dt_g_nn dx_g_nn pts_r1 +
    ω_r2 * sapnnNonhomMacroResidualLoss dt_U_nn div_F_nn pts_r2 +
    ω_b * sapnnNonhomBoundaryLoss f_nn f_ref U_nn U_ref pts_b +
    ω_d * sapnnNonhomDataLoss f_nn f_data U_nn U_data pts_d

lemma sapnnNonhomTotalLoss_def {P : Type*} {dx Nm Nr1 Nr2 Nb Nd Nl : ℕ} :
    sapnnNonhomTotalLoss (P := P) (dx := dx) (Nm := Nm) (Nr1 := Nr1)
      (Nr2 := Nr2) (Nb := Nb) (Nd := Nd) (Nl := Nl) =
      fun ω_m ω_r1 ω_r2 ω_b ω_d ε μ ω_quad v_grid φ M_nn g_nn dt_g_nn dx_g_nn
        f_nn f_ref f_data U_nn dt_U_nn div_F_nn U_ref U_data
        pts_m pts_r1 pts_r2 pts_b pts_d ↦
        ω_m * sapnnNonhomMomentLoss ω_quad U_nn f_nn φ pts_m +
          ω_r1 * sapnnNonhomKineticResidualLoss ε μ v_grid M_nn g_nn dt_g_nn dx_g_nn pts_r1 +
          ω_r2 * sapnnNonhomMacroResidualLoss dt_U_nn div_F_nn pts_r2 +
          ω_b * sapnnNonhomBoundaryLoss f_nn f_ref U_nn U_ref pts_b +
          ω_d * sapnnNonhomDataLoss f_nn f_data U_nn U_data pts_d := rfl

@[simp]
lemma sapnnNonhomTotalLoss_apply {P : Type*} {dx Nm Nr1 Nr2 Nb Nd Nl : ℕ}
    (ω_m ω_r1 ω_r2 ω_b ω_d ε μ : ℝ)
    (ω_quad : Fin Nl → ℝ)
    (v_grid : Fin Nl → EuclideanSpace ℝ (Fin dx))
    (φ : Fin 3 → Fin Nl → ℝ)
    (M_nn g_nn dt_g_nn : Fin Nl → P → ℝ)
    (dx_g_nn : Fin Nl → P → EuclideanSpace ℝ (Fin dx))
    (f_nn f_ref f_data : Fin Nl → P → ℝ)
    (U_nn dt_U_nn div_F_nn U_ref U_data : Fin 3 → P → ℝ)
    (pts_m : Fin Nm → P) (pts_r1 : Fin Nr1 → P)
    (pts_r2 : Fin Nr2 → P) (pts_b : Fin Nb → P) (pts_d : Fin Nd → P) :
    sapnnNonhomTotalLoss ω_m ω_r1 ω_r2 ω_b ω_d ε μ ω_quad v_grid φ M_nn g_nn dt_g_nn dx_g_nn
      f_nn f_ref f_data U_nn dt_U_nn div_F_nn U_ref U_data
      pts_m pts_r1 pts_r2 pts_b pts_d =
      ω_m * sapnnNonhomMomentLoss ω_quad U_nn f_nn φ pts_m +
        ω_r1 * sapnnNonhomKineticResidualLoss ε μ v_grid M_nn g_nn dt_g_nn dx_g_nn pts_r1 +
        ω_r2 * sapnnNonhomMacroResidualLoss dt_U_nn div_F_nn pts_r2 +
        ω_b * sapnnNonhomBoundaryLoss f_nn f_ref U_nn U_ref pts_b +
        ω_d * sapnnNonhomDataLoss f_nn f_data U_nn U_data pts_d := rfl

/-- Asymptotic $\varepsilon = 0$ limit loss $\mathcal{L}^0(\theta)$ (`ex_article.tex`, lines 777,
871–882, Fig. `fg:AP`), where $\mathcal{L}^0_{r1}$ enforces local equilibrium relaxation
$M \exp(-g^{NN}_\theta) = 1$ and $\mathcal{L}_{r2}$ enforces compressible Euler macroscopic
conservation. -/
@[expose] noncomputable def sapnnNonhomAsymptoticLoss {P : Type*} {Nm Nr1 Nr2 Nb Nd Nl : ℕ}
    (ω_m ω_r1 ω_r2 ω_b ω_d μ : ℝ)
    (ω_quad : Fin Nl → ℝ)
    (φ : Fin 3 → Fin Nl → ℝ)
    (M_nn g_nn : Fin Nl → P → ℝ)
    (f_nn f_ref f_data : Fin Nl → P → ℝ)
    (U_nn dt_U_nn div_F_nn U_ref U_data : Fin 3 → P → ℝ)
    (pts_m : Fin Nm → P) (pts_r1 : Fin Nr1 → P)
    (pts_r2 : Fin Nr2 → P) (pts_b : Fin Nb → P) (pts_d : Fin Nd → P) : ℝ :=
  ω_m * sapnnNonhomMomentLoss ω_quad U_nn f_nn φ pts_m +
    ω_r1 * (∑ n1 : Fin Nr1, ∑ l : Fin Nl,
      (μ * (M_nn l (pts_r1 n1) * Real.exp (-g_nn l (pts_r1 n1)) - 1)) ^ 2) +
    ω_r2 * sapnnNonhomMacroResidualLoss dt_U_nn div_F_nn pts_r2 +
    ω_b * sapnnNonhomBoundaryLoss f_nn f_ref U_nn U_ref pts_b +
    ω_d * sapnnNonhomDataLoss f_nn f_data U_nn U_data pts_d

lemma sapnnNonhomAsymptoticLoss_def {P : Type*} {Nm Nr1 Nr2 Nb Nd Nl : ℕ} :
    sapnnNonhomAsymptoticLoss (P := P) (Nm := Nm) (Nr1 := Nr1)
      (Nr2 := Nr2) (Nb := Nb) (Nd := Nd) (Nl := Nl) =
      fun ω_m ω_r1 ω_r2 ω_b ω_d μ ω_quad φ M_nn g_nn f_nn f_ref f_data
        U_nn dt_U_nn div_F_nn U_ref U_data pts_m pts_r1 pts_r2 pts_b pts_d ↦
        ω_m * sapnnNonhomMomentLoss ω_quad U_nn f_nn φ pts_m +
          ω_r1 * (∑ n1 : Fin Nr1, ∑ l : Fin Nl,
            (μ * (M_nn l (pts_r1 n1) * Real.exp (-g_nn l (pts_r1 n1)) - 1)) ^ 2) +
          ω_r2 * sapnnNonhomMacroResidualLoss dt_U_nn div_F_nn pts_r2 +
          ω_b * sapnnNonhomBoundaryLoss f_nn f_ref U_nn U_ref pts_b +
          ω_d * sapnnNonhomDataLoss f_nn f_data U_nn U_data pts_d := rfl

@[simp]
lemma sapnnNonhomAsymptoticLoss_apply {P : Type*} {Nm Nr1 Nr2 Nb Nd Nl : ℕ}
    (ω_m ω_r1 ω_r2 ω_b ω_d μ : ℝ)
    (ω_quad : Fin Nl → ℝ)
    (φ : Fin 3 → Fin Nl → ℝ)
    (M_nn g_nn : Fin Nl → P → ℝ)
    (f_nn f_ref f_data : Fin Nl → P → ℝ)
    (U_nn dt_U_nn div_F_nn U_ref U_data : Fin 3 → P → ℝ)
    (pts_m : Fin Nm → P) (pts_r1 : Fin Nr1 → P)
    (pts_r2 : Fin Nr2 → P) (pts_b : Fin Nb → P) (pts_d : Fin Nd → P) :
    sapnnNonhomAsymptoticLoss ω_m ω_r1 ω_r2 ω_b ω_d μ ω_quad φ M_nn g_nn f_nn f_ref f_data
      U_nn dt_U_nn div_F_nn U_ref U_data pts_m pts_r1 pts_r2 pts_b pts_d =
      ω_m * sapnnNonhomMomentLoss ω_quad U_nn f_nn φ pts_m +
        ω_r1 * (∑ n1 : Fin Nr1, ∑ l : Fin Nl,
          (μ * (M_nn l (pts_r1 n1) * Real.exp (-g_nn l (pts_r1 n1)) - 1)) ^ 2) +
        ω_r2 * sapnnNonhomMacroResidualLoss dt_U_nn div_F_nn pts_r2 +
        ω_b * sapnnNonhomBoundaryLoss f_nn f_ref U_nn U_ref pts_b +
        ω_d * sapnnNonhomDataLoss f_nn f_data U_nn U_data pts_d := rfl

private lemma tendsto_finset_sum_fun {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {c : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Asymptotic-preserving $\varepsilon \to 0$ convergence of the non-homogeneous SAPNN loss
$\mathcal{L}^\varepsilon(\theta) \to \mathcal{L}^0(\theta)$ (`ex_article.tex`, Fig. `fg:AP`,
lines 766–777, 871–882). -/
theorem tendsto_sapnnNonhomTotalLoss_ap {P : Type*} {dx Nm Nr1 Nr2 Nb Nd Nl : ℕ}
    (ω_m ω_r1 ω_r2 ω_b ω_d μ : ℝ)
    (ω_quad : Fin Nl → ℝ)
    (v_grid : Fin Nl → EuclideanSpace ℝ (Fin dx))
    (φ : Fin 3 → Fin Nl → ℝ)
    (M_nn g_nn dt_g_nn : Fin Nl → P → ℝ)
    (dx_g_nn : Fin Nl → P → EuclideanSpace ℝ (Fin dx))
    (f_nn f_ref f_data : Fin Nl → P → ℝ)
    (U_nn dt_U_nn div_F_nn U_ref U_data : Fin 3 → P → ℝ)
    (pts_m : Fin Nm → P) (pts_r1 : Fin Nr1 → P)
    (pts_r2 : Fin Nr2 → P) (pts_b : Fin Nb → P) (pts_d : Fin Nd → P) :
    Tendsto (fun ε ↦ sapnnNonhomTotalLoss ω_m ω_r1 ω_r2 ω_b ω_d ε μ ω_quad v_grid φ
      M_nn g_nn dt_g_nn dx_g_nn f_nn f_ref f_data U_nn dt_U_nn div_F_nn U_ref U_data
      pts_m pts_r1 pts_r2 pts_b pts_d)
      (nhds 0)
      (nhds (sapnnNonhomAsymptoticLoss ω_m ω_r1 ω_r2 ω_b ω_d μ ω_quad φ M_nn g_nn f_nn f_ref f_data
        U_nn dt_U_nn div_F_nn U_ref U_data pts_m pts_r1 pts_r2 pts_b pts_d)) := by
  have h_r1 : Tendsto (fun ε ↦
      sapnnNonhomKineticResidualLoss ε μ v_grid M_nn g_nn dt_g_nn dx_g_nn pts_r1)
      (nhds 0)
      (nhds (∑ n1 : Fin Nr1, ∑ l : Fin Nl,
        (μ * (M_nn l (pts_r1 n1) * Real.exp (-g_nn l (pts_r1 n1)) - 1)) ^ 2)) := by
    rw [sapnnNonhomKineticResidualLoss_def]
    refine tendsto_finset_sum_fun univ fun n1 _ ↦ tendsto_finset_sum_fun univ fun l _ ↦ ?_
    have h_term : Tendsto (fun ε : ℝ ↦
        (ε * (dt_g_nn l (pts_r1 n1) + ⟪v_grid l, dx_g_nn l (pts_r1 n1)⟫_ℝ) -
          μ * (M_nn l (pts_r1 n1) * Real.exp (-g_nn l (pts_r1 n1)) - 1)) ^ 2)
        (nhds 0)
        (nhds ((0 * (dt_g_nn l (pts_r1 n1) + ⟪v_grid l, dx_g_nn l (pts_r1 n1)⟫_ℝ) -
          μ * (M_nn l (pts_r1 n1) * Real.exp (-g_nn l (pts_r1 n1)) - 1)) ^ 2)) :=
      ((tendsto_id.mul tendsto_const_nhds).sub tendsto_const_nhds).pow 2
    simpa [zero_mul, zero_sub, neg_sq] using h_term
  rw [sapnnNonhomTotalLoss_def, sapnnNonhomAsymptoticLoss_def]
  exact (((tendsto_const_nhds.add (tendsto_const_nhds.mul h_r1)).add
    tendsto_const_nhds).add tendsto_const_nhds).add tendsto_const_nhds

/-- Equilibrium reduction of $\mathcal{L}^0(\theta)$: when $\exp(g^{NN}_\theta) = M[U^{NN}_\theta]$
at the kinetic residual points (so $M \exp(-g^{NN}_\theta) - 1 = 0$, corresponding to local
Maxwellian equilibrium $f^{NN}_\theta = M[U^{NN}_\theta]$) and the discrete moments of
$f^{NN}_\theta$ match $U^{NN}_\theta$, the equilibrium relaxation penalty and moment penalty vanish
identically, reducing $\mathcal{L}^0(\theta)$ to the Euler conservation and boundary/data terms
(`fg:AP`). -/
theorem sapnnNonhomAsymptoticLoss_equilibrium_eq {P : Type*} {Nm Nr1 Nr2 Nb Nd Nl : ℕ}
    (ω_m ω_r1 ω_r2 ω_b ω_d μ : ℝ)
    (ω_quad : Fin Nl → ℝ)
    (φ : Fin 3 → Fin Nl → ℝ)
    (M_nn g_nn : Fin Nl → P → ℝ)
    (f_nn f_ref f_data : Fin Nl → P → ℝ)
    (U_nn dt_U_nn div_F_nn U_ref U_data : Fin 3 → P → ℝ)
    (pts_m : Fin Nm → P) (pts_r1 : Fin Nr1 → P)
    (pts_r2 : Fin Nr2 → P) (pts_b : Fin Nb → P) (pts_d : Fin Nd → P)
    (hg_eq : ∀ (n1 : Fin Nr1) (l : Fin Nl), Real.exp (g_nn l (pts_r1 n1)) = M_nn l (pts_r1 n1))
    (hm_eq : ∀ (h : Fin 3) (j : Fin Nm),
      U_nn h (pts_m j) = ∑ l : Fin Nl, ω_quad l * f_nn l (pts_m j) * φ h l) :
    sapnnNonhomAsymptoticLoss ω_m ω_r1 ω_r2 ω_b ω_d μ ω_quad φ M_nn g_nn f_nn f_ref f_data
      U_nn dt_U_nn div_F_nn U_ref U_data pts_m pts_r1 pts_r2 pts_b pts_d =
      ω_r2 * sapnnNonhomMacroResidualLoss dt_U_nn div_F_nn pts_r2 +
        ω_b * sapnnNonhomBoundaryLoss f_nn f_ref U_nn U_ref pts_b +
        ω_d * sapnnNonhomDataLoss f_nn f_data U_nn U_data pts_d := by
  rw [sapnnNonhomAsymptoticLoss_apply, sapnnNonhomMomentLoss_apply]
  have hm0 : ∑ h : Fin 3, ∑ j : Fin Nm,
      (U_nn h (pts_m j) - ∑ l : Fin Nl, ω_quad l * f_nn l (pts_m j) * φ h l) ^ 2 = 0 :=
    sum_eq_zero fun h _ ↦ sum_eq_zero fun j _ ↦ by simp [hm_eq h j]
  have hr0 : ∑ n1 : Fin Nr1, ∑ l : Fin Nl,
      (μ * (M_nn l (pts_r1 n1) * Real.exp (-g_nn l (pts_r1 n1)) - 1)) ^ 2 = 0 :=
    sum_eq_zero fun n1 _ ↦ sum_eq_zero fun l _ ↦ by
      rw [← hg_eq n1 l, ← Real.exp_add, add_neg_cancel, Real.exp_zero, sub_self, mul_zero,
        zero_pow (by positivity)]
  rw [hm0, hr0, mul_zero, mul_zero, add_zero, zero_add]

end NonhomogeneousSAPNN

section NumericalExamples

/-- Composite Gauss-Lobatto reference expectation
$\mathbb{E}_{GL}[f] = \frac{1}{N_1} \sum_{i=1}^{N_1} \sum_{j=1}^{N_2} \omega_j f(z_{ij})$
(`ex_article.tex`, eq. `fGL`, line 1048). -/
@[expose] noncomputable def gaussLobattoExpectation {Z : Type*} {N₁ N₂ : ℕ}
    (ω : Fin N₂ → ℝ) (z : Fin N₁ → Fin N₂ → Z) (f : Z → ℝ) : ℝ :=
  (N₁ : ℝ)⁻¹ * ∑ i : Fin N₁, ∑ j : Fin N₂, ω j * f (z i j)

lemma gaussLobattoExpectation_def {Z : Type*} {N₁ N₂ : ℕ} :
    gaussLobattoExpectation (Z := Z) (N₁ := N₁) (N₂ := N₂) =
      fun ω z f ↦ (N₁ : ℝ)⁻¹ * ∑ i : Fin N₁, ∑ j : Fin N₂, ω j * f (z i j) := rfl

@[simp]
lemma gaussLobattoExpectation_apply {Z : Type*} {N₁ N₂ : ℕ}
    (ω : Fin N₂ → ℝ) (z : Fin N₁ → Fin N₂ → Z) (f : Z → ℝ) :
    gaussLobattoExpectation ω z f =
      (N₁ : ℝ)⁻¹ * ∑ i : Fin N₁, ∑ j : Fin N₂, ω j * f (z i j) := rfl

/-- Constant preservation of `gaussLobattoExpectation` when $N_1 \ge 1$ and
$\sum_j \omega_j = 1$. -/
theorem gaussLobattoExpectation_const {Z : Type*} {N₁ N₂ : ℕ}
    (hN₁ : 1 ≤ N₁) {ω : Fin N₂ → ℝ} (hω : ∑ j : Fin N₂, ω j = 1)
    (z : Fin N₁ → Fin N₂ → Z) (c : ℝ) :
    gaussLobattoExpectation ω z (fun _ ↦ c) = c := by
  have hN₁_ne : (N₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : N₁ ≠ 0)
  rw [gaussLobattoExpectation_apply]
  have h_inner : ∀ i : Fin N₁, ∑ j : Fin N₂, ω j * c = c := by
    intro i
    rw [← sum_mul, hω, one_mul]
  have h_outer : ∑ i : Fin N₁, ∑ j : Fin N₂, ω j * c = ∑ _i : Fin N₁, c :=
    sum_congr rfl fun i _ ↦ h_inner i
  rw [h_outer, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hN₁_ne, one_mul]

/-- Entropic calibration cost $\mathcal{J}(\mu) = \lvert H(f_B) - H(f_{\mathrm{Bolt}}) \rvert$
(`ex_article.tex`, Section 5.1, line 1083) comparing the Boltzmann entropy functional
`boltzmannEntropyFunctional` of the BGK surrogate $f_B$ and reference Boltzmann solution
$f_{\mathrm{Bolt}}$. -/
@[expose]
noncomputable def entropicCalibrationCost {d : ℕ}
    (f_B f_Bolt : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  |boltzmannEntropyFunctional f_B - boltzmannEntropyFunctional f_Bolt|

lemma entropicCalibrationCost_def {d : ℕ} :
    entropicCalibrationCost (d := d) =
      fun f_B f_Bolt ↦ |boltzmannEntropyFunctional f_B - boltzmannEntropyFunctional f_Bolt| := rfl

@[simp]
lemma entropicCalibrationCost_apply {d : ℕ}
    (f_B f_Bolt : EuclideanSpace ℝ (Fin d) → ℝ) :
    entropicCalibrationCost f_B f_Bolt =
      |boltzmannEntropyFunctional f_B - boltzmannEntropyFunctional f_Bolt| := rfl

/-- Nonnegativity of the entropic calibration cost $\mathcal{J}(\mu) \ge 0$. -/
theorem entropicCalibrationCost_nonneg {d : ℕ}
    (f_B f_Bolt : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ entropicCalibrationCost f_B f_Bolt :=
  abs_nonneg _

/-- Zero characterization $\mathcal{J}(\mu) = 0 \iff H(f_B) = H(f_{\mathrm{Bolt}})$. -/
theorem entropicCalibrationCost_eq_zero_iff {d : ℕ}
    (f_B f_Bolt : EuclideanSpace ℝ (Fin d) → ℝ) :
    entropicCalibrationCost f_B f_Bolt = 0 ↔
      boltzmannEntropyFunctional f_B = boltzmannEntropyFunctional f_Bolt := by
  rw [entropicCalibrationCost_apply, abs_eq_zero, sub_eq_zero]

/-- Two-bumps relaxation initial distribution (`ex_article.tex`, Section 5.2.1 `exam1`,
lines 1102–1106):
$f_0(z, v) = \frac{\rho_0}{2\pi}\left(\exp(-\lVert v - s(z) + d_{\mathrm{vec}}\rVert^2 / \sigma)
+ \exp(-\lVert v - s(z) - d_{\mathrm{vec}}\rVert^2 / \sigma)\right)$, where
$s(z) = (z_1 \sin(2\pi z_2), z_1 \cos(2\pi z_2))$. -/
@[expose] noncomputable def twoBumpsInitial (ρ₀ σ d : ℝ)
    (z : ℝ × ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let s : EuclideanSpace ℝ (Fin 2) :=
    !₂[z.1 * Real.sin (2 * Real.pi * z.2), z.1 * Real.cos (2 * Real.pi * z.2)]
  let dvec : EuclideanSpace ℝ (Fin 2) := !₂[d, d]
  (ρ₀ / (2 * Real.pi)) *
    (Real.exp (-‖v - s + dvec‖ ^ 2 / σ) + Real.exp (-‖v - s - dvec‖ ^ 2 / σ))

lemma twoBumpsInitial_def (ρ₀ σ d : ℝ) :
    twoBumpsInitial ρ₀ σ d = fun z v ↦
      let s : EuclideanSpace ℝ (Fin 2) :=
        !₂[z.1 * Real.sin (2 * Real.pi * z.2), z.1 * Real.cos (2 * Real.pi * z.2)]
      let dvec : EuclideanSpace ℝ (Fin 2) := !₂[d, d]
      (ρ₀ / (2 * Real.pi)) *
        (Real.exp (-‖v - s + dvec‖ ^ 2 / σ) + Real.exp (-‖v - s - dvec‖ ^ 2 / σ)) := rfl

@[simp]
lemma twoBumpsInitial_apply (ρ₀ σ d : ℝ)
    (z : ℝ × ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    twoBumpsInitial ρ₀ σ d z v =
      (ρ₀ / (2 * Real.pi)) *
        (Real.exp (-‖v - !₂[z.1 * Real.sin (2 * Real.pi * z.2),
          z.1 * Real.cos (2 * Real.pi * z.2)] + !₂[d, d]‖ ^ 2 / σ) +
         Real.exp (-‖v - !₂[z.1 * Real.sin (2 * Real.pi * z.2),
          z.1 * Real.cos (2 * Real.pi * z.2)] - !₂[d, d]‖ ^ 2 / σ)) := rfl

/-- Strict positivity of `twoBumpsInitial` for $\rho_0 > 0$. -/
theorem twoBumpsInitial_pos {ρ₀ σ d : ℝ} (hρ : 0 < ρ₀)
    (z : ℝ × ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    0 < twoBumpsInitial ρ₀ σ d z v := by
  rw [twoBumpsInitial_apply]
  exact mul_pos (div_pos hρ Real.two_pi_pos)
    (add_pos (Real.exp_pos _) (Real.exp_pos _))

/-- Exact total velocity mass $\int_{\mathbb{R}^2} f_0(z, v) \, dv = \rho_0 \sigma$ of
`twoBumpsInitial` for $\sigma > 0$ (equal to $0.375$ at $\rho_0 = 0.75, \sigma = 0.5$). -/
theorem integral_twoBumpsInitial {ρ₀ σ d : ℝ} (hσ : 0 < σ) (z : ℝ × ℝ) :
    ∫ v : EuclideanSpace ℝ (Fin 2), twoBumpsInitial ρ₀ σ d z v = ρ₀ * σ := by
  let s : EuclideanSpace ℝ (Fin 2) :=
    !₂[z.1 * Real.sin (2 * Real.pi * z.2), z.1 * Real.cos (2 * Real.pi * z.2)]
  let dvec : EuclideanSpace ℝ (Fin 2) := !₂[d, d]
  have hσ2 : 0 < σ / 2 := half_pos hσ
  have h_decomp : twoBumpsInitial ρ₀ σ d z =
      fun v ↦ (ρ₀ * σ / 2) * bgkLocalMaxwellian 1 1 (s - dvec) (σ / 2) v +
        (ρ₀ * σ / 2) * bgkLocalMaxwellian 1 1 (s + dvec) (σ / 2) v := by
    ext v
    rw [twoBumpsInitial_apply]
    simp only [bgkLocalMaxwellian_apply, one_mul, Nat.cast_ofNat]
    have hπ : 0 < 2 * Real.pi * (σ / 2) := by positivity
    have hpow : (2 * Real.pi * (σ / 2)) ^ (-(2 : ℝ) / 2) = (Real.pi * σ)⁻¹ := by
      have hexp : -(2 : ℝ) / 2 = (-1 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg_one]
      congr 1; ring
    rw [hpow]
    have hv1 : v - s + dvec = v - (s - dvec) := by abel
    have hv2 : v - s - dvec = v - (s + dvec) := by abel
    rw [hv1, hv2]
    have hdiv1 : -‖v - (s - dvec)‖ ^ 2 / (2 * (σ / 2)) = -‖v - (s - dvec)‖ ^ 2 / σ := by
      congr 1; ring
    have hdiv2 : -‖v - (s + dvec)‖ ^ 2 / (2 * (σ / 2)) = -‖v - (s + dvec)‖ ^ 2 / σ := by
      congr 1; ring
    rw [hdiv1, hdiv2]
    field_simp [Real.pi_ne_zero, hσ.ne']
  rw [h_decomp, integral_add
      ((integrable_bgkLocalMaxwellian zero_lt_one hσ2 1 (s - dvec)).const_mul _)
      ((integrable_bgkLocalMaxwellian zero_lt_one hσ2 1 (s + dvec)).const_mul _),
    integral_const_mul, integral_const_mul,
    ← kineticDensity_apply (bgkLocalMaxwellian 1 1 (s - dvec) (σ / 2)),
    ← kineticDensity_apply (bgkLocalMaxwellian 1 1 (s + dvec) (σ / 2)),
    integral_bgkLocalMaxwellian zero_lt_one hσ2,
    integral_bgkLocalMaxwellian zero_lt_one hσ2]
  ring

/-- Sod shock-tube uncertain initial distribution (`ex_article.tex`, Section 5.3.1 `exam3`,
lines 1240–1249): $\rho_0(x) = 1$ for $x \le 0.5$ and $0.125$ for $x > 0.5$,
$T_0(z, x) = (1 + s z)$ for $x \le 0.5$ and $(0.8 + s z)$ for $x > 0.5$, and
$f_0(z, x, v) = \frac{\rho_0(x)}{2\pi} \exp(-\lVert v \rVert^2 / (2 T_0(z, x)))$. -/
@[expose] noncomputable def sodInitial (s z x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let ρ₀ : ℝ := if x ≤ 0.5 then 1 else 0.125
  let T₀ : ℝ := if x ≤ 0.5 then 1 + s * z else 0.8 + s * z
  (ρ₀ / (2 * Real.pi)) * Real.exp (-‖v‖ ^ 2 / (2 * T₀))

lemma sodInitial_def :
    sodInitial = fun s z x v ↦
      let ρ₀ : ℝ := if x ≤ 0.5 then 1 else 0.125
      let T₀ : ℝ := if x ≤ 0.5 then 1 + s * z else 0.8 + s * z
      (ρ₀ / (2 * Real.pi)) * Real.exp (-‖v‖ ^ 2 / (2 * T₀)) := rfl

@[simp]
lemma sodInitial_apply (s z x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    sodInitial s z x v =
      ((if x ≤ 0.5 then (1 : ℝ) else 0.125) / (2 * Real.pi)) *
        Real.exp (-‖v‖ ^ 2 / (2 * (if x ≤ 0.5 then 1 + s * z else 0.8 + s * z))) := rfl

/-- Strict positivity of `sodInitial` for $s = 0.25$ and all $z, x \in \mathbb{R}$,
$v \in \mathbb{R}^2$ (`ex_article.tex`, line 1246). -/
theorem sodInitial_pos (z x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    0 < sodInitial 0.25 z x v := by
  rw [sodInitial_apply]
  have hρ : 0 < if x ≤ 0.5 then (1 : ℝ) else 0.125 := by split_ifs <;> norm_num
  exact mul_pos (div_pos hρ Real.two_pi_pos) (Real.exp_pos _)

/-- Exact velocity mass $\int_{\mathbb{R}^2} f_0(z, x, v) \, dv = \rho_0(x) T_0(z, x)$ of
`sodInitial` when $T_0(z, x) > 0$. -/
theorem integral_sodInitial {s z x : ℝ}
    (hT : 0 < if x ≤ 0.5 then 1 + s * z else 0.8 + s * z) :
    ∫ v : EuclideanSpace ℝ (Fin 2), sodInitial s z x v =
      (if x ≤ 0.5 then (1 : ℝ) else 0.125) *
        (if x ≤ 0.5 then 1 + s * z else 0.8 + s * z) := by
  set ρ₀ : ℝ := if x ≤ 0.5 then (1 : ℝ) else 0.125
  set T₀ : ℝ := if x ≤ 0.5 then 1 + s * z else 0.8 + s * z
  have h_eq : sodInitial s z x = fun v ↦ T₀ * bgkLocalMaxwellian 1 ρ₀ 0 T₀ v := by
    ext v
    rw [sodInitial_apply]
    simp only [bgkLocalMaxwellian_apply, one_mul, sub_zero, Nat.cast_ofNat]
    have hpow : (2 * Real.pi * T₀) ^ (-(2 : ℝ) / 2) = (2 * Real.pi * T₀)⁻¹ := by
      have hexp : -(2 : ℝ) / 2 = (-1 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg_one]
    rw [hpow]
    field_simp [Real.pi_ne_zero, hT.ne']
    ring
  rw [h_eq, integral_const_mul,
    ← kineticDensity_apply (bgkLocalMaxwellian 1 ρ₀ 0 T₀),
    integral_bgkLocalMaxwellian zero_lt_one hT, mul_comm]

/-- Lax Riemann-problem uncertain initial distribution (`ex_article.tex`, Section 5.3.2 `exam4`,
lines 1282–1293):
$(\rho_0, u_{0,x}, u_{0,y}, T_0)(z, x) = (0.445 + 0.02 z_1, 0.698, 0, 3.528)$ for $x \le 0.5$ and
$(0.5, 0, 0, 0.571 + 0.02 z_2)$ for $x > 0.5$, with
$f_0(z, x, v) = \frac{\rho_0(z, x)}{2\pi T_0(z, x)}
\exp(-\lVert v - u_0(x) \rVert^2 / (2 T_0(z, x)))$. -/
@[expose] noncomputable def laxInitial (z : ℝ × ℝ) (x : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let ρ₀ : ℝ := if x ≤ 0.5 then 0.445 + 0.02 * z.1 else 0.5
  let u₀ : EuclideanSpace ℝ (Fin 2) := if x ≤ 0.5 then !₂[0.698, 0] else !₂[0, 0]
  let T₀ : ℝ := if x ≤ 0.5 then 3.528 else 0.571 + 0.02 * z.2
  (ρ₀ / (2 * Real.pi * T₀)) * Real.exp (-‖v - u₀‖ ^ 2 / (2 * T₀))

lemma laxInitial_def :
    laxInitial = fun z x v ↦
      let ρ₀ : ℝ := if x ≤ 0.5 then 0.445 + 0.02 * z.1 else 0.5
      let u₀ : EuclideanSpace ℝ (Fin 2) := if x ≤ 0.5 then !₂[0.698, 0] else !₂[0, 0]
      let T₀ : ℝ := if x ≤ 0.5 then 3.528 else 0.571 + 0.02 * z.2
      (ρ₀ / (2 * Real.pi * T₀)) * Real.exp (-‖v - u₀‖ ^ 2 / (2 * T₀)) := rfl

@[simp]
lemma laxInitial_apply (z : ℝ × ℝ) (x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    laxInitial z x v =
      ((if x ≤ 0.5 then 0.445 + 0.02 * z.1 else 0.5) /
        (2 * Real.pi * (if x ≤ 0.5 then 3.528 else 0.571 + 0.02 * z.2))) *
        Real.exp (-‖v - (if x ≤ 0.5 then (!₂[0.698, 0] : EuclideanSpace ℝ (Fin 2))
          else !₂[0, 0])‖ ^ 2 /
          (2 * (if x ≤ 0.5 then 3.528 else 0.571 + 0.02 * z.2))) := rfl

/-- Strict positivity of `laxInitial` for $z_1, z_2 \in [-1, 1]$ (`ex_article.tex`, line 1285). -/
theorem laxInitial_pos {z : ℝ × ℝ}
    (hz1 : z.1 ∈ Set.Icc (-1 : ℝ) 1) (hz2 : z.2 ∈ Set.Icc (-1 : ℝ) 1)
    (x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    0 < laxInitial z x v := by
  rw [laxInitial_apply]
  have hz1_lo : -1 ≤ z.1 := hz1.1
  have hz2_lo : -1 ≤ z.2 := hz2.1
  have hρ : 0 < if x ≤ 0.5 then 0.445 + 0.02 * z.1 else 0.5 := by
    split_ifs <;> linarith
  have hT : 0 < if x ≤ 0.5 then 3.528 else 0.571 + 0.02 * z.2 := by
    split_ifs <;> linarith
  exact mul_pos (div_pos hρ (mul_pos Real.two_pi_pos hT)) (Real.exp_pos _)

/-- Exact velocity mass $\int_{\mathbb{R}^2} f_0(z, x, v) \, dv = \rho_0(z, x)$ of `laxInitial`
for $z_2 \in [-1, 1]$. -/
theorem integral_laxInitial {z : ℝ × ℝ}
    (hz2 : z.2 ∈ Set.Icc (-1 : ℝ) 1) (x : ℝ) :
    ∫ v : EuclideanSpace ℝ (Fin 2), laxInitial z x v =
      if x ≤ 0.5 then 0.445 + 0.02 * z.1 else 0.5 := by
  have hz2_lo : -1 ≤ z.2 := hz2.1
  set ρ₀ : ℝ := if x ≤ 0.5 then 0.445 + 0.02 * z.1 else 0.5
  set u₀ : EuclideanSpace ℝ (Fin 2) := if x ≤ 0.5 then !₂[0.698, 0] else !₂[0, 0]
  set T₀ : ℝ := if x ≤ 0.5 then 3.528 else 0.571 + 0.02 * z.2
  have hT : 0 < T₀ := by dsimp only [T₀]; split_ifs <;> linarith
  have h_eq : laxInitial z x = bgkLocalMaxwellian 1 ρ₀ u₀ T₀ := by
    ext v
    rw [laxInitial_apply]
    simp only [bgkLocalMaxwellian_apply, one_mul, Nat.cast_ofNat]
    have hpow : (2 * Real.pi * T₀) ^ (-(2 : ℝ) / 2) = (2 * Real.pi * T₀)⁻¹ := by
      have hexp : -(2 : ℝ) / 2 = (-1 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg_one]
    rw [hpow, div_eq_mul_inv]
  rw [h_eq, ← kineticDensity_apply (bgkLocalMaxwellian 1 ρ₀ u₀ T₀),
    integral_bgkLocalMaxwellian zero_lt_one hT]

/-- Double rarefaction uncertain initial distribution (`ex_article.tex`, Section 5.3.3 `exam2`,
lines 1320–1331):
$(\rho_0, u_{0,x}, u_{0,y}, T_0)(z, x) = (1, -2 + 0.05 z_1, 0, 0.4)$ for $x \le 0.5$ and
$(1, 2 + 0.05 z_2, 0, 0.4)$ for $x > 0.5$, with
$f_0(z, x, v) = \frac{\rho_0}{2\pi T_0} \exp(-\lVert v - u_0(z, x) \rVert^2 / (2 T_0))$. -/
@[expose] noncomputable def doubleRarefactionInitial (z : ℝ × ℝ) (x : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let u₀ : EuclideanSpace ℝ (Fin 2) :=
    if x ≤ 0.5 then !₂[-2 + 0.05 * z.1, 0] else !₂[2 + 0.05 * z.2, 0]
  (1 / (2 * Real.pi * 0.4)) * Real.exp (-‖v - u₀‖ ^ 2 / (2 * 0.4))

lemma doubleRarefactionInitial_def :
    doubleRarefactionInitial = fun z x v ↦
      let u₀ : EuclideanSpace ℝ (Fin 2) :=
        if x ≤ 0.5 then !₂[-2 + 0.05 * z.1, 0] else !₂[2 + 0.05 * z.2, 0]
      (1 / (2 * Real.pi * 0.4)) * Real.exp (-‖v - u₀‖ ^ 2 / (2 * 0.4)) := rfl

@[simp]
lemma doubleRarefactionInitial_apply (z : ℝ × ℝ) (x : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    doubleRarefactionInitial z x v =
      (1 / (2 * Real.pi * 0.4)) *
        Real.exp (-‖v - (if x ≤ 0.5 then (!₂[-2 + 0.05 * z.1, 0] : EuclideanSpace ℝ (Fin 2))
          else !₂[2 + 0.05 * z.2, 0])‖ ^ 2 / (2 * 0.4)) := rfl

/-- Strict positivity of `doubleRarefactionInitial` for all $z \in \mathbb{R}^2$ and
$x \in \mathbb{R}$ (`ex_article.tex`, lines 1320–1331). -/
theorem doubleRarefactionInitial_pos (z : ℝ × ℝ) (x : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    0 < doubleRarefactionInitial z x v := by
  rw [doubleRarefactionInitial_apply]
  exact mul_pos (div_pos zero_lt_one (by positivity)) (Real.exp_pos _)

/-- Exact unit velocity mass $\int_{\mathbb{R}^2} f_0(z, x, v) \, dv = 1$ of
`doubleRarefactionInitial`. -/
theorem integral_doubleRarefactionInitial (z : ℝ × ℝ) (x : ℝ) :
    ∫ v : EuclideanSpace ℝ (Fin 2), doubleRarefactionInitial z x v = 1 := by
  set u₀ : EuclideanSpace ℝ (Fin 2) :=
    if x ≤ 0.5 then !₂[-2 + 0.05 * z.1, 0] else !₂[2 + 0.05 * z.2, 0]
  have h_eq : doubleRarefactionInitial z x = bgkLocalMaxwellian 1 1 u₀ 0.4 := by
    ext v
    rw [doubleRarefactionInitial_apply]
    simp only [bgkLocalMaxwellian_apply, one_mul, Nat.cast_ofNat]
    have hpow : (2 * Real.pi * 0.4) ^ (-(2 : ℝ) / 2) = (2 * Real.pi * 0.4)⁻¹ := by
      have hexp : -(2 : ℝ) / 2 = (-1 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg_one]
    rw [hpow, one_div]
  rw [h_eq, ← kineticDensity_apply (bgkLocalMaxwellian 1 1 u₀ 0.4),
    integral_bgkLocalMaxwellian zero_lt_one (by norm_num)]

end NumericalExamples

end Papers.arxiv_2506_10636
