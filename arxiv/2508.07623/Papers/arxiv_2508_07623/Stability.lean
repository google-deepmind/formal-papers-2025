module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhun Gou, Nan-Jing Huang, Jian-Hao Kang,
   Jen-Chih Yao, "Nash Equilibria of Noncooperative/Mixed Differential Games with Density
   Constraints in Infinite Dimensions", arXiv:2508.07623 (v2), https://arxiv.org/abs/2508.07623.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07623.Perturbation

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Stability of Noncooperative Equilibria and Perturbed Variational Inequalities

This module develops the perturbed coercive affine variational inequality engine on `U_ε^n`,
eventual unique solvability of perturbed noncooperative variational inequalities, and norm
convergence of perturbed equilibria, equilibrium value functions, and overall weighted aggregate
payoffs (OWAP), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_07623.eventually_existsUnique_perturbedAffineVI`,
  `Papers.arxiv_2508_07623.tendsto_perturbedAffineVI`:
  general coercive affine variational inequality perturbation engine on `perturbedMarketSet`.
- `Papers.arxiv_2508_07623.IsNNEStable`, `Papers.arxiv_2508_07623.IsPayoffStable`,
  `Papers.arxiv_2508_07623.IsOWAPStable`,
  `Papers.arxiv_2508_07623.eventually_existsUnique_isPerturbedNNEVI`,
  `Papers.arxiv_2508_07623.tendsto_perturbedNNEVI`,
  `Papers.arxiv_2508_07623.tendsto_perturbedPayoffVector`,
  `Papers.arxiv_2508_07623.tendsto_perturbedOWAP`,
  `Papers.arxiv_2508_07623.isNNEStable_and_isOWAPStable_of_isCoerciveOperator`,
  `Papers.arxiv_2508_07623.isPayoffStable_of_isCoerciveOperator`:
  stability predicates and unconditional stability of noncooperative variational equilibria,
  payoff vectors, and weighted aggregate payoffs under positive definiteness of `P`.

## Source correspondence

Anchored to `Gou-2025_Cournot_game.tex` (`arXiv:2508.07623v2`):

- Definition 3.2 (Eq. (30)), Theorem 3.8, and Remark 3.4:
  `IsNNEStable`, `IsPayoffStable`, `IsOWAPStable`, `eventually_existsUnique_perturbedAffineVI`,
  `tendsto_perturbedAffineVI`, `eventually_existsUnique_isPerturbedNNEVI`,
  `tendsto_perturbedNNEVI`, `tendsto_perturbedPayoffVector`, `tendsto_perturbedOWAP`,
  `isNNEStable_of_isCoerciveOperator`, `isPayoffStable_of_isCoerciveOperator`,
  `isOWAPStable_of_isCoerciveOperator`, `isNNEStable_and_isOWAPStable_of_isCoerciveOperator`.

## Formalization notes

- In the proof of Theorem 3.8 (line 709), the affine rescaling
  `Z ↦ (Z - \varepsilon_{2k}) / (1 + \varepsilon_{1k})` integrates to
  `(1 + \varepsilon_{1k} - (b - a) \varepsilon_{2k}^{(i)}) / (1 + \varepsilon_{1k})` rather than
  `1` when `\varepsilon_{2k}^{(i)} ≠ 0`. Replacing the denominator in coordinate `i` by
  `1 + \varepsilon_{1k} - (b - a) \varepsilon_{2k}^{(i)}` (which converges to `1 > 0` as `k → ∞`)
  restores an exact affine bijection between `U^n` and `U_ε^n`, so Theorem 3.8 holds as stated.
-/

public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2508_07623

/-! ### Perturbed Coercive Affine Variational Inequality Stability Engine -/

private lemma norm_marketCoord_le {a b : ℝ} {n : ℕ} (v : MarketL2 a b n) (i : Fin n) :
    ‖v i‖ ≤ ‖v‖ := by
  have hsq : ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖v k‖) (Finset.mem_univ i)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg v)).2

private lemma norm_marketL2_le_sum_norm {a b : ℝ} {n : ℕ} (v : MarketL2 a b n) :
    ‖v‖ ≤ ∑ i : Fin n, ‖v i‖ := by
  have hnonneg : 0 ≤ ∑ i : Fin n, ‖v i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (v i)
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin n, ‖v i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (v i)
  exact (abs_le_of_sq_le_sq' hsq hnonneg).2

private lemma norm_constL2_eq_abs_mul_sqrt {a b : ℝ} (hab : a < b) (c : ℝ) :
    ‖constL2 a b c‖ = |c| * Real.sqrt (b - a) := by
  have hsq : ‖constL2 a b c‖ ^ 2 = (|c| * Real.sqrt (b - a)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_constL2_left]
    change c * ∫ x, constL2 a b c x ∂spatialMeasure a b = (|c| * Real.sqrt (b - a)) ^ 2
    rw [integral_congr_ae (coeFn_constL2 a b c), MeasureTheory.integral_const,
      spatialMeasure_real_univ hab.le, smul_eq_mul, mul_pow, sq_abs,
      Real.sq_sqrt (sub_nonneg.mpr hab.le)]
    ring
  nlinarith [norm_nonneg (constL2 a b c),
    mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg (b - a))]

private noncomputable def marketCoordConst {a b : ℝ} (n : ℕ) (c : Fin n → ℝ) :
    MarketL2 a b n :=
  WithLp.toLp 2 fun i ↦ constL2 a b (c i)

private lemma marketCoordConst_apply {a b : ℝ} (n : ℕ) (c : Fin n → ℝ) (i : Fin n) :
    marketCoordConst n c i = constL2 a b (c i) :=
  rfl

private noncomputable def scaleMarket {a b : ℝ} (n : ℕ) (r : Fin n → ℝ)
    (v : MarketL2 a b n) : MarketL2 a b n :=
  WithLp.toLp 2 fun i ↦ r i • v i

private lemma scaleMarket_apply {a b : ℝ} (n : ℕ) (r : Fin n → ℝ)
    (v : MarketL2 a b n) (i : Fin n) :
    scaleMarket n r v i = r i • v i :=
  rfl

private lemma inner_scaleMarket_left {a b : ℝ} (n : ℕ) (r : Fin n → ℝ)
    (u w : MarketL2 a b n) :
    ⟪scaleMarket n r u, w⟫ = ∑ i : Fin n, r i * ⟪u i, w i⟫ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scaleMarket_apply, real_inner_smul_left]

private lemma scaleMarket_sub {a b : ℝ} (n : ℕ) (r : Fin n → ℝ)
    (u v : MarketL2 a b n) :
    scaleMarket n r u - scaleMarket n r v = scaleMarket n r (u - v) := by
  refine PiLp.ext fun i ↦ ?_
  simp [scaleMarket_apply, smul_sub]

private noncomputable def diagScaleCLM {a b : ℝ} (n : ℕ) (r : Fin n → ℝ) :
    MarketL2 a b n →L[ℝ] MarketL2 a b n :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ SpatialL2 a b)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i ↦
      (r i • ContinuousLinearMap.id ℝ (SpatialL2 a b)).comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ SpatialL2 a b) i))

private lemma diagScaleCLM_apply_coord {a b : ℝ} (n : ℕ) (r : Fin n → ℝ)
    (v : MarketL2 a b n) (i : Fin n) :
    diagScaleCLM n r v i = r i • v i := by
  simp [diagScaleCLM]

private lemma diagScaleCLM_apply {a b : ℝ} (n : ℕ) (r : Fin n → ℝ)
    (v : MarketL2 a b n) :
    diagScaleCLM n r v = scaleMarket n r v := by
  refine PiLp.ext fun i ↦ ?_
  rw [diagScaleCLM_apply_coord, scaleMarket_apply]

private lemma norm_diagScaleCLM_sub_id_le {a b : ℝ} (n : ℕ) (r : Fin n → ℝ) :
    ‖diagScaleCLM n r - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ ≤
      ∑ i : Fin n, |r i - 1| := by
  refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) fun v ↦ ?_
  rw [sub_apply]
  calc ‖diagScaleCLM n r v - ContinuousLinearMap.id ℝ (MarketL2 a b n) v‖
      ≤ ∑ i : Fin n,
          ‖(diagScaleCLM n r v - ContinuousLinearMap.id ℝ (MarketL2 a b n) v) i‖ :=
        norm_marketL2_le_sum_norm _
    _ ≤ ∑ i : Fin n, |r i - 1| * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [PiLp.sub_apply, diagScaleCLM_apply_coord, ContinuousLinearMap.id_apply]
        have hrew : r i • v i - v i = (r i - 1) • v i := by rw [sub_smul, one_smul]
        rw [hrew, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_marketCoord_le v i) (abs_nonneg _)
    _ = (∑ i : Fin n, |r i - 1|) * ‖v‖ := (Finset.sum_mul _ _ _).symm

private lemma affineTransform_mem_admissibleMarketSet {a b : ℝ} (hab : a < b) {n : ℕ}
    {ε₁ : ℝ} {ε₂ : EuclideanSpace ℝ (Fin n)}
    (hscale : ∀ i : Fin n, 0 < 1 + ε₁ - (b - a) * ε₂ i)
    {z : MarketL2 a b n} (hz : z ∈ perturbedMarketSet a b ε₁ ε₂) :
    scaleMarket n (fun i ↦ (1 + ε₁ - (b - a) * ε₂ i)⁻¹)
        (z - marketCoordConst n (fun i ↦ ε₂ i)) ∈ admissibleMarketSet a b n := by
  rw [mem_admissibleMarketSet_iff]
  intro i
  rw [mem_perturbedMarketSet_iff] at hz
  obtain ⟨hint, hae⟩ := hz i
  rw [mem_admissibleDensitySet_iff]
  have hsi : 0 < 1 + ε₁ - (b - a) * ε₂ i := hscale i
  refine ⟨?_, ?_⟩
  · rw [inner_marketBasisConst] at hint
    have hconst_int : ⟪constL2 a b (ε₂ i), constL2 a b 1⟫ = (b - a) * ε₂ i := by
      rw [inner_constL2_one_right, integral_congr_ae (coeFn_constL2 a b (ε₂ i)),
        MeasureTheory.integral_const, spatialMeasure_real_univ hab.le, smul_eq_mul]
    rw [scaleMarket_apply, real_inner_smul_left, PiLp.sub_apply,
      marketCoordConst_apply, inner_sub_left, hint, hconst_int]
    field_simp [hsi.ne']
  · have hsub_ae : ∀ᵐ x ∂spatialMeasure a b,
        0 ≤ ((z - marketCoordConst n (fun i ↦ ε₂ i) : MarketL2 a b n) i) x := by
      filter_upwards [hae, Lp.coeFn_sub (z i) (constL2 a b (ε₂ i)),
        coeFn_constL2 a b (ε₂ i)] with x hx_le hx_sub hx_c
      have hsub_x : ((z - marketCoordConst n (fun i ↦ ε₂ i) : MarketL2 a b n) i) x =
          z i x - constL2 a b (ε₂ i) x := by
        simpa [PiLp.sub_apply, marketCoordConst_apply] using hx_sub
      rw [hsub_x, hx_c]
      linarith
    filter_upwards [hsub_ae, Lp.coeFn_smul ((1 + ε₁ - (b - a) * ε₂ i)⁻¹)
      ((z - marketCoordConst n (fun i ↦ ε₂ i) : MarketL2 a b n) i)] with x hx0 hsmul
    have hsmul_x : (scaleMarket n (fun i ↦ (1 + ε₁ - (b - a) * ε₂ i)⁻¹)
        (z - marketCoordConst n (fun i ↦ ε₂ i)) i) x =
        (1 + ε₁ - (b - a) * ε₂ i)⁻¹ *
          ((z - marketCoordConst n (fun i ↦ ε₂ i) : MarketL2 a b n) i) x := by
      simpa [scaleMarket_apply, smul_eq_mul] using hsmul
    rw [hsmul_x]
    exact mul_nonneg (inv_nonneg.mpr hsi.le) hx0

private lemma affineTransform_inv_mem_perturbedMarketSet {a b : ℝ} (hab : a < b) {n : ℕ}
    {ε₁ : ℝ} {ε₂ : EuclideanSpace ℝ (Fin n)}
    (hscale : ∀ i : Fin n, 0 < 1 + ε₁ - (b - a) * ε₂ i)
    {w : MarketL2 a b n} (hw : w ∈ admissibleMarketSet a b n) :
    scaleMarket n (fun i ↦ 1 + ε₁ - (b - a) * ε₂ i) w +
        marketCoordConst n (fun i ↦ ε₂ i) ∈ perturbedMarketSet a b ε₁ ε₂ := by
  rw [mem_perturbedMarketSet_iff]
  intro i
  rw [mem_admissibleMarketSet_iff] at hw
  obtain ⟨hint, hae⟩ := mem_admissibleDensitySet_iff.mp (hw i)
  have hsi : 0 < 1 + ε₁ - (b - a) * ε₂ i := hscale i
  refine ⟨?_, ?_⟩
  · have hconst_int : ⟪constL2 a b (ε₂ i), constL2 a b 1⟫ = (b - a) * ε₂ i := by
      rw [inner_constL2_one_right, integral_congr_ae (coeFn_constL2 a b (ε₂ i)),
        MeasureTheory.integral_const, spatialMeasure_real_univ hab.le, smul_eq_mul]
    rw [inner_marketBasisConst, PiLp.add_apply, scaleMarket_apply, marketCoordConst_apply,
      inner_add_left, real_inner_smul_left, hint, hconst_int]
    ring
  · filter_upwards [hae, Lp.coeFn_add (scaleMarket n (fun i ↦ 1 + ε₁ - (b - a) * ε₂ i) w i)
      (constL2 a b (ε₂ i)), Lp.coeFn_smul (1 + ε₁ - (b - a) * ε₂ i) (w i),
      coeFn_constL2 a b (ε₂ i)] with x hx0 hadd hsmul hconst
    have hx_eq : ((scaleMarket n (fun i ↦ 1 + ε₁ - (b - a) * ε₂ i) w +
        marketCoordConst n (fun i ↦ ε₂ i) : MarketL2 a b n) i) x =
        (1 + ε₁ - (b - a) * ε₂ i) * w i x + ε₂ i := by
      have h1 : ((scaleMarket n (fun i ↦ 1 + ε₁ - (b - a) * ε₂ i) w +
          marketCoordConst n (fun i ↦ ε₂ i) : MarketL2 a b n) i) x =
          scaleMarket n (fun i ↦ 1 + ε₁ - (b - a) * ε₂ i) w i x + constL2 a b (ε₂ i) x := hadd
      have h2 : scaleMarket n (fun i ↦ 1 + ε₁ - (b - a) * ε₂ i) w i x =
          (1 + ε₁ - (b - a) * ε₂ i) * w i x := by
        simpa [scaleMarket_apply, smul_eq_mul] using hsmul
      rw [h1, h2, hconst]
    rw [hx_eq]
    nlinarith [hx0, hsi]

private lemma scaleMarket_cancel_inv {a b : ℝ} {n : ℕ} {r : Fin n → ℝ}
    (hr : ∀ i : Fin n, r i ≠ 0) (v : MarketL2 a b n) :
    scaleMarket n r (scaleMarket n (fun i ↦ (r i)⁻¹) v) = v := by
  refine PiLp.ext fun i ↦ ?_
  simp only [scaleMarket_apply, smul_smul, mul_inv_cancel₀ (hr i), one_smul]

private lemma scaleMarket_inv_cancel {a b : ℝ} {n : ℕ} {r : Fin n → ℝ}
    (hr : ∀ i : Fin n, r i ≠ 0) (v : MarketL2 a b n) :
    scaleMarket n (fun i ↦ (r i)⁻¹) (scaleMarket n r v) = v := by
  refine PiLp.ext fun i ↦ ?_
  simp only [scaleMarket_apply, smul_smul, inv_mul_cancel₀ (hr i), one_smul]

private lemma affineTransform_vi_iff {a b : ℝ} (hab : a < b) {n : ℕ}
    {ε₁ : ℝ} {ε₂ : EuclideanSpace ℝ (Fin n)}
    (hscale : ∀ i : Fin n, 0 < 1 + ε₁ - (b - a) * ε₂ i)
    (P_k : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q_k : MarketL2 a b n)
    (v : MarketL2 a b n) :
    GameTheory.IsVariationalInequalitySol (perturbedMarketSet a b ε₁ ε₂)
        (fun z ↦ P_k z + Q_k) v ↔
      GameTheory.IsVariationalInequalitySol (admissibleMarketSet a b n)
        (fun w ↦ diagScaleCLM n (fun i ↦ 1 + ε₁ - (b - a) * ε₂ i)
          (P_k (diagScaleCLM n (fun i ↦ 1 + ε₁ - (b - a) * ε₂ i) w)) +
          diagScaleCLM n (fun i ↦ 1 + ε₁ - (b - a) * ε₂ i)
            (P_k (marketCoordConst n (fun i ↦ ε₂ i)) + Q_k))
        (scaleMarket n (fun i ↦ (1 + ε₁ - (b - a) * ε₂ i)⁻¹)
          (v - marketCoordConst n (fun i ↦ ε₂ i))) := by
  let s : Fin n → ℝ := fun i ↦ 1 + ε₁ - (b - a) * ε₂ i
  have hs_ne : ∀ i : Fin n, s i ≠ 0 := fun i ↦ (hscale i).ne'
  let c₀ : MarketL2 a b n := marketCoordConst n (fun i ↦ ε₂ i)
  let vbar : MarketL2 a b n := scaleMarket n (fun i ↦ (s i)⁻¹) (v - c₀)
  have hv_eq : v = scaleMarket n s vbar + c₀ := by
    dsimp only [vbar]
    rw [scaleMarket_cancel_inv hs_ne (v - c₀), sub_add_cancel]
  rw [GameTheory.isVariationalInequalitySol_iff, GameTheory.isVariationalInequalitySol_iff]
  constructor
  · intro ⟨hv_mem, hv_vi⟩
    refine ⟨affineTransform_mem_admissibleMarketSet hab hscale hv_mem, fun W hW ↦ ?_⟩
    let Z : MarketL2 a b n := scaleMarket n s W + c₀
    have hZ_mem : Z ∈ perturbedMarketSet a b ε₁ ε₂ :=
      affineTransform_inv_mem_perturbedMarketSet hab hscale hW
    have hZ_vi := hv_vi Z hZ_mem
    have hdiff_Z : Z - v = scaleMarket n s (W - vbar) := by
      dsimp only [Z]
      rw [hv_eq, add_sub_add_right_eq_sub, scaleMarket_sub]
    have hv_arg : diagScaleCLM n s vbar + c₀ = v := by
      rw [diagScaleCLM_apply]
      exact hv_eq.symm
    have hinner : ⟪diagScaleCLM n s (P_k (diagScaleCLM n s vbar)) +
        diagScaleCLM n s (P_k c₀ + Q_k), W - vbar⟫ =
        ⟪P_k v + Q_k, Z - v⟫ := by
      have harg_eq : P_k (diagScaleCLM n s vbar) + (P_k c₀ + Q_k) = P_k v + Q_k := by
        rw [← add_assoc, ← map_add, hv_arg]
      rw [hdiff_Z, ← map_add, harg_eq, diagScaleCLM_apply, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [scaleMarket_apply, scaleMarket_apply, real_inner_smul_left, real_inner_smul_right]
    linarith
  · intro ⟨hvbar_mem, hvbar_vi⟩
    refine ⟨?_, fun Z hZ ↦ ?_⟩
    · rw [hv_eq]
      exact affineTransform_inv_mem_perturbedMarketSet hab hscale hvbar_mem
    · let W : MarketL2 a b n := scaleMarket n (fun i ↦ (s i)⁻¹) (Z - c₀)
      have hW_mem : W ∈ admissibleMarketSet a b n :=
        affineTransform_mem_admissibleMarketSet hab hscale hZ
      have hW_vi := hvbar_vi W hW_mem
      have hZ_eq : Z = scaleMarket n s W + c₀ := by
        dsimp only [W]
        rw [scaleMarket_cancel_inv hs_ne (Z - c₀), sub_add_cancel]
      have hdiff_Z : Z - v = scaleMarket n s (W - vbar) := by
        rw [hZ_eq, hv_eq, add_sub_add_right_eq_sub, scaleMarket_sub]
      have hv_arg : diagScaleCLM n s vbar + c₀ = v := by
        rw [diagScaleCLM_apply]
        exact hv_eq.symm
      have hinner : ⟪diagScaleCLM n s (P_k (diagScaleCLM n s vbar)) +
          diagScaleCLM n s (P_k c₀ + Q_k), W - vbar⟫ =
          ⟪P_k v + Q_k, Z - v⟫ := by
        have harg_eq : P_k (diagScaleCLM n s vbar) + (P_k c₀ + Q_k) = P_k v + Q_k := by
          rw [← add_assoc, ← map_add, hv_arg]
        rw [hdiff_Z, ← map_add, harg_eq, diagScaleCLM_apply, PiLp.inner_apply, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [scaleMarket_apply, scaleMarket_apply, real_inner_smul_left, real_inner_smul_right]
      linarith

/-- Eventual unique existence of solutions to the perturbed coercive affine variational inequality
on `perturbedMarketSet a b (ε₁ k) (ε₂ k)` when `a < b`, `P` is `ε_P`-coercive (`0 < ε_P`),
`‖P - P_seq k‖ → 0`, `ε₁ k → 0`, and `ε₂ k i → 0`. -/
theorem eventually_existsUnique_perturbedAffineVI {a b : ℝ} (hab : a < b) {n : ℕ}
    {ε_P : ℝ} (hεP : 0 < ε_P) {P : MarketL2 a b n →L[ℝ] MarketL2 a b n}
    (hP : IsCoerciveOperator ε_P P)
    {P_seq : ℕ → MarketL2 a b n →L[ℝ] MarketL2 a b n}
    (Q_seq : ℕ → MarketL2 a b n)
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)}
    (hP_lim : Tendsto (fun k ↦ ‖P - P_seq k‖) atTop (𝓝 0))
    (hε₁_lim : Tendsto ε₁ atTop (𝓝 0))
    (hε₂_lim : ∀ i : Fin n, Tendsto (fun k ↦ ε₂ k i) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∃! v : MarketL2 a b n,
      GameTheory.IsVariationalInequalitySol (perturbedMarketSet a b (ε₁ k) (ε₂ k))
        (fun z ↦ P_seq k z + Q_seq k) v := by
  have hcoer := eventually_isCoerciveOperator_of_tendsto hεP hP hP_lim
  have hscale_lim : ∀ i : Fin n,
      Tendsto (fun k ↦ 1 + ε₁ k - (b - a) * ε₂ k i) atTop (𝓝 1) := by
    intro i
    simpa using (tendsto_const_nhds.add hε₁_lim).sub ((hε₂_lim i).const_mul (b - a))
  have hscale_pos : ∀ᶠ k in atTop, ∀ i : Fin n, 0 < 1 + ε₁ k - (b - a) * ε₂ k i := by
    have h_i : ∀ i : Fin n, ∀ᶠ k in atTop, 0 < 1 + ε₁ k - (b - a) * ε₂ k i := fun i ↦
      (hscale_lim i).eventually (lt_mem_nhds one_pos)
    exact eventually_all.mpr h_i
  filter_upwards [hcoer, hscale_pos] with k hk_coer hk_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, ⟨fun i ↦ Fin.elim0 i, fun z _ ↦ ?_⟩, fun y _ ↦ Subsingleton.elim y 0⟩
    have hz : z = 0 := Subsingleton.elim z 0
    simp [hz]
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let s : Fin n → ℝ := fun i ↦ 1 + ε₁ k - (b - a) * ε₂ k i
    have hs_pos : ∀ i : Fin n, 0 < s i := hk_pos
    let D : MarketL2 a b n →L[ℝ] MarketL2 a b n := diagScaleCLM n s
    let Ptilde : MarketL2 a b n →L[ℝ] MarketL2 a b n := D.comp ((P_seq k).comp D)
    let Qtilde : MarketL2 a b n := D (P_seq k (marketCoordConst n (fun i ↦ ε₂ k i)) + Q_seq k)
    let smin : ℝ := Finset.univ.inf' Finset.univ_nonempty s
    have hsmin_pos : 0 < smin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hs_pos i
    have hD_norm : ∀ w : MarketL2 a b n, smin * ‖w‖ ≤ ‖D w‖ := by
      intro w
      have hsq : (smin * ‖w‖) ^ 2 ≤ ‖D w‖ ^ 2 := by
        rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [diagScaleCLM_apply_coord, norm_smul, Real.norm_of_nonneg (hs_pos i).le, mul_pow]
        have hs_le : smin ^ 2 ≤ s i ^ 2 :=
          pow_le_pow_left₀ hsmin_pos.le (Finset.inf'_le s (Finset.mem_univ i)) 2
        exact mul_le_mul_of_nonneg_right hs_le (sq_nonneg _)
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg (D w))).2
    have hD_adj : ∀ w₁ w₂ : MarketL2 a b n, ⟪D w₁, w₂⟫ = ⟪w₁, D w₂⟫ := by
      intro w₁ w₂
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [diagScaleCLM_apply_coord, diagScaleCLM_apply_coord, real_inner_smul_left,
        real_inner_smul_right]
    let ε_tilde : ℝ := (ε_P / 4) * smin ^ 2
    have hε_tilde_pos : 0 < ε_tilde := mul_pos (by positivity) (sq_pos_of_pos hsmin_pos)
    have hPtilde_coer : IsCoerciveOperator ε_tilde Ptilde := by
      rw [isCoerciveOperator_iff]
      intro w
      have h1 : (ε_P / 4) * ‖D w‖ ^ 2 ≤ ⟪(P_seq k) (D w), D w⟫ :=
        isCoerciveOperator_iff.mp hk_coer (D w)
      have h2 : smin ^ 2 * ‖w‖ ^ 2 ≤ ‖D w‖ ^ 2 := by
        have hdw := hD_norm w
        have hmul :=
          mul_le_mul hdw hdw (mul_nonneg hsmin_pos.le (norm_nonneg w)) (norm_nonneg (D w))
        linarith
      have h3 : ⟪Ptilde w, w⟫ = ⟪(P_seq k) (D w), D w⟫ := by
        change ⟪D ((P_seq k) (D w)), w⟫ = ⟪(P_seq k) (D w), D w⟫
        exact hD_adj _ w
      calc ε_tilde * ‖w‖ ^ 2
          = (ε_P / 4) * (smin ^ 2 * ‖w‖ ^ 2) := by
              dsimp only [ε_tilde]
              ring
        _ ≤ (ε_P / 4) * ‖D w‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ ⟪(P_seq k) (D w), D w⟫ := h1
        _ = ⟪Ptilde w, w⟫ := h3.symm
    obtain ⟨w, hw_vi, hw_uniq⟩ := existsUnique_isVariationalInequalitySol_affine hab n
      hε_tilde_pos hPtilde_coer Qtilde
    let c₀ : MarketL2 a b n := marketCoordConst n (fun i ↦ ε₂ k i)
    let v : MarketL2 a b n := scaleMarket n s w + c₀
    have hv_trans : scaleMarket n (fun i ↦ (s i)⁻¹) (v - c₀) = w := by
      dsimp only [v]
      rw [add_sub_cancel_right]
      exact scaleMarket_inv_cancel (fun i ↦ (hs_pos i).ne') w
    refine ⟨v, (affineTransform_vi_iff hab hs_pos (P_seq k) (Q_seq k) v).mpr ?_, fun y hy ↦ ?_⟩
    · dsimp only [Ptilde, Qtilde, s] at hw_vi ⊢
      rwa [hv_trans]
    · have hy_w : scaleMarket n (fun i ↦ (s i)⁻¹) (y - c₀) = w :=
        hw_uniq _ ((affineTransform_vi_iff hab hs_pos (P_seq k) (Q_seq k) y).mp hy)
      calc y = scaleMarket n s (scaleMarket n (fun i ↦ (s i)⁻¹) (y - c₀)) + c₀ := by
              rw [scaleMarket_cancel_inv (fun i ↦ (hs_pos i).ne') (y - c₀), sub_add_cancel]
        _ = v := by rw [hy_w]

/-- General stability theorem for coercive affine variational inequalities on
`perturbedMarketSet`: if `P` is `ε_P`-coercive (`0 < ε_P`), `‖P - P_seq k‖ → 0`,
`‖Q - Q_seq k‖ → 0`, `ε₁ k → 0`, `ε₂ k i → 0`, and `u` solves the unperturbed affine VI
while `v_seq k` eventually solves the perturbed affine VI, then `‖u - v_seq k‖ → 0`. -/
theorem tendsto_perturbedAffineVI {a b : ℝ} (hab : a < b) {n : ℕ}
    {ε_P : ℝ} (hεP : 0 < ε_P) {P : MarketL2 a b n →L[ℝ] MarketL2 a b n}
    (hP : IsCoerciveOperator ε_P P) (Q : MarketL2 a b n)
    {P_seq : ℕ → MarketL2 a b n →L[ℝ] MarketL2 a b n}
    (Q_seq : ℕ → MarketL2 a b n)
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)}
    (hP_lim : Tendsto (fun k ↦ ‖P - P_seq k‖) atTop (𝓝 0))
    (hQ_lim : Tendsto (fun k ↦ ‖Q - Q_seq k‖) atTop (𝓝 0))
    (hε₁_lim : Tendsto ε₁ atTop (𝓝 0))
    (hε₂_lim : ∀ i : Fin n, Tendsto (fun k ↦ ε₂ k i) atTop (𝓝 0))
    {u : MarketL2 a b n}
    (hu : GameTheory.IsVariationalInequalitySol (admissibleMarketSet a b n) (fun z ↦ P z + Q) u)
    {v_seq : ℕ → MarketL2 a b n}
    (hv : ∀ᶠ k in atTop,
      GameTheory.IsVariationalInequalitySol (perturbedMarketSet a b (ε₁ k) (ε₂ k))
        (fun z ↦ P_seq k z + Q_seq k) (v_seq k)) :
    Tendsto (fun k ↦ ‖u - v_seq k‖) atTop (𝓝 0) := by
  have hcoer := eventually_isCoerciveOperator_of_tendsto hεP hP hP_lim
  have hscale_lim : ∀ i : Fin n,
      Tendsto (fun k ↦ 1 + ε₁ k - (b - a) * ε₂ k i) atTop (𝓝 1) := by
    intro i
    simpa using (tendsto_const_nhds.add hε₁_lim).sub ((hε₂_lim i).const_mul (b - a))
  have hscale_pos : ∀ᶠ k in atTop, ∀ i : Fin n, 0 < 1 + ε₁ k - (b - a) * ε₂ k i :=
    eventually_all.mpr fun i ↦ (hscale_lim i).eventually (lt_mem_nhds one_pos)
  let s : ℕ → Fin n → ℝ := fun k i ↦ 1 + ε₁ k - (b - a) * ε₂ k i
  let D : ℕ → MarketL2 a b n →L[ℝ] MarketL2 a b n := fun k ↦ diagScaleCLM n (s k)
  let c₀ : ℕ → MarketL2 a b n := fun k ↦ marketCoordConst n (fun i ↦ ε₂ k i)
  let Ptilde : ℕ → MarketL2 a b n →L[ℝ] MarketL2 a b n := fun k ↦ (D k).comp ((P_seq k).comp (D k))
  let Qtilde : ℕ → MarketL2 a b n := fun k ↦ (D k) (P_seq k (c₀ k) + Q_seq k)
  let vbar : ℕ → MarketL2 a b n := fun k ↦
    scaleMarket n (fun i ↦ (s k i)⁻¹) (v_seq k - c₀ k)
  have hD_lim : Tendsto (fun k ↦ ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖)
      atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun k ↦ ∑ i : Fin n, |s k i - 1|) atTop (𝓝 0) := by
      refine tendsto_fin_sum_zero (fun i k ↦ |s k i - 1|) fun i ↦ ?_
      have hsub : Tendsto (fun k ↦ s k i - 1) atTop (𝓝 0) := by
        simpa using (hscale_lim i).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using hsub.abs
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_diagScaleCLM_sub_id_le n (s k))
      hsum_lim
  have hev_P_bd : ∀ᶠ k in atTop, ‖P_seq k‖ ≤ ‖P‖ + 1 :=
    eventually_norm_le_of_tendsto_sub P P_seq hP_lim
  have hev_Q_bd : ∀ᶠ k in atTop, ‖Q_seq k‖ ≤ ‖Q‖ + 1 :=
    eventually_norm_le_of_tendsto_sub Q Q_seq hQ_lim
  have hev_D_bd : ∀ᶠ k in atTop, ‖D k‖ ≤ ‖ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ + 1 :=
    eventually_norm_le_of_tendsto_sub _ D (by
      have heq : (fun k ↦ ‖ContinuousLinearMap.id ℝ (MarketL2 a b n) - D k‖) =
          fun k ↦ ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ := by
        ext k
        rw [norm_sub_rev]
      rwa [heq])
  have hc0_lim : Tendsto (fun k ↦ ‖c₀ k‖) atTop (𝓝 0) := by
    have hbound : ∀ k : ℕ, ‖c₀ k‖ ≤ ∑ i : Fin n, |ε₂ k i| * Real.sqrt (b - a) := by
      intro k
      calc ‖c₀ k‖ ≤ ∑ i : Fin n, ‖c₀ k i‖ := norm_marketL2_le_sum_norm _
        _ = ∑ i : Fin n, |ε₂ k i| * Real.sqrt (b - a) := by
            refine Finset.sum_congr rfl fun i _ ↦ norm_constL2_eq_abs_mul_sqrt hab (ε₂ k i)
    have hsum_lim : Tendsto (fun k ↦ ∑ i : Fin n, |ε₂ k i| * Real.sqrt (b - a)) atTop (𝓝 0) := by
      refine tendsto_fin_sum_zero (fun i k ↦ |ε₂ k i| * Real.sqrt (b - a)) fun i ↦ ?_
      simpa using (hε₂_lim i).abs.mul_const (Real.sqrt (b - a))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hsum_lim
  have hPtilde_lim : Tendsto (fun k ↦ ‖P - Ptilde k‖) atTop (𝓝 0) := by
    have hbound : ∀ k : ℕ, ‖P - Ptilde k‖ ≤
        ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ * (‖P_seq k‖ * ‖D k‖) +
          ‖P‖ * ‖ContinuousLinearMap.id ℝ (MarketL2 a b n) - D k‖ +
          ‖P - P_seq k‖ * ‖D k‖ := by
      intro k
      have hsplit : P - Ptilde k =
          -((D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)).comp ((P_seq k).comp (D k))) +
            (P.comp (ContinuousLinearMap.id ℝ (MarketL2 a b n) - D k) +
              (P - P_seq k).comp (D k)) := by
        refine ContinuousLinearMap.ext fun z ↦ ?_
        simp only [Ptilde, add_apply, neg_apply, sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_sub]
        abel
      rw [hsplit]
      have h1 : ‖-((D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)).comp
            ((P_seq k).comp (D k)))‖ ≤
          ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ * (‖P_seq k‖ * ‖D k‖) := by
        rw [norm_neg]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      have h2 : ‖P.comp (ContinuousLinearMap.id ℝ (MarketL2 a b n) - D k)‖ ≤
          ‖P‖ * ‖ContinuousLinearMap.id ℝ (MarketL2 a b n) - D k‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have h3 : ‖(P - P_seq k).comp (D k)‖ ≤ ‖P - P_seq k‖ * ‖D k‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      calc ‖-((D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)).comp ((P_seq k).comp (D k))) +
              (P.comp (ContinuousLinearMap.id ℝ (MarketL2 a b n) - D k) +
                (P - P_seq k).comp (D k))‖
          ≤ ‖-((D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)).comp ((P_seq k).comp (D k)))‖ +
              ‖P.comp (ContinuousLinearMap.id ℝ (MarketL2 a b n) - D k) +
                (P - P_seq k).comp (D k)‖ := norm_add_le _ _
        _ ≤ ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ * (‖P_seq k‖ * ‖D k‖) +
              (‖P.comp (ContinuousLinearMap.id ℝ (MarketL2 a b n) - D k)‖ +
                ‖(P - P_seq k).comp (D k)‖) :=
            add_le_add h1 (norm_add_le _ _)
        _ ≤ ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ * (‖P_seq k‖ * ‖D k‖) +
              ‖P‖ * ‖ContinuousLinearMap.id ℝ (MarketL2 a b n) - D k‖ +
              ‖P - P_seq k‖ * ‖D k‖ := by
            linarith [add_le_add h2 h3]
    have ht1 : Tendsto (fun k ↦ ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ *
        (‖P_seq k‖ * ‖D k‖)) atTop (𝓝 0) := by
      have hev_prod : ∀ᶠ k in atTop,
          ‖P_seq k‖ * ‖D k‖ ≤
            (‖P‖ + 1) * (‖ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ + 1) := by
        filter_upwards [hev_P_bd, hev_D_bd] with k hPk hDk
        exact mul_le_mul hPk hDk (norm_nonneg _) (by positivity)
      simpa [mul_comm] using tendsto_zero_mul_of_eventually_bounded
        (fun k ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hev_prod
        (fun _ ↦ norm_nonneg _) hD_lim
    have ht2 : Tendsto (fun k ↦ ‖P‖ * ‖ContinuousLinearMap.id ℝ (MarketL2 a b n) - D k‖)
        atTop (𝓝 0) := by
      have heq : (fun k ↦ ‖P‖ * ‖ContinuousLinearMap.id ℝ (MarketL2 a b n) - D k‖) =
          fun k ↦ ‖P‖ * ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ := by
        ext k
        rw [norm_sub_rev]
      rw [heq]
      simpa using hD_lim.const_mul ‖P‖
    have ht3 : Tendsto (fun k ↦ ‖P - P_seq k‖ * ‖D k‖) atTop (𝓝 0) := by
      simpa [mul_comm] using tendsto_zero_mul_of_eventually_bounded
        (fun _ ↦ norm_nonneg _) hev_D_bd (fun _ ↦ norm_nonneg _) hP_lim
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by simpa using (ht1.add ht2).add ht3)
  have hQtilde_lim : Tendsto (fun k ↦ ‖Q - Qtilde k‖) atTop (𝓝 0) := by
    have hbound : ∀ k : ℕ, ‖Q - Qtilde k‖ ≤
        ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ * ‖Q_seq k‖ + ‖Q - Q_seq k‖ +
          ‖D k‖ * (‖P_seq k‖ * ‖c₀ k‖) := by
      intro k
      have hsplit : Q - Qtilde k =
          (Q - Q_seq k - (D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)) (Q_seq k)) -
            (D k) (P_seq k (c₀ k)) := by
        simp only [Qtilde, map_add, sub_apply, ContinuousLinearMap.id_apply]
        abel
      rw [hsplit]
      have h1 : ‖Q - Q_seq k - (D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)) (Q_seq k)‖ ≤
          ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ * ‖Q_seq k‖ + ‖Q - Q_seq k‖ := by
        have hop := (D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)).le_opNorm (Q_seq k)
        calc ‖Q - Q_seq k - (D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)) (Q_seq k)‖
            ≤ ‖Q - Q_seq k‖ + ‖(D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)) (Q_seq k)‖ :=
              norm_sub_le _ _
          _ ≤ ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ * ‖Q_seq k‖ + ‖Q - Q_seq k‖ := by
              linarith
      have h2 : ‖(D k) (P_seq k (c₀ k))‖ ≤ ‖D k‖ * (‖P_seq k‖ * ‖c₀ k‖) :=
        ((D k).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((P_seq k).le_opNorm (c₀ k)) (norm_nonneg _))
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have ht1 : Tendsto
        (fun k ↦ ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ * ‖Q_seq k‖) atTop (𝓝 0) := by
      simpa [mul_comm] using tendsto_zero_mul_of_eventually_bounded
        (fun _ ↦ norm_nonneg _) hev_Q_bd (fun _ ↦ norm_nonneg _) hD_lim
    have ht3 : Tendsto (fun k ↦ ‖D k‖ * (‖P_seq k‖ * ‖c₀ k‖)) atTop (𝓝 0) := by
      have hp_c0 : Tendsto (fun k ↦ ‖P_seq k‖ * ‖c₀ k‖) atTop (𝓝 0) :=
        tendsto_zero_mul_of_eventually_bounded (fun _ ↦ norm_nonneg _) hev_P_bd
          (fun _ ↦ norm_nonneg _) hc0_lim
      exact tendsto_zero_mul_of_eventually_bounded (fun _ ↦ norm_nonneg _) hev_D_bd
        (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hp_c0
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by simpa using (ht1.add hQ_lim).add ht3)
  have hPtilde_coer := eventually_isCoerciveOperator_of_tendsto hεP hP hPtilde_lim
  have hU_mem : u ∈ admissibleMarketSet a b n :=
    (GameTheory.isVariationalInequalitySol_iff.mp hu).1
  have hu_vi := (GameTheory.isVariationalInequalitySol_iff.mp hu).2
  have hvbar_bound : ∀ᶠ k in atTop,
      ‖u - vbar k‖ ≤ (4 / ε_P) * (‖P - Ptilde k‖ * ‖u‖ + ‖Q - Qtilde k‖) := by
    filter_upwards [hv, hscale_pos, hPtilde_coer] with k hvk hk_pos hk_coer
    have hvbar_vi := (affineTransform_vi_iff hab hk_pos (P_seq k) (Q_seq k) (v_seq k)).mp hvk
    have hvbar_mem : vbar k ∈ admissibleMarketSet a b n :=
      (GameTheory.isVariationalInequalitySol_iff.mp hvbar_vi).1
    have hvbar_test := (GameTheory.isVariationalInequalitySol_iff.mp hvbar_vi).2 u hU_mem
    have hu_test := hu_vi (vbar k) hvbar_mem
    have hcoer_uv : (ε_P / 4) * ‖u - vbar k‖ ^ 2 ≤ ⟪Ptilde k (u - vbar k), u - vbar k⟫ :=
      isCoerciveOperator_iff.mp hk_coer (u - vbar k)
    have hinner_diff : ⟪Ptilde k (u - vbar k), u - vbar k⟫ ≤
        ⟪(P - Ptilde k) u + (Q - Qtilde k), vbar k - u⟫ := by
      have h1 : 0 ≤ ⟪P u + Q, vbar k - u⟫ := hu_test
      have h2 : 0 ≤ ⟪Ptilde k (vbar k) + Qtilde k, u - vbar k⟫ := by
        simpa [Ptilde, Qtilde, D, c₀, vbar, diagScaleCLM_apply] using hvbar_test
      have hid : ⟪Ptilde k (u - vbar k), u - vbar k⟫ =
          ⟪(P - Ptilde k) u + (Q - Qtilde k), vbar k - u⟫ -
            ⟪P u + Q, vbar k - u⟫ - ⟪Ptilde k (vbar k) + Qtilde k, u - vbar k⟫ := by
        have h_pt_sub : ⟪Ptilde k (u - vbar k), u - vbar k⟫ =
            ⟪Ptilde k u, u - vbar k⟫ - ⟪Ptilde k (vbar k), u - vbar k⟫ := by
          rw [map_sub, inner_sub_left]
        have h_neg : vbar k - u = -(u - vbar k) := by rw [neg_sub]
        rw [h_pt_sub, h_neg, inner_neg_right,
          inner_add_left, inner_add_left, inner_add_left,
          inner_neg_right, inner_neg_right, sub_apply, inner_sub_left, inner_sub_left]
        ring
      linarith
    have hcs : ⟪(P - Ptilde k) u + (Q - Qtilde k), vbar k - u⟫ ≤
        (‖P - Ptilde k‖ * ‖u‖ + ‖Q - Qtilde k‖) * ‖u - vbar k‖ := by
      calc ⟪(P - Ptilde k) u + (Q - Qtilde k), vbar k - u⟫
          ≤ ‖(P - Ptilde k) u + (Q - Qtilde k)‖ * ‖vbar k - u‖ := real_inner_le_norm _ _
        _ ≤ (‖(P - Ptilde k) u‖ + ‖Q - Qtilde k‖) * ‖u - vbar k‖ := by
            rw [norm_sub_rev (vbar k) u]
            exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
        _ ≤ (‖P - Ptilde k‖ * ‖u‖ + ‖Q - Qtilde k‖) * ‖u - vbar k‖ :=
            mul_le_mul_of_nonneg_right
              (add_le_add ((P - Ptilde k).le_opNorm u) le_rfl) (norm_nonneg _)
    have hquad : (ε_P / 4) * ‖u - vbar k‖ ^ 2 ≤
        (‖P - Ptilde k‖ * ‖u‖ + ‖Q - Qtilde k‖) * ‖u - vbar k‖ :=
      hcoer_uv.trans (hinner_diff.trans hcs)
    by_cases huv0 : ‖u - vbar k‖ = 0
    · rw [huv0]
      positivity
    · have huv_pos : 0 < ‖u - vbar k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm huv0)
      have hdiv : (ε_P / 4) * ‖u - vbar k‖ ≤ ‖P - Ptilde k‖ * ‖u‖ + ‖Q - Qtilde k‖ :=
        le_of_mul_le_mul_right (by nlinarith [sq (‖u - vbar k‖)]) huv_pos
      calc ‖u - vbar k‖ = (4 / ε_P) * ((ε_P / 4) * ‖u - vbar k‖) := by
              field_simp [hεP.ne']
        _ ≤ (4 / ε_P) * (‖P - Ptilde k‖ * ‖u‖ + ‖Q - Qtilde k‖) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hvbar_lim : Tendsto (fun k ↦ ‖u - vbar k‖) atTop (𝓝 0) := by
    have hlim_rhs :
        Tendsto (fun k ↦ (4 / ε_P) * (‖P - Ptilde k‖ * ‖u‖ + ‖Q - Qtilde k‖)) atTop (𝓝 0) := by
      simpa using ((hPtilde_lim.mul_const ‖u‖).add hQtilde_lim).const_mul (4 / ε_P)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hvbar_bound
  have hv_vbar_lim : Tendsto (fun k ↦ ‖vbar k - v_seq k‖) atTop (𝓝 0) := by
    have hev_bd : ∀ᶠ k in atTop, ‖vbar k - v_seq k‖ ≤
        ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ * ‖vbar k‖ + ‖c₀ k‖ := by
      filter_upwards [hscale_pos] with k hk_pos
      have hv_eq : v_seq k = (D k) (vbar k) + c₀ k := by
        rw [diagScaleCLM_apply]
        dsimp only [vbar]
        rw [scaleMarket_cancel_inv (fun i ↦ (hk_pos i).ne') (v_seq k - c₀ k), sub_add_cancel]
      have hrew : vbar k - v_seq k =
          -((D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)) (vbar k) + c₀ k) := by
        rw [hv_eq, sub_apply, ContinuousLinearMap.id_apply]
        abel
      rw [hrew, norm_neg]
      exact (norm_add_le _ _).trans
        (add_le_add ((D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)).le_opNorm _) le_rfl)
    have hev_vbar_bd : ∀ᶠ k in atTop, ‖vbar k‖ ≤ ‖u‖ + 1 := by
      filter_upwards [hvbar_lim.eventually (gt_mem_nhds one_pos)] with k hk
      calc ‖vbar k‖ = ‖u - (u - vbar k)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖u‖ + ‖u - vbar k‖ := norm_sub_le _ _
        _ ≤ ‖u‖ + 1 := by linarith
    have hprod_lim : Tendsto
        (fun k ↦ ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ * ‖vbar k‖ + ‖c₀ k‖)
        atTop (𝓝 0) := by
      have h1 : Tendsto
          (fun k ↦ ‖D k - ContinuousLinearMap.id ℝ (MarketL2 a b n)‖ * ‖vbar k‖)
          atTop (𝓝 0) := by
        simpa [mul_comm] using tendsto_zero_mul_of_eventually_bounded
          (fun _ ↦ norm_nonneg _) hev_vbar_bd (fun _ ↦ norm_nonneg _) hD_lim
      simpa using h1.add hc0_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_bd
  have hsum_lim : Tendsto (fun k ↦ ‖u - vbar k‖ + ‖vbar k - v_seq k‖) atTop (𝓝 0) := by
    simpa using hvbar_lim.add hv_vbar_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun k ↦ norm_sub_le_norm_sub_add_norm_sub u (vbar k) (v_seq k))

/-! ### Stability of Noncooperative Equilibria, Payoffs, and OWAP -/

/-- Stability predicate for the noncooperative variational equilibrium:
`lim_{k → ∞} ‖u - v_seq k‖_{H^n} = 0` whenever `(G_seq k, ε₁ k, ε₂ k)` satisfies
`TendstoPerturbedGame` and `v_seq k` eventually solves `IsPerturbedNNEVI`. -/
@[expose] def IsNNEStable {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) : Prop :=
  ∀ (G_seq : ℕ → DifferentialGame a b s T n) (ε₁ : ℕ → ℝ)
    (ε₂ : ℕ → EuclideanSpace ℝ (Fin n)) (v_seq : ℕ → MarketL2 a b n),
    TendstoPerturbedGame G G_seq ε₁ ε₂ →
      (∀ᶠ k in atTop, IsPerturbedNNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) →
      Tendsto (fun k ↦ ‖u - v_seq k‖) atTop (𝓝 0)

/-- Definitional unfolding of `IsNNEStable`. -/
theorem isNNEStable_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) :
    IsNNEStable G hsT u =
      ∀ (G_seq : ℕ → DifferentialGame a b s T n) (ε₁ : ℕ → ℝ)
        (ε₂ : ℕ → EuclideanSpace ℝ (Fin n)) (v_seq : ℕ → MarketL2 a b n),
        TendstoPerturbedGame G G_seq ε₁ ε₂ →
          (∀ᶠ k in atTop, IsPerturbedNNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) →
          Tendsto (fun k ↦ ‖u - v_seq k‖) atTop (𝓝 0) :=
  rfl

/-- Stability predicate for the market payoff vector `\widehat{V} = P u + Q`:
`lim_{k → ∞} ‖\widehat{V} - \widehat{W}_k‖_{H^n} = 0` where `\widehat{W}_k = P_k v_seq k + Q_k`. -/
@[expose] def IsPayoffStable {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) : Prop :=
  ∀ (G_seq : ℕ → DifferentialGame a b s T n) (ε₁ : ℕ → ℝ)
    (ε₂ : ℕ → EuclideanSpace ℝ (Fin n)) (v_seq : ℕ → MarketL2 a b n),
    TendstoPerturbedGame G G_seq ε₁ ε₂ →
      (∀ᶠ k in atTop, IsPerturbedNNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) →
      Tendsto (fun k ↦ ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖)
        atTop (𝓝 0)

/-- Definitional unfolding of `IsPayoffStable`. -/
theorem isPayoffStable_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) :
    IsPayoffStable G hsT u =
      ∀ (G_seq : ℕ → DifferentialGame a b s T n) (ε₁ : ℕ → ℝ)
        (ε₂ : ℕ → EuclideanSpace ℝ (Fin n)) (v_seq : ℕ → MarketL2 a b n),
        TendstoPerturbedGame G G_seq ε₁ ε₂ →
          (∀ᶠ k in atTop, IsPerturbedNNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) →
          Tendsto (fun k ↦ ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖)
            atTop (𝓝 0) :=
  rfl

/-- Stability predicate for the overall weighted aggregate payoff (OWAP)
`lim_{k → ∞} |⟪u, \widehat{V}⟫_{H^n} - ⟪v_seq k, \widehat{W}_k⟫_{H^n}| = 0`. -/
@[expose] def IsOWAPStable {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) : Prop :=
  ∀ (G_seq : ℕ → DifferentialGame a b s T n) (ε₁ : ℕ → ℝ)
    (ε₂ : ℕ → EuclideanSpace ℝ (Fin n)) (v_seq : ℕ → MarketL2 a b n),
    TendstoPerturbedGame G G_seq ε₁ ε₂ →
      (∀ᶠ k in atTop, IsPerturbedNNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) →
      Tendsto
        (fun k ↦ |⟪u, payoffVector G hsT u⟫ - ⟪v_seq k, payoffVector (G_seq k) hsT (v_seq k)⟫|)
        atTop (𝓝 0)

/-- Definitional unfolding of `IsOWAPStable`. -/
theorem isOWAPStable_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) :
    IsOWAPStable G hsT u =
      ∀ (G_seq : ℕ → DifferentialGame a b s T n) (ε₁ : ℕ → ℝ)
        (ε₂ : ℕ → EuclideanSpace ℝ (Fin n)) (v_seq : ℕ → MarketL2 a b n),
        TendstoPerturbedGame G G_seq ε₁ ε₂ →
          (∀ᶠ k in atTop, IsPerturbedNNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) →
          Tendsto
            (fun k ↦
              |⟪u, payoffVector G hsT u⟫ - ⟪v_seq k, payoffVector (G_seq k) hsT (v_seq k)⟫|)
            atTop (𝓝 0) :=
  rfl

/-- Eventual unique existence of solutions to `IsPerturbedNNEVI (G_seq k) hsT (ε₁ k) (ε₂ k)`
when `a < b`, `nneGameOperator G hsT` is `ε_P`-coercive (`0 < ε_P`), and `TendstoPerturbedGame`
holds. -/
theorem eventually_existsUnique_isPerturbedNNEVI {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    {ε_P : ℝ} (hεP : 0 < ε_P) (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT))
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂) :
    ∀ᶠ k in atTop, ∃! v : MarketL2 a b n,
      IsPerturbedNNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) v := by
  simp_rw [isPerturbedNNEVI_iff_isVariationalInequalitySol]
  exact eventually_existsUnique_perturbedAffineVI hab hεP hP
    (fun k ↦ gamePayoffConst (G_seq k) hsT)
    (tendsto_nneGameOperator_of_tendstoPerturbedGame hsT hG)
    hG.tendsto_eps1 hG.tendsto_eps2

/-- Norm convergence `lim_{k → ∞} ‖u - v_seq k‖_{H^n} = 0` of perturbed noncooperative variational
equilibria to the unperturbed equilibrium `u` under coercivity of `P` and `TendstoPerturbedGame`. -/
theorem tendsto_perturbedNNEVI {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    {ε_P : ℝ} (hεP : 0 < ε_P) (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT))
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂)
    {u : MarketL2 a b n} (hu : IsNNEVI G hsT u)
    {v_seq : ℕ → MarketL2 a b n}
    (hv : ∀ᶠ k in atTop, IsPerturbedNNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) :
    Tendsto (fun k ↦ ‖u - v_seq k‖) atTop (𝓝 0) := by
  rw [isNNEVI_iff_isVariationalInequalitySol] at hu
  simp_rw [isPerturbedNNEVI_iff_isVariationalInequalitySol] at hv
  exact tendsto_perturbedAffineVI hab hεP hP (gamePayoffConst G hsT)
    (fun k ↦ gamePayoffConst (G_seq k) hsT)
    (tendsto_nneGameOperator_of_tendstoPerturbedGame hsT hG)
    (tendsto_gamePayoffConst_of_tendstoPerturbedGame hsT hG)
    hG.tendsto_eps1 hG.tendsto_eps2 hu hv

/-- Norm convergence `lim_{k → ∞} ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖ = 0`
of the equilibrium value functions (Remark 3.4). -/
theorem tendsto_perturbedPayoffVector {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    {ε_P : ℝ} (hεP : 0 < ε_P) (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT))
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂)
    {u : MarketL2 a b n} (hu : IsNNEVI G hsT u)
    {v_seq : ℕ → MarketL2 a b n}
    (hv : ∀ᶠ k in atTop, IsPerturbedNNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) :
    Tendsto (fun k ↦ ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖)
      atTop (𝓝 0) := by
  have hv_lim := tendsto_perturbedNNEVI hab hsT hεP hP hG hu hv
  have hP_lim := tendsto_nneGameOperator_of_tendstoPerturbedGame hsT hG
  have hQ_lim := tendsto_gamePayoffConst_of_tendstoPerturbedGame hsT hG
  have hev_v_bd : ∀ᶠ k in atTop, ‖v_seq k‖ ≤ ‖u‖ + 1 := by
    filter_upwards [hv_lim.eventually (gt_mem_nhds one_pos)] with k hk
    calc ‖v_seq k‖ = ‖u - (u - v_seq k)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖u‖ + ‖u - v_seq k‖ := norm_sub_le _ _
      _ ≤ ‖u‖ + 1 := by linarith
  have hbound : ∀ k : ℕ,
      ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖ ≤
        ‖nneGameOperator G hsT‖ * ‖u - v_seq k‖ +
          ‖nneGameOperator G hsT - nneGameOperator (G_seq k) hsT‖ * ‖v_seq k‖ +
          ‖gamePayoffConst G hsT - gamePayoffConst (G_seq k) hsT‖ := by
    intro k
    rw [payoffVector_eq_nneGameOperator_add, payoffVector_eq_nneGameOperator_add]
    have hsplit : (nneGameOperator G hsT u + gamePayoffConst G hsT) -
        (nneGameOperator (G_seq k) hsT (v_seq k) + gamePayoffConst (G_seq k) hsT) =
        nneGameOperator G hsT (u - v_seq k) +
          (nneGameOperator G hsT - nneGameOperator (G_seq k) hsT) (v_seq k) +
          (gamePayoffConst G hsT - gamePayoffConst (G_seq k) hsT) := by
      simp only [map_sub, sub_apply]
      abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((nneGameOperator G hsT).le_opNorm _)
        ((nneGameOperator G hsT - nneGameOperator (G_seq k) hsT).le_opNorm _))) le_rfl)
  have ht1 : Tendsto (fun k ↦ ‖nneGameOperator G hsT‖ * ‖u - v_seq k‖) atTop (𝓝 0) := by
    simpa using hv_lim.const_mul ‖nneGameOperator G hsT‖
  have ht2 : Tendsto
      (fun k ↦ ‖nneGameOperator G hsT - nneGameOperator (G_seq k) hsT‖ * ‖v_seq k‖)
      atTop (𝓝 0) := by
    simpa [mul_comm] using tendsto_zero_mul_of_eventually_bounded
      (fun _ ↦ norm_nonneg _) hev_v_bd (fun _ ↦ norm_nonneg _) hP_lim
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by simpa using (ht1.add ht2).add hQ_lim)

/-- Convergence of the overall weighted aggregate payoff
`lim_{k → ∞} |⟪u, \widehat{V}⟫ - ⟪v_seq k, \widehat{W}_k⟫| = 0`. -/
theorem tendsto_perturbedOWAP {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    {ε_P : ℝ} (hεP : 0 < ε_P) (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT))
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂)
    {u : MarketL2 a b n} (hu : IsNNEVI G hsT u)
    {v_seq : ℕ → MarketL2 a b n}
    (hv : ∀ᶠ k in atTop, IsPerturbedNNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) :
    Tendsto (fun k ↦ |⟪u, payoffVector G hsT u⟫ - ⟪v_seq k, payoffVector (G_seq k) hsT (v_seq k)⟫|)
      atTop (𝓝 0) := by
  have hv_lim := tendsto_perturbedNNEVI hab hsT hεP hP hG hu hv
  have hW_lim := tendsto_perturbedPayoffVector hab hsT hεP hP hG hu hv
  have hev_v_bd : ∀ᶠ k in atTop, ‖v_seq k‖ ≤ ‖u‖ + 1 := by
    filter_upwards [hv_lim.eventually (gt_mem_nhds one_pos)] with k hk
    calc ‖v_seq k‖ = ‖u - (u - v_seq k)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖u‖ + ‖u - v_seq k‖ := norm_sub_le _ _
      _ ≤ ‖u‖ + 1 := by linarith
  have hbound : ∀ k : ℕ,
      |⟪u, payoffVector G hsT u⟫ - ⟪v_seq k, payoffVector (G_seq k) hsT (v_seq k)⟫| ≤
        ‖u - v_seq k‖ * ‖payoffVector G hsT u‖ +
          ‖v_seq k‖ * ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖ := by
    intro k
    have hsplit : ⟪u, payoffVector G hsT u⟫ - ⟪v_seq k, payoffVector (G_seq k) hsT (v_seq k)⟫ =
        ⟪u - v_seq k, payoffVector G hsT u⟫ +
          ⟪v_seq k, payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)⟫ := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [hsplit]
    calc |⟪u - v_seq k, payoffVector G hsT u⟫ +
          ⟪v_seq k, payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)⟫|
        ≤ |⟪u - v_seq k, payoffVector G hsT u⟫| +
            |⟪v_seq k, payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)⟫| :=
          abs_add_le _ _
      _ ≤ ‖u - v_seq k‖ * ‖payoffVector G hsT u‖ +
            ‖v_seq k‖ * ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
  have ht1 : Tendsto (fun k ↦ ‖u - v_seq k‖ * ‖payoffVector G hsT u‖) atTop (𝓝 0) := by
    simpa using hv_lim.mul_const ‖payoffVector G hsT u‖
  have ht2 : Tendsto
      (fun k ↦ ‖v_seq k‖ * ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖)
      atTop (𝓝 0) :=
    tendsto_zero_mul_of_eventually_bounded (fun _ ↦ norm_nonneg _) hev_v_bd
      (fun _ ↦ norm_nonneg _) hW_lim
  exact squeeze_zero (fun _ ↦ abs_nonneg _) hbound (by simpa using ht1.add ht2)

/-- Under `a < b` and `ε_P`-coercivity (`0 < ε_P`) of `nneGameOperator G hsT`, the unique
variational equilibrium `u` satisfying `IsNNEVI G hsT u` is `IsNNEStable`. -/
theorem isNNEStable_of_isCoerciveOperator {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} (hsT : s ≤ T)
    {ε_P : ℝ} (hεP : 0 < ε_P) (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT))
    {u : MarketL2 a b n} (hu : IsNNEVI G hsT u) :
    IsNNEStable G hsT u :=
  fun _ _ _ _ hG hv ↦ tendsto_perturbedNNEVI hab hsT hεP hP hG hu hv

/-- Under `a < b` and `ε_P`-coercivity (`0 < ε_P`) of `nneGameOperator G hsT`, the equilibrium
payoff vector at `u` is `IsPayoffStable` (Remark 3.4). -/
theorem isPayoffStable_of_isCoerciveOperator {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} (hsT : s ≤ T)
    {ε_P : ℝ} (hεP : 0 < ε_P) (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT))
    {u : MarketL2 a b n} (hu : IsNNEVI G hsT u) :
    IsPayoffStable G hsT u :=
  fun _ _ _ _ hG hv ↦ tendsto_perturbedPayoffVector hab hsT hεP hP hG hu hv

/-- Under `a < b` and `ε_P`-coercivity (`0 < ε_P`) of `nneGameOperator G hsT`, the equilibrium OWAP
at `u` is `IsOWAPStable`. -/
theorem isOWAPStable_of_isCoerciveOperator {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} (hsT : s ≤ T)
    {ε_P : ℝ} (hεP : 0 < ε_P) (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT))
    {u : MarketL2 a b n} (hu : IsNNEVI G hsT u) :
    IsOWAPStable G hsT u :=
  fun _ _ _ _ hG hv ↦ tendsto_perturbedOWAP hab hsT hεP hP hG hu hv

/-- Joint stability theorem for both the noncooperative equilibrium and the overall weighted
aggregate payoff under `a < b` and `ε_P`-coercivity (`0 < ε_P`) of `nneGameOperator G hsT`. -/
theorem isNNEStable_and_isOWAPStable_of_isCoerciveOperator {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} (hsT : s ≤ T)
    {ε_P : ℝ} (hεP : 0 < ε_P) (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT)) :
    ∃! u : MarketL2 a b n, IsNNEVI G hsT u ∧ IsNNEStable G hsT u ∧ IsOWAPStable G hsT u := by
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_isNNEVI hab G hsT hεP hP
  refine ⟨u, ⟨hu, isNNEStable_of_isCoerciveOperator hab hsT hεP hP hu,
    isOWAPStable_of_isCoerciveOperator hab hsT hεP hP hu⟩, fun y hy ↦ hu_uniq y hy.1⟩

end Papers.arxiv_2508_07623
