module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pau Colomer, Christian Deppe, Holger Boche,
   Andreas Winter, "Quantum Hypothesis Testing Lemma for Deterministic Identification over
   Quantum Channels", arXiv:2504.20991 (v2), https://arxiv.org/abs/2504.20991v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import PaperLib.Topology.MetricSpace.ProductBoxDimension
public import Papers.arxiv_2504_20991.TraceFrobeniusBounds

/-!
# Minkowski Dimensions, DI Rates, and Converse Capacity Bounds

This module formalizes the Minkowski (box-counting) dimension formulas from Section II, finiteness
of the Minkowski dimensions of the square-root output state space $\sqrt{\widetilde{\mathcal{X}}}$,
the slightly superlinear deterministic identification (DI) rates and capacities from Section I and
Section IV, and the converse upper bounds for Theorem IV.2 and Theorem IV.4 of
Colomer, Deppe, Boche, and Winter (`arXiv:2504.20991v2`).

## Main results

- `Papers.arxiv_2504_20991.lowerMinkowskiDim`, `Papers.arxiv_2504_20991.upperMinkowskiDim`:
  real-valued lower and upper Minkowski dimensions $\underline{d}_M(F)$ and $\overline{d}_M(F)$.
- `Papers.arxiv_2504_20991.lowerBoxDim_eq_liminf_covering_and_packing`,
  `Papers.arxiv_2504_20991.upperBoxDim_eq_limsup_covering_and_packing`:
  Section II equivalence of the covering-number ($\Gamma_\delta$) and packing-number ($\Pi_\delta$)
  logarithmic `liminf`/`limsup` formulas for totally bounded sets.
- `Papers.arxiv_2504_20991.IsCQChannel.upperBoxDim_sqrtOutputStateSet_lt_top`,
  `Papers.arxiv_2504_20991.IsCQChannel.lowerBoxDim_sqrtOutputStateSet_lt_top`:
  finiteness of the Minkowski dimensions of $\sqrt{\widetilde{\mathcal{X}}}$ in the Frobenius norm.
- `Papers.arxiv_2504_20991.diRate`, `Papers.arxiv_2504_20991.simDIRate`,
  `Papers.arxiv_2504_20991.superlinearDICapacity`,
  `Papers.arxiv_2504_20991.superlinearSimDICapacity`,
  `Papers.arxiv_2504_20991.optimisticDICapacity`: slightly superlinear DI rates and capacities.
- `Papers.arxiv_2504_20991.liminf_diRate_le_half_lowerMinkowskiDim`,
  `Papers.arxiv_2504_20991.limsup_diRate_le_half_upperMinkowskiDim`:
  converse upper bounds for pessimistic and optimistic DI capacities.

## Attribution

The mathematical content formalized in this file is due to Pau Colomer, Christian Deppe,
Holger Boche, and Andreas Winter, *"Quantum Hypothesis Testing Lemma for Deterministic
Identification over Quantum Channels"*, `arXiv:2504.20991v2` (2025), licensed under CC BY 4.0.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_20991

open Bornology Filter Matrix Set Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Kronecker MatrixOrder NNReal
open scoped Matrix.Norms.Frobenius

/-! ### 1. Section II: Lower and Upper Minkowski Dimensions -/

/-- The real-valued **lower Minkowski dimension** $\underline{d}_M(F)$ (Section II), defined as the
real projection of the canonical lower box-counting dimension `Metric.lowerBoxDim F`. -/
def lowerMinkowskiDim {E : Type*} [PseudoMetricSpace E] (F : Set E) : ℝ :=
  (Metric.lowerBoxDim F).toReal

/-- Definitional expansion of `lowerMinkowskiDim`. -/
theorem lowerMinkowskiDim_def {E : Type*} [PseudoMetricSpace E] (F : Set E) :
    lowerMinkowskiDim F = (Metric.lowerBoxDim F).toReal := rfl

/-- The lower Minkowski dimension is always nonnegative. -/
theorem lowerMinkowskiDim_nonneg {E : Type*} [PseudoMetricSpace E] (F : Set E) :
    0 ≤ lowerMinkowskiDim F := ENNReal.toReal_nonneg

/-- The real-valued **upper Minkowski dimension** $\overline{d}_M(F)$ (Section II), defined as the
real projection of the canonical upper box-counting dimension `Metric.upperBoxDim F`. -/
def upperMinkowskiDim {E : Type*} [PseudoMetricSpace E] (F : Set E) : ℝ :=
  (Metric.upperBoxDim F).toReal

/-- Definitional expansion of `upperMinkowskiDim`. -/
theorem upperMinkowskiDim_def {E : Type*} [PseudoMetricSpace E] (F : Set E) :
    upperMinkowskiDim F = (Metric.upperBoxDim F).toReal := rfl

/-- The upper Minkowski dimension is always nonnegative. -/
theorem upperMinkowskiDim_nonneg {E : Type*} [PseudoMetricSpace E] (F : Set E) :
    0 ≤ upperMinkowskiDim F := ENNReal.toReal_nonneg

/-- For any totally bounded set $F$ and radius $\varepsilon > 0$, the internal covering number
$\Gamma_\varepsilon(F)$ is finite. -/
theorem coveringNumber_ne_top_of_totallyBounded {E : Type*} [PseudoMetricSpace E]
    {F : Set E} (hF : TotallyBounded F) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε F ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded hε hF)

/-- For any totally bounded set $F$ and radius $\varepsilon > 0$, the packing number
$\Pi_\varepsilon(F)$ is finite. -/
theorem packingNumber_ne_top_of_totallyBounded {E : Type*} [PseudoMetricSpace E]
    {F : Set E} (hF : TotallyBounded F) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.packingNumber ε F ≠ ⊤ := by
  have hle : Metric.packingNumber ε F ≤ Metric.coveringNumber (ε / 2) F := by
    conv_lhs => rw [← mul_div_cancel₀ ε two_ne_zero]
    exact (Metric.packingNumber_two_mul_le_externalCoveringNumber (ε / 2) F).trans
      (Metric.externalCoveringNumber_le_coveringNumber (ε / 2) F)
  exact ne_top_of_le_ne_top (coveringNumber_ne_top_of_totallyBounded hF (half_pos hε)) hle

/-- **Section II, Lower Minkowski Dimension Formula**: for any totally bounded set $F$,
`Metric.lowerBoxDim F` coincides with both the covering-number ($\Gamma_\delta$) and packing-number
($\Pi_\delta$) logarithmic inferior limits as $\delta \to 0^+$. -/
theorem lowerBoxDim_eq_liminf_covering_and_packing {E : Type*} [PseudoMetricSpace E]
    {F : Set E} (hF : TotallyBounded F) :
    Metric.lowerBoxDim F =
      liminf (fun δ : ℝ ↦
        ENNReal.ofReal (Real.log ((Metric.coveringNumber (Real.toNNReal δ) F).toNat : ℝ) /
          (-Real.log δ))) (𝓝[>] 0) ∧
    Metric.lowerBoxDim F =
      liminf (fun δ : ℝ ↦
        ENNReal.ofReal (Real.log ((Metric.packingNumber (Real.toNNReal δ) F).toNat : ℝ) /
          (-Real.log δ))) (𝓝[>] 0) := by
  refine ⟨Metric.lowerBoxDim_eq_liminf_log_div_neg_log hF.isBounded zero_lt_one zero_lt_one
      zero_lt_one (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_),
    Metric.lowerBoxDim_eq_liminf_log_div_neg_log hF.isBounded zero_lt_one zero_lt_one
      zero_lt_one (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)⟩
  · rw [one_mul, ENat.natCast_toNat
      (coveringNumber_ne_top_of_totallyBounded hF (Real.toNNReal_pos.mpr hδ.1))]
  · rw [one_mul, ENat.natCast_toNat
      (coveringNumber_ne_top_of_totallyBounded hF (Real.toNNReal_pos.mpr hδ.1))]
    exact Metric.coveringNumber_le_packingNumber _ F
  · rw [one_mul, ENat.natCast_toNat
      (packingNumber_ne_top_of_totallyBounded hF (Real.toNNReal_pos.mpr hδ.1))]
    exact Metric.coveringNumber_le_packingNumber _ F
  · rw [one_mul, ENat.natCast_toNat
      (packingNumber_ne_top_of_totallyBounded hF (Real.toNNReal_pos.mpr hδ.1))]

/-- **Section II, Upper Minkowski Dimension Formula**: for any totally bounded set $F$,
`Metric.upperBoxDim F` coincides with both the covering-number ($\Gamma_\delta$) and packing-number
($\Pi_\delta$) logarithmic superior limits as $\delta \to 0^+$. -/
theorem upperBoxDim_eq_limsup_covering_and_packing {E : Type*} [PseudoMetricSpace E]
    {F : Set E} (hF : TotallyBounded F) :
    Metric.upperBoxDim F =
      limsup (fun δ : ℝ ↦
        ENNReal.ofReal (Real.log ((Metric.coveringNumber (Real.toNNReal δ) F).toNat : ℝ) /
          (-Real.log δ))) (𝓝[>] 0) ∧
    Metric.upperBoxDim F =
      limsup (fun δ : ℝ ↦
        ENNReal.ofReal (Real.log ((Metric.packingNumber (Real.toNNReal δ) F).toNat : ℝ) /
          (-Real.log δ))) (𝓝[>] 0) := by
  refine ⟨Metric.upperBoxDim_eq_limsup_log_div_neg_log hF.isBounded zero_lt_one zero_lt_one
      zero_lt_one (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_),
    Metric.upperBoxDim_eq_limsup_log_div_neg_log hF.isBounded zero_lt_one zero_lt_one
      zero_lt_one (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)⟩
  · rw [one_mul, ENat.natCast_toNat
      (coveringNumber_ne_top_of_totallyBounded hF (Real.toNNReal_pos.mpr hδ.1))]
  · rw [one_mul, ENat.natCast_toNat
      (coveringNumber_ne_top_of_totallyBounded hF (Real.toNNReal_pos.mpr hδ.1))]
    exact Metric.coveringNumber_le_packingNumber _ F
  · rw [one_mul, ENat.natCast_toNat
      (packingNumber_ne_top_of_totallyBounded hF (Real.toNNReal_pos.mpr hδ.1))]
    exact Metric.coveringNumber_le_packingNumber _ F
  · rw [one_mul, ENat.natCast_toNat
      (packingNumber_ne_top_of_totallyBounded hF (Real.toNNReal_pos.mpr hδ.1))]

/-! ### 2. Lipschitz Dimension Monotonicity and Finiteness of Output Space Dimension -/

private lemma isBounded_image_of_lipschitzOnWith {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] {K : ℝ≥0} {f : E → F} {S : Set E}
    (hf : LipschitzOnWith K f S) (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (f '' S) := by
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hS
  refine Metric.isBounded_iff.mpr ⟨(K : ℝ) * max D 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hf.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_left ((hD hx hy).trans (le_max_left D 0)) K.coe_nonneg)

private lemma nnreal_scale_inv_rpow {C K' ε' s : ℝ≥0} (hK' : 0 < K') :
    C * ε'⁻¹ ^ (s : ℝ) = (K' ^ (s : ℝ) * C) * (K' * ε')⁻¹ ^ (s : ℝ) := by
  rw [mul_inv, NNReal.mul_rpow, NNReal.inv_rpow, NNReal.inv_rpow]
  calc C * (ε' ^ (s : ℝ))⁻¹
      = (K' ^ (s : ℝ) * (K' ^ (s : ℝ))⁻¹) * (C * (ε' ^ (s : ℝ))⁻¹) := by
        rw [mul_inv_cancel₀ (NNReal.rpow_pos hK').ne', one_mul]
    _ = (K' ^ (s : ℝ) * C) * ((K' ^ (s : ℝ))⁻¹ * (ε' ^ (s : ℝ))⁻¹) := by ring

/-- A Lipschitz map on a subset $S$ does not increase `Metric.lowerBoxDim`. -/
theorem lowerBoxDim_image_le_of_lipschitzOnWith {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] {K : ℝ≥0} {f : E → F} {S : Set E}
    (hf : LipschitzOnWith K f S) :
    Metric.lowerBoxDim (f '' S) ≤ Metric.lowerBoxDim S := by
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  let K' : ℝ≥0 := max K 1
  have hK'_pos : 0 < K' := zero_lt_one.trans_le (le_max_right K 1)
  have hf' : LipschitzOnWith K' f S := hf.weaken (le_max_left K 1)
  refine Metric.lowerBoxDim_le_of_hasLowerBoxScaling (C := K' ^ (s : ℝ) * C)
    ⟨isBounded_image_of_lipschitzOnWith hf' hC.1, fun δ hδ ↦ ?_⟩
  obtain ⟨ε', hε'0, hε'δ, hcov'⟩ := hC.2 (div_pos hδ hK'_pos)
  refine ⟨K' * ε', mul_pos hK'_pos hε'0,
    (mul_le_mul_of_nonneg_left hε'δ zero_le).trans_eq (mul_div_cancel₀ δ hK'_pos.ne'), ?_⟩
  exact (ENat.toENNReal_mono (Metric.coveringNumber_image_le_of_lipschitzOnWith hf')).trans
    (hcov'.trans_eq (congrArg ENNReal.ofNNReal (nnreal_scale_inv_rpow hK'_pos)))

/-- A Lipschitz map on a subset $S$ does not increase `Metric.upperBoxDim`. -/
theorem upperBoxDim_image_le_of_lipschitzOnWith {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] {K : ℝ≥0} {f : E → F} {S : Set E}
    (hf : LipschitzOnWith K f S) :
    Metric.upperBoxDim (f '' S) ≤ Metric.upperBoxDim S := by
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  let K' : ℝ≥0 := max K 1
  have hK'1 : 1 ≤ K' := le_max_right K 1
  have hK'_pos : 0 < K' := zero_lt_one.trans_le hK'1
  have hf' : LipschitzOnWith K' f S := hf.weaken (le_max_left K 1)
  refine Metric.upperBoxDim_le_of_hasBoxScaling (C := K' ^ (s : ℝ) * C)
    ⟨isBounded_image_of_lipschitzOnWith hf' hC.1, fun ε hε0 hε1 ↦ ?_⟩
  let ε' : ℝ≥0 := ε / K'
  have hε'0 : 0 < ε' := div_pos hε0 hK'_pos
  have hε'1 : ε' ≤ 1 := (div_le_self zero_le hK'1).trans hε1
  have hK'ε' : K' * ε' = ε := mul_div_cancel₀ ε hK'_pos.ne'
  have hcov := Metric.coveringNumber_image_le_of_lipschitzOnWith (ε := ε') hf'
  rw [hK'ε'] at hcov
  exact (ENat.toENNReal_mono hcov).trans
    ((hC.2 hε'0 hε'1).trans_eq
      (by rw [nnreal_scale_inv_rpow hK'_pos, hK'ε']))

private lemma upperBoxDim_pi_Icc_lt_top :
    ∀ k : ℕ,
      Metric.upperBoxDim
        (Set.pi Set.univ (fun _ : Fin k ↦ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) < ⊤
  | 0 => by
    have hsub :
        Set.pi Set.univ (fun _ : Fin 0 ↦ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆
          ({fun i : Fin 0 ↦ Fin.elim0 i} : Set (Fin 0 → ℝ × ℝ)) := by
      intro f _; rw [Set.mem_singleton_iff]; funext i; exact Fin.elim0 i
    exact (Metric.upperBoxDim_mono hsub).trans_lt
      (by rw [Metric.upperBoxDim_singleton]; exact ENNReal.zero_lt_top)
  | k + 1 => by
    let S₁ : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
    let Sₖ : Set (Fin k → ℝ × ℝ) := Set.pi Set.univ (fun _ : Fin k ↦ S₁)
    have hIcc : Metric.upperBoxDim (Icc (-1 : ℝ) 1) < ⊤ :=
      Metric.hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top.mp (Metric.hasFiniteUpperBoxDim_Icc (-1) 1)
    have hS₁ : Metric.upperBoxDim S₁ < ⊤ :=
      (Metric.upperBoxDim_prod_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hIcc, hIcc⟩)
    let g : (ℝ × ℝ) × (Fin k → ℝ × ℝ) → (Fin (k + 1) → ℝ × ℝ) :=
      fun p ↦ Fin.cons p.1 p.2
    have hg_lip : LipschitzOnWith 1 g (S₁ ×ˢ Sₖ) := by
      refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun p q ↦ ?_)
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact le_max_left (dist p.1 q.1) (dist p.2 q.2)
      · exact (dist_le_pi_dist p.2 q.2 j).trans (le_max_right (dist p.1 q.1) (dist p.2 q.2))
    have hsub : Set.pi Set.univ (fun _ : Fin (k + 1) ↦ S₁) ⊆ g '' (S₁ ×ˢ Sₖ) := by
      intro f hf
      refine ⟨(f 0, Fin.tail f), ⟨hf 0 (Set.mem_univ 0), fun j _ ↦ hf j.succ (Set.mem_univ _)⟩, ?_⟩
      exact Fin.cons_self_tail f
    exact (Metric.upperBoxDim_mono hsub).trans_lt
      ((upperBoxDim_image_le_of_lipschitzOnWith hg_lip).trans_lt
        ((Metric.upperBoxDim_prod_le S₁ Sₖ).trans_lt
          (ENNReal.add_lt_top.mpr ⟨hS₁, upperBoxDim_pi_Icc_lt_top k⟩)))

/-- The upper box-counting dimension of $\sqrt{\widetilde{\mathcal{X}}}$ in the Frobenius norm is
strictly finite. -/
theorem IsCQChannel.upperBoxDim_sqrtOutputStateSet_lt_top {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) :
    Metric.upperBoxDim (sqrtOutputStateSet W) < ⊤ := by
  classical
  let k : ℕ := Fintype.card (B × B)
  let e : B × B ≃ Fin k := Fintype.equivFin (B × B)
  let cube : Set (Fin k → ℝ × ℝ) :=
    Set.pi Set.univ (fun _ : Fin k ↦ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  let Φ : (Fin k → ℝ × ℝ) → Matrix B B ℂ :=
    fun f ↦ Matrix.of fun i j ↦ ⟨(f (e (i, j))).1, (f (e (i, j))).2⟩
  let L : ℝ≥0 := Real.toNNReal (Real.sqrt (2 * (k : ℝ)))
  have hΦ_lip : LipschitzOnWith L Φ cube := by
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun f g ↦ ?_)
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, Matrix.frobenius_norm_def]
    have hentry (i j : B) :
        ‖(Φ f - Φ g) i j‖ ^ 2 ≤ 2 * dist f g ^ 2 := by
      have hre : ((Φ f - Φ g) i j).re = (f (e (i, j))).1 - (g (e (i, j))).1 := rfl
      have him : ((Φ f - Φ g) i j).im = (f (e (i, j))).2 - (g (e (i, j))).2 := rfl
      have h1 : |(f (e (i, j))).1 - (g (e (i, j))).1| ≤ dist (f (e (i, j))) (g (e (i, j))) :=
        le_max_left _ _
      have h2 : |(f (e (i, j))).2 - (g (e (i, j))).2| ≤ dist (f (e (i, j))) (g (e (i, j))) :=
        le_max_right _ _
      have h3 : dist (f (e (i, j))) (g (e (i, j))) ≤ dist f g := dist_le_pi_dist f g (e (i, j))
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hsq1 : ((f (e (i, j))).1 - (g (e (i, j))).1) ^ 2 ≤ dist f g ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans h3) 2
      have hsq2 : ((f (e (i, j))).2 - (g (e (i, j))).2) ^ 2 ≤ dist f g ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h2.trans h3) 2
      linarith
    have hk_eq : (k : ℝ) = (Fintype.card B : ℝ) * (Fintype.card B : ℝ) := by
      dsimp [k]; rw [Fintype.card_prod, Nat.cast_mul]
    have hsum :
        (∑ i : B, ∑ j : B, ‖(Φ f - Φ g) i j‖ ^ (2 : ℝ)) ≤
          2 * (k : ℝ) * dist f g ^ 2 := by
      calc (∑ i : B, ∑ j : B, ‖(Φ f - Φ g) i j‖ ^ (2 : ℝ))
          = ∑ i : B, ∑ j : B, ‖(Φ f - Φ g) i j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            exact Real.rpow_two _
        _ ≤ ∑ _i : B, ∑ _j : B, (2 * dist f g ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
        _ = 2 * (k : ℝ) * dist f g ^ 2 := by
            rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              nsmul_eq_mul, hk_eq]
            ring
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (∑ i : B, ∑ j : B, ‖(Φ f - Φ g) i j‖ ^ (2 : ℝ))
        ≤ Real.sqrt (2 * (k : ℝ) * dist f g ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (2 * (k : ℝ)) * dist f g := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]
  have hsub : sqrtOutputStateSet W ⊆ Φ '' cube := by
    intro A hA
    obtain ⟨x, rfl⟩ := mem_sqrtOutputStateSet_iff.mp hA
    have hnorm : ‖CFC.sqrt (W x)‖ = 1 := frobenius_norm_sqrt_of_isDensityMatrix (hW.apply x)
    let f : Fin k → ℝ × ℝ :=
      fun l ↦ ((CFC.sqrt (W x) (e.symm l).1 (e.symm l).2).re,
        (CFC.sqrt (W x) (e.symm l).1 (e.symm l).2).im)
    refine ⟨f, fun l _ ↦ ?_, ?_⟩
    · have hentry : ‖CFC.sqrt (W x) (e.symm l).1 (e.symm l).2‖ ≤ 1 := by
        rw [← hnorm, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_sq (norm_nonneg (CFC.sqrt (W x) (e.symm l).1 (e.symm l).2))]
        refine Real.sqrt_le_sqrt ?_
        rw [← Real.rpow_two]
        have h1 : ‖CFC.sqrt (W x) (e.symm l).1 (e.symm l).2‖ ^ (2 : ℝ) ≤
            ∑ j : B, ‖CFC.sqrt (W x) (e.symm l).1 j‖ ^ (2 : ℝ) :=
          Finset.single_le_sum (f := fun j : B ↦ ‖CFC.sqrt (W x) (e.symm l).1 j‖ ^ (2 : ℝ))
            (fun j _ ↦ by positivity) (Finset.mem_univ (e.symm l).2)
        exact h1.trans (Finset.single_le_sum
          (f := fun i : B ↦ ∑ j : B, ‖CFC.sqrt (W x) i j‖ ^ (2 : ℝ))
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) (Finset.mem_univ (e.symm l).1))
      have hre : |(CFC.sqrt (W x) (e.symm l).1 (e.symm l).2).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans hentry
      have him : |(CFC.sqrt (W x) (e.symm l).1 (e.symm l).2).im| ≤ 1 :=
        (Complex.abs_im_le_norm _).trans hentry
      exact ⟨abs_le.mp hre, abs_le.mp him⟩
    · ext i j
      simp [Φ, f]
  exact (Metric.upperBoxDim_mono hsub).trans_lt
    ((upperBoxDim_image_le_of_lipschitzOnWith hΦ_lip).trans_lt (upperBoxDim_pi_Icc_lt_top k))

/-- The lower box-counting dimension of $\sqrt{\widetilde{\mathcal{X}}}$ in the Frobenius norm is
strictly finite. -/
theorem IsCQChannel.lowerBoxDim_sqrtOutputStateSet_lt_top {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) :
    Metric.lowerBoxDim (sqrtOutputStateSet W) < ⊤ :=
  (Metric.lowerBoxDim_le_upperBoxDim _).trans_lt hW.upperBoxDim_sqrtOutputStateSet_lt_top

/-- The square-root output state space $\sqrt{\widetilde{\mathcal{X}}}$ of any cq-channel is
totally bounded in the Frobenius norm. -/
theorem IsCQChannel.totallyBounded_sqrtOutputStateSet {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) :
    TotallyBounded (sqrtOutputStateSet W) :=
  (Metric.hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top.mpr
    hW.upperBoxDim_sqrtOutputStateSet_lt_top).totallyBounded

/-- For any cq-channel $W$,
$\underline{d}_M(\sqrt{\widetilde{\mathcal{X}}}) \le
\overline{d}_M(\sqrt{\widetilde{\mathcal{X}}})$. -/
theorem IsCQChannel.lowerMinkowskiDim_le_upperMinkowskiDim {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) :
    lowerMinkowskiDim (sqrtOutputStateSet W) ≤ upperMinkowskiDim (sqrtOutputStateSet W) :=
  ENNReal.toReal_mono hW.upperBoxDim_sqrtOutputStateSet_lt_top.ne
    (Metric.lowerBoxDim_le_upperBoxDim _)

/-! ### 3. DI Rates, `BddAbove`, and Superlinear DI Capacities -/

/-- Relaxing error thresholds $\lambda_1 \le \lambda_1'$ and $\lambda_2 \le \lambda_2'$ preserves
valid DI codes. -/
def DICode.mono_errors {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} {n N : ℕ} {lam₁ lam₂ lam₁' lam₂' : ℝ}
    (code : DICode W n N lam₁ lam₂) (h₁ : lam₁ ≤ lam₁') (h₂ : lam₂ ≤ lam₂') :
    DICode W n N lam₁' lam₂' where
  u := code.u
  E := code.E
  effect := code.effect
  typeI_le j := (sub_le_sub_left h₁ 1).trans (code.typeI_le j)
  typeII_le j k hjk := (code.typeII_le j k hjk).trans h₂

/-- When $\lambda_1 + \lambda_2 < 1$, the set of achievable DI code sizes
$\{N : \mathbb{N} \mid \mathrm{Nonempty}\,(\mathrm{DICode}\,W\,n\,N\,\lambda_1\,\lambda_2)\}$ is
bounded above for every blocklength $n \in \mathbb{N}$. -/
theorem IsCQChannel.bddAbove_diCode_set {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ + lam₂ < 1) :
    BddAbove {N : ℕ | Nonempty (DICode W n N lam₁ lam₂)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun N ⟨code⟩ ↦ ?_⟩
    by_contra! hgt
    let j0 : Fin N := ⟨0, by omega⟩
    let j1 : Fin N := ⟨1, by omega⟩
    have hjne : j0 ≠ j1 := by intro h; injection h with h; omega
    have hu_eq : code.u j0 = code.u j1 := Subsingleton.elim _ _
    have hI := code.typeI_le j0
    have hII := code.typeII_le j1 j0 hjne.symm
    rw [← hu_eq] at hII
    linarith
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    let ε : ℝ≥0 := Real.toNNReal ((1 - lam₁ - lam₂) / (4 * Real.sqrt n))
    have hε_pos : 0 < ε := Real.toNNReal_pos.mpr (div_pos (by linarith) (by positivity))
    have hε_lt : 2 * (ε : ℝ) < (1 - lam₁ - lam₂) / Real.sqrt n := by
      rw [Real.coe_toNNReal _ (div_nonneg (by linarith) (by positivity))]
      have hpos : 0 < (1 - lam₁ - lam₂) / Real.sqrt n := div_pos (by linarith) hsqrt_pos
      have hrew : (1 - lam₁ - lam₂) / (4 * Real.sqrt n) =
          ((1 - lam₁ - lam₂) / Real.sqrt n) / 4 := by ring
      linarith
    have hcov_fin : Metric.coveringNumber ε (sqrtOutputStateSet W) ≠ ⊤ :=
      coveringNumber_ne_top_of_totallyBounded hW.totallyBounded_sqrtOutputStateSet hε_pos
    refine ⟨((Metric.coveringNumber ε (sqrtOutputStateSet W)).toNat) ^ n, fun N ⟨code⟩ ↦ ?_⟩
    have hle := code.card_le_coveringNumber_pow hW hn hlam hε_lt
    rw [← ENat.natCast_toNat hcov_fin, ← Nat.cast_pow, Nat.cast_le] at hle
    exact hle

/-- When $\lambda_1 + \lambda_2 < 1$, the set of achievable simultaneous DI code sizes is bounded
above for every blocklength $n \in \mathbb{N}$. -/
theorem IsCQChannel.bddAbove_simDICode_set {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ + lam₂ < 1) :
    BddAbove {N : ℕ | Nonempty (SimultaneousDICode W n N lam₁ lam₂)} := by
  refine (hW.bddAbove_diCode_set n hlam).mono ?_
  rintro _ ⟨code⟩
  exact ⟨code.toDICode⟩

/-- For any blocklength $n \ge 1$, $\lambda_1 + \lambda_2 < 1$, and radius $\varepsilon$ satisfying
$2\varepsilon < (1 - \lambda_1 - \lambda_2)/\sqrt{n}$, the maximum DI code size satisfies
$(N_{\mathrm{DI}}(n, \lambda_1, \lambda_2) : \mathbb{N}_\infty) \le
(\mathrm{Metric.coveringNumber}\,\varepsilon\,(\mathrm{sqrtOutputStateSet}\,W))^n$. -/
theorem IsCQChannel.maxDICodeSize_le_coveringNumber_pow {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {n : ℕ} (hn : 0 < n) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ + lam₂ < 1) {ε : ℝ≥0}
    (hε_lt : 2 * (ε : ℝ) < (1 - lam₁ - lam₂) / Real.sqrt n) :
    (maxDICodeSize W n lam₁ lam₂ : ℕ∞) ≤
      (Metric.coveringNumber ε (sqrtOutputStateSet W)) ^ n := by
  by_cases htop : Metric.coveringNumber ε (sqrtOutputStateSet W) = ⊤
  · rw [htop, ENat.top_pow hn.ne']; exact le_top
  · rw [← ENat.natCast_toNat htop, ← Nat.cast_pow, Nat.cast_le, maxDICodeSize_def]
    rcases Set.eq_empty_or_nonempty {N : ℕ | Nonempty (DICode W n N lam₁ lam₂)} with hemp | hne
    · rw [hemp, csSup_empty]; exact Nat.zero_le _
    · refine csSup_le hne fun N ⟨code⟩ ↦ ?_
      have hle := code.card_le_coveringNumber_pow hW hn hlam hε_lt
      rwa [← ENat.natCast_toNat htop, ← Nat.cast_pow, Nat.cast_le] at hle

/-- The finite-blocklength superlinear ($n \log_2 n$) DI rate
$\frac{\log_2 N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n}$. -/
def diRate {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (lam₁ lam₂ : ℝ) : ℝ :=
  Real.logb 2 (maxDICodeSize W n lam₁ lam₂ : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ))

/-- Definitional expansion of `diRate`. -/
theorem diRate_def {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (lam₁ lam₂ : ℝ) :
    diRate W n lam₁ lam₂ =
      Real.logb 2 (maxDICodeSize W n lam₁ lam₂ : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) := rfl

private lemma logb_two_natCast_nonneg (m : ℕ) : 0 ≤ Real.logb 2 (m : ℝ) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · exact Real.logb_nonneg one_lt_two (by exact_mod_cast hm)

/-- The finite-blocklength DI rate `diRate W n lam₁ lam₂` is always nonnegative. -/
theorem diRate_nonneg {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (lam₁ lam₂ : ℝ) :
    0 ≤ diRate W n lam₁ lam₂ :=
  div_nonneg (logb_two_natCast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg n) (logb_two_natCast_nonneg n))

/-- The finite-blocklength superlinear simultaneous DI rate
$\frac{\log_2 N_{\mathrm{DI}}^{\mathrm{sim}}(n, \lambda_1, \lambda_2)}{n \log_2 n}$. -/
def simDIRate {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (lam₁ lam₂ : ℝ) : ℝ :=
  Real.logb 2 (maxSimDICodeSize W n lam₁ lam₂ : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ))

/-- Definitional expansion of `simDIRate`. -/
theorem simDIRate_def {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (lam₁ lam₂ : ℝ) :
    simDIRate W n lam₁ lam₂ =
      Real.logb 2 (maxSimDICodeSize W n lam₁ lam₂ : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) := rfl

/-- The finite-blocklength simultaneous DI rate `simDIRate W n lam₁ lam₂` is always nonnegative. -/
theorem simDIRate_nonneg {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (lam₁ lam₂ : ℝ) :
    0 ≤ simDIRate W n lam₁ lam₂ :=
  div_nonneg (logb_two_natCast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg n) (logb_two_natCast_nonneg n))

/-- The **slightly superlinear DI capacity** $\dot{C}_{\mathrm{DI}}(W)$ (Section I):
$$\dot{C}_{\mathrm{DI}}(W) :=
  \inf_{\lambda_1, \lambda_2 > 0,\, \lambda_1 + \lambda_2 < 1}
  \liminf_{n \to \infty} \frac{\log_2 N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n}.$$ -/
def superlinearDICapacity {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) : ℝ :=
  sInf {R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
    R = liminf (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop}

/-- Definitional expansion of `superlinearDICapacity`. -/
theorem superlinearDICapacity_def {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) :
    superlinearDICapacity W =
      sInf {R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
        R = liminf (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop} := rfl

/-- The **slightly superlinear simultaneous DI capacity** $\dot{C}_{\mathrm{DI}}^{\mathrm{sim}}(W)$
(Section I). -/
def superlinearSimDICapacity {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) : ℝ :=
  sInf {R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
    R = liminf (fun n : ℕ ↦ simDIRate W n lam₁ lam₂) atTop}

/-- Definitional expansion of `superlinearSimDICapacity`. -/
theorem superlinearSimDICapacity_def {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) :
    superlinearSimDICapacity W =
      sInf {R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
        R = liminf (fun n : ℕ ↦ simDIRate W n lam₁ lam₂) atTop} := rfl

/-- The **slightly superlinear optimistic DI capacity** $\dot{C}_{\mathrm{DI}}^{\mathrm{opt}}(W)$
(Section IV, Theorem IV.4):
$$\dot{C}_{\mathrm{DI}}^{\mathrm{opt}}(W) :=
  \inf_{\substack{\lambda_1, \lambda_2 > 0 \\ \lambda_1 + \lambda_2 < 1}}
  \limsup_{n \to \infty} \frac{\log_2 N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n}.$$ -/
def optimisticDICapacity {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) : ℝ :=
  sInf {R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
    R = limsup (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop}

/-- Definitional expansion of `optimisticDICapacity`. -/
theorem optimisticDICapacity_def {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) :
    optimisticDICapacity W =
      sInf {R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
        R = limsup (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop} := rfl

/-! ### 4. Converse Upper Bounds for Pessimistic and Optimistic DI Capacities -/

private lemma diRate_le_of_coveringNumber_le {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {n : ℕ} (hn : 2 ≤ n) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ + lam₂ < 1) {ε C s : ℝ≥0}
    (hε_lt : 2 * (ε : ℝ) < (1 - lam₁ - lam₂) / Real.sqrt n)
    (hcov : (Metric.coveringNumber ε (sqrtOutputStateSet W) : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)))
    {c : ℝ} (hc_pos : 0 < c) (hε_ge : c / Real.sqrt n ≤ (ε : ℝ)) :
    diRate W n lam₁ lam₂ ≤
      (1 / 2 : ℝ) * (s : ℝ) +
        Real.logb 2 (max ((C : ℝ) * c⁻¹ ^ (s : ℝ)) 1) / Real.logb 2 (n : ℝ) := by
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_real_pos
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast hn)
  let K : ℝ := max ((C : ℝ) * c⁻¹ ^ (s : ℝ)) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hcov_fin : Metric.coveringNumber ε (sqrtOutputStateSet W) ≠ ⊤ :=
    fun htop ↦ ENNReal.coe_ne_top (top_le_iff.mp (htop ▸ hcov))
  have hM_le : (maxDICodeSize W n lam₁ lam₂ : ℕ∞) ≤
      (Metric.coveringNumber ε (sqrtOutputStateSet W)) ^ n :=
    hW.maxDICodeSize_le_coveringNumber_pow hn_pos hlam hε_lt
  rw [← ENat.natCast_toNat hcov_fin, ← Nat.cast_pow, Nat.cast_le] at hM_le
  have hcov_real : ((Metric.coveringNumber ε (sqrtOutputStateSet W)).toNat : ℝ) ≤
      K * (n : ℝ) ^ ((1 / 2 : ℝ) * (s : ℝ)) := by
    have h1 : (((Metric.coveringNumber ε (sqrtOutputStateSet W)).toNat : ℕ∞) : ℝ≥0∞) ≤
        ↑(C * ε⁻¹ ^ (s : ℝ)) := by
      simpa only [ENat.natCast_toNat hcov_fin] using hcov
    rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at h1
    push_cast at h1
    have hinv_le : (ε : ℝ)⁻¹ ≤ c⁻¹ * Real.sqrt n := by
      have hdiv_pos : 0 < c / Real.sqrt n := div_pos hc_pos hsqrt_pos
      have h2 := inv_anti₀ hdiv_pos hε_ge
      rwa [inv_div, div_eq_inv_mul] at h2
    have hrpow_le :
        ((ε : ℝ)⁻¹) ^ (s : ℝ) ≤ (c⁻¹ ^ (s : ℝ)) * (n : ℝ) ^ ((1 / 2 : ℝ) * (s : ℝ)) := by
      calc ((ε : ℝ)⁻¹) ^ (s : ℝ)
          ≤ (c⁻¹ * Real.sqrt n) ^ (s : ℝ) :=
            Real.rpow_le_rpow (inv_nonneg.mpr (NNReal.coe_nonneg ε)) hinv_le s.coe_nonneg
        _ = c⁻¹ ^ (s : ℝ) * (Real.sqrt n) ^ (s : ℝ) :=
            Real.mul_rpow (inv_nonneg.mpr hc_pos.le) hsqrt_pos.le
        _ = c⁻¹ ^ (s : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ) * (s : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_real_pos.le]
    calc ((Metric.coveringNumber ε (sqrtOutputStateSet W)).toNat : ℝ)
        ≤ (C : ℝ) * ((ε : ℝ)⁻¹) ^ (s : ℝ) := h1
      _ ≤ (C : ℝ) * (c⁻¹ ^ (s : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ) * (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hrpow_le C.coe_nonneg
      _ = ((C : ℝ) * c⁻¹ ^ (s : ℝ)) * (n : ℝ) ^ ((1 / 2 : ℝ) * (s : ℝ)) := by ring
      _ ≤ K * (n : ℝ) ^ ((1 / 2 : ℝ) * (s : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_real_pos.le _)
  rcases (maxDICodeSize W n lam₁ lam₂).eq_zero_or_pos with h0 | hpos
  · rw [diRate_def, h0, Nat.cast_zero, Real.logb_zero, zero_div]
    exact add_nonneg (mul_nonneg (by norm_num) s.coe_nonneg)
      (div_nonneg (Real.logb_nonneg one_lt_two hK1) hlogn_pos.le)
  · have hM_real : (maxDICodeSize W n lam₁ lam₂ : ℝ) ≤
        (K * (n : ℝ) ^ ((1 / 2 : ℝ) * (s : ℝ))) ^ n := by
      calc (maxDICodeSize W n lam₁ lam₂ : ℝ)
          ≤ (((Metric.coveringNumber ε (sqrtOutputStateSet W)).toNat : ℝ)) ^ n := by
            exact_mod_cast hM_le
        _ ≤ (K * (n : ℝ) ^ ((1 / 2 : ℝ) * (s : ℝ))) ^ n :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hcov_real n
    have hlog_le :
        Real.logb 2 (maxDICodeSize W n lam₁ lam₂ : ℝ) ≤
          (n : ℝ) * (Real.logb 2 K + ((1 / 2 : ℝ) * (s : ℝ)) * Real.logb 2 (n : ℝ)) := by
      have hbase_pos : 0 < K * (n : ℝ) ^ ((1 / 2 : ℝ) * (s : ℝ)) :=
        mul_pos hK_pos (Real.rpow_pos_of_pos hn_real_pos _)
      calc Real.logb 2 (maxDICodeSize W n lam₁ lam₂ : ℝ)
          ≤ Real.logb 2 ((K * (n : ℝ) ^ ((1 / 2 : ℝ) * (s : ℝ))) ^ n) :=
            Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hpos) hM_real
        _ = (n : ℝ) * Real.logb 2 (K * (n : ℝ) ^ ((1 / 2 : ℝ) * (s : ℝ))) := by
            rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hbase_pos]
        _ = (n : ℝ) * (Real.logb 2 K + ((1 / 2 : ℝ) * (s : ℝ)) * Real.logb 2 (n : ℝ)) := by
            rw [Real.logb_mul hK_pos.ne' (Real.rpow_pos_of_pos hn_real_pos _).ne',
              Real.logb_rpow_eq_mul_logb_of_pos hn_real_pos]
    rw [diRate_def, div_le_iff₀ (mul_pos hn_real_pos hlogn_pos)]
    calc Real.logb 2 (maxDICodeSize W n lam₁ lam₂ : ℝ)
        ≤ (n : ℝ) * (Real.logb 2 K + ((1 / 2 : ℝ) * (s : ℝ)) * Real.logb 2 (n : ℝ)) := hlog_le
      _ = ((1 / 2 : ℝ) * (s : ℝ) + Real.logb 2 K / Real.logb 2 (n : ℝ)) *
            ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
          field_simp [hlogn_pos.ne']; ring

/-- For any real constants $a, b$, $a + b / \log_2 n \to a$ as $n \to \infty$. -/
theorem tendsto_add_div_logb_nat (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ a + b / Real.logb 2 (n : ℝ)) atTop (𝓝 a) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop := by
    simp only [Real.logb]
    exact (Tendsto.atTop_div_const (Real.log_pos one_lt_two))
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog)

private lemma eventually_diRate_le_of_hasBoxScaling {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {lam₁ lam₂ : ℝ} (hlam : lam₁ + lam₂ < 1)
    {C s : ℝ≥0} (hC : Metric.HasBoxScaling C s (sqrtOutputStateSet W)) :
    ∀ᶠ n : ℕ in atTop,
      diRate W n lam₁ lam₂ ≤
        (1 / 2 : ℝ) * (s : ℝ) +
          Real.logb 2 (max ((C : ℝ) * ((1 - lam₁ - lam₂) / 4)⁻¹ ^ (s : ℝ)) 1) /
            Real.logb 2 (n : ℝ) := by
  let c : ℝ := (1 - lam₁ - lam₂) / 4
  have hc_pos : 0 < c := div_pos (by linarith) (by norm_num)
  filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil (c ^ 2) + 1))] with n hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hceil_le : Nat.ceil (c ^ 2) ≤ n := by
    have := (le_max_right 2 (Nat.ceil (c ^ 2) + 1)).trans hn; omega
  have hsqrt_ge : c ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq hc_pos.le]
    exact Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast hceil_le))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  let ε : ℝ≥0 := Real.toNNReal (c / Real.sqrt n)
  have hε0 : 0 < ε := Real.toNNReal_pos.mpr (div_pos hc_pos hsqrt_pos)
  have hε1 : ε ≤ 1 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_pos hc_pos hsqrt_pos).le, NNReal.coe_one]
    exact (div_le_one hsqrt_pos).mpr hsqrt_ge
  have hε_lt : 2 * (ε : ℝ) < (1 - lam₁ - lam₂) / Real.sqrt n := by
    rw [Real.coe_toNNReal _ (div_pos hc_pos hsqrt_pos).le]
    have hpos : 0 < (1 - lam₁ - lam₂) / Real.sqrt n := div_pos (by linarith) hsqrt_pos
    have hrew : c / Real.sqrt n = ((1 - lam₁ - lam₂) / Real.sqrt n) / 4 := by dsimp [c]; ring
    linarith
  exact diRate_le_of_coveringNumber_le hW hn2 hlam hε_lt (hC.2 hε0 hε1) hc_pos
    (by rw [Real.coe_toNNReal _ (div_pos hc_pos hsqrt_pos).le])

/-- When $\lambda_1 + \lambda_2 < 1$, the sequence `diRate W · lam₁ lam₂` is eventually bounded
above as $n \to \infty$. -/
theorem IsCQChannel.isBoundedUnder_diRate {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {lam₁ lam₂ : ℝ} (hlam : lam₁ + lam₂ < 1) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ diRate W n lam₁ lam₂) := by
  obtain ⟨s, _, C, hC⟩ :=
    Metric.exists_hasBoxScaling_of_upperBoxDim_lt hW.upperBoxDim_sqrtOutputStateSet_lt_top
  exact ((tendsto_add_div_logb_nat _ _).isBoundedUnder_le).mono_le
    (eventually_diRate_le_of_hasBoxScaling hW hlam hC)

/-- For any cq-channel $W$ and any $\lambda_1, \lambda_2 > 0$ with $\lambda_1 + \lambda_2 < 1$,
$$\dot{C}_{\mathrm{DI}}(W) \le
  \liminf_{n \to \infty} \frac{\log_2 N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n}.$$ -/
theorem superlinearDICapacity_le_liminf_diRate {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam : lam₁ + lam₂ < 1) :
    superlinearDICapacity W ≤ liminf (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop := by
  refine csInf_le ⟨0, ?_⟩ ⟨lam₁, hlam₁, lam₂, hlam₂, hlam, rfl⟩
  rintro R ⟨l₁, _, l₂, _, hl, rfl⟩
  exact le_liminf_of_le (hW.isBoundedUnder_diRate hl).isCoboundedUnder_ge
    (Eventually.of_forall fun n ↦ diRate_nonneg W n l₁ l₂)

/-- For any cq-channel $W$ and any $\lambda_1, \lambda_2 > 0$ with $\lambda_1 + \lambda_2 < 1$,
$$\dot{C}_{\mathrm{DI}}^{\mathrm{opt}}(W) \le
  \limsup_{n \to \infty} \frac{\log_2 N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n}.$$ -/
theorem optimisticDICapacity_le_limsup_diRate {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam : lam₁ + lam₂ < 1) :
    optimisticDICapacity W ≤ limsup (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop := by
  refine csInf_le ⟨0, ?_⟩ ⟨lam₁, hlam₁, lam₂, hlam₂, hlam, rfl⟩
  rintro R ⟨l₁, _, l₂, _, hl, rfl⟩
  exact le_limsup_of_frequently_le (Frequently.of_forall fun n ↦ diRate_nonneg W n l₁ l₂)
    (hW.isBoundedUnder_diRate hl)

/-- **Optimistic Converse Bound** (Theorem IV.4 upper bound): for any cq-channel $W$ and any
$\lambda_1, \lambda_2$ with $\lambda_1 + \lambda_2 < 1$,
$$\limsup_{n \to \infty} \frac{\log_2 N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n} \le
  \frac{1}{2} \overline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right).$$ -/
theorem limsup_diRate_le_half_upperMinkowskiDim {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {lam₁ lam₂ : ℝ} (hlam : lam₁ + lam₂ < 1) :
    limsup (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop ≤
      (1 / 2 : ℝ) * upperMinkowskiDim (sqrtOutputStateSet W) := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  have hlt :
      Metric.upperBoxDim (sqrtOutputStateSet W) <
        ENNReal.ofReal (upperMinkowskiDim (sqrtOutputStateSet W) + η) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hW.upperBoxDim_sqrtOutputStateSet_lt_top.ne,
      ← upperMinkowskiDim_def]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos (upperMinkowskiDim_nonneg _) hη)).mpr (by linarith)
  obtain ⟨s, hs_lt, C, hC⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt hlt
  have hs_real : (s : ℝ) < upperMinkowskiDim (sqrtOutputStateSet W) + η :=
    ENNReal.coe_lt_ofReal.mp hs_lt
  have hlim_le :
      limsup (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop ≤ (1 / 2 : ℝ) * (s : ℝ) := by
    rw [← (tendsto_add_div_logb_nat ((1 / 2 : ℝ) * (s : ℝ))
      (Real.logb 2 (max ((C : ℝ) * ((1 - lam₁ - lam₂) / 4)⁻¹ ^ (s : ℝ)) 1))).limsup_eq]
    exact limsup_le_limsup (eventually_diRate_le_of_hasBoxScaling hW hlam hC)
      (isCoboundedUnder_le_of_le atTop fun n ↦ diRate_nonneg W n lam₁ lam₂)
      ((tendsto_add_div_logb_nat _ _).isBoundedUnder_le)
  linarith

/-- **Pessimistic Converse Bound** (Theorem IV.2 upper bound): for any cq-channel $W$ and any
$\lambda_1, \lambda_2$ with $\lambda_1 + \lambda_2 < 1$,
$$\liminf_{n \to \infty} \frac{\log_2 N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n} \le
  \frac{1}{2} \underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right).$$ -/
theorem liminf_diRate_le_half_lowerMinkowskiDim {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {lam₁ lam₂ : ℝ} (hlam : lam₁ + lam₂ < 1) :
    liminf (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop ≤
      (1 / 2 : ℝ) * lowerMinkowskiDim (sqrtOutputStateSet W) := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  have hlt :
      Metric.lowerBoxDim (sqrtOutputStateSet W) <
        ENNReal.ofReal (lowerMinkowskiDim (sqrtOutputStateSet W) + η) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hW.lowerBoxDim_sqrtOutputStateSet_lt_top.ne,
      ← lowerMinkowskiDim_def]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos (lowerMinkowskiDim_nonneg _) hη)).mpr (by linarith)
  obtain ⟨s, hs_lt, C, hC⟩ := Metric.exists_hasLowerBoxScaling_of_lowerBoxDim_lt hlt
  have hs_real : (s : ℝ) < lowerMinkowskiDim (sqrtOutputStateSet W) + η :=
    ENNReal.coe_lt_ofReal.mp hs_lt
  let a : ℝ := (1 - lam₁ - lam₂) / 4
  have ha_pos : 0 < a := div_pos (by linarith) (by norm_num)
  let c : ℝ := a / 2
  have hc_pos : 0 < c := half_pos ha_pos
  let K : ℝ := max ((C : ℝ) * c⁻¹ ^ (s : ℝ)) 1
  have hfreq : ∃ᶠ n : ℕ in atTop,
      diRate W n lam₁ lam₂ ≤ (1 / 2 : ℝ) * (s : ℝ) + η / 4 := by
    rw [Filter.frequently_atTop]
    intro N₀
    let N₁ : ℕ := max (max N₀ 4) (Nat.ceil ((2 : ℝ) ^ (4 * Real.logb 2 K / η)) + 1)
    let δ : ℝ≥0 := Real.toNNReal (a / Real.sqrt (N₁ + 1 : ℝ))
    have hδ_pos : 0 < δ :=
      Real.toNNReal_pos.mpr (div_pos ha_pos (Real.sqrt_pos.mpr (by positivity)))
    obtain ⟨ε, hε0, hεδ, hcov⟩ := hC.2 hδ_pos
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε0
    have hε_le : (ε : ℝ) ≤ a / Real.sqrt (N₁ + 1 : ℝ) := by
      have h := NNReal.coe_le_coe.mpr hεδ
      rwa [Real.coe_toNNReal _ (div_pos ha_pos (Real.sqrt_pos.mpr (by positivity))).le] at h
    let m : ℝ := a / (ε : ℝ)
    have hm_pos : 0 < m := div_pos ha_pos hε_pos
    have hm_ge : Real.sqrt (N₁ + 1 : ℝ) ≤ m :=
      (le_div_iff₀ hε_pos).mpr
        ((mul_comm _ _).trans_le ((le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hε_le))
    have hm_sq_ge : (N₁ : ℝ) + 1 ≤ m ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm_ge 2
      rwa [Real.sq_sqrt (by positivity)] at this
    let n : ℕ := ⌊m ^ 2⌋₊
    have hN₁_le_n : N₁ ≤ n := Nat.le_floor (by linarith)
    have hN₀_le_n : N₀ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hN₁_le_n
    have hn4 : 4 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hN₁_le_n
    have hn2 : 2 ≤ n := by omega
    have hn_le_msq : (n : ℝ) ≤ m ^ 2 := Nat.floor_le (by positivity)
    have hmsq_le_2n : m ^ 2 ≤ 2 * (n : ℝ) := by
      have hlt1 := Nat.lt_floor_add_one (m ^ 2)
      have hn4_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    have hsqrt_n_le_m : Real.sqrt n ≤ m := by
      rw [← Real.sqrt_sq hm_pos.le]; exact Real.sqrt_le_sqrt hn_le_msq
    have hm_le_2sqrt_n : m ≤ 2 * Real.sqrt n := by
      have : m ^ 2 ≤ (2 * Real.sqrt n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this
    have hε_lt : 2 * (ε : ℝ) < (1 - lam₁ - lam₂) / Real.sqrt n := by
      have h1 : (ε : ℝ) * Real.sqrt n ≤ a := (le_div_iff₀' hε_pos).mp hsqrt_n_le_m
      have h2 : (ε : ℝ) ≤ a / Real.sqrt n :=
        (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr h1
      have ha_lt : 2 * a < 1 - lam₁ - lam₂ := by dsimp [a]; linarith
      calc 2 * (ε : ℝ)
          ≤ 2 * (a / Real.sqrt n) := by linarith
        _ = (2 * a) / Real.sqrt n := by ring
        _ < (1 - lam₁ - lam₂) / Real.sqrt n :=
            div_lt_div_of_pos_right ha_lt (Real.sqrt_pos.mpr (by positivity))
    have hε_ge : c / Real.sqrt n ≤ (ε : ℝ) := by
      have h1 : a ≤ (ε : ℝ) * (2 * Real.sqrt n) := (div_le_iff₀' hε_pos).mp hm_le_2sqrt_n
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      dsimp [c]; linarith
    have hrate := diRate_le_of_coveringNumber_le hW hn2 hlam hε_lt hcov hc_pos hε_ge
    have hn_gt_pow : (2 : ℝ) ^ (4 * Real.logb 2 K / η) < (n : ℝ) := by
      have hceil : Nat.ceil ((2 : ℝ) ^ (4 * Real.logb 2 K / η)) < n :=
        lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hN₁_le_n)
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hceil)
    have hlogn_gt : 4 * Real.logb 2 K / η < Real.logb 2 (n : ℝ) := by
      have := Real.logb_lt_logb one_lt_two (by positivity) hn_gt_pow
      rwa [Real.logb_rpow two_pos one_lt_two.ne'] at this
    have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast hn2)
    have hdiv_lt : Real.logb 2 K / Real.logb 2 (n : ℝ) < η / 4 := by
      have h1 := (div_lt_iff₀ hη).mp hlogn_gt
      rw [div_lt_iff₀ hlogn_pos]
      linarith
    exact ⟨n, hN₀_le_n, hrate.trans (by linarith)⟩
  have hlim_le :
      liminf (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop ≤ (1 / 2 : ℝ) * (s : ℝ) + η / 4 :=
    liminf_le_of_frequently_le hfreq
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n ↦ diRate_nonneg W n lam₁ lam₂))
  linarith

end Papers.arxiv_2504_20991
