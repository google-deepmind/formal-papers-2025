module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borna Khodabandeh, Amirabbas Afzali,
   Amirhossein Afsharrad, Seyed Shahabeddin Mousavi, Sanjay Lall, Sajjad Amini, Seyed-Mohsen
   Moosavi-Dezfooli, "LORE: Lagrangian-Optimized Robust Embeddings for Visual Encoders",
   arXiv:2505.18884 (v2), https://arxiv.org/abs/2505.18884v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2505_18884.Basic

/-!
# Suboptimality Gap and Monotonicity for Fidelity-Constrained Robust Embeddings

This module formalizes the suboptimality gap bound and its monotonicity
in the fidelity tolerance $\rho$ for LORE
("Lagrangian-Optimized Robust Embeddings for Visual Encoders", `arXiv:2505.18884v2`):

1. **Geometry and uniform first-argument Lipschitzness**: $\ell_2$-norm bound on `lInfBall`
   (`norm_le_sqrt_mul_of_mem_lInfBall`), uniform first-argument Lipschitz predicate
   `IsFirstArgLipschitz`, and pointwise `BddAbove` for adversarial suprema of Lipschitz encoders
   (`bddAbove_pointwiseAdvLoss_of_lipschitz`).
2. **Adversarial and clean loss perturbation bounds**: pointwise and expected bounds under
   `IsFirstArgLipschitz` (`abs_pointwiseAdvLoss_sub_le`, `abs_pointwiseAdvLoss_sub_le_of_lipschitz`,
   `abs_cleanLoss_sub_le`, `abs_expectedAdvLoss_sub_le`, `abs_expectedAdvLoss_sub_le_add`).
3. **Suboptimality gap and monotonicity in $\rho$**: the repaired suboptimality bound carrying the
   explicit Lipschitz factor $L_d$ of $d(\cdot, c)$ (`suboptimality_repaired`,
   `suboptimality_unit_lipschitz`, `suboptimality_optVal_repaired`), and monotonicity of the
   suboptimality gap in $\rho$ (`suboptimality_antitone_in_rho`).
4. **Non-vacuity and source erratum witness**: concrete non-trivial witness satisfying all
   hypotheses of `suboptimality_repaired` with strict positive gap (`exists_suboptimality_witness`),
   together with a counterexample demonstrating that omitting the factor $L_d$ falsifies the
   stated upper bound when $L_d > 1$ (`not_suboptimality_without_Ld`).

## Main declarations

* `Papers.arxiv_2505_18884.norm_le_sqrt_mul_of_mem_lInfBall`
* `Papers.arxiv_2505_18884.IsFirstArgLipschitz`,
  `Papers.arxiv_2505_18884.isFirstArgLipschitz_def`,
  `Papers.arxiv_2505_18884.isFirstArgLipschitz_iff`,
  `Papers.arxiv_2505_18884.isFirstArgLipschitz_norm_dist`
* `Papers.arxiv_2505_18884.bddAbove_pointwiseAdvLoss_of_lipschitz`,
  `Papers.arxiv_2505_18884.lipschitzWith_sub`
* `Papers.arxiv_2505_18884.abs_pointwiseAdvLoss_sub_le`,
  `Papers.arxiv_2505_18884.abs_pointwiseAdvLoss_sub_le_of_lipschitz`,
  `Papers.arxiv_2505_18884.abs_cleanLoss_sub_le`,
  `Papers.arxiv_2505_18884.abs_expectedAdvLoss_sub_le`,
  `Papers.arxiv_2505_18884.abs_expectedAdvLoss_sub_le_add`
* `Papers.arxiv_2505_18884.suboptimality_repaired`,
  `Papers.arxiv_2505_18884.suboptimality_unit_lipschitz`,
  `Papers.arxiv_2505_18884.suboptimality_optVal_repaired`,
  `Papers.arxiv_2505_18884.suboptimality_antitone_in_rho`
* `Papers.arxiv_2505_18884.exists_suboptimality_witness`,
  `Papers.arxiv_2505_18884.not_suboptimality_without_Ld`

## Formalization Notes

In `arXiv:2505.18884v2`, Theorem 6.2 (`sec/experiment.tex:171-187`) omits the first-argument
Lipschitz constant $L_d$ of the dissimilarity function $d(\cdot, \phi_0(x))$ from the upper bound on
$R_\rho - R$ (setting $L_d = 1$ "for brevity" in Appendix A, `sec/appendix.tex:54`, even though
Assumption 6.1 allows arbitrary $L_d$). The theorem `not_suboptimality_without_Ld` gives a concrete
counterexample with $L_d = 2$, `suboptimality_repaired` proves the sharp bound with explicit $L_d$,
and `suboptimality_unit_lipschitz` records the $L_d = 1$ specialization.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2505_18884

/-! ### 1. Geometry of lInfBall and First-Argument Lipschitzness -/
section LipschitzGeometry

/-- Every vector $\delta$ in the closed $\ell_\infty$ ball of radius $\varepsilon \ge 0$ in
$\mathbb{R}^k$ satisfies $\|\delta\|_2 \le \sqrt{k}\,\varepsilon$. -/
theorem norm_le_sqrt_mul_of_mem_lInfBall {k : ℕ} {ε : ℝ} {δ : EuclideanSpace ℝ (Fin k)}
    (hδ : δ ∈ lInfBall k ε) (hε : 0 ≤ ε) :
    ‖δ‖ ≤ √(k : ℝ) * ε := by
  have hcoord : ∀ i : Fin k, |δ i| ≤ ε := mem_lInfBall_iff.mp hδ
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin k, ‖δ i‖ ^ 2 ≤ (√(k : ℝ) * ε) ^ 2 := by
    calc ∑ i : Fin k, ‖δ i‖ ^ 2
        ≤ ∑ _i : Fin k, ε ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (δ i), hcoord i]) (hcoord i)
      _ = (k : ℝ) * ε ^ 2 := by simp
      _ = (√(k : ℝ) * ε) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hε))

/-- Uniform first-argument Lipschitz condition:
$|d(u_1, c) - d(u_2, c)| \le L_d \|u_1 - u_2\|$ for all $u_1, u_2, c \in Y$. -/
def IsFirstArgLipschitz {Y : Type*} [NormedAddCommGroup Y] (d : Y → Y → ℝ) (L_d : ℝ) : Prop :=
  ∀ u₁ u₂ c, |d u₁ c - d u₂ c| ≤ L_d * ‖u₁ - u₂‖

/-- Definitional expansion of `IsFirstArgLipschitz`. -/
lemma isFirstArgLipschitz_def {Y : Type*} [NormedAddCommGroup Y] (d : Y → Y → ℝ) (L_d : ℝ) :
    IsFirstArgLipschitz d L_d ↔ ∀ u₁ u₂ c, |d u₁ c - d u₂ c| ≤ L_d * ‖u₁ - u₂‖ := Iff.rfl

/-- Characterization of `IsFirstArgLipschitz`. -/
@[grind =] theorem isFirstArgLipschitz_iff {Y : Type*} [NormedAddCommGroup Y]
    {d : Y → Y → ℝ} {L_d : ℝ} :
    IsFirstArgLipschitz d L_d ↔ ∀ u₁ u₂ c, |d u₁ c - d u₂ c| ≤ L_d * ‖u₁ - u₂‖ := Iff.rfl

/-- The norm distance $(u, c) \mapsto \|u - c\|$ is $1$-Lipschitz in its first argument. -/
theorem isFirstArgLipschitz_norm_dist {Y : Type*} [NormedAddCommGroup Y] :
    IsFirstArgLipschitz (fun u c : Y ↦ ‖u - c‖) 1 := by
  intro u₁ u₂ c
  rw [one_mul]
  calc |‖u₁ - c‖ - ‖u₂ - c‖|
      ≤ ‖(u₁ - c) - (u₂ - c)‖ := abs_norm_sub_norm_le _ _
    _ = ‖u₁ - u₂‖ := by simp

/-- Scaling a first-argument $L_d$-Lipschitz dissimilarity by $c \ge 0$ yields a
first-argument $(c L_d)$-Lipschitz dissimilarity. -/
theorem isFirstArgLipschitz_const_mul {Y : Type*} [NormedAddCommGroup Y] {d : Y → Y → ℝ}
    {L_d c : ℝ} (hd : IsFirstArgLipschitz d L_d) (hc : 0 ≤ c) :
    IsFirstArgLipschitz (fun u v ↦ c * d u v) (c * L_d) := by
  intro u₁ u₂ v
  rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd u₁ u₂ v) hc

/-- For a Lipschitz encoder $\phi$ and a first-argument $L_d$-Lipschitz dissimilarity $d$,
the adversarial values over $\Delta \subseteq \ell_\infty(\varepsilon)$ are bounded above. -/
theorem bddAbove_pointwiseAdvLoss_of_lipschitz {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {d : Y → Y → ℝ} {L_d : ℝ} (hd : IsFirstArgLipschitz d L_d) (hLd : 0 ≤ L_d)
    {L : ℝ≥0} {φ : EuclideanSpace ℝ (Fin k) → Y} (hφ : LipschitzWith L φ)
    {Δ : Set (EuclideanSpace ℝ (Fin k))} {ε : ℝ} (hΔ : Δ ⊆ lInfBall k ε) (hε : 0 ≤ ε)
    (φ₀ : EuclideanSpace ℝ (Fin k) → Y) (x : EuclideanSpace ℝ (Fin k)) :
    BddAbove ((fun δ ↦ d (φ (x + δ)) (φ₀ x)) '' Δ) := by
  refine ⟨d (φ x) (φ₀ x) + L_d * ((L : ℝ) * (√(k : ℝ) * ε)), ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  have h1 : d (φ (x + δ)) (φ₀ x) - d (φ x) (φ₀ x) ≤ L_d * ‖φ (x + δ) - φ x‖ :=
    (le_abs_self _).trans (hd (φ (x + δ)) (φ x) (φ₀ x))
  have h2 : ‖φ (x + δ) - φ x‖ ≤ (L : ℝ) * ‖δ‖ := by
    simpa [dist_eq_norm, add_sub_cancel_left] using hφ.dist_le_mul (x + δ) x
  have h3 : ‖δ‖ ≤ √(k : ℝ) * ε := norm_le_sqrt_mul_of_mem_lInfBall (hΔ hδ) hε
  have h4 : L_d * ‖φ (x + δ) - φ x‖ ≤ L_d * ((L : ℝ) * (√(k : ℝ) * ε)) :=
    mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 L.coe_nonneg)) hLd
  linarith

/-- The difference of an $L_1$-Lipschitz map and an $L_2$-Lipschitz map into a normed group is
$(L_1 + L_2)$-Lipschitz. -/
theorem lipschitzWith_sub {X Y : Type*} [PseudoEMetricSpace X] [NormedAddCommGroup Y]
    {L₁ L₂ : ℝ≥0} {φ₁ φ₂ : X → Y} (h₁ : LipschitzWith L₁ φ₁) (h₂ : LipschitzWith L₂ φ₂) :
    LipschitzWith (L₁ + L₂) (fun x ↦ φ₁ x - φ₂ x) := by
  intro x y
  have hed : edist (φ₁ x - φ₂ x) (φ₁ y - φ₂ y) ≤ edist (φ₁ x) (φ₁ y) + edist (φ₂ x) (φ₂ y) := by
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa only [dist_eq_norm, sub_sub_sub_comm] using norm_sub_le (φ₁ x - φ₁ y) (φ₂ x - φ₂ y)
  calc edist (φ₁ x - φ₂ x) (φ₁ y - φ₂ y)
      ≤ edist (φ₁ x) (φ₁ y) + edist (φ₂ x) (φ₂ y) := hed
    _ ≤ L₁ * edist x y + L₂ * edist x y := add_le_add (h₁ x y) (h₂ x y)
    _ = ((L₁ + L₂ : ℝ≥0) : ℝ≥0∞) * edist x y := by rw [ENNReal.coe_add, add_mul]

end LipschitzGeometry

/-! ### 2. Pointwise, Clean, and Expected Adversarial Loss Bounds -/
section LossPerturbationBounds

private lemma pointwiseAdvLoss_sub_le {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {d : Y → Y → ℝ} {L_d : ℝ} (hd : IsFirstArgLipschitz d L_d) (hLd : 0 ≤ L_d)
    {Δ : Set (EuclideanSpace ℝ (Fin k))} (hΔ : Δ.Nonempty) {ε : ℝ}
    (hΔsub : Δ ⊆ lInfBall k ε) (hε : 0 ≤ ε)
    {L : ℝ≥0} {φ₁ φ₂ φ₀ : EuclideanSpace ℝ (Fin k) → Y}
    (hLip : LipschitzWith L (fun x ↦ φ₁ x - φ₂ x))
    {x : EuclideanSpace ℝ (Fin k)}
    (hbdd₂ : BddAbove ((fun δ ↦ d (φ₂ (x + δ)) (φ₀ x)) '' Δ)) :
    pointwiseAdvLoss d Δ φ₁ φ₀ x - pointwiseAdvLoss d Δ φ₂ φ₀ x ≤
      L_d * (√(k : ℝ) * (L : ℝ) * ε + ‖φ₁ x - φ₂ x‖) := by
  suffices h : pointwiseAdvLoss d Δ φ₁ φ₀ x ≤
      pointwiseAdvLoss d Δ φ₂ φ₀ x + L_d * (√(k : ℝ) * (L : ℝ) * ε + ‖φ₁ x - φ₂ x‖) by
    linarith
  refine pointwiseAdvLoss_le hΔ φ₁ φ₀ x fun δ hδ ↦ ?_
  have hsup : d (φ₂ (x + δ)) (φ₀ x) ≤ pointwiseAdvLoss d Δ φ₂ φ₀ x :=
    le_pointwiseAdvLoss hbdd₂ hδ
  have hd_diff : d (φ₁ (x + δ)) (φ₀ x) - d (φ₂ (x + δ)) (φ₀ x) ≤
      L_d * ‖φ₁ (x + δ) - φ₂ (x + δ)‖ :=
    (le_abs_self _).trans (hd (φ₁ (x + δ)) (φ₂ (x + δ)) (φ₀ x))
  have hnorm_split : ‖φ₁ (x + δ) - φ₂ (x + δ)‖ ≤
      ‖(φ₁ (x + δ) - φ₂ (x + δ)) - (φ₁ x - φ₂ x)‖ + ‖φ₁ x - φ₂ x‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le ((φ₁ (x + δ) - φ₂ (x + δ)) - (φ₁ x - φ₂ x)) (φ₁ x - φ₂ x)
  have hlip_step : ‖(φ₁ (x + δ) - φ₂ (x + δ)) - (φ₁ x - φ₂ x)‖ ≤ (L : ℝ) * ‖δ‖ := by
    simpa only [dist_eq_norm, add_sub_cancel_left] using hLip.dist_le_mul (x + δ) x
  have hball : ‖δ‖ ≤ √(k : ℝ) * ε := norm_le_sqrt_mul_of_mem_lInfBall (hΔsub hδ) hε
  have hdiff_bound : ‖φ₁ (x + δ) - φ₂ (x + δ)‖ ≤ √(k : ℝ) * (L : ℝ) * ε + ‖φ₁ x - φ₂ x‖ := by
    have hmul : (L : ℝ) * ‖δ‖ ≤ √(k : ℝ) * (L : ℝ) * ε := by
      calc (L : ℝ) * ‖δ‖
          ≤ (L : ℝ) * (√(k : ℝ) * ε) := mul_le_mul_of_nonneg_left hball L.coe_nonneg
        _ = √(k : ℝ) * (L : ℝ) * ε := by ring
    linarith
  have hLd_bound : L_d * ‖φ₁ (x + δ) - φ₂ (x + δ)‖ ≤
      L_d * (√(k : ℝ) * (L : ℝ) * ε + ‖φ₁ x - φ₂ x‖) :=
    mul_le_mul_of_nonneg_left hdiff_bound hLd
  linarith

/-- Pointwise adversarial loss stability under a Lipschitz difference `φ₁ - φ₂` and a
first-argument $L_d$-Lipschitz dissimilarity $d$. -/
theorem abs_pointwiseAdvLoss_sub_le {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {d : Y → Y → ℝ} {L_d : ℝ} (hd : IsFirstArgLipschitz d L_d) (hLd : 0 ≤ L_d)
    {Δ : Set (EuclideanSpace ℝ (Fin k))} (hΔ : Δ.Nonempty) {ε : ℝ}
    (hΔsub : Δ ⊆ lInfBall k ε) (hε : 0 ≤ ε)
    {L : ℝ≥0} {φ₁ φ₂ φ₀ : EuclideanSpace ℝ (Fin k) → Y}
    (hLip : LipschitzWith L (fun x ↦ φ₁ x - φ₂ x))
    {x : EuclideanSpace ℝ (Fin k)}
    (hbdd₁ : BddAbove ((fun δ ↦ d (φ₁ (x + δ)) (φ₀ x)) '' Δ))
    (hbdd₂ : BddAbove ((fun δ ↦ d (φ₂ (x + δ)) (φ₀ x)) '' Δ)) :
    |pointwiseAdvLoss d Δ φ₁ φ₀ x - pointwiseAdvLoss d Δ φ₂ φ₀ x| ≤
      L_d * (√(k : ℝ) * (L : ℝ) * ε + ‖φ₁ x - φ₂ x‖) := by
  have hLip_rev : LipschitzWith L (fun x ↦ φ₂ x - φ₁ x) := by
    intro a b
    have h1 : edist (φ₂ a - φ₁ a) (φ₂ b - φ₁ b) = edist (φ₁ a - φ₂ a) (φ₁ b - φ₂ b) := by
      simp only [edist_dist, dist_eq_norm]
      congr 1
      rw [← norm_neg]
      congr 1
      abel
    rw [h1]
    exact hLip a b
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact pointwiseAdvLoss_sub_le hd hLd hΔ hΔsub hε hLip hbdd₂
  · rw [norm_sub_rev (φ₁ x) (φ₂ x)]
    exact pointwiseAdvLoss_sub_le hd hLd hΔ hΔsub hε hLip_rev hbdd₁

/-- Pointwise adversarial loss stability for individually $L_1$- and $L_2$-Lipschitz encoders. -/
theorem abs_pointwiseAdvLoss_sub_le_of_lipschitz {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {d : Y → Y → ℝ} {L_d : ℝ} (hd : IsFirstArgLipschitz d L_d) (hLd : 0 ≤ L_d)
    {Δ : Set (EuclideanSpace ℝ (Fin k))} (hΔ : Δ.Nonempty) {ε : ℝ}
    (hΔsub : Δ ⊆ lInfBall k ε) (hε : 0 ≤ ε)
    {L₁ L₂ : ℝ≥0} {φ₁ φ₂ φ₀ : EuclideanSpace ℝ (Fin k) → Y}
    (hφ₁ : LipschitzWith L₁ φ₁) (hφ₂ : LipschitzWith L₂ φ₂)
    (x : EuclideanSpace ℝ (Fin k)) :
    |pointwiseAdvLoss d Δ φ₁ φ₀ x - pointwiseAdvLoss d Δ φ₂ φ₀ x| ≤
      L_d * (√(k : ℝ) * ((L₁ : ℝ) + (L₂ : ℝ)) * ε + ‖φ₁ x - φ₂ x‖) := by
  have hbdd₁ := bddAbove_pointwiseAdvLoss_of_lipschitz hd hLd hφ₁ hΔsub hε φ₀ x
  have hbdd₂ := bddAbove_pointwiseAdvLoss_of_lipschitz hd hLd hφ₂ hΔsub hε φ₀ x
  have hsub := lipschitzWith_sub hφ₁ hφ₂
  simpa only [NNReal.coe_add] using
    abs_pointwiseAdvLoss_sub_le hd hLd hΔ hΔsub hε hsub hbdd₁ hbdd₂

/-- Expected clean loss stability under first-argument $L_d$-Lipschitzness of $d$. -/
theorem abs_cleanLoss_sub_le {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} {d : Y → Y → ℝ} {L_d : ℝ} (hd : IsFirstArgLipschitz d L_d)
    {φ₁ φ₂ φ₀ : X → Y}
    (hc₁ : Integrable (fun x ↦ d (φ₁ x) (φ₀ x)) μ)
    (hc₂ : Integrable (fun x ↦ d (φ₂ x) (φ₀ x)) μ)
    (hnorm : Integrable (fun x ↦ ‖φ₁ x - φ₂ x‖) μ) :
    |cleanLoss μ d φ₁ φ₀ - cleanLoss μ d φ₂ φ₀| ≤ L_d * ∫ x, ‖φ₁ x - φ₂ x‖ ∂μ := by
  rw [cleanLoss_def, cleanLoss_def, ← integral_sub hc₁ hc₂]
  calc |∫ x, (d (φ₁ x) (φ₀ x) - d (φ₂ x) (φ₀ x)) ∂μ|
      = ‖∫ x, (d (φ₁ x) (φ₀ x) - d (φ₂ x) (φ₀ x)) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖d (φ₁ x) (φ₀ x) - d (φ₂ x) (φ₀ x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, L_d * ‖φ₁ x - φ₂ x‖ ∂μ := by
        refine integral_mono (hc₁.sub hc₂).norm (hnorm.const_mul L_d) fun x ↦ ?_
        simpa only [Real.norm_eq_abs] using hd (φ₁ x) (φ₂ x) (φ₀ x)
    _ = L_d * ∫ x, ‖φ₁ x - φ₂ x‖ ∂μ := integral_const_mul L_d _

/-- Expected adversarial loss stability under a Lipschitz difference `φ₁ - φ₂` and a
first-argument $L_d$-Lipschitz dissimilarity $d$. -/
theorem abs_expectedAdvLoss_sub_le {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {μ : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure μ]
    {d : Y → Y → ℝ} {L_d : ℝ} (hd : IsFirstArgLipschitz d L_d) (hLd : 0 ≤ L_d)
    {Δ : Set (EuclideanSpace ℝ (Fin k))} (hΔ : Δ.Nonempty) {ε : ℝ}
    (hΔsub : Δ ⊆ lInfBall k ε) (hε : 0 ≤ ε)
    {L : ℝ≥0} {φ₁ φ₂ φ₀ : EuclideanSpace ℝ (Fin k) → Y}
    (hLip : LipschitzWith L (fun x ↦ φ₁ x - φ₂ x))
    (hbdd₁ : ∀ᵐ x ∂μ, BddAbove ((fun δ ↦ d (φ₁ (x + δ)) (φ₀ x)) '' Δ))
    (hbdd₂ : ∀ᵐ x ∂μ, BddAbove ((fun δ ↦ d (φ₂ (x + δ)) (φ₀ x)) '' Δ))
    (hint₁ : Integrable (fun x ↦ pointwiseAdvLoss d Δ φ₁ φ₀ x) μ)
    (hint₂ : Integrable (fun x ↦ pointwiseAdvLoss d Δ φ₂ φ₀ x) μ)
    (hnorm : Integrable (fun x ↦ ‖φ₁ x - φ₂ x‖) μ) :
    |expectedAdvLoss μ d Δ φ₁ φ₀ - expectedAdvLoss μ d Δ φ₂ φ₀| ≤
      L_d * (√(k : ℝ) * (L : ℝ) * ε + ∫ x, ‖φ₁ x - φ₂ x‖ ∂μ) := by
  let c : ℝ := √(k : ℝ) * (L : ℝ) * ε
  have hint_rhs : Integrable (fun x ↦ L_d * (c + ‖φ₁ x - φ₂ x‖)) μ :=
    ((integrable_const c).add hnorm).const_mul L_d
  have hpoint : ∀ᵐ x ∂μ, ‖pointwiseAdvLoss d Δ φ₁ φ₀ x - pointwiseAdvLoss d Δ φ₂ φ₀ x‖ ≤
      L_d * (c + ‖φ₁ x - φ₂ x‖) := by
    filter_upwards [hbdd₁, hbdd₂] with x hx₁ hx₂
    simpa only [Real.norm_eq_abs, c] using
      abs_pointwiseAdvLoss_sub_le hd hLd hΔ hΔsub hε hLip hx₁ hx₂
  rw [expectedAdvLoss_def, expectedAdvLoss_def, ← integral_sub hint₁ hint₂]
  calc |∫ x, (pointwiseAdvLoss d Δ φ₁ φ₀ x - pointwiseAdvLoss d Δ φ₂ φ₀ x) ∂μ|
      = ‖∫ x, (pointwiseAdvLoss d Δ φ₁ φ₀ x - pointwiseAdvLoss d Δ φ₂ φ₀ x) ∂μ‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖pointwiseAdvLoss d Δ φ₁ φ₀ x - pointwiseAdvLoss d Δ φ₂ φ₀ x‖ ∂μ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ x, L_d * (c + ‖φ₁ x - φ₂ x‖) ∂μ :=
          integral_mono_ae (hint₁.sub hint₂).norm hint_rhs hpoint
    _ = L_d * ∫ x, (c + ‖φ₁ x - φ₂ x‖) ∂μ := integral_const_mul L_d _
    _ = L_d * (∫ _x, c ∂μ + ∫ x, ‖φ₁ x - φ₂ x‖ ∂μ) := by
          rw [integral_add (integrable_const c) hnorm]
    _ = L_d * (c + ∫ x, ‖φ₁ x - φ₂ x‖ ∂μ) := by
          simp [integral_const]

/-- Expected adversarial loss stability for individually $L_1$- and $L_2$-Lipschitz encoders. -/
theorem abs_expectedAdvLoss_sub_le_add {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {μ : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure μ]
    {d : Y → Y → ℝ} {L_d : ℝ} (hd : IsFirstArgLipschitz d L_d) (hLd : 0 ≤ L_d)
    {Δ : Set (EuclideanSpace ℝ (Fin k))} (hΔ : Δ.Nonempty) {ε : ℝ}
    (hΔsub : Δ ⊆ lInfBall k ε) (hε : 0 ≤ ε)
    {L₁ L₂ : ℝ≥0} {φ₁ φ₂ φ₀ : EuclideanSpace ℝ (Fin k) → Y}
    (hφ₁ : LipschitzWith L₁ φ₁) (hφ₂ : LipschitzWith L₂ φ₂)
    (hint₁ : Integrable (fun x ↦ pointwiseAdvLoss d Δ φ₁ φ₀ x) μ)
    (hint₂ : Integrable (fun x ↦ pointwiseAdvLoss d Δ φ₂ φ₀ x) μ)
    (hnorm : Integrable (fun x ↦ ‖φ₁ x - φ₂ x‖) μ) :
    |expectedAdvLoss μ d Δ φ₁ φ₀ - expectedAdvLoss μ d Δ φ₂ φ₀| ≤
      L_d * (√(k : ℝ) * ((L₁ : ℝ) + (L₂ : ℝ)) * ε + ∫ x, ‖φ₁ x - φ₂ x‖ ∂μ) := by
  have hbdd₁ := ae_of_all μ fun x ↦ bddAbove_pointwiseAdvLoss_of_lipschitz hd hLd hφ₁ hΔsub hε φ₀ x
  have hbdd₂ := ae_of_all μ fun x ↦ bddAbove_pointwiseAdvLoss_of_lipschitz hd hLd hφ₂ hΔsub hε φ₀ x
  simpa only [NNReal.coe_add] using
    abs_expectedAdvLoss_sub_le hd hLd hΔ hΔsub hε (lipschitzWith_sub hφ₁ hφ₂)
      hbdd₁ hbdd₂ hint₁ hint₂ hnorm

end LossPerturbationBounds

/-! ### 3. Suboptimality Gap and Monotonicity in Tolerance -/
section SuboptimalityGap

private lemma unconstrainedOptVal_eq_of_isMin {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} {d : Y → Y → ℝ} {Δ : Set X} {φ₀ : X → Y} {H : Set (X → Y)}
    {φStar : X → Y} (hmem : φStar ∈ H)
    (hmin : ∀ φ ∈ H, expectedAdvLoss μ d Δ φStar φ₀ ≤ expectedAdvLoss μ d Δ φ φ₀) :
    unconstrainedOptVal μ d Δ φ₀ H = expectedAdvLoss μ d Δ φStar φ₀ := by
  rw [unconstrainedOptVal_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨expectedAdvLoss μ d Δ φStar φ₀, ?_⟩ ⟨φStar, hmem, rfl⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact hmin φ hφ
  · refine le_csInf ⟨expectedAdvLoss μ d Δ φStar φ₀, ⟨φStar, hmem, rfl⟩⟩ ?_
    rintro _ ⟨φ, hφ, rfl⟩
    exact hmin φ hφ

private lemma primalOptVal_eq_of_isMin {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} {d : Y → Y → ℝ} {Δ : Set X} {φ₀ : X → Y} {m : X → ℝ} {ρ : ℝ}
    {H : Set (X → Y)} {φRho : X → Y} (hmem : φRho ∈ fidelityClass μ d φ₀ m ρ H)
    (hmin : ∀ φ ∈ fidelityClass μ d φ₀ m ρ H,
      expectedAdvLoss μ d Δ φRho φ₀ ≤ expectedAdvLoss μ d Δ φ φ₀) :
    primalOptVal μ d Δ φ₀ m ρ H = expectedAdvLoss μ d Δ φRho φ₀ := by
  rw [primalOptVal_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨expectedAdvLoss μ d Δ φRho φ₀, ?_⟩ ⟨φRho, hmem, rfl⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact hmin φ hφ
  · refine le_csInf ⟨expectedAdvLoss μ d Δ φRho φ₀, ⟨φRho, hmem, rfl⟩⟩ ?_
    rintro _ ⟨φ, hφ, rfl⟩
    exact hmin φ hφ

/-- Repaired suboptimality gap bound for fidelity-constrained robust embeddings with explicit
first-argument Lipschitz constant $L_d$ of the dissimilarity $d$. -/
theorem suboptimality_repaired {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {μ : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure μ]
    {d : Y → Y → ℝ} {L_d : ℝ} (hd : IsFirstArgLipschitz d L_d) (hLd : 0 ≤ L_d)
    {Δ : Set (EuclideanSpace ℝ (Fin k))} (hΔ : Δ.Nonempty) {ε : ℝ}
    (hΔsub : Δ ⊆ lInfBall k ε) (hε : 0 ≤ ε)
    {φ₀ : EuclideanSpace ℝ (Fin k) → Y} {m : EuclideanSpace ℝ (Fin k) → ℝ} {ρ : ℝ}
    {H : Set (EuclideanSpace ℝ (Fin k) → Y)}
    {φStar φRho : EuclideanSpace ℝ (Fin k) → Y}
    (hφStar_min : ∀ φ ∈ H, expectedAdvLoss μ d Δ φStar φ₀ ≤ expectedAdvLoss μ d Δ φ φ₀)
    (hφRho_mem : φRho ∈ fidelityClass μ d φ₀ m ρ H)
    {L_diff L_ρ L' : ℝ≥0}
    (hLip_diff : LipschitzWith L_diff (fun x ↦ φRho x - φStar x))
    (hLip_rho : LipschitzWith L_ρ φRho)
    (hLip_star : LipschitzWith L' φStar)
    (hL_le : (L_diff : ℝ) ≤ (L_ρ : ℝ) + (L' : ℝ))
    (hint_rho : Integrable (fun x ↦ pointwiseAdvLoss d Δ φRho φ₀ x) μ)
    (hint_star : Integrable (fun x ↦ pointwiseAdvLoss d Δ φStar φ₀ x) μ)
    (hnorm : Integrable (fun x ↦ ‖φRho x - φStar x‖) μ) :
    0 ≤ expectedAdvLoss μ d Δ φRho φ₀ - expectedAdvLoss μ d Δ φStar φ₀ ∧
      expectedAdvLoss μ d Δ φRho φ₀ - expectedAdvLoss μ d Δ φStar φ₀ ≤
        L_d * (√(k : ℝ) * (L_diff : ℝ) * ε + ∫ x, ‖φRho x - φStar x‖ ∂μ) ∧
      L_d * (√(k : ℝ) * (L_diff : ℝ) * ε + ∫ x, ‖φRho x - φStar x‖ ∂μ) ≤
        L_d * (√(k : ℝ) * ((L_ρ : ℝ) + (L' : ℝ)) * ε + ∫ x, ‖φRho x - φStar x‖ ∂μ) := by
  have hnonneg : 0 ≤ expectedAdvLoss μ d Δ φRho φ₀ - expectedAdvLoss μ d Δ φStar φ₀ :=
    sub_nonneg.mpr (hφStar_min φRho (fidelityClass_subset μ d φ₀ m ρ H hφRho_mem))
  have hbdd_rho :=
    ae_of_all μ fun x ↦ bddAbove_pointwiseAdvLoss_of_lipschitz hd hLd hLip_rho hΔsub hε φ₀ x
  have hbdd_star :=
    ae_of_all μ fun x ↦ bddAbove_pointwiseAdvLoss_of_lipschitz hd hLd hLip_star hΔsub hε φ₀ x
  have hmid : expectedAdvLoss μ d Δ φRho φ₀ - expectedAdvLoss μ d Δ φStar φ₀ ≤
      L_d * (√(k : ℝ) * (L_diff : ℝ) * ε + ∫ x, ‖φRho x - φStar x‖ ∂μ) := by
    rw [← abs_of_nonneg hnonneg]
    exact abs_expectedAdvLoss_sub_le hd hLd hΔ hΔsub hε hLip_diff
      hbdd_rho hbdd_star hint_rho hint_star hnorm
  have hupper : L_d * (√(k : ℝ) * (L_diff : ℝ) * ε + ∫ x, ‖φRho x - φStar x‖ ∂μ) ≤
      L_d * (√(k : ℝ) * ((L_ρ : ℝ) + (L' : ℝ)) * ε + ∫ x, ‖φRho x - φStar x‖ ∂μ) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hLd
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL_le (Real.sqrt_nonneg _)) hε
  exact ⟨hnonneg, hmid, hupper⟩

/-- Specialization of `suboptimality_repaired` when the dissimilarity $d$ is $1$-Lipschitz in
its first argument ($L_d = 1$). -/
theorem suboptimality_unit_lipschitz {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {μ : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure μ]
    {d : Y → Y → ℝ} (hd : IsFirstArgLipschitz d 1)
    {Δ : Set (EuclideanSpace ℝ (Fin k))} (hΔ : Δ.Nonempty) {ε : ℝ}
    (hΔsub : Δ ⊆ lInfBall k ε) (hε : 0 ≤ ε)
    {φ₀ : EuclideanSpace ℝ (Fin k) → Y} {m : EuclideanSpace ℝ (Fin k) → ℝ} {ρ : ℝ}
    {H : Set (EuclideanSpace ℝ (Fin k) → Y)}
    {φStar φRho : EuclideanSpace ℝ (Fin k) → Y}
    (hφStar_min : ∀ φ ∈ H, expectedAdvLoss μ d Δ φStar φ₀ ≤ expectedAdvLoss μ d Δ φ φ₀)
    (hφRho_mem : φRho ∈ fidelityClass μ d φ₀ m ρ H)
    {L_diff L_ρ L' : ℝ≥0}
    (hLip_diff : LipschitzWith L_diff (fun x ↦ φRho x - φStar x))
    (hLip_rho : LipschitzWith L_ρ φRho)
    (hLip_star : LipschitzWith L' φStar)
    (hL_le : (L_diff : ℝ) ≤ (L_ρ : ℝ) + (L' : ℝ))
    (hint_rho : Integrable (fun x ↦ pointwiseAdvLoss d Δ φRho φ₀ x) μ)
    (hint_star : Integrable (fun x ↦ pointwiseAdvLoss d Δ φStar φ₀ x) μ)
    (hnorm : Integrable (fun x ↦ ‖φRho x - φStar x‖) μ) :
    0 ≤ expectedAdvLoss μ d Δ φRho φ₀ - expectedAdvLoss μ d Δ φStar φ₀ ∧
      expectedAdvLoss μ d Δ φRho φ₀ - expectedAdvLoss μ d Δ φStar φ₀ ≤
        √(k : ℝ) * (L_diff : ℝ) * ε + ∫ x, ‖φRho x - φStar x‖ ∂μ ∧
      √(k : ℝ) * (L_diff : ℝ) * ε + ∫ x, ‖φRho x - φStar x‖ ∂μ ≤
        √(k : ℝ) * ((L_ρ : ℝ) + (L' : ℝ)) * ε + ∫ x, ‖φRho x - φStar x‖ ∂μ := by
  simpa only [one_mul] using
    suboptimality_repaired hd zero_le_one hΔ hΔsub hε hφStar_min hφRho_mem
      hLip_diff hLip_rho hLip_star hL_le hint_rho hint_star hnorm

/-- Repaired suboptimality gap bound expressed directly in terms of `primalOptVal` and
`unconstrainedOptVal` when minimizers $\phi_\rho^* \in \mathcal{H}_\rho$ and
$\phi^* \in \mathcal{H}$ exist. -/
theorem suboptimality_optVal_repaired {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {μ : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure μ]
    {d : Y → Y → ℝ} {L_d : ℝ} (hd : IsFirstArgLipschitz d L_d) (hLd : 0 ≤ L_d)
    {Δ : Set (EuclideanSpace ℝ (Fin k))} (hΔ : Δ.Nonempty) {ε : ℝ}
    (hΔsub : Δ ⊆ lInfBall k ε) (hε : 0 ≤ ε)
    {φ₀ : EuclideanSpace ℝ (Fin k) → Y} {m : EuclideanSpace ℝ (Fin k) → ℝ} {ρ : ℝ}
    {H : Set (EuclideanSpace ℝ (Fin k) → Y)}
    {φStar φRho : EuclideanSpace ℝ (Fin k) → Y}
    (hφStar_mem : φStar ∈ H)
    (hφStar_min : ∀ φ ∈ H, expectedAdvLoss μ d Δ φStar φ₀ ≤ expectedAdvLoss μ d Δ φ φ₀)
    (hφRho_mem : φRho ∈ fidelityClass μ d φ₀ m ρ H)
    (hφRho_min : ∀ φ ∈ fidelityClass μ d φ₀ m ρ H,
      expectedAdvLoss μ d Δ φRho φ₀ ≤ expectedAdvLoss μ d Δ φ φ₀)
    {L_diff L_ρ L' : ℝ≥0}
    (hLip_diff : LipschitzWith L_diff (fun x ↦ φRho x - φStar x))
    (hLip_rho : LipschitzWith L_ρ φRho)
    (hLip_star : LipschitzWith L' φStar)
    (hL_le : (L_diff : ℝ) ≤ (L_ρ : ℝ) + (L' : ℝ))
    (hint_rho : Integrable (fun x ↦ pointwiseAdvLoss d Δ φRho φ₀ x) μ)
    (hint_star : Integrable (fun x ↦ pointwiseAdvLoss d Δ φStar φ₀ x) μ)
    (hnorm : Integrable (fun x ↦ ‖φRho x - φStar x‖) μ) :
    0 ≤ primalOptVal μ d Δ φ₀ m ρ H - unconstrainedOptVal μ d Δ φ₀ H ∧
      primalOptVal μ d Δ φ₀ m ρ H - unconstrainedOptVal μ d Δ φ₀ H ≤
        L_d * (√(k : ℝ) * (L_diff : ℝ) * ε + ∫ x, ‖φRho x - φStar x‖ ∂μ) ∧
      L_d * (√(k : ℝ) * (L_diff : ℝ) * ε + ∫ x, ‖φRho x - φStar x‖ ∂μ) ≤
        L_d * (√(k : ℝ) * ((L_ρ : ℝ) + (L' : ℝ)) * ε + ∫ x, ‖φRho x - φStar x‖ ∂μ) := by
  rw [primalOptVal_eq_of_isMin hφRho_mem hφRho_min,
    unconstrainedOptVal_eq_of_isMin hφStar_mem hφStar_min]
  exact suboptimality_repaired hd hLd hΔ hΔsub hε hφStar_min hφRho_mem
    hLip_diff hLip_rho hLip_star hL_le hint_rho hint_star hnorm

/-- The optimal suboptimality gap $R_\rho - R$ is nonnegative and antitone in the tolerance
$\rho$ whenever $d \ge 0$, $m \ge 0$ a.e., and the tighter feasible class is nonempty. -/
theorem suboptimality_antitone_in_rho {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} {d : Y → Y → ℝ} (hd : ∀ u v, 0 ≤ d u v) (Δ : Set X) (φ₀ : X → Y)
    {m : X → ℝ} (hm : ∀ᵐ x ∂μ, 0 ≤ m x) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (H : Set (X → Y))
    (hne : (fidelityClass μ d φ₀ m ρ₁ H).Nonempty) :
    0 ≤ primalOptVal μ d Δ φ₀ m ρ₂ H - unconstrainedOptVal μ d Δ φ₀ H ∧
      primalOptVal μ d Δ φ₀ m ρ₂ H - unconstrainedOptVal μ d Δ φ₀ H ≤
        primalOptVal μ d Δ φ₀ m ρ₁ H - unconstrainedOptVal μ d Δ φ₀ H := by
  have hne₂ : (fidelityClass μ d φ₀ m ρ₂ H).Nonempty := hne.mono (fidelityClass_mono hρ hm H)
  have hle₁ := unconstrainedOptVal_le_primalOptVal hd Δ φ₀ m ρ₂ H hne₂
  have hle₂ := primalOptVal_antitone hd Δ φ₀ hm hρ H hne
  exact ⟨sub_nonneg.mpr hle₁, sub_le_sub_right hle₂ _⟩

end SuboptimalityGap

/-! ### 4. Non-Vacuity Witness and Counterexample Without L_d -/
section Witnesses

/-- Non-trivial witness on $\mathbb{R}^2$ ($k = 2$, $Y = \mathbb{R}^2$, $\varepsilon = 1$,
$L_d = 2$, with two-point probability measure $\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_{x_1}$)
jointly satisfying every hypothesis of `suboptimality_repaired` with a strictly positive
suboptimality gap $R_\rho - R > 0$. -/
theorem exists_suboptimality_witness :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2)))
      (Δ : Set (EuclideanSpace ℝ (Fin 2)))
      (d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (m : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ρ : ℝ)
      (H : Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
      (φStar φRho : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (L_diff L_ρ L' : ℝ≥0),
      (∃ x₀ x₁ : EuclideanSpace ℝ (Fin 2), x₀ ≠ x₁ ∧
        μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁) ∧
      IsProbabilityMeasure μ ∧
      (0 : ℝ) ≤ 1 ∧
      Δ.Nonempty ∧
      Δ ⊆ lInfBall 2 1 ∧
      IsFirstArgLipschitz d 2 ∧
      (0 : ℝ) ≤ 2 ∧
      φStar ∈ H ∧
      (∀ φ ∈ H, expectedAdvLoss μ d Δ φStar φ₀ ≤ expectedAdvLoss μ d Δ φ φ₀) ∧
      φRho ∈ fidelityClass μ d φ₀ m ρ H ∧
      LipschitzWith L_diff (fun x ↦ φRho x - φStar x) ∧
      LipschitzWith L_ρ φRho ∧
      LipschitzWith L' φStar ∧
      (L_diff : ℝ) ≤ (L_ρ : ℝ) + (L' : ℝ) ∧
      Integrable (fun x ↦ pointwiseAdvLoss d Δ φRho φ₀ x) μ ∧
      Integrable (fun x ↦ pointwiseAdvLoss d Δ φStar φ₀ x) μ ∧
      Integrable (fun x ↦ ‖φRho x - φStar x‖) μ ∧
      0 < expectedAdvLoss μ d Δ φRho φ₀ - expectedAdvLoss μ d Δ φStar φ₀ := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hv₀_norm : ‖v₀‖ = 1 := by
    simpa only [v₀] using (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  let x₁ : EuclideanSpace ℝ (Fin 2) := (20⁻¹ : ℝ) • v₀
  have hx₁_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ x₁ := by
    intro h
    have hn := congrArg norm h
    simp [x₁, norm_smul, hv₀_norm] at hn
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hfin : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by simp
  have hint_mu : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable f μ := fun f ↦
    ((integrable_dirac eNorm_lt_top).smul_measure hfin).add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure hfin)
  have hint_eq : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ∫ x, f x ∂μ = 2⁻¹ * f 0 + 2⁻¹ * f x₁ := by
    intro f
    rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure hfin)
        ((integrable_dirac eNorm_lt_top).smul_measure hfin),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  let Δ : Set (EuclideanSpace ℝ (Fin 2)) := lInfBall 2 1
  let d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun u c ↦ 2 * ‖u - c‖
  let φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
  let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let ρ : ℝ := 1
  let φStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (2 : ℝ) • v₀
  let φRho : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (10 : ℝ) • x
  let H : Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := {φStar, φRho}
  have hΔ_ne : Δ.Nonempty := lInfBall_nonempty 2 (by norm_num)
  have hd_lip : IsFirstArgLipschitz d 2 := by
    simpa only [d, mul_one] using
      isFirstArgLipschitz_const_mul (isFirstArgLipschitz_norm_dist (Y := EuclideanSpace ℝ (Fin 2)))
        (by norm_num)
  have hLip_rho : LipschitzWith 10 φRho := by
    intro x y
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_ofNat]
    have hsmul : ‖(10 : ℝ) • x - (10 : ℝ) • y‖ = 10 * ‖x - y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [hsmul, ENNReal.ofReal_mul (by norm_num)]
    simp
  have hLip_star : LipschitzWith 0 φStar := LipschitzWith.const _
  have hLip_diff : LipschitzWith 10 (fun x ↦ φRho x - φStar x) := by
    simpa using lipschitzWith_sub hLip_rho hLip_star
  have hv₀_mem : v₀ ∈ Δ := mem_lInfBall_iff.mpr fun i ↦ by
    fin_cases i <;> simp [v₀]
  have hpt_star0 : pointwiseAdvLoss d Δ φStar φ₀ 0 ≤ 4 := by
    refine pointwiseAdvLoss_le hΔ_ne φStar φ₀ 0 fun δ _ ↦ ?_
    simp only [d, φStar, φ₀, sub_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hv₀_norm]
    norm_num
  have hpt_star1 : pointwiseAdvLoss d Δ φStar φ₀ x₁ ≤ 4 := by
    refine pointwiseAdvLoss_le hΔ_ne φStar φ₀ x₁ fun δ _ ↦ ?_
    have hdiff : φStar (x₁ + δ) - φ₀ x₁ = (2 - 20⁻¹ : ℝ) • v₀ := by
      simp only [φStar, φ₀, x₁]
      module
    rw [show d (φStar (x₁ + δ)) (φ₀ x₁) = 2 * ‖φStar (x₁ + δ) - φ₀ x₁‖ from rfl, hdiff,
      norm_smul, Real.norm_of_nonneg (by norm_num), hv₀_norm]
    norm_num
  have hloss_star : expectedAdvLoss μ d Δ φStar φ₀ ≤ 4 := by
    rw [expectedAdvLoss_def, hint_eq]
    linarith
  have hbdd_rho0 := bddAbove_pointwiseAdvLoss_of_lipschitz hd_lip (by norm_num) hLip_rho
    (ε := 1) Subset.rfl (by norm_num) φ₀ 0
  have hbdd_rho1 := bddAbove_pointwiseAdvLoss_of_lipschitz hd_lip (by norm_num) hLip_rho
    (ε := 1) Subset.rfl (by norm_num) φ₀ x₁
  have hpt_rho0 : 20 ≤ pointwiseAdvLoss d Δ φRho φ₀ 0 := by
    have hpt := le_pointwiseAdvLoss hbdd_rho0 hv₀_mem
    have hval : d (φRho (0 + v₀)) (φ₀ 0) = 20 := by
      simp only [d, φRho, φ₀, zero_add, sub_zero, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10), hv₀_norm]
      norm_num
    exact hval ▸ hpt
  have hpt_rho1 : 20 ≤ pointwiseAdvLoss d Δ φRho φ₀ x₁ := by
    have hpt := le_pointwiseAdvLoss hbdd_rho1 hv₀_mem
    have hdiff : φRho (x₁ + v₀) - φ₀ x₁ = (10 + 9 * 20⁻¹ : ℝ) • v₀ := by
      simp only [φRho, φ₀, x₁]
      module
    have hval : d (φRho (x₁ + v₀)) (φ₀ x₁) = 2 * (10 + 9 * 20⁻¹) := by
      rw [show d (φRho (x₁ + v₀)) (φ₀ x₁) = 2 * ‖φRho (x₁ + v₀) - φ₀ x₁‖ from rfl, hdiff,
        norm_smul, Real.norm_of_nonneg (by norm_num), hv₀_norm]
      ring
    linarith
  have hloss_rho : 20 ≤ expectedAdvLoss μ d Δ φRho φ₀ := by
    rw [expectedAdvLoss_def, hint_eq]
    linarith
  refine ⟨μ, Δ, d, φ₀, m, ρ, H, φStar, φRho, 10, 10, 0, ⟨0, x₁, hx₁_ne, rfl⟩, hμ, by norm_num,
    hΔ_ne, Subset.rfl, hd_lip, by norm_num, by simp [H], ?_, ?_, hLip_diff, hLip_rho, hLip_star,
    by norm_num, hint_mu _, hint_mu _, hint_mu _, by linarith⟩
  · intro φ hφ
    rcases Set.mem_insert_iff.mp hφ with rfl | hφ'
    · exact le_rfl
    · rw [Set.mem_singleton_iff.mp hφ']
      linarith
  · refine mem_fidelityClass_iff.mpr ⟨by simp [H], ?_⟩
    rw [ae_iff, add_apply, smul_apply, smul_apply, add_eq_zero, smul_eq_mul, smul_eq_mul,
      mul_eq_zero, mul_eq_zero]
    simp only [← ae_iff]
    rw [ae_dirac_eq, ae_dirac_eq, eventually_pure, eventually_pure]
    refine ⟨by simp [d, φRho, φ₀, m, ρ], ?_⟩
    have hdiff : φRho x₁ - φ₀ x₁ = (9 * 20⁻¹ : ℝ) • v₀ := by
      simp only [φRho, φ₀, x₁]
      module
    rw [show d (φRho x₁) (φ₀ x₁) = 2 * ‖φRho x₁ - φ₀ x₁‖ from rfl, hdiff, norm_smul,
      Real.norm_of_nonneg (by norm_num), hv₀_norm]
    norm_num [m, ρ]

/-- Counterexample showing that the literal suboptimality bound without the first-argument
Lipschitz factor $L_d$ fails when $L_d = 2$: on $\mathbb{R}$ ($k = 1$, $\varepsilon = 1$,
$d(u, c) = 2\|u - c\|$, $\mu = \delta_0$), all standing hypotheses hold with $R_\rho = 20$ and
$R = 4$, yet $R_\rho - R = 16 > 12 = \sqrt{1}(L_\rho + L')\varepsilon +
\int \|\phi_\rho^*(x) - \phi^*(x)\|\,d\mu(x)$. -/
theorem not_suboptimality_without_Ld :
    ∃ (Δ : Set (EuclideanSpace ℝ (Fin 1)))
      (d : ℝ → ℝ → ℝ)
      (φ₀ φStar φRho : EuclideanSpace ℝ (Fin 1) → ℝ)
      (m : EuclideanSpace ℝ (Fin 1) → ℝ)
      (ρ : ℝ)
      (H : Set (EuclideanSpace ℝ (Fin 1) → ℝ)),
      let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
      Δ = lInfBall 1 1 ∧
      (∀ u c, d u c = 2 * ‖u - c‖) ∧
      (∀ u v, 0 ≤ d u v) ∧
      (∀ x, 0 ≤ m x) ∧
      0 ≤ ρ ∧
      IsFirstArgLipschitz d 2 ∧
      φStar ∈ H ∧
      (∀ φ ∈ H, expectedAdvLoss μ d Δ φStar φ₀ ≤ expectedAdvLoss μ d Δ φ φ₀) ∧
      φRho ∈ fidelityClass μ d φ₀ m ρ H ∧
      (∀ φ ∈ fidelityClass μ d φ₀ m ρ H,
        expectedAdvLoss μ d Δ φRho φ₀ ≤ expectedAdvLoss μ d Δ φ φ₀) ∧
      LipschitzWith 10 φRho ∧
      LipschitzWith 0 φStar ∧
      LipschitzWith 10 (fun x ↦ φRho x - φStar x) ∧
      Integrable (fun x ↦ pointwiseAdvLoss d Δ φRho φ₀ x) μ ∧
      Integrable (fun x ↦ pointwiseAdvLoss d Δ φStar φ₀ x) μ ∧
      Integrable (fun x ↦ ‖φRho x - φStar x‖) μ ∧
      expectedAdvLoss μ d Δ φRho φ₀ = 20 ∧
      expectedAdvLoss μ d Δ φStar φ₀ = 4 ∧
      primalOptVal μ d Δ φ₀ m ρ H = 20 ∧
      unconstrainedOptVal μ d Δ φ₀ H = 4 ∧
      √(1 : ℝ) * ((10 : ℝ) + 0) * 1 + ∫ x, ‖φRho x - φStar x‖ ∂μ = 12 ∧
      √(1 : ℝ) * ((10 : ℝ) + 0) * 1 + ∫ x, ‖φRho x - φStar x‖ ∂μ <
        expectedAdvLoss μ d Δ φRho φ₀ - expectedAdvLoss μ d Δ φStar φ₀ := by
  let Δ : Set (EuclideanSpace ℝ (Fin 1)) := lInfBall 1 1
  let d : ℝ → ℝ → ℝ := fun u c ↦ 2 * ‖u - c‖
  let φ₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 10 * x 0
  let φStar : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 2
  let φRho : EuclideanSpace ℝ (Fin 1) → ℝ := φ₀
  let m : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let ρ : ℝ := 1
  let H : Set (EuclideanSpace ℝ (Fin 1) → ℝ) := {φStar, φ₀}
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  have hΔ_ne : Δ.Nonempty := lInfBall_nonempty 1 (by norm_num)
  have hd_lip : IsFirstArgLipschitz d 2 := by
    simpa only [d, mul_one] using
      isFirstArgLipschitz_const_mul (isFirstArgLipschitz_norm_dist (Y := ℝ)) (by norm_num)
  have hLip_rho : LipschitzWith 10 φRho := by
    intro x y
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_ofNat]
    have hcoord : ‖φRho x - φRho y‖ ≤ 10 * ‖x - y‖ := by
      have h0 : ‖x 0 - y 0‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
      calc ‖10 * x 0 - 10 * y 0‖
          = 10 * ‖x 0 - y 0‖ := by
              rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ 10 * ‖x - y‖ := mul_le_mul_of_nonneg_left h0 (by norm_num)
    calc ENNReal.ofReal ‖φRho x - φRho y‖
        ≤ ENNReal.ofReal (10 * ‖x - y‖) := ENNReal.ofReal_le_ofReal hcoord
      _ = 10 * ENNReal.ofReal ‖x - y‖ := by
            rw [ENNReal.ofReal_mul (by norm_num)]; simp
  have hLip_star : LipschitzWith 0 φStar := LipschitzWith.const _
  have hLip_diff : LipschitzWith 10 (fun x ↦ φRho x - φStar x) := by
    simpa using lipschitzWith_sub hLip_rho hLip_star
  have hloss_star : expectedAdvLoss μ d Δ φStar φ₀ = 4 := by
    rw [expectedAdvLoss_def, integral_dirac]
    refine le_antisymm ?_ ?_
    · refine pointwiseAdvLoss_le hΔ_ne φStar φ₀ 0 fun δ _ ↦ ?_
      simp [d, φStar, φ₀]
      norm_num
    · have hbdd := bddAbove_pointwiseAdvLoss_of_lipschitz hd_lip (by norm_num) hLip_star
        (ε := 1) Subset.rfl (by norm_num) φ₀ 0
      have h0 := le_pointwiseAdvLoss hbdd (zero_mem_lInfBall 1 (by norm_num))
      have hval : d (φStar (0 + 0)) (φ₀ 0) = 4 := by
        simp [d, φStar, φ₀]
        norm_num
      exact hval ▸ h0
  have hloss_rho : expectedAdvLoss μ d Δ φRho φ₀ = 20 := by
    rw [expectedAdvLoss_def, integral_dirac]
    refine le_antisymm ?_ ?_
    · refine pointwiseAdvLoss_le hΔ_ne φRho φ₀ 0 fun δ hδ ↦ ?_
      have hδ0 : |δ 0| ≤ 1 := (mem_lInfBall_iff.mp hδ) 0
      have hcalc : d (φRho (0 + δ)) (φ₀ 0) = 20 * |δ 0| := by
        simp [d, φRho, φ₀, Real.norm_eq_abs, abs_mul]
        ring
      rw [hcalc]
      nlinarith
    · let δ₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
      have hδ₁ : δ₁ ∈ Δ := mem_lInfBall_iff.mpr fun i ↦ by
        fin_cases i
        simp [δ₁]
      have hbdd := bddAbove_pointwiseAdvLoss_of_lipschitz hd_lip (by norm_num) hLip_rho
        (ε := 1) Subset.rfl (by norm_num) φ₀ 0
      have h1 := le_pointwiseAdvLoss hbdd hδ₁
      have hval : d (φRho (0 + δ₁)) (φ₀ 0) = 20 := by
        simp [d, φRho, φ₀, δ₁, Real.norm_eq_abs]
        norm_num
      exact hval ▸ h1
  have hstar_min : ∀ φ ∈ H, expectedAdvLoss μ d Δ φStar φ₀ ≤ expectedAdvLoss μ d Δ φ φ₀ := by
    intro φ hφ
    rcases Set.mem_insert_iff.mp hφ with rfl | hφ'
    · exact le_rfl
    · rw [Set.mem_singleton_iff.mp hφ']
      linarith
  have hrho_mem : φRho ∈ fidelityClass μ d φ₀ m ρ H := by
    refine mem_fidelityClass_iff.mpr ⟨by simp [H, φRho], ?_⟩
    rw [ae_dirac_eq]
    simp [d, φRho, φ₀, m, ρ]
  have hrho_min : ∀ φ ∈ fidelityClass μ d φ₀ m ρ H,
      expectedAdvLoss μ d Δ φRho φ₀ ≤ expectedAdvLoss μ d Δ φ φ₀ := by
    intro φ hφ_mem
    obtain ⟨hφH, hφae⟩ := mem_fidelityClass_iff.mp hφ_mem
    rcases Set.mem_insert_iff.mp hφH with rfl | hφ'
    · rw [ae_dirac_eq] at hφae
      have hbad : (2 : ℝ) * 2 ≤ 1 := by
        simpa [d, φStar, φ₀, m, ρ, Real.norm_eq_abs] using hφae
      norm_num at hbad
    · rw [Set.mem_singleton_iff.mp hφ']
  have hint_norm : ∫ x, ‖φRho x - φStar x‖ ∂μ = 2 := by
    rw [integral_dirac]
    simp [φRho, φStar, φ₀]
  refine ⟨Δ, d, φ₀, φStar, φRho, m, ρ, H, rfl, fun _ _ ↦ rfl, fun u v ↦ by positivity,
    fun _ ↦ by norm_num, by norm_num, hd_lip, by simp [H], hstar_min, hrho_mem, hrho_min,
    hLip_rho, hLip_star, hLip_diff, integrable_dirac eNorm_lt_top, integrable_dirac eNorm_lt_top,
    integrable_dirac eNorm_lt_top, hloss_rho, hloss_star, ?_, ?_, ?_, ?_⟩
  · rw [primalOptVal_eq_of_isMin hrho_mem hrho_min, hloss_rho]
  · rw [unconstrainedOptVal_eq_of_isMin (by simp [H]) hstar_min, hloss_star]
  · rw [hint_norm]
    norm_num
  · rw [hint_norm, hloss_rho, hloss_star]
    norm_num

end Witnesses

end Papers.arxiv_2505_18884
