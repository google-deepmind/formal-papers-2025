module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Weihs, Jingmin Sun, Zecheng Zhang,
   Hayden Schaeffer, "A Deep Learning Framework for Multi-Operator Learning: Architectures and
   Approximation Theory", arXiv:2510.25379 (v1), https://arxiv.org/abs/2510.25379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25379.SingleOperatorBudget
public import Papers.arxiv_2510_25379.MultiOperatorVariants
public import Papers.arxiv_2510_25379.MultiOperatorDomainVariants
public import Papers.arxiv_2510_25379.MultiOperatorRates

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Joint Scaling, Budget, Domain-Variant, and Basis Non-Vacuity Witnesses for `arXiv:2510.25379v1`

Constructs explicit non-degenerate Assumption `S.4` classes, parameter-dependent hypercube radii,
finite-basis linear reconstruction grids, and bilinear-plus-coordinate operators jointly verifying
all quantitative scaling laws, parameter-budget rates, domain/range architecture variants, and
counterexamples across Sections 2–4:

1. `nonvacuity_standard_scaling_and_budgets`: full Assumption `S.4` classes on `[-1,1]^2` and an
   integral-plus-coordinate operator `G_std` verifying Theorem 2.7 (`p < d_U` disproof),
   Remark 3.11, Remark 3.15, Remark 3.17, and Definition 3.3 / Remark 3.19 (Case IV).
2. `nonvacuity_varying_domain_variants`: strictly parameter-dependent input/output hypercube radii
   `γ_U(α'), γ_V(α') ∈ [1, 2]` jointly verifying Remark 3.19 Cases I–III.
3. `nonvacuity_finite_basis_remark318`: explicit two-node stable linear reconstruction grid on
   `[-1,1]^2` (`Λ = 3`) jointly verifying all Remark 3.18 fixed-`ε` and budget-rate theorems.
-/

public section

namespace Papers.arxiv_2510_25379

open Asymptotics Filter MeasureTheory NeuralNetwork Set
open scoped ENNReal Topology

/-! ### Private Geometric, Lebesgue, and `L^r` Integral Helpers -/

private lemma abs_coord_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ ‖x‖ := by
  have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [Real.norm_eq_abs] using Finset.single_le_sum
      (f := fun k : Fin d ↦ ‖x k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma lipschitzBoundedSet_full (d : ℕ) (γ L β : ℝ) :
    IsLipschitzBoundedSet d γ L β
      {u | (∀ x ∈ hypercube d γ, ∀ y ∈ hypercube d γ, |u x - u y| ≤ L * ‖x - y‖) ∧
        ∀ x ∈ hypercube d γ, |u x| ≤ β} :=
  isLipschitzBoundedSet_iff.mpr ⟨fun _ h ↦ h.1, fun _ h ↦ h.2⟩

private lemma const_mem_full {d : ℕ} {γ L β : ℝ} (hL : 0 ≤ L) (c : ℝ) (hc : |c| ≤ β) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈
      {u | (∀ x ∈ hypercube d γ, ∀ y ∈ hypercube d γ, |u x - u y| ≤ L * ‖x - y‖) ∧
        ∀ x ∈ hypercube d γ, |u x| ≤ β} :=
  ⟨fun _ _ _ _ ↦ by simpa using mul_nonneg hL (norm_nonneg _), fun _ _ ↦ hc⟩

private lemma hypercube_mono_ge {d : ℕ} {γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) :
    hypercube d γ₁ ⊆ hypercube d γ₂ := fun _ hx ↦
  mem_hypercube_iff.mpr fun i ↦ Set.Icc_subset_Icc (neg_le_neg h) h (mem_hypercube_iff.mp hx i)

private lemma mem_boundedCubeBall_cube2_of_ge {γ β : ℝ} (hγ : 1 ≤ γ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : u ∈ BoundedCubeBall 2 γ β) :
    u ∈ BoundedCubeBall 2 1 β := by
  rw [mem_boundedCubeBall_iff] at hu ⊢
  exact ⟨hu.1.mono_measure (Measure.restrict_mono (hypercube_mono_ge hγ) le_rfl),
    fun x hx ↦ hu.2 x (hypercube_mono_ge hγ hx)⟩

private lemma lpCubeDist_cube2_le_of_ge {γ β r : ℝ} (hγ : 1 ≤ γ)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁ : u₁ ∈ BoundedCubeBall 2 γ β) (hu₂ : u₂ ∈ BoundedCubeBall 2 γ β) :
    lpCubeDist 2 1 r u₁ u₂ ≤ lpCubeDist 2 γ r u₁ u₂ := by
  rw [mem_boundedCubeBall_iff] at hu₁ hu₂
  have hle : eLpNorm (fun x ↦ u₁ x - u₂ x) (ENNReal.ofReal r)
        (Measure.restrict volume (hypercube 2 1)) ≤
      eLpNorm (fun x ↦ u₁ x - u₂ x) (ENNReal.ofReal r)
        (Measure.restrict volume (hypercube 2 γ)) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono (hypercube_mono_ge hγ) le_rfl)
  have hae : ∀ᵐ y ∂(Measure.restrict volume (hypercube 2 γ)), ‖u₁ y - u₂ y‖ ≤ 2 * β :=
    ae_restrict_of_forall_mem (isCompact_hypercube 2 γ).isClosed.measurableSet fun y hy ↦ by
      rw [Real.norm_eq_abs]; linarith [abs_sub (u₁ y) (u₂ y), hu₁.2 y hy, hu₂.2 y hy]
  have hmeas_lt : (Measure.restrict volume (hypercube 2 γ)) Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ, volume_hypercube_eq 2 (by linarith)]
    exact ENNReal.ofReal_ne_top
  have hne : eLpNorm (fun x ↦ u₁ x - u₂ x) (ENNReal.ofReal r)
      (Measure.restrict volume (hypercube 2 γ)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      hmeas_lt) ENNReal.ofReal_ne_top) (eLpNorm_le_of_ae_bound (hu₁.1.sub hu₂.1) hae)
  simpa only [lpCubeDist_def] using ENNReal.toReal_mono hne hle

private lemma abs_integral_cube2_le {β : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : u ∈ BoundedCubeBall 2 1 β) :
    |∫ y in hypercube 2 1, u y| ≤ 4 * β := by
  rw [mem_boundedCubeBall_iff] at hu
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.restrict volume (hypercube 2 1)
  have hμ_univ : μ Set.univ = ENNReal.ofReal 4 := by
    rw [Measure.restrict_apply_univ, volume_hypercube_eq 2 zero_le_one]; norm_num
  have hμ_real : μ.real Set.univ = 4 := by
    rw [Measure.real, hμ_univ, ENNReal.toReal_ofReal (by norm_num)]
  have : IsFiniteMeasure μ := ⟨hμ_univ.symm ▸ ENNReal.ofReal_lt_top⟩
  have hu_int : Integrable u μ := Integrable.of_bound hu.1 β
    (ae_restrict_of_forall_mem (isCompact_hypercube 2 1).isClosed.measurableSet fun y hy ↦ by
      simpa [Real.norm_eq_abs] using hu.2 y hy)
  calc |∫ y in hypercube 2 1, u y| = ‖∫ y, u y ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖u y‖ ∂μ := norm_integral_le_integral_norm u
    _ ≤ ∫ _, β ∂μ := integral_mono_ae hu_int.norm (integrable_const β)
        (ae_restrict_of_forall_mem (isCompact_hypercube 2 1).isClosed.measurableSet fun y hy ↦ by
          simpa [Real.norm_eq_abs] using hu.2 y hy)
    _ = 4 * β := by rw [integral_const, smul_eq_mul, hμ_real, mul_comm]

private lemma abs_integral_sub_cube2_le {β r : ℝ} (hr : 1 ≤ r)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁ : u₁ ∈ BoundedCubeBall 2 1 β) (hu₂ : u₂ ∈ BoundedCubeBall 2 1 β) :
    |(∫ y in hypercube 2 1, u₁ y) - (∫ y in hypercube 2 1, u₂ y)| ≤
      4 * lpCubeDist 2 1 r u₁ u₂ := by
  rw [mem_boundedCubeBall_iff] at hu₁ hu₂
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.restrict volume (hypercube 2 1)
  have hμ_univ : μ Set.univ = ENNReal.ofReal 4 := by
    rw [Measure.restrict_apply_univ, volume_hypercube_eq 2 zero_le_one]; norm_num
  have : IsFiniteMeasure μ := ⟨hμ_univ.symm ▸ ENNReal.ofReal_lt_top⟩
  have hInt : ∀ {u : EuclideanSpace ℝ (Fin 2) → ℝ},
      (AEStronglyMeasurable u (Measure.restrict volume (hypercube 2 1)) ∧
        ∀ x ∈ hypercube 2 1, |u x| ≤ β) → Integrable u μ := fun hu ↦ Integrable.of_bound hu.1 β
    (ae_restrict_of_forall_mem (isCompact_hypercube 2 1).isClosed.measurableSet fun y hy ↦ by
      simpa [Real.norm_eq_abs] using hu.2 y hy)
  have hint_sub : Integrable (fun y ↦ u₁ y - u₂ y) μ := (hInt hu₁).sub (hInt hu₂)
  have hint_norm : ∫ y, ‖u₁ y - u₂ y‖ ∂μ = (eLpNorm (fun y ↦ u₁ y - u₂ y) 1 μ).toReal := by
    have hof : ENNReal.ofReal (∫ y, ‖u₁ y - u₂ y‖ ∂μ) = eLpNorm (fun y ↦ u₁ y - u₂ y) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm]
      · simp_rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
        exact ofReal_integral_eq_lintegral_ofReal (by simp_rw [← Real.norm_eq_abs]; exact
          hint_sub.norm) (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      · exact hint_sub.aestronglyMeasurable
    have htr := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at htr
  have hμ_rpow :
      (μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal r).toReal)).toReal ≤ 4 := by
    rw [hμ_univ, ENNReal.toReal_one, one_div_one, ENNReal.toReal_ofReal (by linarith : 0 ≤ r),
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by norm_num)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self _ (by positivity))).trans_eq
      (Real.rpow_one 4)
  have hae2 : ∀ᵐ y ∂μ, ‖u₁ y - u₂ y‖ ≤ (2 * β) :=
    ae_restrict_of_forall_mem (isCompact_hypercube 2 1).isClosed.measurableSet fun y hy ↦ by
      rw [Real.norm_eq_abs]; linarith [abs_sub (u₁ y) (u₂ y), hu₁.2 y hy, hu₂.2 y hy]
  have heLp_r_top : eLpNorm (fun y ↦ u₁ y - u₂ y) (ENNReal.ofReal r) μ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (hμ_univ ▸ ENNReal.ofReal_ne_top)) ENNReal.ofReal_ne_top)
      (eLpNorm_le_of_ae_bound (hu₁.1.sub hu₂.1) hae2)
  have hμ_rpow_top :
      μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal r).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by
      rw [ENNReal.toReal_one, one_div_one, ENNReal.toReal_ofReal (by linarith : 0 ≤ r)]
      exact sub_nonneg.mpr (div_le_one_of_le₀ hr (by linarith))) (hμ_univ ▸ ENNReal.ofReal_ne_top)
  have hlp_nn : 0 ≤ lpCubeDist 2 1 r u₁ u₂ := by rw [lpCubeDist_def]; exact ENNReal.toReal_nonneg
  have hholder : (eLpNorm (fun y ↦ u₁ y - u₂ y) 1 μ).toReal ≤ 4 * lpCubeDist 2 1 r u₁ u₂ := calc
    (eLpNorm (fun y ↦ u₁ y - u₂ y) 1 μ).toReal
        ≤ (eLpNorm (fun y ↦ u₁ y - u₂ y) (ENNReal.ofReal r) μ *
            μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal r).toReal)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top heLp_r_top hμ_rpow_top)
            (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
              (by simpa using ENNReal.ofReal_le_ofReal hr) hint_sub.aestronglyMeasurable)
    _ = lpCubeDist 2 1 r u₁ u₂ *
          (μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal r).toReal)).toReal := by
        rw [ENNReal.toReal_mul, ← lpCubeDist_def]
    _ ≤ 4 * lpCubeDist 2 1 r u₁ u₂ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hμ_rpow hlp_nn
  have hsub : |(∫ y, u₁ y ∂μ) - (∫ y, u₂ y ∂μ)| ≤ ∫ y, ‖u₁ y - u₂ y‖ ∂μ := by
    rw [← integral_sub (hInt hu₁) (hInt hu₂)]
    exact (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
  linarith [hsub, hint_norm, hholder]

private lemma integral_const_cube2 (c : ℝ) : (∫ _ in hypercube 2 1, c) = 4 * c := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.restrict volume (hypercube 2 1)
  have hμ_univ : μ Set.univ = ENNReal.ofReal 4 := by
    rw [Measure.restrict_apply_univ, volume_hypercube_eq 2 zero_le_one]; norm_num
  have hμ_real : μ.real Set.univ = 4 := by
    rw [Measure.real, hμ_univ, ENNReal.toReal_ofReal (by norm_num)]
  rw [integral_const, smul_eq_mul, hμ_real, mul_comm]

private lemma gProdOp_mem_full {cMul β γ_out : ℝ} (hcMul : 0 ≤ cMul)
    (hc_bdd : cMul * (4 * β) ^ 2 + (1 / 16 : ℝ) * γ_out ≤ 2)
    {α u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : α ∈ BoundedCubeBall 2 1 β) (hu : u ∈ BoundedCubeBall 2 1 β) :
    (fun x ↦ cMul * (∫ y in hypercube 2 1, α y) * (∫ y in hypercube 2 1, u y) +
      (1 / 16 : ℝ) * x 0) ∈
      {v | (∀ x ∈ hypercube 2 γ_out, ∀ y ∈ hypercube 2 γ_out, |v x - v y| ≤ 1 * ‖x - y‖) ∧
        ∀ x ∈ hypercube 2 γ_out, |v x| ≤ 2} := by
  refine ⟨fun x _ y _ ↦ ?_, fun x hx ↦ ?_⟩
  · have hdiff : (cMul * (∫ y in hypercube 2 1, α y) * (∫ y in hypercube 2 1, u y) +
        (1 / 16 : ℝ) * x 0) -
        (cMul * (∫ y in hypercube 2 1, α y) * (∫ y in hypercube 2 1, u y) +
          (1 / 16 : ℝ) * y 0) = (1 / 16 : ℝ) * (x - y) 0 := by simp [PiLp.sub_apply]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (abs_coord_le_norm (x - y) 0) (by norm_num)).trans
      (by linarith [norm_nonneg (x - y)])
  · have hIα := abs_integral_cube2_le hα
    have hIu := abs_integral_cube2_le hu
    have hx0 : |x 0| ≤ γ_out := abs_le.mpr (mem_hypercube_iff.mp hx 0)
    have h4β : 0 ≤ 4 * β := le_trans (abs_nonneg _) hIα
    have habs1 : |cMul * (∫ y in hypercube 2 1, α y) * (∫ y in hypercube 2 1, u y)| ≤
        cMul * (4 * β) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hcMul, sq, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hIα hcMul) hIu (abs_nonneg _)
        (mul_nonneg hcMul h4β)
    have habs2 : |(1 / 16 : ℝ) * x 0| ≤ (1 / 16 : ℝ) * γ_out := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left hx0 (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)

private lemma gProdOp_lip_u {cMul β γ_out r L_G : ℝ} (hcMul : 0 ≤ cMul)
    (hγ_out : 0 ≤ γ_out) (hr : 1 ≤ r) (hc_lip : cMul * (4 * β) * 4 ≤ L_G)
    {α u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ} (hα : α ∈ BoundedCubeBall 2 1 β)
    (hu₁ : u₁ ∈ BoundedCubeBall 2 1 β) (hu₂ : u₂ ∈ BoundedCubeBall 2 1 β) :
    supCubeDist 2 γ_out
      (fun x ↦ cMul * (∫ y in hypercube 2 1, α y) * (∫ y in hypercube 2 1, u₁ y) +
        (1 / 16 : ℝ) * x 0)
      (fun x ↦ cMul * (∫ y in hypercube 2 1, α y) * (∫ y in hypercube 2 1, u₂ y) +
        (1 / 16 : ℝ) * x 0) ≤ L_G * lpCubeDist 2 1 r u₁ u₂ := by
  refine supCubeDist_le hγ_out fun x _ ↦ ?_
  have hIα := abs_integral_cube2_le hα
  have hIu := abs_integral_sub_cube2_le hr hu₁ hu₂
  have hlp : 0 ≤ lpCubeDist 2 1 r u₁ u₂ := by rw [lpCubeDist_def]; exact ENNReal.toReal_nonneg
  have h4β : 0 ≤ 4 * β := le_trans (abs_nonneg _) hIα
  have hdiff : (cMul * (∫ y in hypercube 2 1, α y) * (∫ y in hypercube 2 1, u₁ y) +
      (1 / 16 : ℝ) * x 0) -
      (cMul * (∫ y in hypercube 2 1, α y) * (∫ y in hypercube 2 1, u₂ y) +
        (1 / 16 : ℝ) * x 0) =
      cMul * (∫ y in hypercube 2 1, α y) *
        ((∫ y in hypercube 2 1, u₁ y) - (∫ y in hypercube 2 1, u₂ y)) := by ring
  calc |(cMul * (∫ y in hypercube 2 1, α y) * (∫ y in hypercube 2 1, u₁ y) +
          (1 / 16 : ℝ) * x 0) -
        (cMul * (∫ y in hypercube 2 1, α y) * (∫ y in hypercube 2 1, u₂ y) +
          (1 / 16 : ℝ) * x 0)|
      = cMul * |∫ y in hypercube 2 1, α y| *
          |(∫ y in hypercube 2 1, u₁ y) - (∫ y in hypercube 2 1, u₂ y)| := by
        rw [hdiff, abs_mul, abs_mul, abs_of_nonneg hcMul]
    _ ≤ cMul * (4 * β) * (4 * lpCubeDist 2 1 r u₁ u₂) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hIα hcMul) hIu (abs_nonneg _)
          (mul_nonneg hcMul h4β)
    _ = (cMul * (4 * β) * 4) * lpCubeDist 2 1 r u₁ u₂ := by ring
    _ ≤ L_G * lpCubeDist 2 1 r u₁ u₂ := mul_le_mul_of_nonneg_right hc_lip hlp

private lemma gProdOp_lip_alpha {cMul β γ_out r L_G : ℝ} (hcMul : 0 ≤ cMul)
    (hγ_out : 0 ≤ γ_out) (hr : 1 ≤ r) (hc_lip : cMul * (4 * β) * 4 ≤ L_G)
    {α₁ α₂ u : EuclideanSpace ℝ (Fin 2) → ℝ} (hα₁ : α₁ ∈ BoundedCubeBall 2 1 β)
    (hα₂ : α₂ ∈ BoundedCubeBall 2 1 β) (hu : u ∈ BoundedCubeBall 2 1 β) :
    supCubeDist 2 γ_out
      (fun x ↦ cMul * (∫ y in hypercube 2 1, α₁ y) * (∫ y in hypercube 2 1, u y) +
        (1 / 16 : ℝ) * x 0)
      (fun x ↦ cMul * (∫ y in hypercube 2 1, α₂ y) * (∫ y in hypercube 2 1, u y) +
        (1 / 16 : ℝ) * x 0) ≤ L_G * lpCubeDist 2 1 r α₁ α₂ := by
  refine supCubeDist_le hγ_out fun x _ ↦ ?_
  have hIu := abs_integral_cube2_le hu
  have hIα := abs_integral_sub_cube2_le hr hα₁ hα₂
  have hlp : 0 ≤ lpCubeDist 2 1 r α₁ α₂ := by rw [lpCubeDist_def]; exact ENNReal.toReal_nonneg
  have h4β : 0 ≤ 4 * β := le_trans (abs_nonneg _) hIu
  have hdiff : (cMul * (∫ y in hypercube 2 1, α₁ y) * (∫ y in hypercube 2 1, u y) +
      (1 / 16 : ℝ) * x 0) -
      (cMul * (∫ y in hypercube 2 1, α₂ y) * (∫ y in hypercube 2 1, u y) +
        (1 / 16 : ℝ) * x 0) =
      cMul * ((∫ y in hypercube 2 1, α₁ y) - (∫ y in hypercube 2 1, α₂ y)) *
        (∫ y in hypercube 2 1, u y) := by ring
  calc |(cMul * (∫ y in hypercube 2 1, α₁ y) * (∫ y in hypercube 2 1, u y) +
          (1 / 16 : ℝ) * x 0) -
        (cMul * (∫ y in hypercube 2 1, α₂ y) * (∫ y in hypercube 2 1, u y) +
          (1 / 16 : ℝ) * x 0)|
      = cMul * |(∫ y in hypercube 2 1, α₁ y) - (∫ y in hypercube 2 1, α₂ y)| *
          |∫ y in hypercube 2 1, u y| := by
        rw [hdiff, abs_mul, abs_mul, abs_of_nonneg hcMul]
    _ ≤ cMul * (4 * lpCubeDist 2 1 r α₁ α₂) * (4 * β) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hIα hcMul) hIu (abs_nonneg _)
          (mul_nonneg hcMul (mul_nonneg (by norm_num) hlp))
    _ = (cMul * (4 * β) * 4) * lpCubeDist 2 1 r α₁ α₂ := by ring
    _ ≤ L_G * lpCubeDist 2 1 r α₁ α₂ := mul_le_mul_of_nonneg_right hc_lip hlp

/-! ### Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness on full Assumption `S.4` classes in `d = 2` (`γ = 1, L = 1, β = 2`)
and a non-constant bilinear-plus-coordinate operator `G_std` verifying Theorem 2.7 (`p < d_U`
disproof), Remark 3.11, Remark 3.15, Remark 3.17, and Definition 3.3 / Remark 3.19 (Case IV). -/
theorem nonvacuity_standard_scaling_and_budgets :
    let S : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
      {u | (∀ x ∈ hypercube 2 1, ∀ y ∈ hypercube 2 1, |u x - u y| ≤ 1 * ‖x - y‖) ∧
        ∀ x ∈ hypercube 2 1, |u x| ≤ 2}
    let G_std : (EuclideanSpace ℝ (Fin 2) → ℝ) → (EuclideanSpace ℝ (Fin 2) → ℝ) →
        (EuclideanSpace ℝ (Fin 2) → ℝ) := fun α u x ↦
      (1 / 64 : ℝ) * (∫ y in hypercube 2 1, α y) * (∫ y in hypercube 2 1, u y) + (1 / 16 : ℝ) * x 0
    IsLipschitzBoundedSet 2 1 1 2 S ∧
    ((fun _ ↦ (0 : ℝ)) ∈ S ∧ (fun _ ↦ (2 : ℝ)) ∈ S ∧
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ≠ fun _ ↦ (2 : ℝ)) ∧
    (∀ α ∈ BoundedCubeBall 2 1 2, (∀ u ∈ BoundedCubeBall 2 1 2, G_std α u ∈ S) ∧
      ∀ u₁ ∈ BoundedCubeBall 2 1 2, ∀ u₂ ∈ BoundedCubeBall 2 1 2,
        supCubeDist 2 1 (G_std α u₁) (G_std α u₂) ≤ 1 * lpCubeDist 2 1 2 u₁ u₂) ∧
    (∀ α₁ ∈ BoundedCubeBall 2 1 2, ∀ α₂ ∈ BoundedCubeBall 2 1 2, ∀ u ∈ BoundedCubeBall 2 1 2,
      supCubeDist 2 1 (G_std α₁ u) (G_std α₂ u) ≤ 1 * lpCubeDist 2 1 2 α₁ α₂) ∧
    G_std (fun _ ↦ 2) (fun _ ↦ 2) (WithLp.toLp 2 ![1, 0]) ≠
      G_std (fun _ ↦ 0) (fun _ ↦ 0) (WithLp.toLp 2 ![-1, 0]) ∧
    (∀ C_grid : ℝ, 0 < C_grid → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      let N := max 1 ⌈C_grid * Real.sqrt 2 / ε⌉₊
      ∀ (L K : ℕ) (κ R : ℝ) (q : Fin (N ^ 2) → (EuclideanSpace ℝ (Fin 2) → ℝ)),
        InReluClass (hypercube 2 1) L 1 K κ R q → ¬ ∀ u ∈ S, ∀ x ∈ hypercube 2 1,
          |u x - ∑ k : Fin (N ^ 2), u (uniformGridPoint 2 1 N k) * q k x| ≤ ε) ∧
    (∃ (n_c N H L_1 K_1 L_2 K_2 : ℕ) (κ_1 κ_2 : ℝ)
        (c : Fin n_c → EuclideanSpace ℝ (Fin 2))
        (τ : Fin (N ^ 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (τHat : Fin (H ^ n_c) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (b : Fin (H ^ n_c) → EuclideanSpace ℝ (Fin n_c) → ℝ),
      InReluClass (hypercube 2 1) L_1 4 K_1 κ_1 1 τ ∧
      (∀ k, InLinearCombReluClass (N ^ 2) (hypercube 2 1) L_1 4 K_1 κ_1 1 (τHat k)) ∧
      InReluClass (hypercube n_c 2) L_2 (2 * n_c) K_2 κ_2 1 b ∧
      (∀ m, c m ∈ hypercube 2 1) ∧
      BddAbove (Set.range fun p : S × hypercube 2 1 ↦
        |G_std (fun _ ↦ 2) p.1.1 p.2.1 -
          ∑ k : Fin (H ^ n_c), b k (sampleAtCenters c p.1.1) * τHat k p.2.1|) ∧
      (∀ u ∈ S, ∀ x ∈ hypercube 2 1,
        |G_std (fun _ ↦ 2) u x -
          ∑ k : Fin (H ^ n_c), b k (sampleAtCenters c u) * τHat k x| ≤ 1 / 4) ∧
      sSup (Set.range fun p : S × hypercube 2 1 ↦
        |G_std (fun _ ↦ 2) p.1.1 p.2.1 -
          ∑ k : Fin (H ^ n_c), b k (sampleAtCenters c p.1.1) * τHat k p.2.1|) ≤ 1 / 4) ∧
    (∃ B₀ : ℝ, Real.exp 1 < B₀ ∧ ∃ εFn : ℝ → ℝ,
      (εFn =Θ[atTop] fun B ↦ (Real.log B / Real.log (Real.log B)) ^ (-1 / (2 : ℝ))) ∧
      ∀ {B : ℝ}, B₀ ≤ B → ∃ (ε : ℝ) (n_c N H L_1 K_1 L_2 K_2 : ℕ) (κ_1 κ_2 : ℝ)
        (c : Fin n_c → EuclideanSpace ℝ (Fin 2))
        (τ : Fin (N ^ 2) → (EuclideanSpace ℝ (Fin 2) → ℝ))
        (b : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ))
        (u_k : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin 2) → ℝ)),
        ε = εFn B ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ InReluClass (hypercube 2 1) L_1 4 K_1 κ_1 1 τ ∧
        InReluClass (hypercube n_c 2) L_2 (2 * n_c) K_2 κ_2 1 b ∧
        (∀ m, c m ∈ hypercube 2 1) ∧ (∀ k, u_k k ∈ BoundedCubeBall 2 1 2) ∧
        ((N : ℝ) ^ 2 * (K_1 : ℝ) + (H : ℝ) ^ n_c * (K_2 : ℝ) ≤ B) ∧
        BddAbove (Set.range fun p : S × hypercube 2 1 ↦ |G_std (fun _ ↦ 2) p.1.1 p.2.1 -
          ∑ ℓ : Fin (N ^ 2), ∑ k : Fin (H ^ n_c),
            G_std (fun _ ↦ 2) (u_k k) (uniformGridPoint 2 1 N ℓ) *
              b k (sampleAtCenters c p.1.1) * τ ℓ p.2.1|) ∧
        (∀ u ∈ S, ∀ x ∈ hypercube 2 1, |G_std (fun _ ↦ 2) u x -
          ∑ ℓ : Fin (N ^ 2), ∑ k : Fin (H ^ n_c),
            G_std (fun _ ↦ 2) (u_k k) (uniformGridPoint 2 1 N ℓ) *
              b k (sampleAtCenters c u) * τ ℓ x| ≤ ε) ∧
        sSup (Set.range fun p : S × hypercube 2 1 ↦ |G_std (fun _ ↦ 2) p.1.1 p.2.1 -
          ∑ ℓ : Fin (N ^ 2), ∑ k : Fin (H ^ n_c),
            G_std (fun _ ↦ 2) (u_k k) (uniformGridPoint 2 1 N ℓ) *
              b k (sampleAtCenters c p.1.1) * τ ℓ p.2.1|) ≤ ε) ∧
    (∃ B₀ : ℝ, Real.exp 1 < B₀ ∧ ∃ εFn : ℝ → ℝ,
      (εFn =Θ[atTop] fun B ↦
        (Real.log (Real.log B) / Real.log (Real.log (Real.log B))) ^ (-1 / (2 : ℝ))) ∧
      ∀ {B : ℝ}, B₀ ≤ B → 0 < εFn B ∧ εFn B ≤ 1 / 2 ∧
        ∃ (n_cW n_cU P N H L_1 K_1 L_2 K_2 L_3 K_3 : ℕ) (κ_1 κ_2 κ_3 : ℝ)
          (y : Fin n_cW → EuclideanSpace ℝ (Fin 2)) (c : Fin n_cU → EuclideanSpace ℝ (Fin 2))
          (τ : Fin (N ^ 2) → (EuclideanSpace ℝ (Fin 2) → ℝ))
          (b : Fin (H ^ n_cU) → (EuclideanSpace ℝ (Fin n_cU) → ℝ))
          (u_k : Fin (H ^ n_cU) → (EuclideanSpace ℝ (Fin 2) → ℝ))
          (l : Fin (P ^ n_cW) → (EuclideanSpace ℝ (Fin n_cW) → ℝ))
          (α_p : Fin (P ^ n_cW) → (EuclideanSpace ℝ (Fin 2) → ℝ)),
          InReluClass (hypercube 2 1) L_1 4 K_1 κ_1 1 τ ∧
          InReluClass (hypercube n_cU 2) L_2 (2 * n_cU) K_2 κ_2 1 b ∧
          InReluClass (hypercube n_cW 2) L_3 (2 * n_cW) K_3 κ_3 1 l ∧
          (∀ m, y m ∈ hypercube 2 1) ∧ (∀ m, c m ∈ hypercube 2 1) ∧
          (∀ p, α_p p ∈ BoundedCubeBall 2 1 2) ∧ (∀ k, u_k k ∈ BoundedCubeBall 2 1 2) ∧
          ((P : ℝ) ^ n_cW * (K_3 : ℝ) + (N : ℝ) ^ 2 * (K_1 : ℝ) +
            (H : ℝ) ^ n_cU * (K_2 : ℝ) ≤ B) ∧
          BddAbove (Set.range fun q : S × S × hypercube 2 1 ↦ |G_std q.1.1 q.2.1.1 q.2.2.1 -
            ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ 2),
              G_std (α_p p) (u_k k) (uniformGridPoint 2 1 N ℓ) *
                l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters c q.2.1.1) *
                τ ℓ q.2.2.1|) ∧
          (∀ α ∈ S, ∀ u ∈ S, ∀ x ∈ hypercube 2 1, |G_std α u x -
            ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ 2),
              G_std (α_p p) (u_k k) (uniformGridPoint 2 1 N ℓ) *
                l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x| ≤ εFn B) ∧
          sSup (Set.range fun q : S × S × hypercube 2 1 ↦ |G_std q.1.1 q.2.1.1 q.2.2.1 -
            ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ 2),
              G_std (α_p p) (u_k k) (uniformGridPoint 2 1 N ℓ) *
                l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters c q.2.1.1) *
                τ ℓ q.2.2.1|) ≤ εFn B) ∧
    (∃ (n_cW n_cU P N H L_1 K_1 L_2 K_2 L_3 K_3 : ℕ) (κ_1 κ_2 κ_3 : ℝ)
        (y : Fin n_cW → EuclideanSpace ℝ (Fin 2)) (c : Fin n_cU → EuclideanSpace ℝ (Fin 2))
        (net : DeepMNO n_cW n_cU 2),
      net.P = P ^ n_cW ∧ (∀ p : Fin net.P, net.H p = H ^ n_cU) ∧
      InReluClass (hypercube n_cW 2) L_3 (2 * n_cW) K_3 κ_3 1 net.l ∧
      (∀ p : Fin net.P, InReluClass (hypercube n_cU 2) L_2 (2 * n_cU) K_2 κ_2 1 (net.b p)) ∧
      (∀ (p : Fin net.P) (k : Fin (net.H p)),
        InLinearCombReluClass (N ^ 2) (hypercube 2 1) L_1 4 K_1 κ_1 1 (net.τ p k)) ∧
      (∀ m, y m ∈ hypercube 2 1) ∧ (∀ m, c m ∈ hypercube 2 1) ∧
      BddAbove (Set.range fun q : S × S × hypercube 2 1 ↦ |G_std q.1.1 q.2.1.1 q.2.2.1 -
        net.eval (sampleAtCenters y q.1.1) (sampleAtCenters c q.2.1.1) q.2.2.1|) ∧
      (∀ α ∈ S, ∀ u ∈ S, ∀ x ∈ hypercube 2 1,
        |G_std α u x - net.eval (sampleAtCenters y α) (sampleAtCenters c u) x| ≤ 1 / 4) ∧
      sSup (Set.range fun q : S × S × hypercube 2 1 ↦ |G_std q.1.1 q.2.1.1 q.2.2.1 -
        net.eval (sampleAtCenters y q.1.1) (sampleAtCenters c q.2.1.1) q.2.2.1|) ≤ 1 / 4) := by
  intro S G_std
  have hS : IsLipschitzBoundedSet 2 1 1 2 S := lipschitzBoundedSet_full 2 1 1 2
  have h0S : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ∈ S :=
    const_mem_full zero_le_one 0 (by norm_num)
  have h2S : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ)) ∈ S :=
    const_mem_full zero_le_one 2 (by norm_num)
  have h02 : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ≠ fun _ ↦ (2 : ℝ) := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have hG_range : ∀ α ∈ BoundedCubeBall 2 1 2, (∀ u ∈ BoundedCubeBall 2 1 2, G_std α u ∈ S) ∧
      ∀ u₁ ∈ BoundedCubeBall 2 1 2, ∀ u₂ ∈ BoundedCubeBall 2 1 2,
        supCubeDist 2 1 (G_std α u₁) (G_std α u₂) ≤ 1 * lpCubeDist 2 1 2 u₁ u₂ :=
    fun α hα ↦ ⟨fun u hu ↦ gProdOp_mem_full (by norm_num) (by norm_num) hα hu,
      fun u₁ hu₁ u₂ hu₂ ↦ gProdOp_lip_u (by norm_num) zero_le_one (by norm_num)
        (by norm_num) hα hu₁ hu₂⟩
  have hG_lip : ∀ α₁ ∈ BoundedCubeBall 2 1 2, ∀ α₂ ∈ BoundedCubeBall 2 1 2,
      ∀ u ∈ BoundedCubeBall 2 1 2,
        supCubeDist 2 1 (G_std α₁ u) (G_std α₂ u) ≤ 1 * lpCubeDist 2 1 2 α₁ α₂ :=
    fun α₁ hα₁ α₂ hα₂ u hu ↦ gProdOp_lip_alpha (by norm_num) zero_le_one
      (by norm_num) (by norm_num) hα₁ hα₂ hu
  have hG_nontriv : G_std (fun _ ↦ 2) (fun _ ↦ 2) (WithLp.toLp 2 ![1, 0]) ≠
      G_std (fun _ ↦ 0) (fun _ ↦ 0) (WithLp.toLp 2 ![-1, 0]) := by
    change (1 / 64 : ℝ) * (∫ _ in hypercube 2 1, (2 : ℝ)) * (∫ _ in hypercube 2 1, (2 : ℝ)) +
        (1 / 16 : ℝ) * (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0 ≠
      (1 / 64 : ℝ) * (∫ _ in hypercube 2 1, (0 : ℝ)) * (∫ _ in hypercube 2 1, (0 : ℝ)) +
        (1 / 16 : ℝ) * (WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2)) 0
    simp only [integral_const_cube2]
    norm_num
  have h2_ball : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ)) ∈ BoundedCubeBall 2 1 2 :=
    subset_boundedCubeBall_of_isLipschitzBoundedSet zero_le_one hS h2S
  refine ⟨hS, ⟨h0S, h2S, h02⟩, hG_range, hG_lip, hG_nontriv, fun C_g hCg ↦
    (thm_functionApproximation_width_counterexample (d_U := 2) (p := 1) (by decide) (by decide)
      zero_lt_one (by norm_num) zero_lt_one hCg).2.2, ?_, ?_, ?_, ?_⟩
  · obtain ⟨C_V, C_δ, C', _, _, _, _, _, _, hCV, hCδ, hC', _, _, _, _, _, _, halt⟩ :=
      exists_single_operator_alt_approx (by decide : 1 ≤ 2) zero_lt_one zero_lt_one (by norm_num)
        zero_lt_one zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) hS hS
        (hG_range _ h2_ball).1 (hG_range _ h2_ball).2
    have hcov := exists_ball_cover_hypercube (by decide : 1 ≤ 2) zero_lt_one
      (by positivity : 0 < C_δ * (1 / 4 : ℝ) ^ (2 + 1))
    let M_U := Nat.floor (2 * 1 * Real.sqrt 2 / (C_δ * (1 / 4 : ℝ) ^ (2 + 1))) + 1
    let c : Fin (M_U ^ 2) → EuclideanSpace ℝ (Fin 2) := uniformGridPoint 2 1 M_U
    obtain ⟨L_1, K_1, κ_1, τ, τHat, L_2, K_2, κ_2, b, _, _, _, _, _, hτc, hτHc, _, _, _, _, hbc, _,
      happr, hsup, _⟩ := halt (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) c hcov.1 hcov.2.1
    exact ⟨M_U ^ 2, _, _, L_1, K_1, L_2, K_2, κ_1, κ_2, c, τ, τHat, b, hτc, hτHc, hbc, hcov.1,
      ⟨(1 / 4 : ℝ), by rintro _ ⟨⟨u, x⟩, rfl⟩; exact (happr u.1 u.2).2 x.1 x.2⟩,
      fun u hu x hx ↦ (happr u hu).2 x hx, hsup⟩
  · obtain ⟨_, _, B₀_s, hB₀_s, εFn_s, hθ_s, hbud_s⟩ :=
      exists_single_operator_reversed_param_budget_rate (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
        zero_lt_one zero_lt_one (by norm_num) zero_lt_one zero_lt_one zero_lt_one
        (by norm_num : (1 : ℝ) ≤ 2) hS hS (hG_range _ h2_ball).1 (hG_range _ h2_ball).2
    refine ⟨B₀_s, hB₀_s, εFn_s, by simpa only [Nat.cast_ofNat] using hθ_s, fun {B} hB ↦ ?_⟩
    obtain ⟨ε, n_c, N, H, L_1, K_1, L_2, K_2, κ_1, κ_2, c, τ, b, u_k, h1, h2, h3, h4, h5, hc_mem,
      huk, h6, happr, h7⟩ := hbud_s hB
    exact ⟨ε, n_c, N, H, L_1, K_1, L_2, K_2, κ_1, κ_2, c, τ, b, u_k, h1, h2, h3, h4, h5, hc_mem,
      huk, h6, ⟨ε, by rintro _ ⟨⟨u, x⟩, rfl⟩; exact (happr u.1 u.2).2 x.1 x.2⟩,
      fun u hu x hx ↦ (happr u hu).2 x hx, h7⟩
  · obtain ⟨B₀_m, hB₀_m, εFn_m, hθ_m, hbud_m⟩ :=
      exists_multiple_operator_param_budget_rate (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
        (by decide : 1 ≤ 2) zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num)
        zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 : ℝ) ≤ 2) hS hS hS hG_range hG_lip
    refine ⟨B₀_m, hB₀_m, εFn_m, hθ_m, fun {B} hB ↦ ?_⟩
    obtain ⟨h1, h2, n_cW, n_cU, P, N, H, L_1, K_1, L_2, K_2, L_3, K_3, κ_1, κ_2, κ_3, y, c, τ, b,
      u_k, l, α_p, h3, h4, h5, hy_mem, hc_mem, hαp, huk, h6, happr, h7⟩ := hbud_m hB
    exact ⟨h1, h2, n_cW, n_cU, P, N, H, L_1, K_1, L_2, K_2, L_3, K_3, κ_1, κ_2, κ_3, y, c, τ, b,
      u_k, l, α_p, h3, h4, h5, hy_mem, hc_mem, hαp, huk, h6,
      ⟨εFn_m B, by rintro _ ⟨⟨α, u, x⟩, rfl⟩; exact (happr α.1 α.2 u.1 u.2).2 x.1 x.2⟩,
      fun α hα u hu x hx ↦ (happr α hα u hu).2 x hx, h7⟩
  · obtain ⟨C_V, C_δ, _, C_ζ, C'', _, _, _, _, _, _, _, _, _, hCV, hCδ, _, hCζ, hC'', _, _, _, _, _,
      _, _, _, _, hdeep⟩ := exists_deepMNO_scaling_approx (by decide : 1 ≤ 2) zero_lt_one
        zero_lt_one zero_lt_one (by norm_num) (by norm_num) zero_lt_one zero_lt_one zero_lt_one
        zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 2) hS hS hS
        hG_range hG_lip
    let ζ := C_ζ * (1 / 4 : ℝ)
    have hcovW := exists_ball_cover_hypercube (by decide : 1 ≤ 2) zero_lt_one
      (mul_pos hCζ (by norm_num : (0 : ℝ) < 1 / 4))
    let M_W := Nat.floor (2 * 1 * Real.sqrt 2 / ζ) + 1
    let n_cW := M_W ^ 2
    let y : Fin n_cW → EuclideanSpace ℝ (Fin 2) := uniformGridPoint 2 1 M_W
    let P := max 2 ⌈2 * C'' * Real.sqrt n_cW / (1 / 4 : ℝ)⌉₊
    let M_P := 2 * C'' * Real.sqrt n_cW + 1
    let M_N := 2 * C_V * Real.sqrt 2 + 1
    let δ := C_δ * (1 / 4 : ℝ) ^ ((2 + 1) * (n_cW + 1)) /
      (M_N ^ 2 * (2 * M_P ^ n_cW) ^ (2 + 1))
    have hδ_pos : 0 < δ :=
      div_pos (mul_pos hCδ (pow_pos (by norm_num) _))
        (mul_pos (pow_pos (by positivity) 2) (pow_pos (by positivity) _))
    have hcovU := exists_ball_cover_hypercube (by decide : 1 ≤ 2) zero_lt_one hδ_pos
    let M_U := Nat.floor (2 * 1 * Real.sqrt 2 / δ) + 1
    let n_cU := M_U ^ 2
    let c : Fin n_cU → EuclideanSpace ℝ (Fin 2) := uniformGridPoint 2 1 M_U
    obtain ⟨L_1, K_1, κ_1, _, L_2, K_2, κ_2, _, _, L_3, K_3, κ_3, _, _, net, hnetP, hnetH, _, _, _,
      _, _, hnetl, _, _, _, _, _, _, hτnet, _, _, _, _, _, hnetb, _, _, _, happr, hsup⟩ :=
      hdeep (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) y hcovW.1 hcovW.2.1 c hcovU.1 hcovU.2.1
    exact ⟨n_cW, n_cU, P, _, _, L_1, K_1, L_2, K_2, L_3, K_3, κ_1, κ_2, κ_3, y, c, net, hnetP,
      hnetH, hnetl, hnetb, hτnet, hcovW.1, hcovU.1,
      ⟨(1 / 4 : ℝ), by rintro _ ⟨⟨α, u, x⟩, rfl⟩; exact (happr α.1 α.2 u.1 u.2).2 x.1 x.2⟩,
      fun α hα u hu x hx ↦ (happr α hα u hu).2 x hx, hsup⟩

/-- Joint non-vacuity witness with strictly parameter-dependent input/output hypercube radii
`γ_U(α'), γ_V(α') ∈ [1, 2]` on a shared non-constant operator `G_var`, jointly verifying
Remark 3.19 Cases II (`exists_mno_scaling_approx_shared_domain`), III
(`exists_mno_scaling_approx_shared_range`), and I (`exists_mno_scaling_approx_distinct`). -/
theorem nonvacuity_varying_domain_variants :
    let W : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
      {α | (∀ x ∈ hypercube 2 1, ∀ y ∈ hypercube 2 1, |α x - α y| ≤ 1 * ‖x - y‖) ∧
        ∀ x ∈ hypercube 2 1, |α x| ≤ 2}
    let γ_U : (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ := fun α' ↦ 1 + 1 / (1 + (α' 0) ^ 2)
    let γ_V : (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ :=
      fun α' ↦ 1 + 1 / (1 + (α' (WithLp.toLp 2 ![1, 0])) ^ 2)
    let U : (EuclideanSpace ℝ (Fin 2) → ℝ) → Set (EuclideanSpace ℝ (Fin 2) → ℝ) := fun α' ↦
      {u | (∀ x ∈ hypercube 2 (γ_U α'), ∀ y ∈ hypercube 2 (γ_U α'), |u x - u y| ≤ 1 * ‖x - y‖) ∧
        ∀ x ∈ hypercube 2 (γ_U α'), |u x| ≤ 2}
    let U_eval : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
      {u | (∀ x ∈ hypercube 2 2, ∀ y ∈ hypercube 2 2, |u x - u y| ≤ 1 * ‖x - y‖) ∧
        ∀ x ∈ hypercube 2 2, |u x| ≤ 2}
    let V : (EuclideanSpace ℝ (Fin 2) → ℝ) → Set (EuclideanSpace ℝ (Fin 2) → ℝ) := fun α' ↦
      {v | (∀ x ∈ hypercube 2 (γ_V α'), ∀ y ∈ hypercube 2 (γ_V α'), |v x - v y| ≤ 1 * ‖x - y‖) ∧
        ∀ x ∈ hypercube 2 (γ_V α'), |v x| ≤ 2}
    let G_var : (EuclideanSpace ℝ (Fin 2) → ℝ) → (EuclideanSpace ℝ (Fin 2) → ℝ) →
        (EuclideanSpace ℝ (Fin 2) → ℝ) := fun α u x ↦
      (1 / 64 : ℝ) * (∫ y in hypercube 2 1, α y) * (∫ y in hypercube 2 1, u y) + (1 / 16 : ℝ) * x 0
    IsLipschitzBoundedSet 2 1 1 2 W ∧
    (∀ α', IsLipschitzBoundedSet 2 (γ_U α') 1 2 (U α') ∧
      IsLipschitzBoundedSet 2 (γ_V α') 1 2 (V α') ∧ 1 ≤ γ_U α' ∧ γ_U α' ≤ 2 ∧
      1 ≤ γ_V α' ∧ γ_V α' ≤ 2 ∧ U_eval ⊆ U α') ∧
    ((fun _ ↦ (0 : ℝ)) ∈ W ∧ (fun _ ↦ (1 : ℝ)) ∈ W ∧
      γ_U (fun _ ↦ 0) ≠ γ_U (fun _ ↦ 1) ∧ γ_V (fun _ ↦ 0) ≠ γ_V (fun _ ↦ 1)) ∧
    ((fun _ ↦ (0 : ℝ)) ∈ U_eval ∧ (fun _ ↦ (2 : ℝ)) ∈ U_eval ∧
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ≠ fun _ ↦ (2 : ℝ)) ∧
    G_var (fun _ ↦ 2) (fun _ ↦ 2) (WithLp.toLp 2 ![1, 0]) ≠
      G_var (fun _ ↦ 0) (fun _ ↦ 0) (WithLp.toLp 2 ![-1, 0]) ∧
    (∃ (n_cW n_cU P H L_2 K_2 L_3 K_3 : ℕ) (κ_2 κ_3 : ℝ)
        (N L_1 K_1 : Fin (P ^ n_cW) → ℕ) (κ_1 : Fin (P ^ n_cW) → ℝ)
        (y : Fin n_cW → EuclideanSpace ℝ (Fin 2)) (c : Fin n_cU → EuclideanSpace ℝ (Fin 2))
        (α_p : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (net : DeepMNO n_cW n_cU 2),
      (∀ m, y m ∈ hypercube 2 1) ∧ (∀ m, c m ∈ hypercube 2 1) ∧
      (∀ p, α_p p ∈ BoundedCubeBall 2 1 2) ∧
      net.P = P ^ n_cW ∧ (∀ p : Fin net.P, net.H p = H ^ n_cU) ∧
      InReluClass (hypercube n_cW 2) L_3 (2 * n_cW) K_3 κ_3 1 net.l ∧
      (∀ p : Fin net.P, InReluClass (hypercube n_cU 2) L_2 (2 * n_cU) K_2 κ_2 1 (net.b p)) ∧
      (∀ (h : net.P = P ^ n_cW) (p : Fin (P ^ n_cW)) (k : Fin (net.H (Fin.cast h.symm p))),
        InLinearCombReluClass (N p ^ 2) (hypercube 2 (γ_V (α_p p))) (L_1 p) 4 (K_1 p) (κ_1 p) 1
          (net.τ (Fin.cast h.symm p) k)) ∧
      BddAbove (Set.range fun q : W × W × hypercube 2 1 ↦ |G_var q.1.1 q.2.1.1 q.2.2.1 -
        net.eval (sampleAtCenters y q.1.1) (sampleAtCenters c q.2.1.1) q.2.2.1|) ∧
      (∀ α ∈ W, ∀ u ∈ W, ∀ x ∈ hypercube 2 1,
        |G_var α u x - net.eval (sampleAtCenters y α) (sampleAtCenters c u) x| ≤ 1 / 4) ∧
      sSup (Set.range fun q : W × W × hypercube 2 1 ↦ |G_var q.1.1 q.2.1.1 q.2.2.1 -
        net.eval (sampleAtCenters y q.1.1) (sampleAtCenters c q.2.1.1) q.2.2.1|) ≤ 1 / 4) ∧
    (∃ (n_cW P N L_1 K_1 L_3 K_3 : ℕ) (κ_1 κ_3 : ℝ)
        (y : Fin n_cW → EuclideanSpace ℝ (Fin 2))
        (l : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin n_cW) → ℝ)
        (α_p : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (n_cU H L_2 K_2 : Fin (P ^ n_cW) → ℕ) (κ_2 : Fin (P ^ n_cW) → ℝ)
        (c : ∀ p, Fin (n_cU p) → EuclideanSpace ℝ (Fin 2))
        (b : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin (n_cU p)) → ℝ)
        (τHat : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin 2) → ℝ),
      InReluClass (hypercube n_cW 2) L_3 (2 * n_cW) K_3 κ_3 1 l ∧
      (∀ p, InReluClass (hypercube (n_cU p) 2) (L_2 p) (2 * n_cU p) (K_2 p) (κ_2 p) 1 (b p)) ∧
      (∀ p k, InLinearCombReluClass (N ^ 2) (hypercube 2 1) L_1 4 K_1 κ_1 1 (τHat p k)) ∧
      (∀ m, y m ∈ hypercube 2 1) ∧ (∀ p, α_p p ∈ BoundedCubeBall 2 1 2) ∧
      (∀ p m, c p m ∈ hypercube 2 (γ_U (α_p p))) ∧
      BddAbove (Set.range fun q : W × U_eval × hypercube 2 1 ↦ |G_var q.1.1 q.2.1.1 q.2.2.1 -
        ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H p ^ n_cU p),
          l p (sampleAtCenters y q.1.1) * b p k (sampleAtCenters (c p) q.2.1.1) *
            τHat p k q.2.2.1|) ∧
      (∀ α ∈ W, ∀ u ∈ U_eval, ∀ x ∈ hypercube 2 1, |G_var α u x -
        ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H p ^ n_cU p),
          l p (sampleAtCenters y α) * b p k (sampleAtCenters (c p) u) * τHat p k x| ≤ 1 / 4) ∧
      sSup (Set.range fun q : W × U_eval × hypercube 2 1 ↦ |G_var q.1.1 q.2.1.1 q.2.2.1 -
        ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H p ^ n_cU p),
          l p (sampleAtCenters y q.1.1) * b p k (sampleAtCenters (c p) q.2.1.1) *
            τHat p k q.2.2.1|) ≤ 1 / 4) ∧
    (∃ (n_cW P L_3 K_3 : ℕ) (κ_3 : ℝ) (y : Fin n_cW → EuclideanSpace ℝ (Fin 2))
        (l : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin n_cW) → ℝ)
        (α_p : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (N L_1 K_1 n_cU H L_2 K_2 : Fin (P ^ n_cW) → ℕ) (κ_1 κ_2 : Fin (P ^ n_cW) → ℝ)
        (c : ∀ p, Fin (n_cU p) → EuclideanSpace ℝ (Fin 2))
        (b : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin (n_cU p)) → ℝ)
        (τHat : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin 2) → ℝ),
      InReluClass (hypercube n_cW 2) L_3 (2 * n_cW) K_3 κ_3 1 l ∧
      (∀ p, InReluClass (hypercube (n_cU p) 2) (L_2 p) (2 * n_cU p) (K_2 p) (κ_2 p) 1 (b p)) ∧
      (∀ p k, InLinearCombReluClass (N p ^ 2) (hypercube 2 (γ_V (α_p p))) (L_1 p) 4 (K_1 p)
        (κ_1 p) 1 (τHat p k)) ∧
      (∀ m, y m ∈ hypercube 2 1) ∧ (∀ p, α_p p ∈ BoundedCubeBall 2 1 2) ∧
      (∀ p m, c p m ∈ hypercube 2 (γ_U (α_p p))) ∧
      BddAbove (Set.range fun q : W × U_eval × hypercube 2 1 ↦ |G_var q.1.1 q.2.1.1 q.2.2.1 -
        ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H p ^ n_cU p),
          l p (sampleAtCenters y q.1.1) * b p k (sampleAtCenters (c p) q.2.1.1) *
            τHat p k q.2.2.1|) ∧
      (∀ α ∈ W, ∀ u ∈ U_eval, ∀ x ∈ hypercube 2 1, |G_var α u x -
        ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H p ^ n_cU p),
          l p (sampleAtCenters y α) * b p k (sampleAtCenters (c p) u) * τHat p k x| ≤ 1 / 4) ∧
      sSup (Set.range fun q : W × U_eval × hypercube 2 1 ↦ |G_var q.1.1 q.2.1.1 q.2.2.1 -
        ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H p ^ n_cU p),
          l p (sampleAtCenters y q.1.1) * b p k (sampleAtCenters (c p) q.2.1.1) *
            τHat p k q.2.2.1|) ≤ 1 / 4) := by
  intro W γ_U γ_V U U_eval V G_var
  have hW : IsLipschitzBoundedSet 2 1 1 2 W := lipschitzBoundedSet_full 2 1 1 2
  have hU_set : ∀ α', IsLipschitzBoundedSet 2 (γ_U α') 1 2 (U α') :=
    fun α' ↦ lipschitzBoundedSet_full 2 (γ_U α') 1 2
  have hV_set : ∀ α', IsLipschitzBoundedSet 2 (γ_V α') 1 2 (V α') :=
    fun α' ↦ lipschitzBoundedSet_full 2 (γ_V α') 1 2
  have hU_eval_set : IsLipschitzBoundedSet 2 2 1 2 U_eval := lipschitzBoundedSet_full 2 2 1 2
  have hγ_U_bnd : ∀ α', 1 ≤ γ_U α' ∧ γ_U α' ≤ 2 := fun α' ↦ by
    have hden : (1 : ℝ) ≤ 1 + (α' 0) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    exact ⟨le_add_of_nonneg_right (div_nonneg zero_le_one (by linarith)),
      by linarith [div_le_one_of_le₀ hden (by linarith : (0 : ℝ) ≤ 1 + (α' 0) ^ 2)]⟩
  have hγ_V_bnd : ∀ α', 1 ≤ γ_V α' ∧ γ_V α' ≤ 2 := fun α' ↦ by
    have hden : (1 : ℝ) ≤ 1 + (α' (WithLp.toLp 2 ![1, 0])) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    exact ⟨le_add_of_nonneg_right (div_nonneg zero_le_one (by linarith)),
      by linarith [div_le_one_of_le₀ hden (by linarith :
        (0 : ℝ) ≤ 1 + (α' (WithLp.toLp 2 ![1, 0])) ^ 2)]⟩
  have hU_eval_sub : ∀ α', U_eval ⊆ U α' := fun α' u hu ↦
    ⟨fun x hx y hy ↦ hu.1 x (hypercube_mono_ge (hγ_U_bnd α').2 hx) y
        (hypercube_mono_ge (hγ_U_bnd α').2 hy),
      fun x hx ↦ hu.2 x (hypercube_mono_ge (hγ_U_bnd α').2 hx)⟩
  have h0W : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ∈ W :=
    const_mem_full zero_le_one 0 (by norm_num)
  have h1W : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ∈ W :=
    const_mem_full zero_le_one 1 (by norm_num)
  have hγ_U_ne : γ_U (fun _ ↦ 0) ≠ γ_U (fun _ ↦ 1) := by dsimp [γ_U]; norm_num
  have hγ_V_ne : γ_V (fun _ ↦ 0) ≠ γ_V (fun _ ↦ 1) := by dsimp [γ_V]; norm_num
  have h0Ue : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ∈ U_eval :=
    const_mem_full zero_le_one 0 (by norm_num)
  have h2Ue : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ)) ∈ U_eval :=
    const_mem_full zero_le_one 2 (by norm_num)
  have h02 : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ≠ fun _ ↦ (2 : ℝ) := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have hG_nontriv : G_var (fun _ ↦ 2) (fun _ ↦ 2) (WithLp.toLp 2 ![1, 0]) ≠
      G_var (fun _ ↦ 0) (fun _ ↦ 0) (WithLp.toLp 2 ![-1, 0]) := by
    change (1 / 64 : ℝ) * (∫ _ in hypercube 2 1, (2 : ℝ)) * (∫ _ in hypercube 2 1, (2 : ℝ)) +
        (1 / 16 : ℝ) * (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0 ≠
      (1 / 64 : ℝ) * (∫ _ in hypercube 2 1, (0 : ℝ)) * (∫ _ in hypercube 2 1, (0 : ℝ)) +
        (1 / 16 : ℝ) * (WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2)) 0
    simp only [integral_const_cube2]
    norm_num
  have hG_lip_1 : ∀ α₁ ∈ BoundedCubeBall 2 1 2, ∀ α₂ ∈ BoundedCubeBall 2 1 2,
      ∀ u ∈ BoundedCubeBall 2 1 2,
        supCubeDist 2 1 (G_var α₁ u) (G_var α₂ u) ≤ 1 * lpCubeDist 2 1 2 α₁ α₂ :=
    fun α₁ hα₁ α₂ hα₂ u hu ↦ gProdOp_lip_alpha (by norm_num) zero_le_one
      (by norm_num) (by norm_num) hα₁ hα₂ hu
  have hG_var_range : ∀ α' ∈ BoundedCubeBall 2 1 2,
      (∀ u ∈ BoundedCubeBall 2 (γ_U α') 2, G_var α' u ∈ V α') ∧
      ∀ u₁ ∈ BoundedCubeBall 2 (γ_U α') 2, ∀ u₂ ∈ BoundedCubeBall 2 (γ_U α') 2,
        supCubeDist 2 (γ_V α') (G_var α' u₁) (G_var α' u₂) ≤
          1 * lpCubeDist 2 (γ_U α') 2 u₁ u₂ := fun α' hα' ↦ by
    have hloU := (hγ_U_bnd α').1
    have hhiV := (hγ_V_bnd α').2
    have hloV : 0 ≤ γ_V α' := by linarith [(hγ_V_bnd α').1]
    refine ⟨fun u hu ↦ gProdOp_mem_full (by norm_num) (by linarith) hα'
        (mem_boundedCubeBall_cube2_of_ge hloU hu),
      fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    have h1 := gProdOp_lip_u (cMul := 1 / 64) (β := 2) (r := 2) (L_G := 1) (by norm_num)
      hloV (by norm_num) (by norm_num) hα'
      (mem_boundedCubeBall_cube2_of_ge hloU hu₁) (mem_boundedCubeBall_cube2_of_ge hloU hu₂)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (lpCubeDist_cube2_le_of_ge hloU hu₁ hu₂) zero_le_one)
  have hG_shared_U_range : ∀ α' ∈ BoundedCubeBall 2 1 2,
      (∀ u ∈ BoundedCubeBall 2 1 2, G_var α' u ∈ V α') ∧
      ∀ u₁ ∈ BoundedCubeBall 2 1 2, ∀ u₂ ∈ BoundedCubeBall 2 1 2,
        supCubeDist 2 (γ_V α') (G_var α' u₁) (G_var α' u₂) ≤ 1 * lpCubeDist 2 1 2 u₁ u₂ :=
    fun α' hα' ↦ ⟨fun u hu ↦
        gProdOp_mem_full (by norm_num) (by linarith [(hγ_V_bnd α').2]) hα' hu,
      fun u₁ hu₁ u₂ hu₂ ↦
        gProdOp_lip_u (by norm_num) (by linarith [(hγ_V_bnd α').1])
          (by norm_num) (by norm_num) hα' hu₁ hu₂⟩
  have hG_shared_V_range : ∀ α' ∈ BoundedCubeBall 2 1 2,
      (∀ u ∈ BoundedCubeBall 2 (γ_U α') 2, G_var α' u ∈ W) ∧
      ∀ u₁ ∈ BoundedCubeBall 2 (γ_U α') 2, ∀ u₂ ∈ BoundedCubeBall 2 (γ_U α') 2,
        supCubeDist 2 1 (G_var α' u₁) (G_var α' u₂) ≤ 1 * lpCubeDist 2 (γ_U α') 2 u₁ u₂ :=
    fun α' hα' ↦ by
    have hloU := (hγ_U_bnd α').1
    refine ⟨fun u hu ↦ gProdOp_mem_full (by norm_num) (by norm_num) hα'
        (mem_boundedCubeBall_cube2_of_ge hloU hu),
      fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    have h1 := gProdOp_lip_u (cMul := 1 / 64) (β := 2) (r := 2) (L_G := 1) (by norm_num)
      zero_le_one (by norm_num) (by norm_num) hα'
      (mem_boundedCubeBall_cube2_of_ge hloU hu₁) (mem_boundedCubeBall_cube2_of_ge hloU hu₂)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (lpCubeDist_cube2_le_of_ge hloU hu₁ hu₂) zero_le_one)
  refine ⟨hW, fun α' ↦ ⟨hU_set α', hV_set α', (hγ_U_bnd α').1, (hγ_U_bnd α').2, (hγ_V_bnd α').1,
    (hγ_V_bnd α').2, hU_eval_sub α'⟩, ⟨h0W, h1W, hγ_U_ne, hγ_V_ne⟩, ⟨h0Ue, h2Ue, h02⟩, hG_nontriv,
    ?_, ?_, ?_⟩
  · obtain ⟨_, C_V_sup, C_δ, _, C_ζ, C'', _, _, _, _, _, _, _, _, _, _, hCV_sup, hCδ, _,
      hCζ, hC'', _, _, _, _, _, _, _, _, hc2⟩ := exists_mno_scaling_approx_shared_domain
        (by decide : 1 ≤ 2) (γ_W := 1) (γ_U := 1) (β_W := 2) (β_U := 2) (L_W := 1) (L_U := 1)
        (L_G := 1) (r_G := 2) (γ_V_eval := 1) (γ_V_sup := 2) (L_V_sup := 1) (L_fU_sup := 2)
        zero_lt_one zero_lt_one (by norm_num) (by norm_num) zero_lt_one zero_lt_one zero_lt_one
        (by norm_num) zero_lt_one (by norm_num) zero_lt_one (by norm_num)
        (fun α' _ ↦ hγ_V_bnd α') (fun _ _ ↦ ⟨zero_lt_one, le_rfl⟩) (fun _ _ ↦ zero_lt_one)
        (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) hW hW (fun α' _ ↦ hV_set α')
        hG_shared_U_range hG_lip_1
    let ζ := C_ζ * (1 / 4 : ℝ)
    have hcovW := exists_ball_cover_hypercube (by decide : 1 ≤ 2) zero_lt_one
      (mul_pos hCζ (by norm_num : (0 : ℝ) < 1 / 4))
    let M_W := Nat.floor (2 * 1 * Real.sqrt 2 / ζ) + 1
    let n_cW := M_W ^ 2
    let y : Fin n_cW → EuclideanSpace ℝ (Fin 2) := uniformGridPoint 2 1 M_W
    let P := max 2 ⌈2 * C'' * Real.sqrt n_cW / (1 / 4 : ℝ)⌉₊
    let ε₁ := (1 / 4 : ℝ) / (2 * (P : ℝ) ^ n_cW)
    let δ := C_δ * ε₁ ^ (2 + 1)
    have hδ_pos : 0 < δ := mul_pos hCδ (pow_pos (div_pos (by norm_num) (by positivity)) _)
    have hcovU := exists_ball_cover_hypercube (by decide : 1 ≤ 2) zero_lt_one hδ_pos
    let M_U := Nat.floor (2 * 1 * Real.sqrt 2 / δ) + 1
    let n_cU := M_U ^ 2
    let c : Fin n_cU → EuclideanSpace ℝ (Fin 2) := uniformGridPoint 2 1 M_U
    obtain ⟨N, L_1, K_1, κ_1, _, _, _, _, _, _, _, _, _, _, α_p, net, hnetP, hnetH, _, _, _, _,
      _, hnetl, hαp, _, _, _, _, _, _, hτnet, _, _, _, _, _, hnetb, _, _, _, happr, hsup⟩ :=
      hc2 (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) y hcovW.1 hcovW.2.1 c hcovU.1 hcovU.2.1
    exact ⟨n_cW, n_cU, P, _, _, _, _, _, _, _, N, L_1, K_1, κ_1, y, c, α_p, net, hcovW.1,
      hcovU.1, hαp, hnetP, hnetH, hnetl, hnetb, hτnet,
      ⟨(1 / 4 : ℝ), by rintro _ ⟨⟨α, u, x⟩, rfl⟩; exact (happr α.1 α.2 u.1 u.2).2 x.1 x.2⟩,
      fun α hα u hu x hx ↦ (happr α hα u hu).2 x hx, hsup⟩
  · obtain ⟨C_V, C_δ, _, _, _, _, C_ζ, C'', _, _, _, _, _, _, hCV, _, _, _, hCζ, hC'', _, _, _,
      hc3_pos, hc3⟩ := exists_mno_scaling_approx_shared_range (by decide : 1 ≤ 2)
        (γ_W := 1) (γ_V := 1) (β_W := 2) (β_V := 2) (L_W := 1) (L_V := 1) (L_G := 1) (r_G := 2)
        zero_lt_one zero_lt_one (by norm_num) zero_lt_one zero_lt_one zero_lt_one (by norm_num)
        (fun α' _ ↦ by linarith [(hγ_U_bnd α').1]) (fun _ _ ↦ by norm_num)
        (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ by norm_num) hW
        (fun α' _ ↦ hU_set α') (fun α' _ ↦ hU_eval_sub α') hW hG_shared_V_range
        (fun α₁ h₁ α₂ h₂ u hu ↦ hG_lip_1 α₁ h₁ α₂ h₂ u
          (mem_boundedCubeBall_cube2_of_ge (by norm_num)
            (subset_boundedCubeBall_of_isLipschitzBoundedSet zero_le_one hU_eval_set hu)))
    let ζ := C_ζ * (1 / 4 : ℝ)
    have hζ : 0 < ζ := mul_pos hCζ (by norm_num)
    have hcovW := exists_ball_cover_hypercube (by decide : 1 ≤ 2) zero_lt_one hζ
    let M_W := Nat.floor (2 * 1 * Real.sqrt 2 / ζ) + 1
    let n_cW := M_W ^ 2
    let y : Fin n_cW → EuclideanSpace ℝ (Fin 2) := uniformGridPoint 2 1 M_W
    let P := max 2 ⌈2 * C'' * Real.sqrt n_cW / (1 / 4 : ℝ)⌉₊
    let ε₁ := (1 / 4 : ℝ) / (2 * (P : ℝ) ^ n_cW)
    obtain ⟨L_1, K_1, κ_1, τ, L_3, K_3, κ_3, l, α_p, _, _, _, _, hl_c, hαp, _, _, _, _,
      hτ_c, hc3_inner⟩ := hc3 (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) y hcovW.1 hcovW.2.1
    have hcovU := fun p ↦ exists_ball_cover_hypercube (by decide : 1 ≤ 2)
      (by linarith [(hγ_U_bnd (α_p p)).1] : 0 < γ_U (α_p p))
      (by have := (hc3_pos (α_p p) (hαp p)).1; positivity :
        0 < C_δ (α_p p) * ε₁ ^ (2 + 1))
    let M_U : Fin (P ^ n_cW) → ℕ := fun p ↦
      Nat.floor (2 * γ_U (α_p p) * Real.sqrt 2 / (C_δ (α_p p) * ε₁ ^ (2 + 1))) + 1
    let n_cU : Fin (P ^ n_cW) → ℕ := fun p ↦ M_U p ^ 2
    let c : ∀ p, Fin (n_cU p) → EuclideanSpace ℝ (Fin 2) :=
      fun p m ↦ uniformGridPoint 2 (γ_U (α_p p)) (M_U p) m
    obtain ⟨L_2, K_2, κ_2, b, _, τHat, _, _, _, _, hb_c, hτH_c, _, _, happr, hsup⟩ :=
      hc3_inner c (fun p m ↦ (hcovU p).1 m) (fun p u_x hu ↦ (hcovU p).2.1 u_x hu)
    exact ⟨n_cW, P, _, L_1, K_1, L_3, K_3, κ_1, κ_3, y, l, α_p, n_cU, _, L_2, K_2, κ_2, c, b,
      τHat, hl_c, hb_c, hτH_c, hcovW.1, hαp, fun p m ↦ (hcovU p).1 m,
      ⟨(1 / 4 : ℝ), by rintro _ ⟨⟨α, u, x⟩, rfl⟩; exact (happr α.1 α.2 u.1 u.2).2 x.1 x.2⟩,
      fun α hα u hu x hx ↦ (happr α hα u hu).2 x hx, hsup⟩
  · obtain ⟨_, C_δ, _, _, _, _, _, _, _, C_ζ, C'', _, _, _, hCζ, hC'', _, _, _,
      hc1_pos, hc1⟩ := exists_mno_scaling_approx_distinct (by decide : 1 ≤ 2) (γ_W := 1)
        (β_W := 2) (L_W := 1) (L_G := 1) (r_G := 2) (γ_V_eval := 1) zero_lt_one (by norm_num)
        zero_lt_one zero_lt_one (by norm_num) zero_lt_one
        (fun α' _ ↦ by linarith [(hγ_U_bnd α').1]) (fun α' _ ↦ (hγ_V_bnd α').1)
        (fun _ _ ↦ by norm_num) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
        (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ by norm_num) hW (fun α' _ ↦ hU_set α')
        (fun α' _ ↦ hU_eval_sub α') (fun α' _ ↦ hV_set α') hG_var_range
        (fun α₁ h₁ α₂ h₂ u hu ↦ hG_lip_1 α₁ h₁ α₂ h₂ u
          (mem_boundedCubeBall_cube2_of_ge (by norm_num)
            (subset_boundedCubeBall_of_isLipschitzBoundedSet zero_le_one hU_eval_set hu)))
    let ζ := C_ζ * (1 / 4 : ℝ)
    have hζ : 0 < ζ := mul_pos hCζ (by norm_num)
    have hcovW := exists_ball_cover_hypercube (by decide : 1 ≤ 2) zero_lt_one hζ
    let M_W := Nat.floor (2 * 1 * Real.sqrt 2 / ζ) + 1
    let n_cW := M_W ^ 2
    let y : Fin n_cW → EuclideanSpace ℝ (Fin 2) := uniformGridPoint 2 1 M_W
    let P := max 2 ⌈2 * C'' * Real.sqrt n_cW / (1 / 4 : ℝ)⌉₊
    let ε₁ := (1 / 4 : ℝ) / (2 * (P : ℝ) ^ n_cW)
    obtain ⟨L_3, K_3, κ_3, l, α_p, _, _, _, _, hl_c, hαp, hc1_inner⟩ :=
      hc1 (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) y hcovW.1 hcovW.2.1
    have hcovU := fun p ↦ exists_ball_cover_hypercube (by decide : 1 ≤ 2)
      (by linarith [(hγ_U_bnd (α_p p)).1] : 0 < γ_U (α_p p))
      (by have := (hc1_pos (α_p p) (hαp p)).2.1; positivity :
        0 < C_δ (α_p p) * ε₁ ^ (2 + 1))
    let M_U : Fin (P ^ n_cW) → ℕ := fun p ↦
      Nat.floor (2 * γ_U (α_p p) * Real.sqrt 2 / (C_δ (α_p p) * ε₁ ^ (2 + 1))) + 1
    let n_cU : Fin (P ^ n_cW) → ℕ := fun p ↦ M_U p ^ 2
    let c : ∀ p, Fin (n_cU p) → EuclideanSpace ℝ (Fin 2) :=
      fun p m ↦ uniformGridPoint 2 (γ_U (α_p p)) (M_U p) m
    obtain ⟨L_1, K_1, κ_1, _, L_2, K_2, κ_2, b, _, τHat, _, _, _, _, _, _, _, _, _, hb_c,
      hτH_c, _, _, happr, hsup⟩ :=
      hc1_inner c (fun p m ↦ (hcovU p).1 m) (fun p u_x hu ↦ (hcovU p).2.1 u_x hu)
    exact ⟨n_cW, P, L_3, K_3, κ_3, y, l, α_p, _, L_1, K_1, n_cU, _, L_2, K_2, κ_1, κ_2, c, b,
      τHat, hl_c, hb_c, hτH_c, hcovW.1, hαp, fun p m ↦ (hcovU p).1 m,
      ⟨(1 / 4 : ℝ), by rintro _ ⟨⟨α, u, x⟩, rfl⟩; exact (happr α.1 α.2 u.1 u.2).2 x.1 x.2⟩,
      fun α hα u hu x hx ↦ (happr α hα u hu).2 x hx, hsup⟩

/-- Joint non-vacuity witness on an explicit two-node stable linear reconstruction grid `(y, ψ)`
on `[-1,1]^2` (`Λ = 3`, `β = 3`) and a non-constant operator `G_fin`, jointly verifying all
Remark 3.18 fixed-`ε` and budget-rate theorems (`exists_finite_basis_functional_scaling_approx`,
`exists_mno_scaling_approx_finite_basis_W`, `exists_mno_scaling_approx_finite_basis_WU`,
`exists_mno_single_log_rate_finite_basis_W`, and `exists_improved_orthonormal_basis_rate_note`). -/
theorem nonvacuity_finite_basis_remark318 :
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![1, 0]]
    let ψ : Fin 2 → (EuclideanSpace ℝ (Fin 2) → ℝ) := ![fun x ↦ 1 - x 0, fun x ↦ x 0]
    let W_fin : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
      {α | ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ ∀ x, α x = a * (1 - x 0) + b * x 0}
    let U_gen : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
      {u | (∀ x ∈ hypercube 2 1, ∀ y ∈ hypercube 2 1, |u x - u y| ≤ 2 * ‖x - y‖) ∧
        ∀ x ∈ hypercube 2 1, |u x| ≤ 3}
    let V_fin : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
      {v | (∀ x ∈ hypercube 2 1, ∀ y ∈ hypercube 2 1, |v x - v y| ≤ 1 * ‖x - y‖) ∧
        ∀ x ∈ hypercube 2 1, |v x| ≤ 2}
    let G_fin : (EuclideanSpace ℝ (Fin 2) → ℝ) → (EuclideanSpace ℝ (Fin 2) → ℝ) →
        (EuclideanSpace ℝ (Fin 2) → ℝ) := fun α u x ↦
      (1 / 1296 : ℝ) * (∫ y in hypercube 2 1, α y) * (∫ y in hypercube 2 1, u y) +
        (1 / 16 : ℝ) * x 0
    (∀ m, y m ∈ hypercube 2 1) ∧ (∀ m, ContinuousOn (ψ m) (hypercube 2 1)) ∧
    (∀ x ∈ hypercube 2 1, (∑ m : Fin 2, |ψ m x|) ≤ 3) ∧
    (∀ α ∈ W_fin, (∀ x ∈ hypercube 2 1, |α x| ≤ 3) ∧
      ∀ x ∈ hypercube 2 1, α x = basisReconstruct ψ (sampleAtCenters y α) x) ∧
    IsLipschitzBoundedSet 2 1 2 3 U_gen ∧ W_fin ⊆ U_gen ∧ IsLipschitzBoundedSet 2 1 1 2 V_fin ∧
    ((fun _ ↦ (0 : ℝ)) ∈ W_fin ∧ (fun _ ↦ (1 : ℝ)) ∈ W_fin ∧
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ≠ fun _ ↦ (1 : ℝ)) ∧
    G_fin (fun _ ↦ 1) (fun _ ↦ 1) (WithLp.toLp 2 ![1, 0]) ≠
      G_fin (fun _ ↦ 0) (fun _ ↦ 0) 0 ∧
    (∃ (P N H L_1 K_1 L_2 K_2 L_3 K_3 : ℕ) (κ_1 κ_2 κ_3 : ℝ)
        (τ : Fin (N ^ 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (b : Fin (H ^ 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (u_k : Fin (H ^ 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (l : Fin (P ^ 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (α_p : Fin (P ^ 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
      InReluClass (hypercube 2 1) L_1 4 K_1 κ_1 1 τ ∧
      InReluClass (hypercube 2 3) L_2 4 K_2 κ_2 1 b ∧
      InReluClass (hypercube 2 3) L_3 4 K_3 κ_3 1 l ∧
      (∀ k, u_k k ∈ BoundedCubeBall 2 1 (max 3 (3 * 3))) ∧
      (∀ p, α_p p ∈ BoundedCubeBall 2 1 (max 3 (3 * 3))) ∧
      BddAbove (Set.range fun q : W_fin × W_fin × hypercube 2 1 ↦ |G_fin q.1.1 q.2.1.1 q.2.2.1 -
        ∑ p : Fin (P ^ 2), ∑ k : Fin (H ^ 2), ∑ ℓ : Fin (N ^ 2),
          G_fin (α_p p) (u_k k) (uniformGridPoint 2 1 N ℓ) *
            l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters y q.2.1.1) *
            τ ℓ q.2.2.1|) ∧
      (∀ α ∈ W_fin, ∀ u ∈ W_fin, ∀ x ∈ hypercube 2 1, |G_fin α u x -
        ∑ p : Fin (P ^ 2), ∑ k : Fin (H ^ 2), ∑ ℓ : Fin (N ^ 2),
          G_fin (α_p p) (u_k k) (uniformGridPoint 2 1 N ℓ) *
            l p (sampleAtCenters y α) * b k (sampleAtCenters y u) * τ ℓ x| ≤ 1 / 4) ∧
      sSup (Set.range fun q : W_fin × W_fin × hypercube 2 1 ↦ |G_fin q.1.1 q.2.1.1 q.2.2.1 -
        ∑ p : Fin (P ^ 2), ∑ k : Fin (H ^ 2), ∑ ℓ : Fin (N ^ 2),
          G_fin (α_p p) (u_k k) (uniformGridPoint 2 1 N ℓ) *
            l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters y q.2.1.1) *
            τ ℓ q.2.2.1|) ≤ 1 / 4) ∧
    (∃ B₀ : ℝ, Real.exp 1 < B₀ ∧ ∃ εFn : ℝ → ℝ,
      (εFn =Θ[atTop] fun B ↦
        (Real.log B / Real.log (Real.log B)) ^ (-1 / ((2 : ℝ) * (2 + 1) * (2 + 1)))) ∧
      ∀ {B : ℝ}, B₀ ≤ B → 0 < εFn B ∧ εFn B ≤ 1 / 2 ∧
        ∃ (n_cU P N H L_1 K_1 L_2 K_2 L_3 K_3 : ℕ) (κ_1 κ_2 κ_3 : ℝ)
          (c : Fin n_cU → EuclideanSpace ℝ (Fin 2))
          (τ : Fin (N ^ 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
          (b : Fin (H ^ n_cU) → EuclideanSpace ℝ (Fin n_cU) → ℝ)
          (u_k : Fin (H ^ n_cU) → EuclideanSpace ℝ (Fin 2) → ℝ)
          (l : Fin (P ^ 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
          (α_p : Fin (P ^ 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
          InReluClass (hypercube 2 1) L_1 4 K_1 κ_1 1 τ ∧
          InReluClass (hypercube n_cU 3) L_2 (2 * n_cU) K_2 κ_2 1 b ∧
          InReluClass (hypercube 2 3) L_3 4 K_3 κ_3 1 l ∧
          (∀ m, c m ∈ hypercube 2 1) ∧ (∀ k, u_k k ∈ BoundedCubeBall 2 1 3) ∧
          (∀ p, α_p p ∈ BoundedCubeBall 2 1 (max 3 (3 * 3))) ∧
          ((P : ℝ) ^ 2 * (K_3 : ℝ) + (N : ℝ) ^ 2 * (K_1 : ℝ) +
            (H : ℝ) ^ n_cU * (K_2 : ℝ) ≤ B) ∧
          BddAbove (Set.range fun q : W_fin × U_gen × hypercube 2 1 ↦
            |G_fin q.1.1 q.2.1.1 q.2.2.1 -
              ∑ p : Fin (P ^ 2), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ 2),
                G_fin (α_p p) (u_k k) (uniformGridPoint 2 1 N ℓ) *
                  l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters c q.2.1.1) *
                  τ ℓ q.2.2.1|) ∧
          (∀ α ∈ W_fin, ∀ u ∈ U_gen, ∀ x ∈ hypercube 2 1, |G_fin α u x -
            ∑ p : Fin (P ^ 2), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ 2),
              G_fin (α_p p) (u_k k) (uniformGridPoint 2 1 N ℓ) *
                l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x| ≤ εFn B) ∧
          sSup (Set.range fun q : W_fin × U_gen × hypercube 2 1 ↦ |G_fin q.1.1 q.2.1.1 q.2.2.1 -
            ∑ p : Fin (P ^ 2), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ 2),
              G_fin (α_p p) (u_k k) (uniformGridPoint 2 1 N ℓ) *
                l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters c q.2.1.1) *
                τ ℓ q.2.2.1|) ≤ εFn B) ∧
    (∃ B₀ : ℝ, Real.exp 1 < B₀ ∧ ∃ εFn : ℝ → ℝ,
      (εFn =Θ[atTop] fun B ↦ (B / Real.log B) ^ (-1 / ((2 * 3 * 3 : ℕ) : ℝ))) ∧
      ∀ {B : ℝ}, B₀ ≤ B → 0 < εFn B ∧ εFn B ≤ 1 / 2 ∧
        ∃ (P N H L_1 K_1 L_2 K_2 L_3 K_3 : ℕ) (κ_1 κ_2 κ_3 : ℝ)
          (τ : Fin (N ^ 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
          (b : Fin (H ^ 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
          (u_k : Fin (H ^ 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
          (l : Fin (P ^ 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
          (α_p : Fin (P ^ 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
          InReluClass (hypercube 2 1) L_1 4 K_1 κ_1 1 τ ∧
          InReluClass (hypercube 2 3) L_2 4 K_2 κ_2 1 b ∧
          InReluClass (hypercube 2 3) L_3 4 K_3 κ_3 1 l ∧
          (∀ k, u_k k ∈ BoundedCubeBall 2 1 (max 3 (3 * 3))) ∧
          (∀ p, α_p p ∈ BoundedCubeBall 2 1 (max 3 (3 * 3))) ∧
          ((P : ℝ) ^ 2 * (K_3 : ℝ) + (N : ℝ) ^ 2 * (K_1 : ℝ) +
            (H : ℝ) ^ 2 * (K_2 : ℝ) ≤ B) ∧
          BddAbove (Set.range fun q : W_fin × W_fin × hypercube 2 1 ↦
            |G_fin q.1.1 q.2.1.1 q.2.2.1 -
              ∑ p : Fin (P ^ 2), ∑ k : Fin (H ^ 2), ∑ ℓ : Fin (N ^ 2),
                G_fin (α_p p) (u_k k) (uniformGridPoint 2 1 N ℓ) *
                  l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters y q.2.1.1) *
                  τ ℓ q.2.2.1|) ∧
          (∀ α ∈ W_fin, ∀ u ∈ W_fin, ∀ x ∈ hypercube 2 1, |G_fin α u x -
            ∑ p : Fin (P ^ 2), ∑ k : Fin (H ^ 2), ∑ ℓ : Fin (N ^ 2),
              G_fin (α_p p) (u_k k) (uniformGridPoint 2 1 N ℓ) *
                l p (sampleAtCenters y α) * b k (sampleAtCenters y u) * τ ℓ x| ≤ εFn B) ∧
          sSup (Set.range fun q : W_fin × W_fin × hypercube 2 1 ↦ |G_fin q.1.1 q.2.1.1 q.2.2.1 -
            ∑ p : Fin (P ^ 2), ∑ k : Fin (H ^ 2), ∑ ℓ : Fin (N ^ 2),
              G_fin (α_p p) (u_k k) (uniformGridPoint 2 1 N ℓ) *
                l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters y q.2.1.1) *
                τ ℓ q.2.2.1|) ≤ εFn B) := by
  intro y ψ W_fin U_gen V_fin G_fin
  have hy_mem : ∀ m : Fin 2, y m ∈ hypercube 2 1 := fun m ↦ by
    fin_cases m <;> refine mem_hypercube_iff.mpr fun i ↦ by fin_cases i <;> norm_num [y]
  have hψ_cont : ∀ m : Fin 2, ContinuousOn (ψ m) (hypercube 2 1) := fun m ↦ by
    have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
    fin_cases m
    · exact (continuous_const.sub hc0).continuousOn
    · exact hc0.continuousOn
  have hψ_stab : ∀ x ∈ hypercube 2 1, (∑ m : Fin 2, |ψ m x|) ≤ 3 := fun x hx ↦ by
    have hx0 : |x 0| ≤ 1 := abs_le.mpr (mem_hypercube_iff.mp hx 0)
    rw [Fin.sum_univ_two]
    change |1 - x 0| + |x 0| ≤ 3
    linarith [abs_sub (1 : ℝ) (x 0), (by norm_num : |(1 : ℝ)| = 1)]
  have hW_bdd : ∀ α ∈ W_fin, ∀ x ∈ hypercube 2 1, |α x| ≤ 3 := by
    rintro α ⟨a, b, ha, hb, hα⟩ x hx
    have hx0 : |x 0| ≤ 1 := abs_le.mpr (mem_hypercube_iff.mp hx 0)
    rw [hα x]
    calc |a * (1 - x 0) + b * x 0| ≤ |a| * |1 - x 0| + |b| * |x 0| := by
          simpa only [abs_mul] using abs_add_le (a * (1 - x 0)) (b * x 0)
      _ ≤ 1 * (1 + 1) + 1 * 1 := by
          have h1 : |1 - x 0| ≤ 1 + 1 := by
            linarith [abs_sub (1 : ℝ) (x 0), (by norm_num : |(1 : ℝ)| = 1)]
          exact add_le_add (mul_le_mul ha h1 (abs_nonneg _) zero_le_one)
            (mul_le_mul hb hx0 (abs_nonneg _) zero_le_one)
      _ = 3 := by norm_num
  have hW_rec : ∀ α ∈ W_fin, ∀ x ∈ hypercube 2 1,
      α x = basisReconstruct ψ (sampleAtCenters y α) x := by
    rintro α ⟨a, b, _, _, hα⟩ x _
    rw [basisReconstruct_apply, Fin.sum_univ_two, sampleAtCenters_apply, sampleAtCenters_apply]
    have hy0 : y 0 0 = 0 := rfl
    have hy1 : y 1 0 = 1 := rfl
    rw [hα x, hα (y 0), hα (y 1), hy0, hy1]
    change a * (1 - x 0) + b * x 0 =
      (a * (1 - 0) + b * 0) * (1 - x 0) + (a * (1 - 1) + b * 1) * x 0
    ring
  have hU_gen : IsLipschitzBoundedSet 2 1 2 3 U_gen := lipschitzBoundedSet_full 2 1 2 3
  have hW_sub_U : W_fin ⊆ U_gen := by
    rintro α hα; refine ⟨fun x _ z _ ↦ ?_, hW_bdd α hα⟩
    obtain ⟨a, b, ha, hb, heq⟩ := hα
    rw [heq x, heq z, show (a * (1 - x 0) + b * x 0) - (a * (1 - z 0) + b * z 0) =
      (b - a) * (x - z) 0 by simp [PiLp.sub_apply]; ring, abs_mul]
    have hba : |b - a| ≤ 2 := (abs_sub b a).trans (by linarith only [ha, hb])
    exact mul_le_mul hba (abs_coord_le_norm (x - z) 0) (abs_nonneg _) zero_le_two
  have hV_fin : IsLipschitzBoundedSet 2 1 1 2 V_fin := lipschitzBoundedSet_full 2 1 1 2
  have h0W : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ∈ W_fin :=
    ⟨0, 0, by norm_num, by norm_num, fun _ ↦ by ring⟩
  have h1W : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ∈ W_fin :=
    ⟨1, 1, by norm_num, by norm_num, fun _ ↦ by ring⟩
  have h01 : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ≠ fun _ ↦ (1 : ℝ) := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have hG_nontriv : G_fin (fun _ ↦ 1) (fun _ ↦ 1) (WithLp.toLp 2 ![1, 0]) ≠
      G_fin (fun _ ↦ 0) (fun _ ↦ 0) 0 := by
    change (1 / 1296 : ℝ) * (∫ _ in hypercube 2 1, (1 : ℝ)) * (∫ _ in hypercube 2 1, (1 : ℝ)) +
        (1 / 16 : ℝ) * (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0 ≠
      (1 / 1296 : ℝ) * (∫ _ in hypercube 2 1, (0 : ℝ)) * (∫ _ in hypercube 2 1, (0 : ℝ)) +
        (1 / 16 : ℝ) * (0 : EuclideanSpace ℝ (Fin 2)) 0
    simp only [integral_const_cube2]
    norm_num
  have hmax9 : max (3 : ℝ) (3 * 3) = 9 := by norm_num
  have hG_range9 : ∀ α ∈ BoundedCubeBall 2 1 (max 3 (3 * 3)),
      (∀ u ∈ BoundedCubeBall 2 1 (max 3 (3 * 3)), G_fin α u ∈ V_fin) ∧
      ∀ u₁ ∈ BoundedCubeBall 2 1 (max 3 (3 * 3)), ∀ u₂ ∈ BoundedCubeBall 2 1 (max 3 (3 * 3)),
        supCubeDist 2 1 (G_fin α u₁) (G_fin α u₂) ≤ 1 * lpCubeDist 2 1 2 u₁ u₂ := by
    rw [hmax9]
    exact fun α hα ↦ ⟨fun u hu ↦ gProdOp_mem_full (by norm_num) (by norm_num) hα hu,
      fun u₁ hu₁ u₂ hu₂ ↦ gProdOp_lip_u (by norm_num) zero_le_one (by norm_num)
        (by norm_num) hα hu₁ hu₂⟩
  have hG_lip9 : ∀ α₁ ∈ BoundedCubeBall 2 1 (max 3 (3 * 3)),
      ∀ α₂ ∈ BoundedCubeBall 2 1 (max 3 (3 * 3)),
      ∀ u ∈ BoundedCubeBall 2 1 (max 3 (3 * 3)),
        supCubeDist 2 1 (G_fin α₁ u) (G_fin α₂ u) ≤ 1 * lpCubeDist 2 1 2 α₁ α₂ := by
    rw [hmax9]
    exact fun α₁ hα₁ α₂ hα₂ u hu ↦ gProdOp_lip_alpha (by norm_num) zero_le_one
      (by norm_num) (by norm_num) hα₁ hα₂ hu
  have hsub9 : BoundedCubeBall 2 1 3 ⊆ BoundedCubeBall 2 1 (max 3 (3 * 3)) := fun _ hu ↦ by
    rw [mem_boundedCubeBall_iff] at hu ⊢
    exact ⟨hu.1, fun x hx ↦ (hu.2 x hx).trans (le_max_left _ _)⟩
  refine ⟨hy_mem, hψ_cont, hψ_stab, fun α hα ↦ ⟨hW_bdd α hα, hW_rec α hα⟩, hU_gen, hW_sub_U,
    hV_fin, ⟨h0W, h1W, h01⟩, hG_nontriv, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwu⟩ :=
      exists_mno_scaling_approx_finite_basis_WU (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
        (by decide : 1 ≤ 2) zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num)
        zero_lt_one (by norm_num) (by norm_num) zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 : ℝ) ≤ 2) hy_mem hψ_cont hψ_stab hW_bdd hW_rec hy_mem hψ_cont hψ_stab
        hW_bdd hW_rec hV_fin hG_range9 hG_lip9
    obtain ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, L_3, K_3, κ_3, l, α_p, _, _, _, _, _, _,
      hτc, hbc, hlc, huk, hαp, happr, hsup⟩ := hwu (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    exact ⟨_, _, _, L_1, K_1, L_2, K_2, L_3, K_3, κ_1, κ_2, κ_3, τ, b, u_k, l, α_p,
      hτc, hbc, hlc, huk, hαp,
      ⟨(1 / 4 : ℝ), by rintro _ ⟨⟨α, u, x⟩, rfl⟩; exact (happr α.1 α.2 u.1 u.2).2 x.1 x.2⟩,
      fun α hα u hu x hx ↦ (happr α hα u hu).2 x hx, hsup⟩
  · obtain ⟨B₀_1, hB₀_1, εFn_1, hθ_1, _, hbud_1⟩ :=
      exists_mno_single_log_rate_finite_basis_W (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
        (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) zero_lt_one zero_lt_one zero_lt_one (by norm_num)
        (by norm_num) (by norm_num) zero_lt_one (by norm_num) zero_lt_one zero_lt_one
        (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 2) hy_mem hψ_cont hψ_stab hW_bdd
        hW_rec hU_gen hV_fin
        (fun α hα ↦ ⟨fun u hu ↦ (hG_range9 α hα).1 u (hsub9 hu),
          fun u₁ hu₁ u₂ hu₂ ↦ (hG_range9 α hα).2 u₁ (hsub9 hu₁) u₂ (hsub9 hu₂)⟩)
        (fun α₁ hα₁ α₂ hα₂ u hu ↦ hG_lip9 α₁ hα₁ α₂ hα₂ u (hsub9 hu))
    refine ⟨B₀_1, hB₀_1, εFn_1, by simpa only [Nat.cast_ofNat] using hθ_1, fun {B} hB ↦ ?_⟩
    obtain ⟨h1, h2, n_cU, P, N, H, L_1, K_1, L_2, K_2, L_3, K_3, κ_1, κ_2, κ_3, c, τ, b, u_k, l,
      α_p, h3, h4, h5, hc_mem, huk, hαp, h6, happr, h7⟩ := hbud_1 hB
    exact ⟨h1, h2, n_cU, P, N, H, L_1, K_1, L_2, K_2, L_3, K_3, κ_1, κ_2, κ_3, c, τ, b, u_k, l,
      α_p, h3, h4, h5, hc_mem, huk, hαp, h6,
      ⟨εFn_1 B, by rintro _ ⟨⟨α, u, x⟩, rfl⟩; exact (happr α.1 α.2 u.1 u.2).2 x.1 x.2⟩,
      fun α hα u hu x hx ↦ (happr α hα u hu).2 x hx, h7⟩
  · obtain ⟨B₀_2, hB₀_2, εFn_2, hθ_2, _, _, hbud_2⟩ :=
      exists_improved_orthonormal_basis_rate_note (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
        (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) zero_lt_one zero_lt_one
        zero_lt_one (by norm_num) (by norm_num) zero_lt_one (by norm_num) (by norm_num) zero_lt_one
        zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 2) hy_mem hψ_cont
        hψ_stab hW_bdd hW_rec hy_mem hψ_cont hψ_stab hW_bdd hW_rec hV_fin hG_range9 hG_lip9
    refine ⟨B₀_2, hB₀_2, εFn_2, hθ_2, fun {B} hB ↦ ?_⟩
    obtain ⟨h1, h2, P, N, H, L_1, K_1, L_2, K_2, L_3, K_3, κ_1, κ_2, κ_3, τ, b, u_k, l, α_p,
      h3, h4, h5, huk, hαp, h6, happr, h7⟩ := hbud_2 hB
    exact ⟨h1, h2, P, N, H, L_1, K_1, L_2, K_2, L_3, K_3, κ_1, κ_2, κ_3, τ, b, u_k, l, α_p,
      h3, h4, h5, huk, hαp, h6,
      ⟨εFn_2 B, by rintro _ ⟨⟨α, u, x⟩, rfl⟩; exact (happr α.1 α.2 u.1 u.2).2 x.1 x.2⟩,
      fun α hα u hu x hx ↦ (happr α hα u hu).2 x hx, h7⟩

end Papers.arxiv_2510_25379
