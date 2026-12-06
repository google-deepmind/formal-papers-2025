module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo L. Dattori da Silva, André Pedroso
   Kowacs, "Directional Poincaré inequality on compact Lie groups", arXiv:2510.05409v1,
   https://arxiv.org/abs/2510.05409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05409.TubeSobolev

/-!
# $L^2$ Unitarity, Sharp $H^1$ Bounds, and Global Solvability of Tube Vector Fields

This module establishes the $L^2(\mathbb{T}^1 \times G)$ unitarity, sharp
$H^1(\mathbb{T}^1 \times G)$ gradient estimates, orthogonal-complement invariance, distributional
transpose pairing, Remark 2, and global solvability equivalence for variable-coefficient
tube-type vector fields `Y = \partial_t + a(t) X` (`a \in C^\infty(\mathbb{T}^1, \mathbb{R})`) on
full untruncated Fourier sequences `FourierSeq (tubeProductModel models)`:

* `memSobolev_zero_and_norm_tubeFourierPsi`, `sobolevNorm_zero_tubeFourierPsiInv`,
  `sobolevInner_zero_tubeFourierPsi`, `sobolevInner_zero_tubeFourierPsiInv`: $L^2$ unitarity of
  `\Psi` and `\Psi^{-1}`.
* `memSobolev_one_and_gradientNorm_tubeFourierPsi_le`,
  `memSobolev_one_and_gradientNorm_tubeFourierPsiInv_le`: $H^1$ invariance and the sharp gradient
  bound `\|\nabla(\Psi^{-1} u)\|_{L^2} \le \sqrt{2(C_X \mathrm{var}(a) + 1)}\,\|\nabla u\|_{L^2}`.
* `orthKerTubeH1`, `mem_orthKerTubeH1_iff_psiInv_mem_orthKerSobolev`: bijective invariance of
  `(\ker Y|_{H^1(\mathbb{T}^1 \times G)})^\perp` under `\Psi^{-1}`.
* `tubeTransposeY`, `fourierDualityPair_tubeFourierY`, `InKerTubeTransposeAnnihilator`,
  `IsTubeGloballySolvable`, `remark_tube_ran_ker`, `isTubeGloballySolvable_iff_Y0`: distributional
  transpose `{}^t Y`, Remark 2 for variable-coefficient `Y`, and equivalence of global
  solvability between `Y` and `Y_0 = \partial_t + a_0 X`.
-/

public section

open MeasureTheory Filter Matrix Real
open scoped InnerProductSpace BigOperators ENNReal ContDiff

namespace Papers.arxiv_2510_05409

/-! ### 1. $L^2$ unitarity, sharp $H^1$ gradient inequality, and `orthKerTubeH1` -/

section TubeUnitarityAndGradient

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  {models : ι → TauCeti.IrrepModel ℂ G}

private lemma memSobolev_zero_iff_prod {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (u : FourierSeq (tubeProductModel models)) :
    MemSobolev (tubeLaplacianEig ν) 0 u ↔
      Summable fun q : ι × ℤ => ((models q.1).dim : ℝ) * hsNorm (u (q.2, q.1)) ^ 2 := by
  have _ := hν
  rw [memSobolev_def, ← (Equiv.prodComm ι ℤ).summable_iff]
  refine summable_congr ?_
  rintro ⟨i, k⟩
  change ((models i).dim : ℝ) *
      laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * (0 : ℝ)) *
      hsNorm (u (k, i)) ^ 2 =
    ((models i).dim : ℝ) * hsNorm (u (k, i)) ^ 2
  rw [mul_zero, Real.rpow_zero, mul_one]

private lemma l2_mode_summable_of_memSobolev_zero {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {u : FourierSeq (tubeProductModel models)} (hu : MemSobolev (tubeLaplacianEig ν) 0 u)
    (i : ι) (r c : Fin (models i).dim) :
    Summable fun m : ℤ => ‖u (m, i) r c‖ ^ 2 := by
  have hprod := (memSobolev_zero_iff_prod hν u).mp hu
  have hrow : Summable fun m : ℤ => ((models i).dim : ℝ) * hsNorm (u (m, i)) ^ 2 := by
    have hinj : Function.Injective (fun m : ℤ => (i, m)) :=
      fun m₁ m₂ h => (Prod.mk.inj h).2
    exact (hprod.comp_injective hinj).congr fun _ => rfl
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_) hrow
  have hdim1 : (1 : ℝ) ≤ (models i).dim := by exact_mod_cast (models i).dim_pos
  have hentry := entry_norm_sq_le_hsNorm_sq (u (m, i)) r c
  nlinarith [sq_nonneg (hsNorm (u (m, i)))]

/-- `\Psi` preserves `L^2(\mathbb{T}^1 \times G)` (`MemSobolev ... 0`) and is an exact `L^2`
isometry. -/
theorem memSobolev_zero_and_norm_tubeFourierPsi {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    {u : FourierSeq (tubeProductModel models)} (hu : MemSobolev (tubeLaplacianEig ν) 0 u) :
    MemSobolev (tubeLaplacianEig ν) 0 (tubeFourierPsi a μ u) ∧
    sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierPsi a μ u) =
      sobolevNorm (tubeLaplacianEig ν) 0 u := by
  have hunit : ∀ (i : ι) (r : Fin (models i).dim) (t : ℝ),
      star (tubePhaseExp a (μ i r) t) * tubePhaseExp a (μ i r) t = 1 :=
    fun i r t => by rw [star_tubePhaseExp, tubePhaseExp_mul_neg]
  have h_rc : ∀ (i : ι) (r c : Fin (models i).dim),
      Summable (fun k : ℤ => ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) ∧
      (∑' k : ℤ, ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) =
        ∑' m : ℤ, ‖u (m, i) r c‖ ^ 2 := fun i r c => by
    have hc_l2 := l2_mode_summable_of_memSobolev_zero hν hu i r c
    have h1 := tsum_norm_sq_circleConvSeq_unitary
      (contDiff_tubePhaseExp ha (μ i r)) (tubePhaseExp_periodic ha.continuous ha_per (μ i r))
      (hunit i r) hc_l2
    simpa only [tubeFourierPsi_apply_mk] using h1
  have h_row : ∀ i : ι,
      Summable (fun k : ℤ => ((models i).dim : ℝ) * hsNorm (tubeFourierPsi a μ u (k, i)) ^ 2) ∧
      (∑' k : ℤ, ((models i).dim : ℝ) * hsNorm (tubeFourierPsi a μ u (k, i)) ^ 2) =
        ∑' m : ℤ, ((models i).dim : ℝ) * hsNorm (u (m, i)) ^ 2 := fun i => by
    have hs1 : Summable fun k : ℤ =>
        ((models i).dim : ℝ) * ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
          ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 :=
      (summable_sum fun r _ => summable_sum fun c _ => (h_rc i r c).1).mul_left _
    have hhs_eq : ∀ (w : FourierSeq (tubeProductModel models)) (k : ℤ),
        hsNorm (w (k, i)) ^ 2 =
          ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim, ‖w (k, i) r c‖ ^ 2 :=
      fun w k => hsNorm_sq (w (k, i))
    refine ⟨hs1.congr fun k => by rw [hhs_eq], ?_⟩
    simp_rw [hhs_eq, tsum_mul_left]
    congr 1
    rw [Summable.tsum_finsetSum fun r _ => summable_sum fun c _ => (h_rc i r c).1,
      Summable.tsum_finsetSum fun r _ => summable_sum fun c _ =>
        l2_mode_summable_of_memSobolev_zero hν hu i r c]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Summable.tsum_finsetSum fun c _ => (h_rc i r c).1,
      Summable.tsum_finsetSum fun c _ => l2_mode_summable_of_memSobolev_zero hν hu i r c]
    exact Finset.sum_congr rfl fun c _ => (h_rc i r c).2
  have hu_prod := (memSobolev_zero_iff_prod hν u).mp hu
  have hpsi_prod : Summable fun q : ι × ℤ =>
      ((models q.1).dim : ℝ) * hsNorm (tubeFourierPsi a μ u (q.2, q.1)) ^ 2 := by
    rw [summable_prod_of_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)]
    refine ⟨fun i => (h_row i).1, ?_⟩
    simp_rw [(h_row _).2]
    exact hu_prod.prod
  have hmem0 := (memSobolev_zero_iff_prod hν (tubeFourierPsi a μ u)).mpr hpsi_prod
  refine ⟨hmem0, ?_⟩
  have hsq_eq : sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierPsi a μ u) ^ 2 =
      sobolevNorm (tubeLaplacianEig ν) 0 u ^ 2 := by
    rw [sobolevNorm_sq (tubeLaplacianEig_nonneg hν), sobolevNorm_sq (tubeLaplacianEig_nonneg hν)]
    rw [← (Equiv.prodComm ι ℤ).tsum_eq (fun p : ℤ × ι =>
          ((tubeProductModel models p).dim : ℝ) *
            laplacianWeight (tubeLaplacianEig ν p) ^ (2 * (0 : ℝ)) *
            hsNorm (tubeFourierPsi a μ u p) ^ 2),
      ← (Equiv.prodComm ι ℤ).tsum_eq (fun p : ℤ × ι =>
          ((tubeProductModel models p).dim : ℝ) *
            laplacianWeight (tubeLaplacianEig ν p) ^ (2 * (0 : ℝ)) * hsNorm (u p) ^ 2)]
    have hc1 : ∀ q : ι × ℤ,
        ((tubeProductModel models (Equiv.prodComm ι ℤ q)).dim : ℝ) *
          laplacianWeight (tubeLaplacianEig ν (Equiv.prodComm ι ℤ q)) ^ (2 * (0 : ℝ)) *
          hsNorm (tubeFourierPsi a μ u (Equiv.prodComm ι ℤ q)) ^ 2 =
        ((models q.1).dim : ℝ) * hsNorm (tubeFourierPsi a μ u (q.2, q.1)) ^ 2 := by
      rintro ⟨i, k⟩
      change ((models i).dim : ℝ) *
          laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * (0 : ℝ)) *
          hsNorm (tubeFourierPsi a μ u (k, i)) ^ 2 =
        ((models i).dim : ℝ) * hsNorm (tubeFourierPsi a μ u (k, i)) ^ 2
      rw [mul_zero, Real.rpow_zero, mul_one]
    have hc2 : ∀ q : ι × ℤ,
        ((tubeProductModel models (Equiv.prodComm ι ℤ q)).dim : ℝ) *
          laplacianWeight (tubeLaplacianEig ν (Equiv.prodComm ι ℤ q)) ^ (2 * (0 : ℝ)) *
          hsNorm (u (Equiv.prodComm ι ℤ q)) ^ 2 =
        ((models q.1).dim : ℝ) * hsNorm (u (q.2, q.1)) ^ 2 := by
      rintro ⟨i, k⟩
      change ((models i).dim : ℝ) *
          laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * (0 : ℝ)) *
          hsNorm (u (k, i)) ^ 2 =
        ((models i).dim : ℝ) * hsNorm (u (k, i)) ^ 2
      rw [mul_zero, Real.rpow_zero, mul_one]
    simp_rw [hc1, hc2]
    rw [hpsi_prod.tsum_prod, hu_prod.tsum_prod]
    exact tsum_congr fun i => (h_row i).2
  nlinarith [sobolevNorm_nonneg (tubeLaplacianEig ν) 0 (tubeFourierPsi a μ u),
    sobolevNorm_nonneg (tubeLaplacianEig ν) 0 u]

theorem memSobolev_zero_tubeFourierPsiInv {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    {u : FourierSeq (tubeProductModel models)} (hu : MemSobolev (tubeLaplacianEig ν) 0 u) :
    MemSobolev (tubeLaplacianEig ν) 0 (tubeFourierPsiInv a μ u) := by
  rw [tubeFourierPsiInv_eq_neg]
  exact (memSobolev_zero_and_norm_tubeFourierPsi hν (contDiff_neg_fn ha) (periodic_neg ha_per)
    μ hu).1

theorem sobolevNorm_zero_tubeFourierPsiInv {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    {u : FourierSeq (tubeProductModel models)} (hu : MemSobolev (tubeLaplacianEig ν) 0 u) :
    sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierPsiInv a μ u) =
      sobolevNorm (tubeLaplacianEig ν) 0 u := by
  rw [tubeFourierPsiInv_eq_neg]
  exact (memSobolev_zero_and_norm_tubeFourierPsi hν (contDiff_neg_fn ha) (periodic_neg ha_per)
    μ hu).2

/-- `\Psi` preserves the `L^2(\mathbb{T}^1 \times G)` inner product `sobolevInner ... 0`. -/
theorem sobolevInner_zero_tubeFourierPsi {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    {u v : FourierSeq (tubeProductModel models)}
    (hu : MemSobolev (tubeLaplacianEig ν) 0 u) (hv : MemSobolev (tubeLaplacianEig ν) 0 v) :
    sobolevInner (tubeLaplacianEig ν) 0 (tubeFourierPsi a μ u) (tubeFourierPsi a μ v) =
      sobolevInner (tubeLaplacianEig ν) 0 u v := by
  have hunit : ∀ (i : ι) (r : Fin (models i).dim) (t : ℝ),
      star (tubePhaseExp a (μ i r) t) * tubePhaseExp a (μ i r) t = 1 :=
    fun i r t => by rw [star_tubePhaseExp, tubePhaseExp_mul_neg]
  have hpsi_u := (memSobolev_zero_and_norm_tubeFourierPsi hν ha ha_per μ hu).1
  have hpsi_v := (memSobolev_zero_and_norm_tubeFourierPsi hν ha ha_per μ hv).1
  have h_summ_inner : ∀ {w₁ w₂ : FourierSeq (tubeProductModel models)},
      MemSobolev (tubeLaplacianEig ν) 0 w₁ → MemSobolev (tubeLaplacianEig ν) 0 w₂ →
      Summable fun q : ι × ℤ =>
        ((models q.1).dim : ℂ) * hsInner (w₁ (q.2, q.1)) (w₂ (q.2, q.1)) := by
    intro w₁ w₂ hw₁ hw₂
    have hp1 := (memSobolev_zero_iff_prod hν w₁).mp hw₁
    have hp2 := (memSobolev_zero_iff_prod hν w₂).mp hw₂
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
      ((hp1.add hp2).mul_left (1 / 2 : ℝ)))
    rw [norm_mul, Complex.norm_natCast]
    have hhs : ‖hsInner (w₁ (q.2, q.1)) (w₂ (q.2, q.1))‖ ≤
        (1 / 2 : ℝ) * (hsNorm (w₁ (q.2, q.1)) ^ 2 + hsNorm (w₂ (q.2, q.1)) ^ 2) := by
      rw [hsInner_def, hsNorm_sq, hsNorm_sq]
      calc ‖∑ r, ∑ c, star (w₁ (q.2, q.1) r c) * w₂ (q.2, q.1) r c‖
          ≤ ∑ r, ∑ c, ‖star (w₁ (q.2, q.1) r c) * w₂ (q.2, q.1) r c‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ r, ∑ c, (1 / 2 : ℝ) * (‖w₁ (q.2, q.1) r c‖ ^ 2 + ‖w₂ (q.2, q.1) r c‖ ^ 2) := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
            rw [norm_mul, norm_star]
            nlinarith [sq_nonneg (‖w₁ (q.2, q.1) r c‖ - ‖w₂ (q.2, q.1) r c‖)]
        _ = (1 / 2 : ℝ) * ((∑ r, ∑ c, ‖w₁ (q.2, q.1) r c‖ ^ 2) +
              ∑ r, ∑ c, ‖w₂ (q.2, q.1) r c‖ ^ 2) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    nlinarith [Nat.cast_nonneg (α := ℝ) (models q.1).dim]
  have hs_lhs := h_summ_inner hpsi_u hpsi_v
  have hs_rhs := h_summ_inner hu hv
  rw [sobolevInner_def, sobolevInner_def,
    ← (Equiv.prodComm ι ℤ).tsum_eq (fun p : ℤ × ι =>
      ((tubeProductModel models p).dim : ℂ) *
        (laplacianWeight (tubeLaplacianEig ν p) ^ (2 * (0 : ℝ)) : ℝ) *
        hsInner (tubeFourierPsi a μ u p) (tubeFourierPsi a μ v p)),
    ← (Equiv.prodComm ι ℤ).tsum_eq (fun p : ℤ × ι =>
      ((tubeProductModel models p).dim : ℂ) *
        (laplacianWeight (tubeLaplacianEig ν p) ^ (2 * (0 : ℝ)) : ℝ) *
        hsInner (u p) (v p))]
  have hc_term : ∀ (w₁ w₂ : FourierSeq (tubeProductModel models)) (q : ι × ℤ),
      ((tubeProductModel models (Equiv.prodComm ι ℤ q)).dim : ℂ) *
        (laplacianWeight (tubeLaplacianEig ν (Equiv.prodComm ι ℤ q)) ^ (2 * (0 : ℝ)) : ℝ) *
        hsInner (w₁ (Equiv.prodComm ι ℤ q)) (w₂ (Equiv.prodComm ι ℤ q)) =
      ((models q.1).dim : ℂ) * hsInner (w₁ (q.2, q.1)) (w₂ (q.2, q.1)) := by
    rintro w₁ w₂ ⟨i, k⟩
    change ((models i).dim : ℂ) *
        (laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * (0 : ℝ)) : ℝ) *
        hsInner (w₁ (k, i)) (w₂ (k, i)) =
      ((models i).dim : ℂ) * hsInner (w₁ (k, i)) (w₂ (k, i))
    rw [mul_zero, Real.rpow_zero, Complex.ofReal_one, mul_one]
  simp_rw [hc_term]
  rw [hs_lhs.tsum_prod, hs_rhs.tsum_prod]
  refine tsum_congr fun i => ?_
  have hhs_inner_eq : ∀ (w₁ w₂ : FourierSeq (tubeProductModel models)) (k : ℤ),
      hsInner (w₁ (k, i)) (w₂ (k, i)) =
        ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
          star (w₁ (k, i) r c) * w₂ (k, i) r c :=
    fun w₁ w₂ k => hsInner_def (w₁ (k, i)) (w₂ (k, i))
  simp_rw [hhs_inner_eq, tsum_mul_left]
  congr 1
  have hrc_psi : ∀ r c : Fin (models i).dim,
      Summable fun k : ℤ =>
        star (tubeFourierPsi a μ u (k, i) r c) * tubeFourierPsi a μ v (k, i) r c :=
    fun r c => by
      simpa only [tubeFourierPsi_apply_mk] using
        (tsum_circleConvSeq_inner_unitary (contDiff_tubePhaseExp ha (μ i r))
          (tubePhaseExp_periodic ha.continuous ha_per (μ i r)) (hunit i r)
          (l2_mode_summable_of_memSobolev_zero hν hu i r c)
          (l2_mode_summable_of_memSobolev_zero hν hv i r c)).1
  have hrc_uv : ∀ r c : Fin (models i).dim,
      Summable fun m : ℤ => star (u (m, i) r c) * v (m, i) r c := fun r c => by
    have h1 := l2_mode_summable_of_memSobolev_zero hν hu i r c
    have h2 := l2_mode_summable_of_memSobolev_zero hν hv i r c
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((h1.add h2).mul_left (1 / 2 : ℝ)))
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖u (m, i) r c‖ - ‖v (m, i) r c‖)]
  rw [Summable.tsum_finsetSum fun r _ => summable_sum fun c _ => hrc_psi r c,
    Summable.tsum_finsetSum fun r _ => summable_sum fun c _ => hrc_uv r c]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Summable.tsum_finsetSum fun c _ => hrc_psi r c,
    Summable.tsum_finsetSum fun c _ => hrc_uv r c]
  refine Finset.sum_congr rfl fun c _ => ?_
  simpa only [tubeFourierPsi_apply_mk] using
    (tsum_circleConvSeq_inner_unitary (contDiff_tubePhaseExp ha (μ i r))
      (tubePhaseExp_periodic ha.continuous ha_per (μ i r)) (hunit i r)
      (l2_mode_summable_of_memSobolev_zero hν hu i r c)
      (l2_mode_summable_of_memSobolev_zero hν hv i r c)).2

theorem sobolevInner_zero_tubeFourierPsiInv {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    {u v : FourierSeq (tubeProductModel models)}
    (hu : MemSobolev (tubeLaplacianEig ν) 0 u) (hv : MemSobolev (tubeLaplacianEig ν) 0 v) :
    sobolevInner (tubeLaplacianEig ν) 0 (tubeFourierPsiInv a μ u) (tubeFourierPsiInv a μ v) =
      sobolevInner (tubeLaplacianEig ν) 0 u v := by
  simp_rw [tubeFourierPsiInv_eq_neg]
  exact sobolevInner_zero_tubeFourierPsi hν (contDiff_neg_fn ha) (periodic_neg ha_per) μ hu hv

private lemma mode_grad_bound_tubeFourierPsi {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) {CX : ℝ} (hCX : 0 < CX)
    (hμ_sq : ∀ (i : ι) (r : Fin (models i).dim), (μ i r) ^ 2 ≤ CX * ν i)
    {u : FourierSeq (tubeProductModel models)}
    (i : ι) (r c : Fin (models i).dim)
    (hc0 : Summable fun m : ℤ => ‖u (m, i) r c‖ ^ 2)
    (hc_eig : Summable fun m : ℤ => ((m : ℝ) ^ 2 + ν i) * ‖u (m, i) r c‖ ^ 2) :
    Summable (fun k : ℤ => ((k : ℝ) ^ 2 + ν i) * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) ∧
    (∑' k : ℤ, ((k : ℝ) ^ 2 + ν i) * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) ≤
      (2 * (CX * tubeCircleVar a + 1)) *
        ∑' m : ℤ, ((m : ℝ) ^ 2 + ν i) * ‖u (m, i) r c‖ ^ 2 := by
  have hvar_nonneg := tubeCircleVar_nonneg a
  let K : ℝ := 2 * (CX * tubeCircleVar a + 1)
  have hc1 : Summable fun m : ℤ => ‖Complex.I * (m : ℂ) * u (m, i) r c‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_) hc_eig
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
    nlinarith [hν i, sq_nonneg ‖u (m, i) r c‖]
  let g : ℝ → ℂ := tubePhaseExp a (μ i r)
  have hg : ContDiff ℝ ∞ g := contDiff_tubePhaseExp ha (μ i r)
  have hg_per : Function.Periodic g (2 * Real.pi) :=
    tubePhaseExp_periodic ha.continuous ha_per (μ i r)
  have hunit : ∀ t : ℝ, star (g t) * g t = 1 :=
    fun t => by dsimp only [g]; rw [star_tubePhaseExp, tubePhaseExp_mul_neg]
  obtain ⟨_, hg'⟩ := contDiff_infty_iff_deriv.mp hg
  have hg'_per : Function.Periodic (deriv g) (2 * Real.pi) := fun t => by
    have hcomp : (fun τ => g (τ + 2 * Real.pi)) = g := funext hg_per
    rw [← deriv_comp_add_const g (2 * Real.pi) t, hcomp]
  have hg'_bound : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖deriv g t‖ ^ 2 ≤ CX * tubeCircleVar a * ν i := fun t ht => by
    rw [(hasDerivAt_tubePhaseExp ha.continuous (μ i r) t).deriv, norm_mul, norm_tubePhaseExp,
      mul_one, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
    calc (μ i r) ^ 2 * (a t - tubeCircleMean a) ^ 2
        ≤ (CX * ν i) * tubeCircleVar a :=
          mul_le_mul (hμ_sq i r) (sq_sub_mean_le_tubeCircleVar ha.continuous ht)
            (sq_nonneg _) (mul_nonneg hCX.le (hν i))
      _ = CX * tubeCircleVar a * ν i := by ring
  obtain ⟨hs_dg, hle_dg⟩ := tsum_norm_sq_circleConvSeq_le hg' hg'_per
    (by have := hν i; positivity) hg'_bound hc0
  obtain ⟨hs_gm, heq_gm⟩ := tsum_norm_sq_circleConvSeq_unitary hg hg_per hunit hc1
  obtain ⟨hs_g0, heq_g0⟩ := tsum_norm_sq_circleConvSeq_unitary hg hg_per hunit hc0
  let M₀ : ℝ := Real.sqrt (∑' j : ℤ, ‖u (j, i) r c‖ ^ 2) + 1
  have hc_bdd : ∀ m : ℤ, ‖u (m, i) r c‖ ≤ M₀ * (1 + |(m : ℝ)|) ^ 0 := fun m => by
    rw [pow_zero, mul_one]
    have hm_le : ‖u (m, i) r c‖ ≤ Real.sqrt (∑' j : ℤ, ‖u (j, i) r c‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hc0.le_tsum m fun _ _ => sq_nonneg _)
    dsimp [M₀]; linarith
  have hk_pt : ∀ k : ℤ,
      (k : ℝ) ^ 2 * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 ≤
        2 * ‖circleConvSeq (deriv g) (fun m => u (m, i) r c) k‖ ^ 2 +
          2 * ‖circleConvSeq g (fun m => Complex.I * (m : ℂ) * u (m, i) r c) k‖ ^ 2 := by
    intro k
    have hleib := mul_freq_circleConvSeq_of_poly_growth hg hg_per (by dsimp [M₀]; positivity)
      hc_bdd k
    have hlhs : (k : ℝ) ^ 2 * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 =
        ‖Complex.I * (k : ℂ) * circleConvSeq g (fun m => u (m, i) r c) k‖ ^ 2 := by
      rw [tubeFourierPsi_apply_mk, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_intCast, mul_pow, sq_abs]
    rw [hlhs, hleib]
    set z₁ := circleConvSeq (deriv g) (fun m => u (m, i) r c) k
    set z₂ := circleConvSeq g (fun m => Complex.I * (m : ℂ) * u (m, i) r c) k
    have hsq : ‖z₁ + z₂‖ ^ 2 ≤ (‖z₁‖ + ‖z₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z₁ z₂) 2
    nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖)]
  have hs_k2 : Summable fun k : ℤ => (k : ℝ) ^ 2 * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hk_pt
      ((hs_dg.mul_left 2).add (hs_gm.mul_left 2))
  have hs_g0' : Summable fun k : ℤ => ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 := by
    simpa only [tubeFourierPsi_apply_mk] using hs_g0
  have hs_tot : Summable fun k : ℤ =>
      ((k : ℝ) ^ 2 + ν i) * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 :=
    (hs_k2.add (hs_g0'.mul_left (ν i))).congr fun k => by ring
  refine ⟨hs_tot, ?_⟩
  have hsplit_lhs : (∑' k : ℤ, ((k : ℝ) ^ 2 + ν i) * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) =
      (∑' k : ℤ, (k : ℝ) ^ 2 * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) +
        ν i * ∑' k : ℤ, ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 := by
    have heq_fn : (fun k : ℤ => ((k : ℝ) ^ 2 + ν i) * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) =
        fun k : ℤ => (k : ℝ) ^ 2 * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 +
          ν i * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 := funext fun _ => by ring
    rw [heq_fn, hs_k2.tsum_add (hs_g0'.mul_left (ν i)), tsum_mul_left]
  have hgm_eq : (∑' m : ℤ, ‖Complex.I * (m : ℂ) * u (m, i) r c‖ ^ 2) =
      ∑' m : ℤ, (m : ℝ) ^ 2 * ‖u (m, i) r c‖ ^ 2 :=
    tsum_congr fun m => by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
  have hm2_sum : Summable fun m : ℤ => (m : ℝ) ^ 2 * ‖u (m, i) r c‖ ^ 2 :=
    hc1.congr fun m => by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
  have hsplit_rhs : (∑' m : ℤ, ((m : ℝ) ^ 2 + ν i) * ‖u (m, i) r c‖ ^ 2) =
      (∑' m : ℤ, (m : ℝ) ^ 2 * ‖u (m, i) r c‖ ^ 2) +
        ν i * ∑' m : ℤ, ‖u (m, i) r c‖ ^ 2 := by
    have heq_fn : (fun m : ℤ => ((m : ℝ) ^ 2 + ν i) * ‖u (m, i) r c‖ ^ 2) =
        fun m : ℤ => (m : ℝ) ^ 2 * ‖u (m, i) r c‖ ^ 2 + ν i * ‖u (m, i) r c‖ ^ 2 :=
      funext fun _ => by ring
    rw [heq_fn, hm2_sum.tsum_add (hc0.mul_left (ν i)), tsum_mul_left]
  have hk2_le : (∑' k : ℤ, (k : ℝ) ^ 2 * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) ≤
      2 * (CX * tubeCircleVar a * ν i * ∑' m : ℤ, ‖u (m, i) r c‖ ^ 2) +
        2 * ∑' m : ℤ, (m : ℝ) ^ 2 * ‖u (m, i) r c‖ ^ 2 := by
    calc (∑' k : ℤ, (k : ℝ) ^ 2 * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2)
        ≤ ∑' k : ℤ, (2 * ‖circleConvSeq (deriv g) (fun m => u (m, i) r c) k‖ ^ 2 +
            2 * ‖circleConvSeq g (fun m => Complex.I * (m : ℂ) * u (m, i) r c) k‖ ^ 2) :=
          hs_k2.tsum_le_tsum hk_pt ((hs_dg.mul_left 2).add (hs_gm.mul_left 2))
      _ = 2 * (∑' k : ℤ, ‖circleConvSeq (deriv g) (fun m => u (m, i) r c) k‖ ^ 2) +
            2 * ∑' k : ℤ, ‖circleConvSeq g (fun m => Complex.I * (m : ℂ) * u (m, i) r c) k‖ ^ 2 :=
          by rw [(hs_dg.mul_left 2).tsum_add (hs_gm.mul_left 2), tsum_mul_left, tsum_mul_left]
      _ ≤ 2 * (CX * tubeCircleVar a * ν i * ∑' m : ℤ, ‖u (m, i) r c‖ ^ 2) +
            2 * ∑' m : ℤ, (m : ℝ) ^ 2 * ‖u (m, i) r c‖ ^ 2 := by
          rw [heq_gm, hgm_eq]; gcongr
  have hg0_eq' : (∑' k : ℤ, ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) =
      ∑' m : ℤ, ‖u (m, i) r c‖ ^ 2 := by simpa only [tubeFourierPsi_apply_mk] using heq_g0
  rw [hsplit_lhs, hg0_eq', hsplit_rhs]
  have hsm0_nonneg : 0 ≤ ∑' m : ℤ, ‖u (m, i) r c‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hsm2_nonneg : 0 ≤ ∑' m : ℤ, (m : ℝ) ^ 2 * ‖u (m, i) r c‖ ^ 2 :=
    tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith [hν i, mul_nonneg (mul_nonneg hCX.le hvar_nonneg) hsm2_nonneg,
    mul_nonneg (hν i) hsm0_nonneg]

theorem memSobolev_zero_of_one {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {u : FourierSeq (tubeProductModel models)} (hu : MemSobolev (tubeLaplacianEig ν) 1 u) :
    MemSobolev (tubeLaplacianEig ν) 0 u := by
  rw [memSobolev_def] at hu ⊢
  refine Summable.of_nonneg_of_le (fun p => by
    have := laplacianWeight_pos (tubeLaplacianEig_nonneg hν p); positivity) (fun p => ?_) hu
  rw [mul_zero, Real.rpow_zero, mul_one, mul_one, Real.rpow_two]
  have hw1 : 1 ≤ laplacianWeight (tubeLaplacianEig ν p) ^ 2 :=
    one_le_pow₀ (one_le_laplacianWeight (tubeLaplacianEig_nonneg hν p))
  calc ((tubeProductModel models p).dim : ℝ) * hsNorm (u p) ^ 2
      = 1 * (((tubeProductModel models p).dim : ℝ) * hsNorm (u p) ^ 2) := (one_mul _).symm
    _ ≤ laplacianWeight (tubeLaplacianEig ν p) ^ 2 *
          (((tubeProductModel models p).dim : ℝ) * hsNorm (u p) ^ 2) :=
        mul_le_mul_of_nonneg_right hw1 (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ = ((tubeProductModel models p).dim : ℝ) *
          laplacianWeight (tubeLaplacianEig ν p) ^ 2 * hsNorm (u p) ^ 2 := by ring

/-- `H^1(\mathbb{T}^1 \times G)` invariance and sharp gradient inequality under `\Psi`:
if `|\mu_r(\xi)|^2 \le C_X \nu_\xi` (`C_X > 0`), then `\Psi u \in H^1(\mathbb{T}^1 \times G)` and
`\|\nabla(\Psi u)\|_{L^2} \le \sqrt{2(C_X \mathrm{var}(a) + 1)}\,\|\nabla u\|_{L^2}`. -/
theorem memSobolev_one_and_gradientNorm_tubeFourierPsi_le {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) {CX : ℝ} (hCX : 0 < CX)
    (hμ_sq : ∀ (i : ι) (r : Fin (models i).dim), (μ i r) ^ 2 ≤ CX * ν i)
    {u : FourierSeq (tubeProductModel models)} (hu : MemSobolev (tubeLaplacianEig ν) 1 u) :
    MemSobolev (tubeLaplacianEig ν) 1 (tubeFourierPsi a μ u) ∧
    gradientNorm (tubeLaplacianEig ν) (tubeFourierPsi a μ u) ≤
      Real.sqrt (2 * (CX * tubeCircleVar a + 1)) * gradientNorm (tubeLaplacianEig ν) u := by
  have hu0 := memSobolev_zero_of_one hν hu
  have hpsi0 := (memSobolev_zero_and_norm_tubeFourierPsi hν ha ha_per μ hu0).1
  have hvar_nonneg := tubeCircleVar_nonneg a
  let K : ℝ := 2 * (CX * tubeCircleVar a + 1)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hw1_sq : ∀ p : ℤ × ι,
      laplacianWeight (tubeLaplacianEig ν p) ^ (2 * (1 : ℝ)) = 1 + tubeLaplacianEig ν p := by
    intro p
    rw [mul_one, Real.rpow_two, laplacianWeight_def,
      Real.sq_sqrt (by linarith [tubeLaplacianEig_nonneg hν p])]
  have hu_swap : Summable fun q : ι × ℤ =>
      ((models q.1).dim : ℝ) *
        laplacianWeight (tubeLaplacianEig ν (q.2, q.1)) ^ (2 * (1 : ℝ)) *
        hsNorm (u (q.2, q.1)) ^ 2 :=
    ((Equiv.prodComm ι ℤ).summable_iff.mpr hu).congr fun _ => rfl
  have hu_grad_sum : Summable fun q : ι × ℤ =>
      ((models q.1).dim : ℝ) * tubeLaplacianEig ν (q.2, q.1) * hsNorm (u (q.2, q.1)) ^ 2 := by
    refine Summable.of_nonneg_of_le
      (fun q => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (tubeLaplacianEig_nonneg hν (q.2, q.1))) (sq_nonneg _))
      (fun q => ?_) hu_swap
    rw [hw1_sq]
    nlinarith [Nat.cast_nonneg (α := ℝ) (models q.1).dim, sq_nonneg (hsNorm (u (q.2, q.1)))]
  have hu_rc : ∀ (i : ι) (r c : Fin (models i).dim),
      Summable fun m : ℤ => ((m : ℝ) ^ 2 + ν i) * ‖u (m, i) r c‖ ^ 2 := by
    intro i r c
    have hrow_u : Summable fun m : ℤ =>
        ((models i).dim : ℝ) * tubeLaplacianEig ν (m, i) * hsNorm (u (m, i)) ^ 2 := by
      have hinj : Function.Injective (fun m : ℤ => (i, m)) :=
        fun m₁ m₂ h => (Prod.mk.inj h).2
      exact (hu_grad_sum.comp_injective hinj).congr fun _ => rfl
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (add_nonneg (sq_nonneg _) (hν i)) (sq_nonneg _))
      (fun m => ?_) hrow_u
    have hdim1 : (1 : ℝ) ≤ (models i).dim := by exact_mod_cast (models i).dim_pos
    have hentry := entry_norm_sq_le_hsNorm_sq (u (m, i)) r c
    have heig : 0 ≤ (m : ℝ) ^ 2 + ν i := add_nonneg (sq_nonneg _) (hν i)
    calc ((m : ℝ) ^ 2 + ν i) * ‖u (m, i) r c‖ ^ 2
        ≤ 1 * (((m : ℝ) ^ 2 + ν i) * hsNorm (u (m, i)) ^ 2) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hentry heig
      _ ≤ ((models i).dim : ℝ) * (((m : ℝ) ^ 2 + ν i) * hsNorm (u (m, i)) ^ 2) :=
          mul_le_mul_of_nonneg_right hdim1 (mul_nonneg heig (sq_nonneg _))
      _ = ((models i).dim : ℝ) * tubeLaplacianEig ν (m, i) * hsNorm (u (m, i)) ^ 2 := by
          rw [tubeLaplacianEig_def]; ring
  have h_rc : ∀ (i : ι) (r c : Fin (models i).dim),
      Summable (fun k : ℤ =>
        ((k : ℝ) ^ 2 + ν i) * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) ∧
      (∑' k : ℤ, ((k : ℝ) ^ 2 + ν i) * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) ≤
        K * ∑' m : ℤ, ((m : ℝ) ^ 2 + ν i) * ‖u (m, i) r c‖ ^ 2 :=
    fun i r c => mode_grad_bound_tubeFourierPsi hν ha ha_per μ hCX hμ_sq i r c
      (l2_mode_summable_of_memSobolev_zero hν hu0 i r c) (hu_rc i r c)
  have h_row : ∀ i : ι,
      Summable (fun k : ℤ => ((models i).dim : ℝ) * tubeLaplacianEig ν (k, i) *
        hsNorm (tubeFourierPsi a μ u (k, i)) ^ 2) ∧
      (∑' k : ℤ, ((models i).dim : ℝ) * tubeLaplacianEig ν (k, i) *
        hsNorm (tubeFourierPsi a μ u (k, i)) ^ 2) ≤
      K * ∑' m : ℤ, ((models i).dim : ℝ) * tubeLaplacianEig ν (m, i) * hsNorm (u (m, i)) ^ 2 := by
    intro i
    have hterm : ∀ (w : FourierSeq (tubeProductModel models)) (k : ℤ),
        ((models i).dim : ℝ) * tubeLaplacianEig ν (k, i) * hsNorm (w (k, i)) ^ 2 =
        ((models i).dim : ℝ) * ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
          ((k : ℝ) ^ 2 + ν i) * ‖w (k, i) r c‖ ^ 2 := fun w k => by
      rw [tubeLaplacianEig_def, hsNorm_sq (w (k, i)), mul_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    have hs_psi : Summable fun k : ℤ =>
        ((models i).dim : ℝ) * tubeLaplacianEig ν (k, i) *
          hsNorm (tubeFourierPsi a μ u (k, i)) ^ 2 :=
      ((summable_sum fun r _ => summable_sum fun c _ => (h_rc i r c).1).mul_left _).congr
        fun k => (hterm (tubeFourierPsi a μ u) k).symm
    refine ⟨hs_psi, ?_⟩
    simp_rw [hterm, tsum_mul_left]
    rw [Summable.tsum_finsetSum fun r _ => summable_sum fun c _ => (h_rc i r c).1,
      Summable.tsum_finsetSum fun r _ => summable_sum fun c _ => hu_rc i r c]
    have hinner1 : ∀ r : Fin (models i).dim,
        (∑' k : ℤ, ∑ c : Fin (models i).dim,
          ((k : ℝ) ^ 2 + ν i) * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) =
        ∑ c : Fin (models i).dim, ∑' k : ℤ,
          ((k : ℝ) ^ 2 + ν i) * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 :=
      fun r => Summable.tsum_finsetSum fun c _ => (h_rc i r c).1
    have hinner2 : ∀ r : Fin (models i).dim,
        (∑' m : ℤ, ∑ c : Fin (models i).dim,
          ((m : ℝ) ^ 2 + ν i) * ‖u (m, i) r c‖ ^ 2) =
        ∑ c : Fin (models i).dim, ∑' m : ℤ, ((m : ℝ) ^ 2 + ν i) * ‖u (m, i) r c‖ ^ 2 :=
      fun r => Summable.tsum_finsetSum fun c _ => hu_rc i r c
    simp_rw [hinner1, hinner2]
    calc ((models i).dim : ℝ) * ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
            ∑' k : ℤ, ((k : ℝ) ^ 2 + ν i) * ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2
        ≤ ((models i).dim : ℝ) * ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
            K * ∑' m : ℤ, ((m : ℝ) ^ 2 + ν i) * ‖u (m, i) r c‖ ^ 2 := by
          gcongr with r _ c _; exact (h_rc i r c).2
      _ = K * (((models i).dim : ℝ) * ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
            ∑' m : ℤ, ((m : ℝ) ^ 2 + ν i) * ‖u (m, i) r c‖ ^ 2) := by
          simp_rw [← Finset.mul_sum]; ring
  have hpsi_grad_swap : Summable fun q : ι × ℤ =>
      ((models q.1).dim : ℝ) * tubeLaplacianEig ν (q.2, q.1) *
        hsNorm (tubeFourierPsi a μ u (q.2, q.1)) ^ 2 := by
    rw [summable_prod_of_nonneg fun q => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (tubeLaplacianEig_nonneg hν (q.2, q.1))) (sq_nonneg _)]
    exact ⟨fun i => (h_row i).1, Summable.of_nonneg_of_le
      (fun i => tsum_nonneg fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (tubeLaplacianEig_nonneg hν (k, i))) (sq_nonneg _))
      (fun i => (h_row i).2) (hu_grad_sum.prod.mul_left K)⟩
  have hpsi_grad : Summable fun p : ℤ × ι =>
      ((tubeProductModel models p).dim : ℝ) * tubeLaplacianEig ν p *
        hsNorm (tubeFourierPsi a μ u p) ^ 2 :=
    (Equiv.prodComm ι ℤ).summable_iff.mp (hpsi_grad_swap.congr fun _ => rfl)
  have hmem1 : MemSobolev (tubeLaplacianEig ν) 1 (tubeFourierPsi a μ u) := by
    rw [memSobolev_def] at hpsi0 ⊢
    refine (hpsi0.add hpsi_grad).congr fun p => ?_
    rw [hw1_sq p, mul_zero, Real.rpow_zero, mul_one]; ring
  refine ⟨hmem1, ?_⟩
  have hgrad_sq_le : gradientNormSq (tubeLaplacianEig ν) (tubeFourierPsi a μ u) ≤
      K * gradientNormSq (tubeLaplacianEig ν) u := by
    rw [gradientNormSq_def, gradientNormSq_def,
      ← (Equiv.prodComm ι ℤ).tsum_eq (fun p : ℤ × ι =>
        ((tubeProductModel models p).dim : ℝ) * tubeLaplacianEig ν p *
          hsNorm (tubeFourierPsi a μ u p) ^ 2),
      ← (Equiv.prodComm ι ℤ).tsum_eq (fun p : ℤ × ι =>
        ((tubeProductModel models p).dim : ℝ) * tubeLaplacianEig ν p * hsNorm (u p) ^ 2)]
    have hc_g : ∀ (w : FourierSeq (tubeProductModel models)) (q : ι × ℤ),
        ((tubeProductModel models (Equiv.prodComm ι ℤ q)).dim : ℝ) *
          tubeLaplacianEig ν (Equiv.prodComm ι ℤ q) *
          hsNorm (w (Equiv.prodComm ι ℤ q)) ^ 2 =
        ((models q.1).dim : ℝ) * tubeLaplacianEig ν (q.2, q.1) * hsNorm (w (q.2, q.1)) ^ 2 :=
      fun _ _ => rfl
    simp_rw [hc_g]
    rw [hpsi_grad_swap.tsum_prod, hu_grad_sum.tsum_prod, ← tsum_mul_left]
    exact hpsi_grad_swap.prod.tsum_le_tsum (fun i => (h_row i).2) (hu_grad_sum.prod.mul_left K)
  rw [gradientNorm_def, gradientNorm_def, ← Real.sqrt_mul hK_pos.le]
  exact Real.sqrt_le_sqrt hgrad_sq_le

/-- `H^1(\mathbb{T}^1 \times G)` invariance and sharp gradient inequality under `\Psi^{-1}`:
`\|\nabla(\Psi^{-1} u)\|_{L^2} \le \sqrt{2(C_X \mathrm{var}(a) + 1)}\,\|\nabla u\|_{L^2}`. -/
theorem memSobolev_one_and_gradientNorm_tubeFourierPsiInv_le {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) {CX : ℝ} (hCX : 0 < CX)
    (hμ_sq : ∀ (i : ι) (r : Fin (models i).dim), (μ i r) ^ 2 ≤ CX * ν i)
    {u : FourierSeq (tubeProductModel models)} (hu : MemSobolev (tubeLaplacianEig ν) 1 u) :
    MemSobolev (tubeLaplacianEig ν) 1 (tubeFourierPsiInv a μ u) ∧
    gradientNorm (tubeLaplacianEig ν) (tubeFourierPsiInv a μ u) ≤
      Real.sqrt (2 * (CX * tubeCircleVar a + 1)) * gradientNorm (tubeLaplacianEig ν) u := by
  simpa only [tubeFourierPsiInv_eq_neg, tubeCircleVar_neg] using
    memSobolev_one_and_gradientNorm_tubeFourierPsi_le hν (contDiff_neg_fn ha)
      (periodic_neg ha_per) μ hCX hμ_sq hu

/-- `L^2(\mathbb{T}^1 \times G)`-orthogonal complement
`(\ker Y|_{H^1(\mathbb{T}^1 \times G)})^\perp` inside `H^1(\mathbb{T}^1 \times G)` for a
variable-coefficient tube vector field `Y = \partial_t + a(t) X`. -/
@[expose] def orthKerTubeH1 (ν : ι → ℝ) (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ) :
    Set (FourierSeq (tubeProductModel models)) :=
  {f | MemSobolev (tubeLaplacianEig ν) 1 f ∧
    ∀ u : FourierSeq (tubeProductModel models),
      MemSobolev (tubeLaplacianEig ν) 1 u →
      tubeFourierY a μ u = 0 →
      sobolevInner (tubeLaplacianEig ν) 0 f u = 0}

/-- Equivalence between `L^2`-orthogonality to `\ker Y_0|_{H^1}` and `orthKerSobolev` for the
constant-coefficient multiplier `Y_0 = \partial_t + a_0 X`. -/
theorem orthKerTubeH1_const_eq_orthKerSobolev {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (a₀ : ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ) :
    orthKerTubeH1 (models := models) ν (fun _ => a₀) μ =
      orthKerSobolev (tubeLaplacianEig ν) 1 (1 - 1) (tubeSymbolY0 a₀ μ) := by
  classical
  ext f
  simp only [orthKerTubeH1, Set.mem_ofPred_eq, tubeFourierY_const, sub_self]
  constructor
  · rintro ⟨hf1, horth⟩
    refine (mem_orthKerSobolev_iff_cols_mem_orthKer (tubeLaplacianEig_nonneg hν) 1 0
      (tubeSymbolY0 a₀ μ) (by simpa using hf1)).mpr fun p j => ?_
    rw [Submodule.mem_orthogonal]
    intro v hv
    let u := singleModeCol (models := tubeProductModel models) p v j
    have hu1 : MemSobolev (tubeLaplacianEig ν) 1 u :=
      memSobolev_singleModeCol (tubeLaplacianEig ν) 1 p v j
    have hu_ker : multiplierApply (tubeSymbolY0 a₀ μ) u = 0 := by
      rw [multiplierApply_singleModeCol, LinearMap.mem_ker.mp hv]
      ext q r c
      by_cases hq : q = p
      · subst hq
        rw [singleModeCol_apply_self]
        change (if c = j then (0 : EuclideanSpace ℂ _) r else 0) = 0
        split_ifs <;> rfl
      · rw [singleModeCol_apply_ne hq]; rfl
    have h0 := horth u hu1 hu_ker
    rw [sobolevInner_def, tsum_eq_single p] at h0
    · simp only [mul_zero, Real.rpow_zero, Complex.ofReal_one, mul_one] at h0
      have hdim_ne : ((tubeProductModel models p).dim : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (models p.2).dim_pos.ne'
      have hhs0 : hsInner (f p) (u p) = 0 := (mul_eq_zero.mp h0).resolve_left hdim_ne
      rw [hsInner_eq_sum_cols, Finset.sum_eq_single j] at hhs0
      · dsimp only [u] at hhs0
        rw [singleModeCol_apply_self] at hhs0
        have hv_col : (WithLp.toLp 2 fun i =>
            (Matrix.of fun r c => if c = j then v r else 0) i j) = v := by
          ext r
          change (if j = j then v r else 0) = v r
          split_ifs with h
          · rfl
          · exact absurd rfl h
        rw [hv_col] at hhs0
        exact inner_eq_zero_symm.mp hhs0
      · intro c _ hc
        dsimp only [u]; rw [singleModeCol_apply_self]
        have hv0 : (WithLp.toLp 2 fun i =>
            (Matrix.of fun r c' => if c' = j then v r else 0) i c) = 0 := by
          ext r
          change (if c = j then v r else 0) = 0
          split_ifs with h
          · exact absurd h hc
          · rfl
        rw [hv0, inner_zero_right]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro q hq
      dsimp only [u]
      rw [singleModeCol_apply_ne hq]
      have hhs0 : hsInner (f q) 0 = 0 := by
        rw [hsInner_def]
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => mul_zero _
      rw [hhs0, mul_zero]
  · intro hf_orth
    have hf1 : MemSobolev (tubeLaplacianEig ν) 1 f := by simpa using hf_orth.1
    have hcols := (mem_orthKerSobolev_iff_cols_mem_orthKer (tubeLaplacianEig_nonneg hν) 1 0
      (tubeSymbolY0 a₀ μ) (by simpa using hf1)).mp hf_orth
    refine ⟨hf1, fun u _ hu_ker => ?_⟩
    rw [sobolevInner_def]
    have hterm0 : ∀ p : ℤ × ι, hsInner (f p) (u p) = 0 := fun p => by
      rw [hsInner_eq_sum_cols]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hu_col_ker : (WithLp.toLp 2 fun r => u p r j) ∈
          LinearMap.ker (Matrix.toEuclideanLin (tubeSymbolY0 a₀ μ p)) := by
        rw [LinearMap.mem_ker]
        ext r
        have hp := congrFun (congrFun (congrFun hu_ker p) r) j
        rw [multiplierApply_apply, Pi.zero_apply, Matrix.zero_apply, Matrix.mul_apply] at hp
        exact hp
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp (hcols p j) _ hu_col_ker)
    have hfn0 : (fun p : ℤ × ι =>
        ((tubeProductModel models p).dim : ℂ) *
          (laplacianWeight (tubeLaplacianEig ν p) ^ (2 * (0 : ℝ)) : ℝ) *
          hsInner (f p) (u p)) = fun _ => 0 := funext fun p => by rw [hterm0 p, mul_zero]
    rw [hfn0]
    exact tsum_zero

/-- Bijective invariance of `(\ker Y|_{H^1(\mathbb{T}^1 \times G)})^\perp` under `\Psi^{-1}`:
for every `f \in \mathcal{D}'(\mathbb{T}^1 \times G)`,
`f \in (\ker Y|_{H^1})^\perp \iff \Psi^{-1} f \in (\ker Y_0|_{H^1})^\perp`. -/
theorem mem_orthKerTubeH1_iff_psiInv_mem_orthKerSobolev {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) {CX : ℝ} (hCX : 0 < CX)
    (hμ_sq : ∀ (i : ι) (r : Fin (models i).dim), (μ i r) ^ 2 ≤ CX * ν i)
    {f : FourierSeq (tubeProductModel models)}
    (hf : MemDistribution (tubeLaplacianEig ν) f) :
    f ∈ orthKerTubeH1 ν a μ ↔
      tubeFourierPsiInv a μ f ∈
        orthKerSobolev (tubeLaplacianEig ν) 1 (1 - 1) (tubeSymbolY0 (tubeCircleMean a) μ) := by
  have hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i) := by
    refine ⟨Real.sqrt CX, Real.sqrt_pos.mpr hCX, fun i r => ?_⟩
    rw [laplacianWeight_def, ← Real.sqrt_mul hCX.le, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [hμ_sq i r])
  rw [← orthKerTubeH1_const_eq_orthKerSobolev hν (tubeCircleMean a) μ]
  constructor
  · rintro ⟨hf1, horth⟩
    have hg1 := (memSobolev_one_and_gradientNorm_tubeFourierPsiInv_le hν ha ha_per μ hCX
      hμ_sq hf1).1
    refine ⟨hg1, fun v hv1 hY0v => ?_⟩
    rw [tubeFourierY_const] at hY0v
    have hu1 := (memSobolev_one_and_gradientNorm_tubeFourierPsi_le hν ha ha_per μ hCX
      hμ_sq hv1).1
    have hYu0 : tubeFourierY a μ (tubeFourierPsi a μ v) = 0 := by
      rw [tubeFourierY_psi hν ha ha_per μ ⟨1, hv1⟩, hY0v, tubeFourierPsi_zero]
    have hv_eq := tubeFourierPsiInv_psi hν ha ha_per μ ⟨1, hv1⟩
    calc sobolevInner (tubeLaplacianEig ν) 0 (tubeFourierPsiInv a μ f) v
        = sobolevInner (tubeLaplacianEig ν) 0 (tubeFourierPsiInv a μ f)
            (tubeFourierPsiInv a μ (tubeFourierPsi a μ v)) :=
          congrArg (sobolevInner (tubeLaplacianEig ν) 0 (tubeFourierPsiInv a μ f)) hv_eq.symm
      _ = sobolevInner (tubeLaplacianEig ν) 0 f (tubeFourierPsi a μ v) :=
          sobolevInner_zero_tubeFourierPsiInv hν ha ha_per μ
            (memSobolev_zero_of_one hν hf1) (memSobolev_zero_of_one hν hu1)
      _ = 0 := horth (tubeFourierPsi a μ v) hu1 hYu0
  · rintro ⟨hg1, horth⟩
    have hf_eq := tubeFourierPsi_psiInv hν ha ha_per μ hf
    have hf1 : MemSobolev (tubeLaplacianEig ν) 1 f := by
      rw [← hf_eq]
      exact (memSobolev_one_and_gradientNorm_tubeFourierPsi_le hν ha ha_per μ hCX hμ_sq hg1).1
    refine ⟨hf1, fun u hu1 hYu0 => ?_⟩
    have hv1 := (memSobolev_one_and_gradientNorm_tubeFourierPsiInv_le hν ha ha_per μ hCX
      hμ_sq hu1).1
    have hu_eq := tubeFourierPsi_psiInv hν ha ha_per μ ⟨1, hu1⟩
    have hY0v : tubeFourierY (fun _ => tubeCircleMean a) μ (tubeFourierPsiInv a μ u) = 0 := by
      rw [tubeFourierY_const, ← tubeFourierPsiInv_conj_Y hν ha ha_per μ hμ_bound
        ⟨1, hv1⟩, hu_eq, hYu0, tubeFourierPsiInv_zero]
    calc sobolevInner (tubeLaplacianEig ν) 0 f u
        = sobolevInner (tubeLaplacianEig ν) 0
            (tubeFourierPsiInv a μ f) (tubeFourierPsiInv a μ u) :=
          (sobolevInner_zero_tubeFourierPsiInv hν ha ha_per μ
            (memSobolev_zero_of_one hν hf1) (memSobolev_zero_of_one hν hu1)).symm
      _ = 0 := horth (tubeFourierPsiInv a μ u) hv1 hY0v

end TubeUnitarityAndGradient

/-! ### 2. Distributional transpose ${}^t Y$, Remark 2, and global solvability of $Y$ -/

section TubeGlobalSolvability

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  {models : ι → TauCeti.IrrepModel ℂ G}

/-- Dimension preservation `(tubeProductModel models (tubeConjIdx conjIdx_G p)).dim =
(tubeProductModel models p).dim` induced by `hdim_G`. -/
theorem tubeConjDim (conjIdx_G : ι ≃ ι)
    (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim) (p : ℤ × ι) :
    (tubeProductModel models (tubeConjIdx conjIdx_G p)).dim =
      (tubeProductModel models p).dim := by
  rw [tubeConjIdx_def]
  exact hdim_G p.2

/-- Contragredient spatial eigenvalue family `\mu^*_r(\xi) = -\mu_r(\overline{\xi})`, matching the
formal transpose `\sigma_{{}^t X}(\xi) = \sigma_X(\overline{\xi})^t`. -/
def tubeDualEig (conjIdx_G : ι ≃ ι)
    (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) (i : ι) (r : Fin (models i).dim) : ℝ :=
  -μ (conjIdx_G i) ⟨r.1, (hdim_G i).symm ▸ r.2⟩

private lemma apply_eig_of_eq (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    {i₁ i₂ : ι} (hi : i₁ = i₂) (r₁ : Fin (models i₁).dim) (r₂ : Fin (models i₂).dim)
    (hr : r₁.1 = r₂.1) : μ i₁ r₁ = μ i₂ r₂ := by
  subst hi
  exact congrArg (μ i₁) (Fin.ext hr)

theorem tubeDualEig_conjIdx (conjIdx_G : ι ≃ ι)
    (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (hinv_G : ∀ i : ι, conjIdx_G (conjIdx_G i) = i)
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (i : ι) (r : Fin (models i).dim) :
    tubeDualEig conjIdx_G hdim_G μ (conjIdx_G i) ⟨r.1, (hdim_G i).symm ▸ r.2⟩ = -μ i r := by
  dsimp only [tubeDualEig]
  exact congrArg Neg.neg (apply_eig_of_eq μ (hinv_G i) _ r rfl)

theorem tubeDualEig_bound {ν : ι → ℝ} (conjIdx_G : ι ≃ ι)
    (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (hν_conj : ∀ i : ι, ν (conjIdx_G i) = ν i)
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i)) :
    ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |tubeDualEig conjIdx_G hdim_G μ i r| ≤ B * laplacianWeight (ν i) := by
  obtain ⟨B, hB, hμ⟩ := hμ_bound
  refine ⟨B, hB, fun i r => ?_⟩
  dsimp only [tubeDualEig]
  rw [abs_neg, ← hν_conj i]
  exact hμ (conjIdx_G i) _

/-- Formal distributional transpose `{}^t Y` of `Y = \partial_t + a(t) X` on
`FourierSeq (tubeProductModel models)`. -/
noncomputable def tubeTransposeY (conjIdx_G : ι ≃ ι)
    (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (u : FourierSeq (tubeProductModel models)) : FourierSeq (tubeProductModel models) :=
  -tubeFourierY a (tubeDualEig conjIdx_G hdim_G μ) u

/-- Compatibility of `transposeDualSymbol` with `tubeSymbolY0`:
`{}^t Y_0 = -(\partial_t + a_0 X^*)`. -/
theorem transposeDualSymbol_tubeSymbolY0 (conjIdx_G : ι ≃ ι)
    (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (a₀ : ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ) (p : ℤ × ι) :
    transposeDualSymbol (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G)
        (tubeSymbolY0 a₀ μ) p =
      -tubeSymbolY0 a₀ (tubeDualEig conjIdx_G hdim_G μ) p := by
  rcases p with ⟨k, i⟩
  ext r c
  simp only [transposeDualSymbol_apply, tubeSymbolY0_def, tubeConjIdx_def, Matrix.neg_apply,
    Matrix.diagonal_apply]
  split_ifs with h1 h2 h2
  · subst h2
    dsimp only [tubeDualEig]
    have hconj_snd : (tubeConjIdx conjIdx_G (k, i)).2 = conjIdx_G i := by rw [tubeConjIdx_def]
    have heig : ∀ h', μ (tubeConjIdx conjIdx_G (k, i)).2 ⟨r.1, h'⟩ =
        μ (conjIdx_G i) ⟨r.1, (hdim_G i).symm ▸ r.2⟩ :=
      fun _ => apply_eig_of_eq μ hconj_snd _ _ rfl
    rw [heig]
    push_cast; ring
  · exfalso; exact h2 (Fin.ext (Fin.mk.inj h1).symm)
  · exfalso; exact h1 (Fin.ext (congrArg Fin.val h2).symm)
  · exact neg_zero.symm

@[scoped simp]
theorem tubeFourierPsi_neg_seq (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (u : FourierSeq (tubeProductModel models)) :
    tubeFourierPsi a μ (-u) = -tubeFourierPsi a μ u := by
  ext ⟨k, i⟩ r s
  change Fin (models i).dim at r s
  have hneg : (-tubeFourierPsi a μ u) (k, i) r s = -(tubeFourierPsi a μ u (k, i) r s) := rfl
  have hu_neg : (fun m : ℤ => (-u) (m, i) r s) = fun m => -(u (m, i) r s) := rfl
  rw [hneg, tubeFourierPsi_apply_mk, tubeFourierPsi_apply_mk, hu_neg, circleConvSeq_def,
    circleConvSeq_def]
  simp_rw [mul_neg, tsum_neg]

/-- Absolute convergence and irrep-wise decomposition of `fourierDualityPair` on
`\mathcal{D}'(\mathbb{T}^1 \times G) \times C^\infty(\mathbb{T}^1 \times G)`. -/
private lemma fourierDualityPair_tube_eq_tsum_irrep {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (conjIdx_G : ι ≃ ι) (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (hν_conj : ∀ i : ι, ν (conjIdx_G i) = ν i)
    {u w : FourierSeq (tubeProductModel models)}
    (hu : MemDistribution (tubeLaplacianEig ν) u)
    (hw : MemSmooth (tubeLaplacianEig ν) w) :
    fourierDualityPair (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G) u w =
      ∑' i : ι, ((models i).dim : ℂ) * ∑' k : ℤ,
        ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
          w (k, i) r c *
            u (-k, conjIdx_G i) ⟨r.1, (hdim_G i).symm ▸ r.2⟩ ⟨c.1, (hdim_G i).symm ▸ c.2⟩ := by
  obtain ⟨t, ht⟩ := hu
  have hw_t : MemSobolev (tubeLaplacianEig ν) (-t) w := hw (-t)
  rw [memSobolev_def] at ht hw_t
  have hconj_eig : ∀ p : ℤ × ι,
      tubeLaplacianEig ν (tubeConjIdx conjIdx_G p) = tubeLaplacianEig ν p := fun p => by
    rw [tubeConjIdx_def, tubeLaplacianEig_def, tubeLaplacianEig_def, Int.cast_neg, neg_sq,
      hν_conj p.2]
  have ht_conj : Summable fun p : ℤ × ι =>
      ((tubeProductModel models p).dim : ℝ) *
        laplacianWeight (tubeLaplacianEig ν p) ^ (2 * t) *
        hsNorm (u (tubeConjIdx conjIdx_G p)) ^ 2 := by
    refine ((tubeConjIdx conjIdx_G).summable_iff.mpr ht).congr fun p => ?_
    dsimp only [Function.comp_apply]
    have hdim_cast : ((tubeProductModel models (tubeConjIdx conjIdx_G p)).dim : ℝ) =
        ((tubeProductModel models p).dim : ℝ) :=
      congrArg Nat.cast (tubeConjDim conjIdx_G hdim_G p)
    rw [hdim_cast, hconj_eig p]
  have hrecast_hs : ∀ p : ℤ × ι,
      hsNorm (recastMat (tubeConjDim conjIdx_G hdim_G p) (u (tubeConjIdx conjIdx_G p))) ^ 2 =
        hsNorm (u (tubeConjIdx conjIdx_G p)) ^ 2 := fun p => by
    rw [hsNorm_sq, hsNorm_sq]
    have hd := tubeConjDim conjIdx_G hdim_G p
    refine Finset.sum_bij (fun r _ => ⟨r.1, Nat.lt_of_lt_of_eq r.2 hd.symm⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun r' _ => ⟨⟨r'.1, Nat.lt_of_lt_of_eq r'.2 hd⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun r _ => ?_
    refine Finset.sum_bij (fun c _ => ⟨c.1, Nat.lt_of_lt_of_eq c.2 hd.symm⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun c' _ => ⟨⟨c'.1, Nat.lt_of_lt_of_eq c'.2 hd⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun c _ => ?_
    rw [recastMat_apply]
  have hdom_pair : Summable fun p : ℤ × ι =>
      ((tubeProductModel models p).dim : ℂ) *
        Matrix.trace
          (w p * (recastMat (tubeConjDim conjIdx_G hdim_G p) (u (tubeConjIdx conjIdx_G p)))ᵀ) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      ((hw_t.add ht_conj).mul_left (1 / 2 : ℝ)))
    rw [norm_mul, Complex.norm_natCast]
    set A := w p
    set B := recastMat (tubeConjDim conjIdx_G hdim_G p) (u (tubeConjIdx conjIdx_G p))
    have hwp : 0 < laplacianWeight (tubeLaplacianEig ν p) :=
      laplacianWeight_pos (tubeLaplacianEig_nonneg hν p)
    have htr : ‖Matrix.trace (A * Bᵀ)‖ ≤
        (1 / 2 : ℝ) *
          (laplacianWeight (tubeLaplacianEig ν p) ^ (2 * (-t)) * hsNorm A ^ 2 +
            laplacianWeight (tubeLaplacianEig ν p) ^ (2 * t) * hsNorm B ^ 2) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hsNorm_sq, hsNorm_sq]
      calc ‖∑ r, ∑ c, A r c * B r c‖
          ≤ ∑ r, ∑ c, ‖A r c * B r c‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ r, ∑ c, (1 / 2 : ℝ) *
              (laplacianWeight (tubeLaplacianEig ν p) ^ (2 * (-t)) * ‖A r c‖ ^ 2 +
                laplacianWeight (tubeLaplacianEig ν p) ^ (2 * t) * ‖B r c‖ ^ 2) := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
            rw [norm_mul]
            let x := laplacianWeight (tubeLaplacianEig ν p) ^ (-t) * ‖A r c‖
            let y := laplacianWeight (tubeLaplacianEig ν p) ^ t * ‖B r c‖
            have hxy : ‖A r c‖ * ‖B r c‖ = x * y := by
              dsimp only [x, y]
              calc ‖A r c‖ * ‖B r c‖
                  = (laplacianWeight (tubeLaplacianEig ν p) ^ (-t) *
                      laplacianWeight (tubeLaplacianEig ν p) ^ t) * (‖A r c‖ * ‖B r c‖) := by
                    rw [← Real.rpow_add hwp, neg_add_cancel, Real.rpow_zero, one_mul]
                _ = _ := by ring
            have hx2 : x ^ 2 =
                laplacianWeight (tubeLaplacianEig ν p) ^ (2 * (-t)) * ‖A r c‖ ^ 2 := by
              dsimp only [x]
              rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hwp.le]; ring_nf
            have hy2 : y ^ 2 =
                laplacianWeight (tubeLaplacianEig ν p) ^ (2 * t) * ‖B r c‖ ^ 2 := by
              dsimp only [y]
              rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hwp.le]; ring_nf
            rw [hxy, ← hx2, ← hy2]
            nlinarith [sq_nonneg (x - y)]
        _ = (1 / 2 : ℝ) *
              (laplacianWeight (tubeLaplacianEig ν p) ^ (2 * (-t)) * (∑ r, ∑ c, ‖A r c‖ ^ 2) +
                laplacianWeight (tubeLaplacianEig ν p) ^ (2 * t) * ∑ r, ∑ c, ‖B r c‖ ^ 2) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hB_sq : hsNorm B ^ 2 = hsNorm (u (tubeConjIdx conjIdx_G p)) ^ 2 := hrecast_hs p
    rw [hB_sq] at htr
    nlinarith [Nat.cast_nonneg (α := ℝ) (tubeProductModel models p).dim]
  have hterm_eq : ∀ q : ι × ℤ,
      ((tubeProductModel models (Equiv.prodComm ι ℤ q)).dim : ℂ) *
        Matrix.trace
          (w (Equiv.prodComm ι ℤ q) *
            (recastMat (tubeConjDim conjIdx_G hdim_G (Equiv.prodComm ι ℤ q))
              (u (tubeConjIdx conjIdx_G (Equiv.prodComm ι ℤ q))))ᵀ) =
      ((models q.1).dim : ℂ) *
        ∑ r : Fin (models q.1).dim, ∑ c : Fin (models q.1).dim,
          w (q.2, q.1) r c *
            u (-q.2, conjIdx_G q.1)
              ⟨r.1, (hdim_G q.1).symm ▸ r.2⟩ ⟨c.1, (hdim_G q.1).symm ▸ c.2⟩ := by
    rintro ⟨i, k⟩
    have hstep : ∀ p : ℤ × ι, p = (k, i) →
        ((tubeProductModel models p).dim : ℂ) *
          Matrix.trace (w p * (recastMat (tubeConjDim conjIdx_G hdim_G p)
            (u (tubeConjIdx conjIdx_G p)))ᵀ) =
        ((models i).dim : ℂ) * ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
          w (k, i) r c * u (-k, conjIdx_G i) ⟨r.1, (hdim_G i).symm ▸ r.2⟩
            ⟨c.1, (hdim_G i).symm ▸ c.2⟩ := by
      rintro p rfl
      dsimp only [Matrix.trace, Matrix.diag_apply]
      refine congrArg (((tubeProductModel models (k, i)).dim : ℂ) * ·)
        (Finset.sum_congr rfl fun r _ => ?_)
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.transpose_apply, recastMat_apply]
      congr 1
      have hu_eq : ∀ {p₁ p₂ : ℤ × ι} (hp : p₁ = p₂)
          (r₁ c₁ : Fin (tubeProductModel models p₁).dim)
          (r₂ c₂ : Fin (tubeProductModel models p₂).dim),
          r₁.1 = r₂.1 → c₁.1 = c₂.1 → u p₁ r₁ c₁ = u p₂ r₂ c₂ := by
        intro p₁ p₂ hp r₁ c₁ r₂ c₂ hr hc; subst hp; congr 1 <;> exact Fin.ext ‹_›
      exact hu_eq (tubeConjIdx_def conjIdx_G (k, i)) _ _ _ _ rfl rfl
    exact hstep (Equiv.prodComm ι ℤ (i, k)) rfl
  have hswap : Summable fun q : ι × ℤ =>
      ((models q.1).dim : ℂ) *
        ∑ r : Fin (models q.1).dim, ∑ c : Fin (models q.1).dim,
          w (q.2, q.1) r c *
            u (-q.2, conjIdx_G q.1)
              ⟨r.1, (hdim_G q.1).symm ▸ r.2⟩ ⟨c.1, (hdim_G q.1).symm ▸ c.2⟩ :=
    ((Equiv.prodComm ι ℤ).summable_iff.mpr hdom_pair).congr hterm_eq
  rw [fourierDualityPair_def,
    ← (Equiv.prodComm ι ℤ).tsum_eq (fun p : ℤ × ι =>
      ((tubeProductModel models p).dim : ℂ) *
        Matrix.trace
          (w p * (recastMat (tubeConjDim conjIdx_G hdim_G p) (u (tubeConjIdx conjIdx_G p)))ᵀ))]
  simp_rw [hterm_eq]
  rw [hswap.tsum_prod]
  refine tsum_congr fun i => ?_
  change (∑' k : ℤ, ((models i).dim : ℂ) *
      ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
        w (k, i) r c *
          u (-k, conjIdx_G i) ⟨r.1, (hdim_G i).symm ▸ r.2⟩ ⟨c.1, (hdim_G i).symm ▸ c.2⟩) = _
  exact tsum_mul_left

private lemma rapid_decay_mode_of_memSmooth {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {v : FourierSeq (tubeProductModel models)} (hv : MemSmooth (tubeLaplacianEig ν) v)
    (i : ι) (r c : Fin (models i).dim) (N : ℕ) :
    ∃ C > 0, ∀ m : ℤ, ‖v (m, i) r c‖ ≤ C * (1 + |(m : ℝ)|) ^ (-(N : ℝ)) := by
  have hs := hv N
  rw [memSobolev_def] at hs
  set S : ℝ := ∑' p : ℤ × ι,
    ((tubeProductModel models p).dim : ℝ) *
      laplacianWeight (tubeLaplacianEig ν p) ^ (2 * (N : ℝ)) * hsNorm (v p) ^ 2
  have hS_nn : 0 ≤ S := tsum_nonneg fun p => by
    have := laplacianWeight_pos (tubeLaplacianEig_nonneg hν p); positivity
  refine ⟨Real.sqrt (S + 1) * (2 : ℝ) ^ N, by positivity, fun m => ?_⟩
  have hterm : ((tubeProductModel models (m, i)).dim : ℝ) *
      laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * (N : ℝ)) * hsNorm (v (m, i)) ^ 2 ≤ S :=
    hs.le_tsum (m, i) fun p _ => by
      have := laplacianWeight_pos (tubeLaplacianEig_nonneg hν p); positivity
  have hdim1 : (1 : ℝ) ≤ (tubeProductModel models (m, i)).dim := by
    exact_mod_cast (models i).dim_pos
  have hentry := entry_norm_sq_le_hsNorm_sq (v (m, i)) r c
  have hw_pos : 0 < laplacianWeight (tubeLaplacianEig ν (m, i)) :=
    laplacianWeight_pos (tubeLaplacianEig_nonneg hν (m, i))
  have hbase : laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * (N : ℝ)) *
      ‖v (m, i) r c‖ ^ 2 ≤ S + 1 := by
    have h1 : laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * (N : ℝ)) *
        hsNorm (v (m, i)) ^ 2 ≤ S := by
      nlinarith [Real.rpow_pos_of_pos hw_pos (2 * (N : ℝ)), sq_nonneg (hsNorm (v (m, i)))]
    have h2 := mul_le_mul_of_nonneg_left hentry (Real.rpow_nonneg hw_pos.le (2 * (N : ℝ)))
    linarith
  have hm_le : 1 + |(m : ℝ)| ≤ 2 * laplacianWeight (tubeLaplacianEig ν (m, i)) := by
    have h2 := add_le_two_mul_laplacianWeight_tube hν (m, i)
    have hLi : 1 ≤ laplacianWeight (ν i) := one_le_laplacianWeight (hν i)
    dsimp only at h2; linarith
  have hm_pos : 0 < 1 + |(m : ℝ)| := by positivity
  have hw_inv : laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (-(2 * (N : ℝ))) ≤
      ((2 : ℝ) ^ N * (1 + |(m : ℝ)|) ^ (-(N : ℝ))) ^ 2 := by
    have hle1 : (2 * laplacianWeight (tubeLaplacianEig ν (m, i))) ^ (-(2 * (N : ℝ))) ≤
        (1 + |(m : ℝ)|) ^ (-(2 * (N : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hm_pos hm_le (neg_nonpos.mpr (by positivity))
    rw [Real.mul_rpow zero_le_two hw_pos.le] at hle1
    have h2pos : 0 < (2 : ℝ) ^ (-(2 * (N : ℝ))) := Real.rpow_pos_of_pos zero_lt_two _
    have hle2 : laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (-(2 * (N : ℝ))) ≤
        ((2 : ℝ) ^ (-(2 * (N : ℝ))))⁻¹ * (1 + |(m : ℝ)|) ^ (-(2 * (N : ℝ))) := by
      calc laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (-(2 * (N : ℝ)))
          = ((2 : ℝ) ^ (-(2 * (N : ℝ))))⁻¹ *
              ((2 : ℝ) ^ (-(2 * (N : ℝ))) *
                laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (-(2 * (N : ℝ)))) := by
            rw [← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul]
        _ ≤ ((2 : ℝ) ^ (-(2 * (N : ℝ))))⁻¹ * (1 + |(m : ℝ)|) ^ (-(2 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr h2pos.le)
    refine hle2.trans_eq ?_
    rw [Real.rpow_neg zero_le_two, inv_inv, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ N) 2,
      ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast ((1 + |(m : ℝ)|) ^ (-(N : ℝ))) 2, ← Real.rpow_mul hm_pos.le]
    ring_nf
  have hsqrt : Real.sqrt (S + 1) ^ 2 = S + 1 := Real.sq_sqrt (by linarith)
  have hsq : ‖v (m, i) r c‖ ^ 2 ≤
      (Real.sqrt (S + 1) * (2 : ℝ) ^ N * (1 + |(m : ℝ)|) ^ (-(N : ℝ))) ^ 2 := by
    calc ‖v (m, i) r c‖ ^ 2
        = laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (-(2 * (N : ℝ))) *
            (laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * (N : ℝ)) *
              ‖v (m, i) r c‖ ^ 2) := by
          rw [← mul_assoc, ← Real.rpow_add hw_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ ((2 : ℝ) ^ N * (1 + |(m : ℝ)|) ^ (-(N : ℝ))) ^ 2 * (S + 1) :=
          mul_le_mul hw_inv hbase (by positivity) (by positivity)
      _ = (Real.sqrt (S + 1) * (2 : ℝ) ^ N * (1 + |(m : ℝ)|) ^ (-(N : ℝ))) ^ 2 := by
          conv_lhs => rw [← hsqrt]
          ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Distributional duality identity `\langle u, \Psi_{a, \mu} v \rangle =
\langle \Psi^{-1}_{a, \mu^*} u, v \rangle` for `u \in \mathcal{D}'(\mathbb{T}^1 \times G)` and
`v \in C^\infty(\mathbb{T}^1 \times G)`. -/
theorem fourierDualityPair_tubeFourierPsi {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (conjIdx_G : ι ≃ ι) (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (hinv_G : ∀ i : ι, conjIdx_G (conjIdx_G i) = i)
    (hν_conj : ∀ i : ι, ν (conjIdx_G i) = ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i))
    {u v : FourierSeq (tubeProductModel models)}
    (hu : MemDistribution (tubeLaplacianEig ν) u)
    (hv : MemSmooth (tubeLaplacianEig ν) v) :
    fourierDualityPair (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G)
        u (tubeFourierPsi a μ v) =
      fourierDualityPair (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G)
        (tubeFourierPsiInv a (tubeDualEig conjIdx_G hdim_G μ) u) v := by
  have hpsi_v := memSmooth_tubeFourierPsi hν ha ha_per μ hμ_bound hv
  have hpsiInv_u := memDistribution_tubeFourierPsiInv hν ha ha_per
    (tubeDualEig conjIdx_G hdim_G μ) (tubeDualEig_bound conjIdx_G hdim_G hν_conj μ hμ_bound) hu
  rw [fourierDualityPair_tube_eq_tsum_irrep hν conjIdx_G hdim_G hν_conj hu hpsi_v,
    fourierDualityPair_tube_eq_tsum_irrep hν conjIdx_G hdim_G hν_conj hpsiInv_u hv]
  refine tsum_congr fun i => congrArg (((models i).dim : ℂ) * ·) ?_
  -- Prove entrywise summability and 1D Fubini for each `(r, c)`.
  have hrc : ∀ r c : Fin (models i).dim,
      (Summable fun k : ℤ =>
        tubeFourierPsi a μ v (k, i) r c *
          u (-k, conjIdx_G i) ⟨r.1, (hdim_G i).symm ▸ r.2⟩ ⟨c.1, (hdim_G i).symm ▸ c.2⟩) ∧
      (Summable fun m : ℤ =>
        v (m, i) r c *
          tubeFourierPsiInv a (tubeDualEig conjIdx_G hdim_G μ) u (-m, conjIdx_G i)
            ⟨r.1, (hdim_G i).symm ▸ r.2⟩ ⟨c.1, (hdim_G i).symm ▸ c.2⟩) ∧
      (∑' k : ℤ,
        tubeFourierPsi a μ v (k, i) r c *
          u (-k, conjIdx_G i) ⟨r.1, (hdim_G i).symm ▸ r.2⟩ ⟨c.1, (hdim_G i).symm ▸ c.2⟩) =
      ∑' m : ℤ,
        v (m, i) r c *
          tubeFourierPsiInv a (tubeDualEig conjIdx_G hdim_G μ) u (-m, conjIdx_G i)
            ⟨r.1, (hdim_G i).symm ▸ r.2⟩ ⟨c.1, (hdim_G i).symm ▸ c.2⟩ := by
    intro r c
    let r' : Fin (models (conjIdx_G i)).dim := ⟨r.1, (hdim_G i).symm ▸ r.2⟩
    let c' : Fin (models (conjIdx_G i)).dim := ⟨c.1, (hdim_G i).symm ▸ c.2⟩
    let g : ℝ → ℂ := tubePhaseExp a (μ i r)
    have hg : ContDiff ℝ ∞ g := contDiff_tubePhaseExp ha (μ i r)
    have hg_per : Function.Periodic g (2 * Real.pi) :=
      tubePhaseExp_periodic ha.continuous ha_per (μ i r)
    have hg_dual : tubePhaseExp (-a) (tubeDualEig conjIdx_G hdim_G μ (conjIdx_G i) r') = g := by
      ext t
      rw [tubeDualEig_conjIdx conjIdx_G hdim_G hinv_G μ i r, tubePhaseExp_neg_freq, _root_.neg_neg]
    obtain ⟨Cu, hCu, d, hUb⟩ := poly_growth_mode_of_memDistribution hν hu (conjIdx_G i) r' c'
    obtain ⟨Cv, hCv, hVb⟩ := rapid_decay_mode_of_memSmooth hν hv i r c (d + 2)
    obtain ⟨Kg, hKg, hgb⟩ := circleFourierCoeff_rapid_decay hg hg_per (d + 2)
    let F : ℤ × ℤ → ℂ := fun km =>
      circleFourierCoeff g (km.1 - km.2) * v (km.2, i) r c * u (-km.1, conjIdx_G i) r' c'
    have hs2 : Summable fun n : ℤ => (1 + |(n : ℝ)|) ^ (-(2 : ℝ)) :=
      summable_int_one_add_abs_rpow (by norm_num : (1 : ℝ) < 2)
    have hF_bound : ∀ km : ℤ × ℤ, ‖F km‖ ≤
        (Kg * Cv * Cu) *
          ((1 + |((km.1 - km.2 : ℤ) : ℝ)|) ^ (-(2 : ℝ)) *
            (1 + |(km.2 : ℝ)|) ^ (-(2 : ℝ))) := by
      intro ⟨k, m⟩
      dsimp only [F]
      have hpeetre : 1 + |(k : ℝ)| ≤ (1 + |(m : ℝ)|) * (1 + |((k - m : ℤ) : ℝ)|) := by
        have h1 := one_add_abs_int_sub_le m k
        have habs : |((m - k : ℤ) : ℝ)| = |((k - m : ℤ) : ℝ)| := by
          push_cast; exact abs_sub_comm _ _
        rwa [habs] at h1
      have hUk : ‖u (-k, conjIdx_G i) r' c'‖ ≤
          Cu * ((1 + |(m : ℝ)|) ^ d * (1 + |((k - m : ℤ) : ℝ)|) ^ d) := by
        have h1 := hUb (-k)
        rw [Int.cast_neg, abs_neg] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by positivity) hpeetre d).trans_eq (mul_pow _ _ _)) hCu.le)
      have hm_pos : 0 < 1 + |(m : ℝ)| := by positivity
      have hkm_pos : 0 < 1 + |((k - m : ℤ) : ℝ)| := by positivity
      have hsp_m : (1 + |(m : ℝ)|) ^ (-((d + 2 : ℕ) : ℝ)) * (1 + |(m : ℝ)|) ^ d =
          (1 + |(m : ℝ)|) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast _ d, ← Real.rpow_add hm_pos]; congr 1; push_cast; ring
      have hsp_km : (1 + |((k - m : ℤ) : ℝ)|) ^ (-((d + 2 : ℕ) : ℝ)) *
          (1 + |((k - m : ℤ) : ℝ)|) ^ d = (1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast _ d, ← Real.rpow_add hkm_pos]; congr 1; push_cast; ring
      calc ‖circleFourierCoeff g (k - m) * v (m, i) r c * u (-k, conjIdx_G i) r' c'‖
          = (‖circleFourierCoeff g (k - m)‖ * ‖v (m, i) r c‖) *
              ‖u (-k, conjIdx_G i) r' c'‖ := by rw [norm_mul, norm_mul]
        _ ≤ (Kg * (1 + |((k - m : ℤ) : ℝ)|) ^ (-((d + 2 : ℕ) : ℝ)) *
              (Cv * (1 + |(m : ℝ)|) ^ (-((d + 2 : ℕ) : ℝ)))) *
              (Cu * ((1 + |(m : ℝ)|) ^ d * (1 + |((k - m : ℤ) : ℝ)|) ^ d)) :=
            mul_le_mul (mul_le_mul (hgb (k - m)) (hVb m) (norm_nonneg _) (by positivity))
              hUk (norm_nonneg _) (by positivity)
        _ = (Kg * Cv * Cu) *
              (((1 + |((k - m : ℤ) : ℝ)|) ^ (-((d + 2 : ℕ) : ℝ)) *
                  (1 + |((k - m : ℤ) : ℝ)|) ^ d) *
                ((1 + |(m : ℝ)|) ^ (-((d + 2 : ℕ) : ℝ)) * (1 + |(m : ℝ)|) ^ d)) := by ring
        _ = (Kg * Cv * Cu) *
              ((1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) * (1 + |(m : ℝ)|) ^ (-(2 : ℝ))) := by
            rw [hsp_km, hsp_m]
    let e_km : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
      { toFun := fun km => (km.1 - km.2, km.2)
        invFun := fun ab => (ab.1 + ab.2, ab.2)
        left_inv := fun km => Prod.ext (by dsimp; omega) rfl
        right_inv := fun ab => Prod.ext (by dsimp; omega) rfl }
    have hF_sum : Summable F := by
      have hprod2 := hs2.mul_of_nonneg hs2 (fun _ => by positivity) (fun _ => by positivity)
      have hdom := (e_km.summable_iff.mpr hprod2).mul_left (Kg * Cv * Cu)
      exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF_bound hdom)
    have hF_swap : Summable fun mk : ℤ × ℤ => F (mk.2, mk.1) :=
      (Equiv.prodComm ℤ ℤ).summable_iff.mpr hF_sum
    have hlhs_eq : ∀ k : ℤ,
        tubeFourierPsi a μ v (k, i) r c * u (-k, conjIdx_G i) r' c' = ∑' m : ℤ, F (k, m) :=
      fun k => by
        rw [tubeFourierPsi_apply_mk, circleConvSeq_def]
        dsimp only [F, g]
        rw [← tsum_mul_right]
    have hrhs_eq : ∀ m : ℤ,
        v (m, i) r c *
          tubeFourierPsiInv a (tubeDualEig conjIdx_G hdim_G μ) u (-m, conjIdx_G i) r' c' =
          ∑' k : ℤ, F (k, m) := fun m => by
      rw [tubeFourierPsiInv_eq_neg, tubeFourierPsi_apply_mk, hg_dual, circleConvSeq_def]
      dsimp only [F]
      rw [← (Equiv.neg ℤ).tsum_eq
        (fun n : ℤ => circleFourierCoeff g (-m - n) * u (n, conjIdx_G i) r' c'),
        ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      change v (m, i) r c * (circleFourierCoeff g (-m - -k) * u (-k, conjIdx_G i) r' c') =
        circleFourierCoeff g (k - m) * v (m, i) r c * u (-k, conjIdx_G i) r' c'
      have hfc : circleFourierCoeff g (-m - -k) = circleFourierCoeff g (k - m) :=
        congrArg (circleFourierCoeff g) (by omega)
      exact (congrArg (fun z => v (m, i) r c * (z * u (-k, conjIdx_G i) r' c')) hfc).trans
        (by ring)
    have hs_lhs : Summable fun k : ℤ =>
        tubeFourierPsi a μ v (k, i) r c * u (-k, conjIdx_G i) r' c' :=
      hF_sum.prod.congr fun k => (hlhs_eq k).symm
    have hs_rhs : Summable fun m : ℤ =>
        v (m, i) r c *
          tubeFourierPsiInv a (tubeDualEig conjIdx_G hdim_G μ) u (-m, conjIdx_G i) r' c' :=
      hF_swap.prod.congr fun m => (hrhs_eq m).symm
    refine ⟨hs_lhs, hs_rhs, ?_⟩
    exact (tsum_congr hlhs_eq).trans
      (hF_sum.tsum_prod.symm.trans
        (((Equiv.prodComm ℤ ℤ).tsum_eq F).symm.trans
          (hF_swap.tsum_prod.trans (tsum_congr hrhs_eq).symm)))
  rw [Summable.tsum_finsetSum fun r _ => summable_sum fun c _ => (hrc r c).1,
    Summable.tsum_finsetSum fun r _ => summable_sum fun c _ => (hrc r c).2.1]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Summable.tsum_finsetSum fun c _ => (hrc r c).1,
    Summable.tsum_finsetSum fun c _ => (hrc r c).2.1]
  exact Finset.sum_congr rfl fun c _ => (hrc r c).2.2

/-- Distributional duality identity `\langle u, \Psi^{-1}_{a, \mu} v \rangle =
\langle \Psi_{a, \mu^*} u, v \rangle`. -/
theorem fourierDualityPair_tubeFourierPsiInv {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (conjIdx_G : ι ≃ ι) (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (hinv_G : ∀ i : ι, conjIdx_G (conjIdx_G i) = i)
    (hν_conj : ∀ i : ι, ν (conjIdx_G i) = ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i))
    {u v : FourierSeq (tubeProductModel models)}
    (hu : MemDistribution (tubeLaplacianEig ν) u)
    (hv : MemSmooth (tubeLaplacianEig ν) v) :
    fourierDualityPair (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G)
        u (tubeFourierPsiInv a μ v) =
      fourierDualityPair (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G)
        (tubeFourierPsi a (tubeDualEig conjIdx_G hdim_G μ) u) v := by
  rw [tubeFourierPsiInv_eq_neg, ← tubeFourierPsiInv_neg a (tubeDualEig conjIdx_G hdim_G μ)]
  exact fourierDualityPair_tubeFourierPsi hν conjIdx_G hdim_G hinv_G hν_conj
    (contDiff_neg_fn ha) (periodic_neg ha_per) μ hμ_bound hu hv

@[scoped simp]
theorem multiplierApply_neg_sym
    (σ : ∀ p : ℤ × ι,
      Matrix (Fin (tubeProductModel models p).dim) (Fin (tubeProductModel models p).dim) ℂ)
    (w : FourierSeq (tubeProductModel models)) :
    multiplierApply (-σ) w = -multiplierApply σ w := by
  ext p r c
  rw [multiplierApply_apply, Pi.neg_apply, Pi.neg_apply, Matrix.neg_apply,
    multiplierApply_apply, Matrix.neg_mul, Matrix.neg_apply]

/-- Distributional transpose duality `\langle u, Y v \rangle = \langle {}^t Y u, v \rangle` for
`u \in \mathcal{D}'(\mathbb{T}^1 \times G)` and `v \in C^\infty(\mathbb{T}^1 \times G)`. -/
theorem fourierDualityPair_tubeFourierY {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (conjIdx_G : ι ≃ ι) (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (hinv_G : ∀ i : ι, conjIdx_G (conjIdx_G i) = i)
    (hν_conj : ∀ i : ι, ν (conjIdx_G i) = ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i))
    {u v : FourierSeq (tubeProductModel models)}
    (hu : MemDistribution (tubeLaplacianEig ν) u)
    (hv : MemSmooth (tubeLaplacianEig ν) v) :
    fourierDualityPair (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G)
        u (tubeFourierY a μ v) =
      fourierDualityPair (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G)
        (tubeTransposeY conjIdx_G hdim_G a μ u) v := by
  have hinv_tube : ∀ p : ℤ × ι, tubeConjIdx conjIdx_G (tubeConjIdx conjIdx_G p) = p :=
    fun p => by simp [tubeConjIdx_def, hinv_G]
  have hμ_dual_bound := tubeDualEig_bound conjIdx_G hdim_G hν_conj μ hμ_bound
  have hv_inv := memSmooth_tubeFourierPsiInv hν ha ha_per μ hμ_bound hv
  have hY0v_inv : MemSmooth (tubeLaplacianEig ν)
      (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) (tubeFourierPsiInv a μ v)) :=
    (tubeMultiplierY0 hν (tubeCircleMean a) μ hμ_bound).memSmooth_apply
      (tubeLaplacianEig_nonneg hν) hv_inv
  have hu_inv := memDistribution_tubeFourierPsiInv hν ha ha_per
    (tubeDualEig conjIdx_G hdim_G μ) hμ_dual_bound hu
  have hsym_eq : transposeDualSymbol (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G)
      (tubeSymbolY0 (tubeCircleMean a) μ) =
      -tubeSymbolY0 (tubeCircleMean a) (tubeDualEig conjIdx_G hdim_G μ) :=
    funext (transposeDualSymbol_tubeSymbolY0 conjIdx_G hdim_G (tubeCircleMean a) μ)
  have hY0u_inv : MemDistribution (tubeLaplacianEig ν)
      (multiplierApply
        (transposeDualSymbol (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G)
          (tubeSymbolY0 (tubeCircleMean a) μ))
        (tubeFourierPsiInv a (tubeDualEig conjIdx_G hdim_G μ) u)) := by
    obtain ⟨t, ht⟩ := hu_inv
    rw [hsym_eq, multiplierApply_neg_sym]
    have ht' : MemSobolev (tubeLaplacianEig ν) (1 + (t - 1))
        (tubeFourierPsiInv a (tubeDualEig conjIdx_G hdim_G μ) u) := by
      convert ht using 2; ring
    have hm : MemSobolev (tubeLaplacianEig ν) (t - 1)
        (multiplierApply (tubeSymbolY0 (tubeCircleMean a) (tubeDualEig conjIdx_G hdim_G μ))
          (tubeFourierPsiInv a (tubeDualEig conjIdx_G hdim_G μ) u)) :=
      (tubeMultiplierY0 hν (tubeCircleMean a) (tubeDualEig conjIdx_G hdim_G μ)
        hμ_dual_bound).memSobolev_apply (tubeLaplacianEig_nonneg hν) ht'
    refine ⟨t - 1, hm.congr fun p => ?_⟩
    have hhs_neg : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ), hsNorm (-M) = hsNorm M :=
      fun M => le_antisymm
        (le_of_sq_le_sq (by simp [hsNorm_sq, Matrix.neg_apply]) (hsNorm_nonneg _))
        (le_of_sq_le_sq (by simp [hsNorm_sq, Matrix.neg_apply]) (hsNorm_nonneg _))
    exact congrArg (fun x => _ * x ^ 2)
      (hhs_neg (multiplierApply (tubeSymbolY0 (tubeCircleMean a) (tubeDualEig conjIdx_G hdim_G μ))
        (tubeFourierPsiInv a (tubeDualEig conjIdx_G hdim_G μ) u) p)).symm
  rw [tubeFourierY_eq_psi_Y0_psiInv hν ha ha_per μ hμ_bound hv.memDistribution,
    fourierDualityPair_tubeFourierPsi hν conjIdx_G hdim_G hinv_G hν_conj ha ha_per μ hμ_bound
      hu hY0v_inv,
    fourierDualityPair_apply_right (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G)
      hinv_tube (tubeSymbolY0 (tubeCircleMean a) μ),
    fourierDualityPair_tubeFourierPsiInv hν conjIdx_G hdim_G hinv_G hν_conj ha ha_per μ hμ_bound
      hY0u_inv hv]
  congr 1
  rw [hsym_eq, multiplierApply_neg_sym, tubeFourierPsi_neg_seq, tubeTransposeY,
    tubeFourierY_eq_psi_Y0_psiInv hν ha ha_per (tubeDualEig conjIdx_G hdim_G μ) hμ_dual_bound hu]

/-- Annihilator `(\ker {}^t Y)^0` of the distributional transpose kernel of
`Y = \partial_t + a(t) X` (Definition 4.1 on `\mathbb{T}^1 \times G`). -/
@[expose] def InKerTubeTransposeAnnihilator (ν : ι → ℝ) (conjIdx_G : ι ≃ ι)
    (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (f : FourierSeq (tubeProductModel models)) : Prop :=
  ∀ u : FourierSeq (tubeProductModel models),
    MemDistribution (tubeLaplacianEig ν) u →
    tubeTransposeY conjIdx_G hdim_G a μ u = 0 →
    fourierDualityPair (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G) u f = 0

/-- **Global solvability of variable-coefficient tube vector fields (`IsTubeGloballySolvable`)**:
`Y = \partial_t + a(t) X` is globally solvable on `\mathbb{T}^1 \times G` if for every
`f \in C^\infty(\mathbb{T}^1 \times G) \cap (\ker {}^t Y)^0` there exists
`u \in C^\infty(\mathbb{T}^1 \times G)` such that `Y u = f`. -/
@[expose] def IsTubeGloballySolvable (ν : ι → ℝ) (conjIdx_G : ι ≃ ι)
    (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ) : Prop :=
  ∀ f : FourierSeq (tubeProductModel models),
    MemSmooth (tubeLaplacianEig ν) f →
    InKerTubeTransposeAnnihilator ν conjIdx_G hdim_G a μ f →
    ∃ u : FourierSeq (tubeProductModel models),
      MemSmooth (tubeLaplacianEig ν) u ∧ tubeFourierY a μ u = f

/-- `\Psi^{-1}` maps `(\ker {}^t Y)^0` bijectively onto `(\ker {}^t Y_0)^0` on
`C^\infty(\mathbb{T}^1 \times G)`. -/
theorem inKerTubeTransposeAnnihilator_iff_psiInv {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (conjIdx_G : ι ≃ ι) (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (hinv_G : ∀ i : ι, conjIdx_G (conjIdx_G i) = i)
    (hν_conj : ∀ i : ι, ν (conjIdx_G i) = ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i))
    {f : FourierSeq (tubeProductModel models)} (hf : MemSmooth (tubeLaplacianEig ν) f) :
    InKerTubeTransposeAnnihilator ν conjIdx_G hdim_G a μ f ↔
      InKerTransposeAnnihilator (tubeLaplacianEig ν) (tubeConjIdx conjIdx_G)
        (tubeConjDim conjIdx_G hdim_G) (tubeSymbolY0 (tubeCircleMean a) μ)
        (tubeFourierPsiInv a μ f) := by
  have hμ_dual_bound := tubeDualEig_bound conjIdx_G hdim_G hν_conj μ hμ_bound
  have hf_inv := memSmooth_tubeFourierPsiInv hν ha ha_per μ hμ_bound hf
  have hsym_eq : transposeDualSymbol (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G)
      (tubeSymbolY0 (tubeCircleMean a) μ) =
      -tubeSymbolY0 (tubeCircleMean a) (tubeDualEig conjIdx_G hdim_G μ) :=
    funext (transposeDualSymbol_tubeSymbolY0 conjIdx_G hdim_G (tubeCircleMean a) μ)
  constructor
  · intro hann v hv hker0
    have hv_psi := memDistribution_tubeFourierPsi hν ha ha_per
      (tubeDualEig conjIdx_G hdim_G μ) hμ_dual_bound hv
    have hY0v0 : multiplierApply (tubeSymbolY0 (tubeCircleMean a) (tubeDualEig conjIdx_G hdim_G μ))
        v = 0 := by
      rw [hsym_eq, multiplierApply_neg_sym, neg_eq_zero] at hker0
      exact hker0
    have hker_psi : tubeTransposeY conjIdx_G hdim_G a μ
        (tubeFourierPsi a (tubeDualEig conjIdx_G hdim_G μ) v) = 0 := by
      rw [tubeTransposeY, tubeFourierY_psi hν ha ha_per (tubeDualEig conjIdx_G hdim_G μ) hv,
        hY0v0, tubeFourierPsi_zero, neg_zero]
    rw [fourierDualityPair_tubeFourierPsiInv hν conjIdx_G hdim_G hinv_G hν_conj
      ha ha_per μ hμ_bound hv hf]
    exact hann _ hv_psi hker_psi
  · intro hann u hu hker
    have hu_inv := memDistribution_tubeFourierPsiInv hν ha ha_per
      (tubeDualEig conjIdx_G hdim_G μ) hμ_dual_bound hu
    have hker0 : multiplierApply
        (transposeDualSymbol (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G)
          (tubeSymbolY0 (tubeCircleMean a) μ))
        (tubeFourierPsiInv a (tubeDualEig conjIdx_G hdim_G μ) u) = 0 := by
      have hYu0 : tubeFourierY a (tubeDualEig conjIdx_G hdim_G μ) u = 0 :=
        neg_eq_zero.mp hker
      have hY0u0 : multiplierApply (tubeSymbolY0 (tubeCircleMean a)
            (tubeDualEig conjIdx_G hdim_G μ))
          (tubeFourierPsiInv a (tubeDualEig conjIdx_G hdim_G μ) u) = 0 := by
        rw [← tubeFourierPsiInv_conj_Y hν ha ha_per (tubeDualEig conjIdx_G hdim_G μ)
          hμ_dual_bound hu_inv, tubeFourierPsi_psiInv hν ha ha_per
          (tubeDualEig conjIdx_G hdim_G μ) hu, hYu0, tubeFourierPsiInv_zero]
      rw [hsym_eq, multiplierApply_neg_sym, hY0u0, neg_zero]
    have hf_eq := tubeFourierPsi_psiInv hν ha ha_per μ hf.memDistribution
    calc fourierDualityPair (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G) u f
        = fourierDualityPair (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G)
            u (tubeFourierPsi a μ (tubeFourierPsiInv a μ f)) := by rw [hf_eq]
      _ = fourierDualityPair (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G)
            (tubeFourierPsiInv a (tubeDualEig conjIdx_G hdim_G μ) u)
            (tubeFourierPsiInv a μ f) :=
          fourierDualityPair_tubeFourierPsi hν conjIdx_G hdim_G hinv_G hν_conj
            ha ha_per μ hμ_bound hu hf_inv
      _ = 0 := hann _ hu_inv hker0

/-- **Remark 2 for variable-coefficient tube vector fields (`remark_tube_ran_ker`)**:
For every smooth `f \in C^\infty(\mathbb{T}^1 \times G)`,
`f \in (\ker {}^t Y)^0 \iff f \in (\ker Y|_{H^1(\mathbb{T}^1 \times G)})^\perp`. -/
theorem remark_tube_ran_ker {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (conjIdx_G : ι ≃ ι) (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (hinv_G : ∀ i : ι, conjIdx_G (conjIdx_G i) = i)
    (hν_conj : ∀ i : ι, ν (conjIdx_G i) = ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) {CX : ℝ} (hCX : 0 < CX)
    (hμ_sq : ∀ (i : ι) (r : Fin (models i).dim), (μ i r) ^ 2 ≤ CX * ν i)
    {f : FourierSeq (tubeProductModel models)} (hf : MemSmooth (tubeLaplacianEig ν) f) :
    InKerTubeTransposeAnnihilator ν conjIdx_G hdim_G a μ f ↔
      f ∈ orthKerTubeH1 ν a μ := by
  have hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i) := by
    refine ⟨Real.sqrt CX, Real.sqrt_pos.mpr hCX, fun i r => ?_⟩
    rw [laplacianWeight_def, ← Real.sqrt_mul hCX.le, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [hμ_sq i r])
  have hinv_tube : ∀ p : ℤ × ι, tubeConjIdx conjIdx_G (tubeConjIdx conjIdx_G p) = p :=
    fun p => by simp [tubeConjIdx_def, hinv_G]
  have hnorm_Y0 : ∀ p : ℤ × ι,
      Commute (tubeSymbolY0 (tubeCircleMean a) μ p) (tubeSymbolY0 (tubeCircleMean a) μ p)ᴴ := by
    intro p
    rw [Commute, SemiconjBy, tubeSymbolY0_def, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext r; ring
  have hf_inv := memSmooth_tubeFourierPsiInv hν ha ha_per μ hμ_bound hf
  rw [inKerTubeTransposeAnnihilator_iff_psiInv hν conjIdx_G hdim_G hinv_G hν_conj
      ha ha_per μ hμ_bound hf,
    remark_normal_ran_ker (tubeLaplacianEig_nonneg hν) (tubeConjIdx conjIdx_G)
      (tubeConjDim conjIdx_G hdim_G) hinv_tube (tubeSymbolY0 (tubeCircleMean a) μ) hnorm_Y0
      (tubeFourierPsiInv a μ f) hf_inv,
    ← sub_self (1 : ℝ),
    ← mem_orthKerTubeH1_iff_psiInv_mem_orthKerSobolev hν ha ha_per μ hCX hμ_sq hf.memDistribution]

/-- **Equivalence of global solvability between `Y = \partial_t + a(t) X` and
`Y_0 = \partial_t + a_0 X` (`isTubeGloballySolvable_iff_Y0`)**. -/
theorem isTubeGloballySolvable_iff_Y0 {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (conjIdx_G : ι ≃ ι) (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (hinv_G : ∀ i : ι, conjIdx_G (conjIdx_G i) = i)
    (hν_conj : ∀ i : ι, ν (conjIdx_G i) = ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i)) :
    IsTubeGloballySolvable ν conjIdx_G hdim_G a μ ↔
      IsGloballySolvable (tubeLaplacianEig ν) (tubeConjIdx conjIdx_G)
        (tubeConjDim conjIdx_G hdim_G) (tubeSymbolY0 (tubeCircleMean a) μ) := by
  constructor
  · intro hgsY g hg hann0
    let f := tubeFourierPsi a μ g
    have hf : MemSmooth (tubeLaplacianEig ν) f :=
      memSmooth_tubeFourierPsi hν ha ha_per μ hμ_bound hg
    have hfinv : tubeFourierPsiInv a μ f = g :=
      tubeFourierPsiInv_psi hν ha ha_per μ hg.memDistribution
    have hannf : InKerTubeTransposeAnnihilator ν conjIdx_G hdim_G a μ f :=
      (inKerTubeTransposeAnnihilator_iff_psiInv hν conjIdx_G hdim_G hinv_G hν_conj
        ha ha_per μ hμ_bound hf).mpr (hfinv.symm ▸ hann0)
    obtain ⟨u, hu, hYu⟩ := hgsY f hf hannf
    refine ⟨tubeFourierPsiInv a μ u,
      memSmooth_tubeFourierPsiInv hν ha ha_per μ hμ_bound hu, ?_⟩
    rw [← tubeFourierPsiInv_conj_Y hν ha ha_per μ hμ_bound
      (memDistribution_tubeFourierPsiInv hν ha ha_per μ hμ_bound hu.memDistribution),
      tubeFourierPsi_psiInv hν ha ha_per μ hu.memDistribution, hYu, hfinv]
  · intro hgsY0 f hf hannf
    let g := tubeFourierPsiInv a μ f
    have hg : MemSmooth (tubeLaplacianEig ν) g :=
      memSmooth_tubeFourierPsiInv hν ha ha_per μ hμ_bound hf
    have hann0 : InKerTransposeAnnihilator (tubeLaplacianEig ν) (tubeConjIdx conjIdx_G)
        (tubeConjDim conjIdx_G hdim_G) (tubeSymbolY0 (tubeCircleMean a) μ) g :=
      (inKerTubeTransposeAnnihilator_iff_psiInv hν conjIdx_G hdim_G hinv_G hν_conj
        ha ha_per μ hμ_bound hf).mp hannf
    obtain ⟨v, hv, hY0v⟩ := hgsY0 g hg hann0
    refine ⟨tubeFourierPsi a μ v, memSmooth_tubeFourierPsi hν ha ha_per μ hμ_bound hv, ?_⟩
    rw [tubeFourierY_psi hν ha ha_per μ hv.memDistribution, hY0v]
    exact tubeFourierPsi_psiInv hν ha ha_per μ hf.memDistribution

end TubeGlobalSolvability

end Papers.arxiv_2510_05409
