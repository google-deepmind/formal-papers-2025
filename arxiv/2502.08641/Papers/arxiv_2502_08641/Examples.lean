module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Constructing optimal Wannier
   functions via potential theory: isolated single band for matrix models", arXiv:2502.08641
   (v3), https://arxiv.org/abs/2502.08641v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08641.GaugeChern
public import Papers.arxiv_2502_08641.OptimalWannier

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Tight-Binding Example 1: 3x3 Time-Reversal Symmetric Square-Lattice Model (Section 8.1)

This file formalizes Example 1 in Section 8 (`sec:eg1`, `main.tex:2475-2488`) of Hanwen Zhang,
*"Constructing optimal Wannier functions via potential theory: isolated single band for matrix
models"* (`arXiv:2502.08641v3`), while Examples 2 and 3 (the trivial and topological Haldane
models) are formalized in `ExamplesHaldane.lean`, `ExamplesHaldaneTopo.lean`, and
`ExamplesHaldaneChern.lean`:

* `example1Lattice`: the `π/4`-rotated square lattice (`a = 1`, `det = 1`, `cellArea = 1`).
* `example1H`, `example1E`, `example1_isSimple`, `example1Model`: the `3 × 3` matrix Hamiltonian
  with `t_dd = 0.1`, `t_pd = 2`, `t_pp = -0.25`, `ε_d = 1`, `ε_p = -2`, and its isolated top band.
* `example1_hasTRS`, `example1_chern_eq_zero`: time-reversal symmetry and vanishing Chern number.
* `example1_optimalWannier`: explicit global real-analytic $\Lambda^*$-periodic Bloch frame and
  optimal Wannier gauge for Example 1.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

/-! ### Shared Analyticity, Smoothness, and Berry-Connection Helpers -/

private lemma analyticOnNhd_matrix_entries {n : Type*} [Fintype n]
    {f : EuclideanSpace ℝ (Fin 2) → Matrix n n ℂ} {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hf : ∀ i j : n, AnalyticOnNhd ℝ (fun k ↦ f k i j) s) :
    AnalyticOnNhd ℝ f s := by
  classical
  have heq : f = fun k ↦ ∑ i : n, ∑ j : n, (f k i j) • Matrix.single i j (1 : ℂ) := by
    ext k a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [heq]
  intro k hk
  refine Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
  exact (hf i j k hk).smul analyticAt_const

private lemma analyticOnNhd_inner_const (v : EuclideanSpace ℝ (Fin 2)) :
    AnalyticOnNhd ℝ (fun k : EuclideanSpace ℝ (Fin 2) ↦ ⟪k, v⟫) Set.univ := fun k _ ↦
  ((innerSL ℝ v).analyticAt k).congr (Eventually.of_forall fun y ↦ real_inner_comm y v)

private lemma analyticOnNhd_realCos_inner (v : EuclideanSpace ℝ (Fin 2)) :
    AnalyticOnNhd ℝ (fun k : EuclideanSpace ℝ (Fin 2) ↦ Real.cos ⟪k, v⟫) Set.univ :=
  fun k hk ↦ (Real.analyticAt_cos).comp (analyticOnNhd_inner_const v k hk)

private lemma analyticOnNhd_realSin_inner (v : EuclideanSpace ℝ (Fin 2)) :
    AnalyticOnNhd ℝ (fun k : EuclideanSpace ℝ (Fin 2) ↦ Real.sin ⟪k, v⟫) Set.univ :=
  fun k hk ↦ (Real.analyticAt_sin).comp (analyticOnNhd_inner_const v k hk)

private lemma analyticOnNhd_cexp_I_mul {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hf : AnalyticOnNhd ℝ f s) (c : ℂ) :
    AnalyticOnNhd ℝ (fun k ↦ Complex.exp (c * (f k : ℂ))) s := fun k hk ↦
  ((AnalyticAt.cexp (analyticAt_id (𝕜 := ℂ))).restrictScalars (𝕜 := ℝ)).comp
    (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt (f k)).comp (hf k hk)))

private lemma analyticOnNhd_inv_sqrt {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hf : AnalyticOnNhd ℝ f s) (hpos : ∀ k ∈ s, 0 < f k) :
    AnalyticOnNhd ℝ (fun k ↦ (Real.sqrt (f k))⁻¹) s := by
  intro k hk
  have hcpow : AnalyticAt ℂ (fun z : ℂ ↦ z ^ ((-1 / 2 : ℝ) : ℂ)) (f k : ℂ) :=
    (analyticAt_id (𝕜 := ℂ)).cpow analyticAt_const (Complex.ofReal_mem_slitPlane.mpr (hpos k hk))
  have hcpow_r : AnalyticAt ℝ (fun r : ℝ ↦ (r : ℂ) ^ ((-1 / 2 : ℝ) : ℂ)) (f k) :=
    (hcpow.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt (f k))
  have hr : AnalyticAt ℝ (fun y ↦ ((f y : ℂ) ^ ((-1 / 2 : ℝ) : ℂ)).re) k :=
    (Complex.reCLM.analyticAt _).comp (hcpow_r.comp (hf k hk))
  have hfg : ∀ y : EuclideanSpace ℝ (Fin 2), 0 < f y →
      ((f y : ℂ) ^ ((-1 / 2 : ℝ) : ℂ)).re = (Real.sqrt (f y))⁻¹ := fun y hy ↦ by
    have hpow : (Real.sqrt (f y))⁻¹ = f y ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy.le]; norm_num
    rw [hpow, ← Complex.ofReal_cpow hy.le (-1 / 2 : ℝ), Complex.ofReal_re]
  refine hr.congr ?_
  have hpos_nhd : ∀ᶠ y in 𝓝 k, 0 < f y :=
    ((hf k hk).continuousAt.eventually (isOpen_Ioi.mem_nhds (hpos k hk)))
  filter_upwards [hpos_nhd] with y hy
  exact hfg y hy

private lemma contDiffOn_berryConnection12 {L : Lattice2D} {n : Type*} [Fintype n]
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 1 (berryConnection1 L u) U ∧ ContDiffOn ℝ 1 (berryConnection2 L u) U := by
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by norm_num)
  have hu0 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hdir : ∀ v : EuclideanSpace ℝ (Fin 2),
      ContDiffOn ℝ 1 (fun k ↦ (Complex.I * (star (u k) ⬝ᵥ fderiv ℝ u k v)).re) U := fun v ↦ by
    have hfdv : ContDiffOn ℝ 1 (fun k ↦ fderiv ℝ u k v) U := hu1.clm_apply contDiffOn_const
    have hdot : ContDiffOn ℝ 1 (fun k ↦ star (u k) ⬝ᵥ fderiv ℝ u k v) U := by
      have heq : (fun k ↦ star (u k) ⬝ᵥ fderiv ℝ u k v) =
          fun k ↦ ∑ i : n, Complex.conjCLE (u k i) * fderiv ℝ u k v i := by
        ext k; simp [dotProduct]
      rw [heq]
      refine ContDiffOn.sum fun i _ ↦ ?_
      have hui : ContDiffOn ℝ 1 (fun k ↦ u k i) U :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).contDiff.comp_contDiffOn hu0)
      have hvi : ContDiffOn ℝ 1 (fun k ↦ fderiv ℝ u k v i) U :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).contDiff.comp_contDiffOn hfdv)
      exact (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hui).mul hvi
    exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hdot)
  constructor
  · rw [funext (berryConnection1_def L u)]
    simpa [kappaDeriv1_def] using hdir L.b₁
  · rw [funext (berryConnection2_def L u)]
    simpa [kappaDeriv2_def] using hdir L.b₂

private lemma firstChernNumber12_eq_zero_of_frame {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hu : IsPeriodicAnalyticBlochFrame M u) :
    firstChernNumber12 M = 0 := by
  obtain ⟨hu_an, hu_per, hu_frame⟩ := (isPeriodicAnalyticBlochFrame_iff M u).mp hu
  have hu_cd : ContDiffOn ℝ 2 u Set.univ := hu_an.contDiffOn (n := 2) uniqueDiffOn_univ
  obtain ⟨hA₁, hA₂⟩ := contDiffOn_berryConnection12 isOpen_univ hu_cd
  have hcomp : ∀ k ∈ L.recCell, kappaDeriv1 L (berryConnection2 L u) k -
      kappaDeriv2 L (berryConnection1 L u) k = berryCurvature12 M k := fun k _ ↦
    berryCurvature12_eq_curl_kappa M isOpen_univ hu_cd hu_frame (Set.mem_univ k)
  have hper₁ : ∀ κ₁ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      berryConnection1 L u (L.kEquiv ![κ₁, 1 / 2]) =
        berryConnection1 L u (L.kEquiv ![κ₁, -1 / 2]) := fun κ₁ _ ↦ by
    have hshift : L.kEquiv ![κ₁, 1 / 2] = L.kEquiv ![κ₁, -1 / 2] + L.b₂ := by
      rw [L.kEquiv_apply, L.kEquiv_apply]
      ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring
    have hu_fd : L.IsReciprocalPeriodic (fun k ↦ fderiv ℝ u k L.b₁) := hu_per.fderiv_apply L.b₁
    rw [hshift, berryConnection1_def, berryConnection1_def, kappaDeriv1_def, kappaDeriv1_def,
      hu_per.add_b₂, hu_fd.add_b₂]
  have hper₂ : ∀ κ₂ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      berryConnection2 L u (L.kEquiv ![1 / 2, κ₂]) =
        berryConnection2 L u (L.kEquiv ![-1 / 2, κ₂]) := fun κ₂ _ ↦ by
    have hshift : L.kEquiv ![1 / 2, κ₂] = L.kEquiv ![-1 / 2, κ₂] + L.b₁ := by
      rw [L.kEquiv_apply, L.kEquiv_apply]
      ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring
    have hu_fd : L.IsReciprocalPeriodic (fun k ↦ fderiv ℝ u k L.b₂) := hu_per.fderiv_apply L.b₂
    rw [hshift, berryConnection2_def, berryConnection2_def, kappaDeriv2_def, kappaDeriv2_def,
      hu_per.add_b₁, hu_fd.add_b₁]
  exact (firstChernNumber12_eq_zero_of_periodic_conn M isOpen_univ (Set.subset_univ _) hA₁ hA₂
    hcomp hper₁ hper₂).1

/-! ### 1. Example 1: 3x3 Time-Reversal Symmetric Square-Lattice Model (`sec:eg1`) -/

/-- Square lattice rotated by `π/4` from Example 1 (`sec:eg1`, `main.tex:2477`) with `a = 1`:
`a₁ = (1/√2)(1, -1)` and `a₂ = (1/√2)(1, 1)`. -/
def example1Lattice : Lattice2D where
  a₁ := (1 / Real.sqrt 2) • WithLp.toLp 2 ![1, -1]
  a₂ := (1 / Real.sqrt 2) • WithLp.toLp 2 ![1, 1]
  linIndep := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
    have hpos : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    have hc0 : c 0 + c 1 = 0 := mul_left_cancel₀ hpos (by linarith)
    have hc1 : -c 0 + c 1 = 0 := mul_left_cancel₀ hpos (by linarith)
    fin_cases i
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith

theorem example1Lattice_det : example1Lattice.det = 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : Real.sqrt 2 ≠ 0 := by positivity
  rw [Lattice2D.det_def, example1Lattice]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp; linarith

theorem example1Lattice_cellArea : example1Lattice.cellArea = 1 := by
  rw [Lattice2D.cellArea_def, example1Lattice_det, abs_one]

theorem example1Lattice_b₁ :
    example1Lattice.b₁ = (Real.sqrt 2 * Real.pi) • WithLp.toLp 2 ![1, -1] := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i
  · change example1Lattice.b₁ 0 =
        ((Real.sqrt 2 * Real.pi) • (WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2))) 0
    rw [PiLp.smul_apply, smul_eq_mul, Lattice2D.b₁_apply_zero, example1Lattice_det]
    simp only [example1Lattice, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp; linarith
  · change example1Lattice.b₁ 1 =
        ((Real.sqrt 2 * Real.pi) • (WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2))) 1
    rw [PiLp.smul_apply, smul_eq_mul, Lattice2D.b₁_apply_one, example1Lattice_det]
    simp only [example1Lattice, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp; linarith

theorem example1Lattice_b₂ :
    example1Lattice.b₂ = (Real.sqrt 2 * Real.pi) • WithLp.toLp 2 ![1, 1] := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i
  · change example1Lattice.b₂ 0 =
        ((Real.sqrt 2 * Real.pi) • (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))) 0
    rw [PiLp.smul_apply, smul_eq_mul, Lattice2D.b₂_apply_zero, example1Lattice_det]
    simp only [example1Lattice, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp; linarith
  · change example1Lattice.b₂ 1 =
        ((Real.sqrt 2 * Real.pi) • (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))) 1
    rw [PiLp.smul_apply, smul_eq_mul, Lattice2D.b₂_apply_one, example1Lattice_det]
    simp only [example1Lattice, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp; linarith

private lemma example1_inner_a₁ (k : EuclideanSpace ℝ (Fin 2)) :
    ⟪k, example1Lattice.a₁⟫ = (k 0 - k 1) / Real.sqrt 2 := by
  rw [example1Lattice, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma example1_inner_a₂ (k : EuclideanSpace ℝ (Fin 2)) :
    ⟪k, example1Lattice.a₂⟫ = (k 0 + k 1) / Real.sqrt 2 := by
  rw [example1Lattice, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma example1_inner_recVec (k : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ) :
    ⟪k + example1Lattice.recVec m, example1Lattice.a₁⟫ =
        ⟪k, example1Lattice.a₁⟫ + (m 0 : ℝ) * (2 * Real.pi) ∧
      ⟪k + example1Lattice.recVec m, example1Lattice.a₂⟫ =
        ⟪k, example1Lattice.a₂⟫ + (m 1 : ℝ) * (2 * Real.pi) := by
  have h1 : ⟪example1Lattice.recVec m, example1Lattice.a₁⟫ = (m 0 : ℝ) * (2 * Real.pi) := by
    rw [Lattice2D.recVec_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      example1Lattice.inner_b₁_a₁, example1Lattice.inner_b₂_a₁]
    ring
  have h2 : ⟪example1Lattice.recVec m, example1Lattice.a₂⟫ = (m 1 : ℝ) * (2 * Real.pi) := by
    rw [Lattice2D.recVec_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      example1Lattice.inner_b₁_a₂, example1Lattice.inner_b₂_a₂]
    ring
  exact ⟨by rw [inner_add_left, h1], by rw [inner_add_left, h2]⟩

private def ex1Alpha (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 + 2 * (-0.25 : ℝ) *
    (Real.cos ((k 0 - k 1) / Real.sqrt 2) + Real.cos ((k 0 + k 1) / Real.sqrt 2))

private def ex1Beta (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + 2 * (0.1 : ℝ) *
    (Real.cos ((k 0 - k 1) / Real.sqrt 2) + Real.cos ((k 0 + k 1) / Real.sqrt 2))

private def ex1Z1 (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -(2 : ℂ) * Complex.exp (Complex.I * ((k 0 / Real.sqrt 2 : ℝ) : ℂ)) *
    ((2 : ℂ) * Complex.I * Complex.sin ((k 0 / Real.sqrt 2 : ℝ) : ℂ))

private def ex1Z2 (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (2 : ℂ) * Complex.exp (Complex.I * ((k 0 / Real.sqrt 2 : ℝ) : ℂ)) *
    ((2 : ℂ) * Complex.I * Complex.sin ((k 1 / Real.sqrt 2 : ℝ) : ℂ))

private lemma two_I_mul_sin_eq (z : ℂ) :
    (2 : ℂ) * Complex.I * Complex.sin z =
      Complex.exp (z * Complex.I) - Complex.exp (-(z * Complex.I)) := by
  rw [Complex.sin, show -z * Complex.I = -(z * Complex.I) by ring,
    show (2 : ℂ) * Complex.I * ((Complex.exp (-(z * Complex.I)) -
      Complex.exp (z * Complex.I)) * Complex.I / 2) =
      Complex.I ^ 2 * (Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)) by ring,
    Complex.I_sq]
  ring

private lemma ex1Z1_eq (k : EuclideanSpace ℝ (Fin 2)) :
    ex1Z1 k = 2 * (1 - Complex.exp (Complex.I * ((⟪k, example1Lattice.a₁⟫ +
      ⟪k, example1Lattice.a₂⟫ : ℝ) : ℂ))) := by
  have hsum : ⟪k, example1Lattice.a₁⟫ + ⟪k, example1Lattice.a₂⟫ = 2 * (k 0 / Real.sqrt 2) := by
    rw [example1_inner_a₁, example1_inner_a₂]; ring
  rw [hsum, ex1Z1]
  let x : ℂ := ((k 0 / Real.sqrt 2 : ℝ) : ℂ)
  change -(2 : ℂ) * Complex.exp (Complex.I * x) * ((2 : ℂ) * Complex.I * Complex.sin x) = _
  rw [two_I_mul_sin_eq]
  have h1 : Complex.exp (Complex.I * x) * Complex.exp (x * Complex.I) =
      Complex.exp (Complex.I * ((2 * (k 0 / Real.sqrt 2) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; dsimp [x]; push_cast; ring
  have h2 : Complex.exp (Complex.I * x) * Complex.exp (-(x * Complex.I)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * x + -(x * Complex.I) = 0 by ring, Complex.exp_zero]
  linear_combination (-2 : ℂ) * h1 + 2 * h2

private lemma ex1Z2_eq (k : EuclideanSpace ℝ (Fin 2)) :
    ex1Z2 k = 2 * (Complex.exp (Complex.I * (⟪k, example1Lattice.a₂⟫ : ℂ)) -
      Complex.exp (Complex.I * (⟪k, example1Lattice.a₁⟫ : ℂ))) := by
  rw [ex1Z2, example1_inner_a₁, example1_inner_a₂]
  let x : ℂ := ((k 0 / Real.sqrt 2 : ℝ) : ℂ)
  let y : ℂ := ((k 1 / Real.sqrt 2 : ℝ) : ℂ)
  change (2 : ℂ) * Complex.exp (Complex.I * x) * ((2 : ℂ) * Complex.I * Complex.sin y) = _
  rw [two_I_mul_sin_eq]
  have h1 : Complex.exp (Complex.I * x) * Complex.exp (y * Complex.I) =
      Complex.exp (Complex.I * (((k 0 + k 1) / Real.sqrt 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; dsimp [x, y]; push_cast; ring
  have h2 : Complex.exp (Complex.I * x) * Complex.exp (-(y * Complex.I)) =
      Complex.exp (Complex.I * (((k 0 - k 1) / Real.sqrt 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; dsimp [x, y]; push_cast; ring
  linear_combination 2 * h1 - 2 * h2

/-- `3 × 3` tight-binding Bloch Hamiltonian `H(k)` from Example 1 (`sec:eg1`,
`main.tex:2480-2487`) with `a = 1`, `t_dd = 0.1`, `t_pd = 2`, `t_pp = -0.25`, `ε_d = 1`,
`ε_p = -2`. -/
def example1H (k : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(ex1Alpha k : ℂ), 0, ex1Z1 k;
     0, (ex1Alpha k : ℂ), ex1Z2 k;
     star (ex1Z1 k), star (ex1Z2 k), (ex1Beta k : ℂ)]

theorem example1H_def (k : EuclideanSpace ℝ (Fin 2)) :
    let α : ℝ := -2 + 2 * (-0.25 : ℝ) *
      (Real.cos ((k 0 - k 1) / Real.sqrt 2) + Real.cos ((k 0 + k 1) / Real.sqrt 2))
    let β : ℝ := 1 + 2 * (0.1 : ℝ) *
      (Real.cos ((k 0 - k 1) / Real.sqrt 2) + Real.cos ((k 0 + k 1) / Real.sqrt 2))
    let z₁ : ℂ := -(2 : ℂ) * Complex.exp (Complex.I * ((k 0 / Real.sqrt 2 : ℝ) : ℂ)) *
      ((2 : ℂ) * Complex.I * Complex.sin ((k 0 / Real.sqrt 2 : ℝ) : ℂ))
    let z₂ : ℂ := (2 : ℂ) * Complex.exp (Complex.I * ((k 0 / Real.sqrt 2 : ℝ) : ℂ)) *
      ((2 : ℂ) * Complex.I * Complex.sin ((k 1 / Real.sqrt 2 : ℝ) : ℂ))
    example1H k = !![(α : ℂ), 0, z₁; 0, (α : ℂ), z₂; star z₁, star z₂, (β : ℂ)] := by
  rw [example1H]; rfl

/-- Explicit isolated top energy eigenvalue `E(k)` of `example1H k` (`sec:eg1`). -/
def example1E (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (ex1Alpha k + ex1Beta k) / 2 +
    Real.sqrt (((ex1Alpha k - ex1Beta k) / 2) ^ 2 + (‖ex1Z1 k‖ ^ 2 + ‖ex1Z2 k‖ ^ 2))

theorem example1E_def (k : EuclideanSpace ℝ (Fin 2)) :
    let α : ℝ := -2 + 2 * (-0.25 : ℝ) *
      (Real.cos ((k 0 - k 1) / Real.sqrt 2) + Real.cos ((k 0 + k 1) / Real.sqrt 2))
    let β : ℝ := 1 + 2 * (0.1 : ℝ) *
      (Real.cos ((k 0 - k 1) / Real.sqrt 2) + Real.cos ((k 0 + k 1) / Real.sqrt 2))
    let z₁ : ℂ := -(2 : ℂ) * Complex.exp (Complex.I * ((k 0 / Real.sqrt 2 : ℝ) : ℂ)) *
      ((2 : ℂ) * Complex.I * Complex.sin ((k 0 / Real.sqrt 2 : ℝ) : ℂ))
    let z₂ : ℂ := (2 : ℂ) * Complex.exp (Complex.I * ((k 0 / Real.sqrt 2 : ℝ) : ℂ)) *
      ((2 : ℂ) * Complex.I * Complex.sin ((k 1 / Real.sqrt 2 : ℝ) : ℂ))
    example1E k = (α + β) / 2 + Real.sqrt (((α - β) / 2) ^ 2 + (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2)) := by
  rw [example1E]; rfl

private lemma example1E_eq (k : EuclideanSpace ℝ (Fin 2)) :
    example1E k = (ex1Alpha k + ex1Beta k) / 2 +
      Real.sqrt (((ex1Alpha k - ex1Beta k) / 2) ^ 2 + (‖ex1Z1 k‖ ^ 2 + ‖ex1Z2 k‖ ^ 2)) := by
  rw [example1E]

private lemma ex1Beta_sub_ex1Alpha_ge (k : EuclideanSpace ℝ (Fin 2)) :
    (8 / 5 : ℝ) ≤ ex1Beta k - ex1Alpha k := by
  have hc1 : -1 ≤ Real.cos ((k 0 - k 1) / Real.sqrt 2) := Real.neg_one_le_cos _
  have hc2 : -1 ≤ Real.cos ((k 0 + k 1) / Real.sqrt 2) := Real.neg_one_le_cos _
  have hc1' : Real.cos ((k 0 - k 1) / Real.sqrt 2) ≤ 1 := Real.cos_le_one _
  have hc2' : Real.cos ((k 0 + k 1) / Real.sqrt 2) ≤ 1 := Real.cos_le_one _
  simp only [ex1Beta, ex1Alpha]
  linarith

private lemma example1E_sub_ex1Alpha_pos (k : EuclideanSpace ℝ (Fin 2)) :
    (8 / 5 : ℝ) ≤ example1E k - ex1Alpha k := by
  have hba := ex1Beta_sub_ex1Alpha_ge k
  have hsq : ((ex1Beta k - ex1Alpha k) / 2) ^ 2 ≤
      ((ex1Alpha k - ex1Beta k) / 2) ^ 2 + (‖ex1Z1 k‖ ^ 2 + ‖ex1Z2 k‖ ^ 2) := by
    have hnn : 0 ≤ ‖ex1Z1 k‖ ^ 2 + ‖ex1Z2 k‖ ^ 2 := by positivity
    nlinarith [show ((ex1Beta k - ex1Alpha k) / 2) ^ 2 = ((ex1Alpha k - ex1Beta k) / 2) ^ 2 by
      ring]
  have hsqrt : (ex1Beta k - ex1Alpha k) / 2 ≤
      Real.sqrt (((ex1Alpha k - ex1Beta k) / 2) ^ 2 + (‖ex1Z1 k‖ ^ 2 + ‖ex1Z2 k‖ ^ 2)) :=
    (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  rw [example1E_eq]
  linarith

private lemma ex1_norm_sq_eq (k : EuclideanSpace ℝ (Fin 2)) :
    (ex1Z1 k * star (ex1Z1 k) + ex1Z2 k * star (ex1Z2 k) : ℂ) =
      (((example1E k - ex1Alpha k) * (example1E k - ex1Beta k) : ℝ) : ℂ) := by
  have hdisc_nn : 0 ≤ ((ex1Alpha k - ex1Beta k) / 2) ^ 2 + (‖ex1Z1 k‖ ^ 2 + ‖ex1Z2 k‖ ^ 2) := by
    positivity
  have hsq := Real.sq_sqrt hdisc_nn
  have hz : (ex1Z1 k * star (ex1Z1 k) + ex1Z2 k * star (ex1Z2 k) : ℂ) =
      ((‖ex1Z1 k‖ ^ 2 + ‖ex1Z2 k‖ ^ 2 : ℝ) : ℂ) := by
    have hz1 : ex1Z1 k * star (ex1Z1 k) = ((‖ex1Z1 k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hz2 : ex1Z2 k * star (ex1Z2 k) = ((‖ex1Z2 k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hz1, hz2, Complex.ofReal_add]
  rw [hz]
  congr 1
  rw [example1E_eq]
  linarith

private lemma example1_H_analytic : AnalyticOnNhd ℝ example1H Set.univ := by
  have ha : AnalyticOnNhd ℝ (fun k ↦ (ex1Alpha k : ℂ)) Set.univ := by
    have hcos : AnalyticOnNhd ℝ ex1Alpha Set.univ := by
      have heq : ex1Alpha = fun k ↦ -2 + 2 * (-0.25 : ℝ) *
          (Real.cos ⟪k, example1Lattice.a₁⟫ + Real.cos ⟪k, example1Lattice.a₂⟫) := by
        ext k; simp [ex1Alpha, example1_inner_a₁, example1_inner_a₂]
      rw [heq]
      exact analyticOnNhd_const.add (analyticOnNhd_const.mul
        ((analyticOnNhd_realCos_inner _).add (analyticOnNhd_realCos_inner _)))
    exact fun k hk ↦ (Complex.ofRealCLM.analyticAt _).comp (hcos k hk)
  have hb : AnalyticOnNhd ℝ (fun k ↦ (ex1Beta k : ℂ)) Set.univ := by
    have hcos : AnalyticOnNhd ℝ ex1Beta Set.univ := by
      have heq : ex1Beta = fun k ↦ 1 + 2 * (0.1 : ℝ) *
          (Real.cos ⟪k, example1Lattice.a₁⟫ + Real.cos ⟪k, example1Lattice.a₂⟫) := by
        ext k; simp [ex1Beta, example1_inner_a₁, example1_inner_a₂]
      rw [heq]
      exact analyticOnNhd_const.add (analyticOnNhd_const.mul
        ((analyticOnNhd_realCos_inner _).add (analyticOnNhd_realCos_inner _)))
    exact fun k hk ↦ (Complex.ofRealCLM.analyticAt _).comp (hcos k hk)
  have hz1 : AnalyticOnNhd ℝ ex1Z1 Set.univ := by
    have heq : ex1Z1 = fun k ↦ 2 * (1 - Complex.exp (Complex.I *
        ((⟪k, example1Lattice.a₁⟫ + ⟪k, example1Lattice.a₂⟫ : ℝ) : ℂ))) := funext ex1Z1_eq
    rw [heq]
    have hsum : AnalyticOnNhd ℝ (fun k ↦ ⟪k, example1Lattice.a₁⟫ + ⟪k, example1Lattice.a₂⟫)
        Set.univ :=
      (analyticOnNhd_inner_const _).add (analyticOnNhd_inner_const _)
    exact analyticOnNhd_const.mul
      (analyticOnNhd_const.sub (analyticOnNhd_cexp_I_mul hsum Complex.I))
  have hz2 : AnalyticOnNhd ℝ ex1Z2 Set.univ := by
    have heq : ex1Z2 = fun k ↦ 2 * (Complex.exp (Complex.I * (⟪k, example1Lattice.a₂⟫ : ℂ)) -
        Complex.exp (Complex.I * (⟪k, example1Lattice.a₁⟫ : ℂ))) := funext ex1Z2_eq
    rw [heq]
    exact analyticOnNhd_const.mul
      ((analyticOnNhd_cexp_I_mul (analyticOnNhd_inner_const _) Complex.I).sub
        (analyticOnNhd_cexp_I_mul (analyticOnNhd_inner_const _) Complex.I))
  refine analyticOnNhd_matrix_entries fun i j ↦ ?_
  have hstar : ∀ {g : EuclideanSpace ℝ (Fin 2) → ℂ}, AnalyticOnNhd ℝ g Set.univ →
      AnalyticOnNhd ℝ (fun k ↦ star (g k)) Set.univ := fun hg k hk ↦
    (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hg k hk)
  fin_cases i <;> fin_cases j <;> simp only [example1H, Matrix.of_apply]
  · exact ha
  · exact analyticOnNhd_const
  · exact hz1
  · exact analyticOnNhd_const
  · exact ha
  · exact hz2
  · exact hstar hz1
  · exact hstar hz2
  · exact hb

private lemma example1_H_periodic : example1Lattice.IsReciprocalPeriodic example1H := by
  intro k m
  have ha : ex1Alpha (k + example1Lattice.recVec m) = ex1Alpha k := by
    have h := example1_inner_recVec k m
    simp only [ex1Alpha, ← example1_inner_a₁, ← example1_inner_a₂, h.1, h.2,
      Real.cos_add_int_mul_two_pi _ (m 0), Real.cos_add_int_mul_two_pi _ (m 1)]
  have hb : ex1Beta (k + example1Lattice.recVec m) = ex1Beta k := by
    have h := example1_inner_recVec k m
    simp only [ex1Beta, ← example1_inner_a₁, ← example1_inner_a₂, h.1, h.2,
      Real.cos_add_int_mul_two_pi _ (m 0), Real.cos_add_int_mul_two_pi _ (m 1)]
  have hz1 : ex1Z1 (k + example1Lattice.recVec m) = ex1Z1 k := by
    have h := example1_inner_recVec k m
    rw [ex1Z1_eq, ex1Z1_eq, h.1, h.2]
    congr 2
    have harg : Complex.I * ((⟪k, example1Lattice.a₁⟫ + (m 0 : ℝ) * (2 * Real.pi) +
          (⟪k, example1Lattice.a₂⟫ + (m 1 : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) =
        Complex.I * ((⟪k, example1Lattice.a₁⟫ + ⟪k, example1Lattice.a₂⟫ : ℝ) : ℂ) +
          ((m 0 + m 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hz2 : ex1Z2 (k + example1Lattice.recVec m) = ex1Z2 k := by
    have h := example1_inner_recVec k m
    rw [ex1Z2_eq, ex1Z2_eq, h.1, h.2]
    have he1 : Complex.exp (Complex.I * ((⟪k, example1Lattice.a₁⟫ +
          (m 0 : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (⟪k, example1Lattice.a₁⟫ : ℂ)) := by
      have harg : Complex.I * ((⟪k, example1Lattice.a₁⟫ + (m 0 : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
          Complex.I * (⟪k, example1Lattice.a₁⟫ : ℂ) +
            (m 0 : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have he2 : Complex.exp (Complex.I * ((⟪k, example1Lattice.a₂⟫ +
          (m 1 : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (⟪k, example1Lattice.a₂⟫ : ℂ)) := by
      have harg : Complex.I * ((⟪k, example1Lattice.a₂⟫ + (m 1 : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
          Complex.I * (⟪k, example1Lattice.a₂⟫ : ℂ) +
            (m 1 : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he1, he2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example1H, ha, hb, hz1, hz2]

private lemma example1_H_hermitian (k : EuclideanSpace ℝ (Fin 2)) :
    (example1H k).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example1H, Matrix.conjTranspose_apply]

private lemma ex1_mulVec_apply (k : EuclideanSpace ℝ (Fin 2)) (w : Fin 3 → ℂ) :
    example1H k *ᵥ w =
      ![(ex1Alpha k : ℂ) * w 0 + ex1Z1 k * w 2,
        (ex1Alpha k : ℂ) * w 1 + ex1Z2 k * w 2,
        star (ex1Z1 k) * w 0 + star (ex1Z2 k) * w 1 + (ex1Beta k : ℂ) * w 2] := by
  ext i
  fin_cases i <;> simp [example1H, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Simplicity of the isolated top band `example1E` of `example1H` everywhere on `ℝ²`. -/
theorem example1_isSimple (k : EuclideanSpace ℝ (Fin 2)) :
    (example1H k).IsGeomSimpleEigenvalue (example1E k : ℂ) := by
  let v : Fin 3 → ℂ := ![ex1Z1 k, ex1Z2 k, ((example1E k - ex1Alpha k : ℝ) : ℂ)]
  have hv0 : v 0 = ex1Z1 k := rfl
  have hv1 : v 1 = ex1Z2 k := rfl
  have hv2 : v 2 = ((example1E k - ex1Alpha k : ℝ) : ℂ) := rfl
  have hdiff_pos : (8 / 5 : ℝ) ≤ example1E k - ex1Alpha k := example1E_sub_ex1Alpha_pos k
  have hdiff_ne : ((example1E k - ex1Alpha k : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  have hv_ne : v ≠ 0 := fun h0 ↦ hdiff_ne (congrFun h0 2)
  have hv_eig : example1H k *ᵥ v = (example1E k : ℂ) • v := by
    have hnorm : starRingEnd ℂ (ex1Z1 k) * ex1Z1 k + starRingEnd ℂ (ex1Z2 k) * ex1Z2 k =
        (((example1E k - ex1Alpha k) * (example1E k - ex1Beta k) : ℝ) : ℂ) := by
      rw [← Complex.star_def, mul_comm (star (ex1Z1 k)), mul_comm (star (ex1Z2 k))]
      exact ex1_norm_sq_eq k
    rw [ex1_mulVec_apply]
    ext i
    fin_cases i
    · change (ex1Alpha k : ℂ) * v 0 + ex1Z1 k * v 2 = (example1E k : ℂ) * v 0
      rw [hv0, hv2]; push_cast; ring
    · change (ex1Alpha k : ℂ) * v 1 + ex1Z2 k * v 2 = (example1E k : ℂ) * v 1
      rw [hv1, hv2]; push_cast; ring
    · change star (ex1Z1 k) * v 0 + star (ex1Z2 k) * v 1 + (ex1Beta k : ℂ) * v 2 =
        (example1E k : ℂ) * v 2
      rw [hv0, hv1, hv2, RCLike.star_def]
      have hsplit : (starRingEnd ℂ (ex1Z1 k) * ex1Z1 k + starRingEnd ℂ (ex1Z2 k) * ex1Z2 k +
            (ex1Beta k : ℂ) * ((example1E k - ex1Alpha k : ℝ) : ℂ)) =
          (starRingEnd ℂ (ex1Z1 k) * ex1Z1 k + starRingEnd ℂ (ex1Z2 k) * ex1Z2 k) +
            (ex1Beta k : ℂ) * ((example1E k - ex1Alpha k : ℝ) : ℂ) := rfl
      rw [hsplit, hnorm]
      push_cast; ring
  have hspan : ∀ w : Fin 3 → ℂ, example1H k *ᵥ w = (example1E k : ℂ) • w →
      w = (w 2 / ((example1E k - ex1Alpha k : ℝ) : ℂ)) • v := fun w hw ↦ by
    rw [ex1_mulVec_apply] at hw
    have h0 := congrFun hw 0
    have h1 := congrFun hw 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0 h1
    have hw0 : w 0 = (w 2 / ((example1E k - ex1Alpha k : ℝ) : ℂ)) * ex1Z1 k := by
      have hsub : ((example1E k - ex1Alpha k : ℝ) : ℂ) * w 0 = ex1Z1 k * w 2 := by
        push_cast; linear_combination -h0
      rw [div_mul_eq_mul_div, mul_comm (w 2) _, ← hsub]
      field_simp [hdiff_ne]
    have hw1 : w 1 = (w 2 / ((example1E k - ex1Alpha k : ℝ) : ℂ)) * ex1Z2 k := by
      have hsub : ((example1E k - ex1Alpha k : ℝ) : ℂ) * w 1 = ex1Z2 k * w 2 := by
        push_cast; linear_combination -h1
      rw [div_mul_eq_mul_div, mul_comm (w 2) _, ← hsub]
      field_simp [hdiff_ne]
    ext i
    fin_cases i
    · simp [hv0, hw0]
    · simp [hv1, hw1]
    · change w 2 = (w 2 / ((example1E k - ex1Alpha k : ℝ) : ℂ)) * v 2
      rw [hv2, div_mul_cancel₀ _ hdiff_ne]
  refine ⟨⟨v, hv_ne, hv_eig⟩, fun w₁ w₂ hw₁ hw₂ hw₁_ne ↦ ?_⟩
  have h1 := hspan w₁ hw₁
  have h2 := hspan w₂ hw₂
  have hc1_ne : w₁ 2 ≠ 0 := fun hz ↦ by
    rw [hz, zero_div, zero_smul] at h1
    exact hw₁_ne h1
  refine ⟨w₂ 2 / w₁ 2, ?_⟩
  rw [h2, h1, smul_smul]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, hv2]
  field_simp [hc1_ne, hdiff_ne]

/-- Isolated top-band `BlochBandModel` for Example 1 (`sec:eg1`). -/
def example1Model : BlochBandModel example1Lattice (Fin 3) where
  H := example1H
  E := example1E
  H_analytic := example1_H_analytic
  H_periodic := example1_H_periodic
  H_hermitian := example1_H_hermitian
  E_continuous := by
    have ha : Continuous ex1Alpha := by
      have heq : ex1Alpha = fun k ↦ -2 + 2 * (-0.25 : ℝ) *
          (Real.cos ((k 0 - k 1) / Real.sqrt 2) + Real.cos ((k 0 + k 1) / Real.sqrt 2)) := rfl
      rw [heq]; fun_prop
    have hb : Continuous ex1Beta := by
      have heq : ex1Beta = fun k ↦ 1 + 2 * (0.1 : ℝ) *
          (Real.cos ((k 0 - k 1) / Real.sqrt 2) + Real.cos ((k 0 + k 1) / Real.sqrt 2)) := rfl
      rw [heq]; fun_prop
    have hz1 : Continuous ex1Z1 := by
      have heq : ex1Z1 = fun k ↦ 2 * (1 - Complex.exp (Complex.I *
          ((⟪k, example1Lattice.a₁⟫ + ⟪k, example1Lattice.a₂⟫ : ℝ) : ℂ))) := funext ex1Z1_eq
      rw [heq]; fun_prop
    have hz2 : Continuous ex1Z2 := by
      have heq : ex1Z2 = fun k ↦ 2 * (Complex.exp (Complex.I * (⟪k, example1Lattice.a₂⟫ : ℂ)) -
          Complex.exp (Complex.I * (⟪k, example1Lattice.a₁⟫ : ℂ))) := funext ex1Z2_eq
      rw [heq]; fun_prop
    rw [show example1E = fun k ↦ (ex1Alpha k + ex1Beta k) / 2 +
        Real.sqrt (((ex1Alpha k - ex1Beta k) / 2) ^ 2 + (‖ex1Z1 k‖ ^ 2 + ‖ex1Z2 k‖ ^ 2)) from
      funext example1E_eq]
    fun_prop
  E_periodic := fun k m ↦ by
    have ha : ex1Alpha (k + example1Lattice.recVec m) = ex1Alpha k := by
      have h := example1_inner_recVec k m
      simp only [ex1Alpha, ← example1_inner_a₁, ← example1_inner_a₂, h.1, h.2,
        Real.cos_add_int_mul_two_pi _ (m 0), Real.cos_add_int_mul_two_pi _ (m 1)]
    have hb : ex1Beta (k + example1Lattice.recVec m) = ex1Beta k := by
      have h := example1_inner_recVec k m
      simp only [ex1Beta, ← example1_inner_a₁, ← example1_inner_a₂, h.1, h.2,
        Real.cos_add_int_mul_two_pi _ (m 0), Real.cos_add_int_mul_two_pi _ (m 1)]
    have hz1 : ex1Z1 (k + example1Lattice.recVec m) = ex1Z1 k := by
      have h := congrFun (congrFun (example1_H_periodic k m) 0) 2
      simpa [example1H] using h
    have hz2 : ex1Z2 (k + example1Lattice.recVec m) = ex1Z2 k := by
      have h := congrFun (congrFun (example1_H_periodic k m) 1) 2
      simpa [example1H] using h
    simp only [example1E_eq, ha, hb, hz1, hz2]
  E_simple := example1_isSimple

theorem example1Model_H_def : example1Model.H = example1H := by rw [example1Model]

theorem example1Model_E_def : example1Model.E = example1E := by rw [example1Model]

/-- Example 1 satisfies time-reversal symmetry `H(-k) = \overline{H(k)}` (`sec:eg1`). -/
theorem example1_hasTRS : HasTRS example1Model.H := by
  rw [example1Model_H_def, hasTRS_iff]
  intro k
  have ha : ex1Alpha (-k) = ex1Alpha k := by
    simp only [ex1Alpha, PiLp.neg_apply]
    rw [show (-k 0 - -k 1) / Real.sqrt 2 = -((k 0 - k 1) / Real.sqrt 2) by ring,
      show (-k 0 + -k 1) / Real.sqrt 2 = -((k 0 + k 1) / Real.sqrt 2) by ring,
      Real.cos_neg, Real.cos_neg]
  have hb : ex1Beta (-k) = ex1Beta k := by
    simp only [ex1Beta, PiLp.neg_apply]
    rw [show (-k 0 - -k 1) / Real.sqrt 2 = -((k 0 - k 1) / Real.sqrt 2) by ring,
      show (-k 0 + -k 1) / Real.sqrt 2 = -((k 0 + k 1) / Real.sqrt 2) by ring,
      Real.cos_neg, Real.cos_neg]
  have hz1 : star (ex1Z1 k) = ex1Z1 (-k) := by
    rw [ex1Z1_eq, ex1Z1_eq, star_mul', RCLike.star_def, map_sub, map_one, map_ofNat,
      ← Complex.exp_conj]
    congr 2
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal, inner_neg_left, inner_neg_left,
      show -(⟪k, example1Lattice.a₁⟫) + -(⟪k, example1Lattice.a₂⟫) =
        -(⟪k, example1Lattice.a₁⟫ + ⟪k, example1Lattice.a₂⟫) by ring,
      Complex.ofReal_neg, neg_mul, mul_neg]
  have hz2 : star (ex1Z2 k) = ex1Z2 (-k) := by
    rw [ex1Z2_eq, ex1Z2_eq, star_mul', RCLike.star_def, map_sub, map_ofNat, ← Complex.exp_conj,
      ← Complex.exp_conj]
    congr 2 <;> simp [inner_neg_left]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example1H, ha, hb, hz1, hz2]

/-- Because Example 1 has time-reversal symmetry, its first Chern number vanishes (`sec:eg1`). -/
theorem example1_chern_eq_zero :
    firstChernNumberReal example1Model = 0 ∧
      firstChernNumber12 example1Model = 0 ∧ firstChernNumber example1Model = 0 :=
  firstChernNumber_trs_eq_zero example1Model example1_hasTRS

/-- Explicit global real-analytic `Λ*`-periodic Bloch frame and optimal Wannier gauge for
Example 1 (`sec:eg1`). -/
theorem example1_optimalWannier :
    ∃ u : EuclideanSpace ℝ (Fin 2) → Fin 3 → ℂ,
      IsPeriodicAnalyticBlochFrame example1Model u ∧
        let u_opt := optimalWannierGauge example1Lattice u
        IsPeriodicAnalyticBlochFrame example1Model u_opt ∧
          (∀ k, div2D (berryConnection u_opt) k = 0) ∧
          wannierCenter example1Lattice u_opt =
            helmholtzHarmonicPart example1Lattice (berryConnection u) ∧
          (∀ v : EuclideanSpace ℝ (Fin 2) → Fin 3 → ℂ,
            IsPeriodicAnalyticBlochFrame example1Model v →
            wannierVariance example1Lattice u_opt ≤ wannierVariance example1Lattice v) := by
  let v : EuclideanSpace ℝ (Fin 2) → Fin 3 → ℂ := fun k ↦
    ![ex1Z1 k, ex1Z2 k, ((example1Model.E k - ex1Alpha k : ℝ) : ℂ)]
  let normSq : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ (star (v k) ⬝ᵥ v k).re
  let u : EuclideanSpace ℝ (Fin 2) → Fin 3 → ℂ := fun k ↦ (Real.sqrt (normSq k))⁻¹ • v k
  have hdiff_pos : ∀ k, (8 / 5 : ℝ) ≤ example1Model.E k - ex1Alpha k := fun k ↦ by
    rw [example1Model_E_def]; exact example1E_sub_ex1Alpha_pos k
  have hnormSq_eq : ∀ k, normSq k = ‖ex1Z1 k‖ ^ 2 + ‖ex1Z2 k‖ ^ 2 +
      (example1Model.E k - ex1Alpha k) ^ 2 := fun k ↦ by
    have hv0 : v k 0 = ex1Z1 k := rfl
    have hv1 : v k 1 = ex1Z2 k := rfl
    have hv2 : v k 2 = ((example1Model.E k - ex1Alpha k : ℝ) : ℂ) := rfl
    rw [show normSq k = (star (v k) ⬝ᵥ v k).re from rfl, dotProduct, Fin.sum_univ_three]
    simp only [Pi.star_apply, hv0, hv1, hv2, Complex.add_re]
    have h0 : (star (ex1Z1 k) * ex1Z1 k).re = ‖ex1Z1 k‖ ^ 2 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    have h1 : (star (ex1Z2 k) * ex1Z2 k).re = ‖ex1Z2 k‖ ^ 2 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    have h2 : (star ((example1Model.E k - ex1Alpha k : ℝ) : ℂ) *
        ((example1Model.E k - ex1Alpha k : ℝ) : ℂ)).re = (example1Model.E k - ex1Alpha k) ^ 2 := by
      simp [sq]
    rw [h0, h1, h2]
  have hnormSq_pos : ∀ k, 0 < normSq k := fun k ↦ by
    rw [hnormSq_eq]
    have h2 : (8 / 5 : ℝ) ≤ example1Model.E k - ex1Alpha k := hdiff_pos k
    positivity
  have hα_an : AnalyticOnNhd ℝ ex1Alpha Set.univ := by
    have heq : ex1Alpha = fun k ↦ -2 + 2 * (-0.25 : ℝ) *
        (Real.cos ⟪k, example1Lattice.a₁⟫ + Real.cos ⟪k, example1Lattice.a₂⟫) := by
      ext k; simp [ex1Alpha, example1_inner_a₁, example1_inner_a₂]
    rw [heq]
    exact analyticOnNhd_const.add (analyticOnNhd_const.mul
      ((analyticOnNhd_realCos_inner _).add (analyticOnNhd_realCos_inner _)))
  have hz1_an : AnalyticOnNhd ℝ ex1Z1 Set.univ := fun k hk ↦ by
    have hcomp : AnalyticAt ℝ (fun y ↦ example1H y 0 2) k :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2).analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℂ) 0).analyticAt _).comp
          (example1_H_analytic k hk))
    exact hcomp.congr (Eventually.of_forall fun y ↦ by simp [example1H])
  have hz2_an : AnalyticOnNhd ℝ ex1Z2 Set.univ := fun k hk ↦ by
    have hcomp : AnalyticAt ℝ (fun y ↦ example1H y 1 2) k :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2).analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℂ) 1).analyticAt _).comp
          (example1_H_analytic k hk))
    exact hcomp.congr (Eventually.of_forall fun y ↦ by simp [example1H])
  have hv_an : AnalyticOnNhd ℝ v Set.univ := fun k hk ↦ by
    have h2 : AnalyticAt ℝ (fun y ↦ ((example1Model.E y - ex1Alpha y : ℝ) : ℂ)) k :=
      (Complex.ofRealCLM.analyticAt _).comp
        ((example1Model.E_analyticOnNhd k hk).sub (hα_an k hk))
    have heq : v = fun y ↦ ex1Z1 y • ![1, 0, 0] + ex1Z2 y • ![0, 1, 0] +
        ((example1Model.E y - ex1Alpha y : ℝ) : ℂ) • ![0, 0, 1] := by
      ext y i; fin_cases i <;> simp [v]
    rw [heq]
    exact (((hz1_an k hk).smul analyticAt_const).add
      ((hz2_an k hk).smul analyticAt_const)).add (h2.smul analyticAt_const)
  have hnormSq_an : AnalyticOnNhd ℝ normSq Set.univ := fun k hk ↦ by
    have heq : normSq = fun y ↦
        (Complex.reCLM (star (v y 0) * v y 0 + star (v y 1) * v y 1 + star (v y 2) * v y 2)) := by
      ext y; simp [normSq, dotProduct, Fin.sum_univ_three]
    rw [heq]
    have hcomp : ∀ i : Fin 3, AnalyticAt ℝ (fun y ↦ v y i) k := fun i ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i).analyticAt _).comp
        (hv_an k hk)
    have hmul : ∀ i : Fin 3, AnalyticAt ℝ (fun y ↦ star (v y i) * v y i) k := fun i ↦
      ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hcomp i)).mul (hcomp i)
    exact (Complex.reCLM.analyticAt _).comp (((hmul 0).add (hmul 1)).add (hmul 2))
  have hscale_an : AnalyticOnNhd ℝ (fun k ↦ (Real.sqrt (normSq k))⁻¹) Set.univ :=
    analyticOnNhd_inv_sqrt hnormSq_an (fun k _ ↦ hnormSq_pos k)
  have hu_an : AnalyticOnNhd ℝ u Set.univ := fun k hk ↦ by
    change AnalyticAt ℝ (fun y ↦ (((Real.sqrt (normSq y))⁻¹ : ℝ) : ℂ) • v y) k
    exact ((Complex.ofRealCLM.analyticAt _).comp (hscale_an k hk)).smul (hv_an k hk)
  have hv_per : example1Lattice.IsReciprocalPeriodic v := fun k m ↦ by
    have hz1 := congrFun (congrFun (example1_H_periodic k m) 0) 2
    have hz2 := congrFun (congrFun (example1_H_periodic k m) 1) 2
    have ha := congrFun (congrFun (example1_H_periodic k m) 0) 0
    have he := example1Model.E_periodic k m
    have ha' : ex1Alpha (k + example1Lattice.recVec m) = ex1Alpha k :=
      Complex.ofReal_injective (by simpa [example1H] using ha)
    have hz1' : ex1Z1 (k + example1Lattice.recVec m) = ex1Z1 k := by
      simpa [example1H] using hz1
    have hz2' : ex1Z2 (k + example1Lattice.recVec m) = ex1Z2 k := by
      simpa [example1H] using hz2
    ext i; fin_cases i <;> simp [v, hz1', hz2', ha', he]
  have hu_per : example1Lattice.IsReciprocalPeriodic u := fun k m ↦ by
    simp only [u, normSq, hv_per k m]
  have hu_frame : IsBlochFrame example1Model u Set.univ :=
    (isBlochFrame_iff example1Model u Set.univ).mpr fun k _ ↦ by
      have hv_eig : example1Model.H k *ᵥ v k = (example1Model.E k : ℂ) • v k := by
        have hnorm : starRingEnd ℂ (ex1Z1 k) * ex1Z1 k + starRingEnd ℂ (ex1Z2 k) * ex1Z2 k =
            (((example1E k - ex1Alpha k) * (example1E k - ex1Beta k) : ℝ) : ℂ) := by
          rw [← Complex.star_def, mul_comm (star (ex1Z1 k)), mul_comm (star (ex1Z2 k))]
          exact ex1_norm_sq_eq k
        rw [example1Model_H_def, example1Model_E_def, ex1_mulVec_apply]
        ext i
        fin_cases i
        · change (ex1Alpha k : ℂ) * v k 0 + ex1Z1 k * v k 2 = (example1E k : ℂ) * v k 0
          have hv0 : v k 0 = ex1Z1 k := rfl
          have hv2 : v k 2 = ((example1E k - ex1Alpha k : ℝ) : ℂ) := by
            rw [← example1Model_E_def]; rfl
          rw [hv0, hv2]; push_cast; ring
        · change (ex1Alpha k : ℂ) * v k 1 + ex1Z2 k * v k 2 = (example1E k : ℂ) * v k 1
          have hv1 : v k 1 = ex1Z2 k := rfl
          have hv2 : v k 2 = ((example1E k - ex1Alpha k : ℝ) : ℂ) := by
            rw [← example1Model_E_def]; rfl
          rw [hv1, hv2]; push_cast; ring
        · change star (ex1Z1 k) * v k 0 + star (ex1Z2 k) * v k 1 + (ex1Beta k : ℂ) * v k 2 =
            (example1E k : ℂ) * v k 2
          have hv0 : v k 0 = ex1Z1 k := rfl
          have hv1 : v k 1 = ex1Z2 k := rfl
          have hv2 : v k 2 = ((example1E k - ex1Alpha k : ℝ) : ℂ) := by
            rw [← example1Model_E_def]; rfl
          rw [hv0, hv1, hv2, RCLike.star_def]
          have hsplit : (starRingEnd ℂ (ex1Z1 k) * ex1Z1 k + starRingEnd ℂ (ex1Z2 k) * ex1Z2 k +
                (ex1Beta k : ℂ) * ((example1E k - ex1Alpha k : ℝ) : ℂ)) =
              (starRingEnd ℂ (ex1Z1 k) * ex1Z1 k + starRingEnd ℂ (ex1Z2 k) * ex1Z2 k) +
                (ex1Beta k : ℂ) * ((example1E k - ex1Alpha k : ℝ) : ℂ) := rfl
          rw [hsplit, hnorm]
          push_cast; ring
      have him0 : (star (v k) ⬝ᵥ v k).im = 0 := by
        simp only [dotProduct, Complex.im_sum, Complex.mul_im]
        exact Finset.sum_eq_zero fun i _ ↦ by
          simp only [Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      have hnorm_re : star (v k) ⬝ᵥ v k = (normSq k : ℂ) := Complex.ext rfl him0
      have hu_eq : u k = ((Real.sqrt (normSq k))⁻¹ : ℂ) • v k := by
        ext i; simp [u, Complex.real_smul]
      refine ⟨?_, ?_⟩
      · rw [hu_eq, Matrix.mulVec_smul, hv_eig, smul_comm]
      · rw [hu_eq]
        have hcc : star ((Real.sqrt (normSq k))⁻¹ : ℂ) * ((Real.sqrt (normSq k))⁻¹ : ℂ) =
            (((Real.sqrt (normSq k)) ^ 2)⁻¹ : ℂ) := by simp [sq]
        calc star (((Real.sqrt (normSq k))⁻¹ : ℂ) • v k) ⬝ᵥ
                (((Real.sqrt (normSq k))⁻¹ : ℂ) • v k)
            = (star ((Real.sqrt (normSq k))⁻¹ : ℂ) * ((Real.sqrt (normSq k))⁻¹ : ℂ)) *
                (star (v k) ⬝ᵥ v k) := by
              simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (((Real.sqrt (normSq k)) ^ 2)⁻¹ : ℂ) * (normSq k : ℂ) := by rw [hcc, hnorm_re]
          _ = 1 := by
              norm_cast
              rw [Real.sq_sqrt (hnormSq_pos k).le, inv_mul_cancel₀ (hnormSq_pos k).ne']
  have hu_pab : IsPeriodicAnalyticBlochFrame example1Model u :=
    (isPeriodicAnalyticBlochFrame_iff example1Model u).mpr ⟨hu_an, hu_per, hu_frame⟩
  have hopt := optimalWannierGauge_spec example1Model hu_pab
  exact ⟨u, hu_pab, hopt.2.1, hopt.2.2.1.2, hopt.2.2.2.1, fun w hw ↦ (hopt.2.2.2.2.2 w hw).1⟩

end Papers.arxiv_2502_08641
