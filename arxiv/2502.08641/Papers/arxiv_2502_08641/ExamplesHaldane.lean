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

public import Papers.arxiv_2502_08641.Stage3Realty

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Tight-Binding Example 2: Honeycomb Lattice and Trivial Haldane Model (Section 8)

This file formalizes the honeycomb Bravais lattice, shared $2 \times 2$ Haldane Bloch Hamiltonian
machinery, and Example 2 in Section 8 (`sec:trivial`, `main.tex:2720-2727`) of Hanwen Zhang,
*"Constructing optimal Wannier functions via potential theory: isolated single band for matrix
models"* (`arXiv:2502.08641v3`), while Example 3 (the topological Haldane model) is formalized in
`ExamplesHaldaneTopo.lean` and `ExamplesHaldaneChern.lean`:

* `haldaneLattice`: the honeycomb Bravais lattice with `a₁ = (1/2)(√3, 1)`, `a₂ = (1/2)(√3, -1)`,
  `det = -√3/2`, `cellArea = √3/2`, and reciprocal basis
  `b₁ = (2π/√3)(1, √3)`, `b₂ = (2π/√3)(1, -√3)` (`sec:trivial`, `main.tex:2722`).
* `haldaneD1`, `haldaneD2`, `haldaneMatrix`: general `2 × 2` Haldane Bloch Hamiltonian family
  and exact eigenvector/simplicity criteria (`haldane_isSimple`).
* Example 2 (`sec:trivial`, `main.tex:2724-2727`): `example2H`, `example2E`, `example2Model` with
  `t₁ = 1`, `V₀ = 0.5`, time-reversal symmetry (`example2_hasTRS`), `firstChernNumber = 0`
  (`example2_chern_eq_zero`), explicit global real-analytic $\Lambda^*$-periodic Bloch frame, and
  optimal real Wannier gauge (`example2_optimalWannier`, `example2_real_optimalWannier`).
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

/-! ### 1. Honeycomb Lattice and Generic 2x2 Haldane Helpers -/

/-- Honeycomb Bravais lattice from Examples 2 and 3 (`sec:trivial`, `main.tex:2722`) with `a = 1`:
`a₁ = (1/2)(√3, 1)` and `a₂ = (1/2)(√3, -1)`. -/
def haldaneLattice : Lattice2D where
  a₁ := (1 / 2 : ℝ) • WithLp.toLp 2 ![Real.sqrt 3, 1]
  a₂ := (1 / 2 : ℝ) • WithLp.toLp 2 ![Real.sqrt 3, -1]
  linIndep := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at h0 h1
    change c 0 * (1 / 2 * Real.sqrt 3) + c 1 * (1 / 2 * Real.sqrt 3) = 0 at h0
    change c 0 * (1 / 2 * 1) + c 1 * (1 / 2 * (-1)) = 0 at h1
    have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
    have hsum : c 0 + c 1 = 0 := by nlinarith
    have hdiff : c 0 - c 1 = 0 := by linarith
    fin_cases i
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith

theorem haldaneLattice_det : haldaneLattice.det = -(Real.sqrt 3 / 2) := by
  rw [Lattice2D.det_def, haldaneLattice]
  change (1 / 2 * Real.sqrt 3) * (1 / 2 * (-1)) - (1 / 2 * 1) * (1 / 2 * Real.sqrt 3) = _
  ring

theorem haldaneLattice_cellArea : haldaneLattice.cellArea = Real.sqrt 3 / 2 := by
  rw [Lattice2D.cellArea_def, haldaneLattice_det, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 2)]

theorem haldaneLattice_b₁ :
    haldaneLattice.b₁ = (2 * Real.pi / Real.sqrt 3) • WithLp.toLp 2 ![1, Real.sqrt 3] := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  ext i
  fin_cases i
  · change haldaneLattice.b₁ 0 =
        ((2 * Real.pi / Real.sqrt 3) • (WithLp.toLp 2 ![1, Real.sqrt 3] :
          EuclideanSpace ℝ (Fin 2))) 0
    rw [PiLp.smul_apply, smul_eq_mul, Lattice2D.b₁_apply_zero, haldaneLattice_det]
    change (2 * Real.pi / -(Real.sqrt 3 / 2)) * (1 / 2 * (-1)) = _
    simp only [Matrix.cons_val_zero]
    field_simp
  · change haldaneLattice.b₁ 1 =
        ((2 * Real.pi / Real.sqrt 3) • (WithLp.toLp 2 ![1, Real.sqrt 3] :
          EuclideanSpace ℝ (Fin 2))) 1
    rw [PiLp.smul_apply, smul_eq_mul, Lattice2D.b₁_apply_one, haldaneLattice_det]
    change (2 * Real.pi / -(Real.sqrt 3 / 2)) * (-(1 / 2 * Real.sqrt 3)) = _
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp

theorem haldaneLattice_b₂ :
    haldaneLattice.b₂ = (2 * Real.pi / Real.sqrt 3) • WithLp.toLp 2 ![1, -Real.sqrt 3] := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  ext i
  fin_cases i
  · change haldaneLattice.b₂ 0 =
        ((2 * Real.pi / Real.sqrt 3) • (WithLp.toLp 2 ![1, -Real.sqrt 3] :
          EuclideanSpace ℝ (Fin 2))) 0
    rw [PiLp.smul_apply, smul_eq_mul, Lattice2D.b₂_apply_zero, haldaneLattice_det]
    change (2 * Real.pi / -(Real.sqrt 3 / 2)) * (-(1 / 2 * 1)) = _
    simp only [Matrix.cons_val_zero]
    field_simp
  · change haldaneLattice.b₂ 1 =
        ((2 * Real.pi / Real.sqrt 3) • (WithLp.toLp 2 ![1, -Real.sqrt 3] :
          EuclideanSpace ℝ (Fin 2))) 1
    rw [PiLp.smul_apply, smul_eq_mul, Lattice2D.b₂_apply_one, haldaneLattice_det]
    change (2 * Real.pi / -(Real.sqrt 3 / 2)) * (1 / 2 * Real.sqrt 3) = _
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp

/-- Inner product of `haldaneLattice.kEquiv ![κ₁, κ₂]` with `haldaneLattice.a₁`. -/
theorem haldane_inner_a₁_kEquiv (κ₁ κ₂ : ℝ) :
    ⟪haldaneLattice.kEquiv ![κ₁, κ₂], haldaneLattice.a₁⟫ = 2 * Real.pi * κ₁ := by
  rw [haldaneLattice.kEquiv_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    haldaneLattice.inner_b₁_a₁, haldaneLattice.inner_b₂_a₁]
  change κ₁ * (2 * Real.pi) + κ₂ * 0 = 2 * Real.pi * κ₁
  ring

/-- Inner product of `haldaneLattice.kEquiv ![κ₁, κ₂]` with `haldaneLattice.a₂`. -/
theorem haldane_inner_a₂_kEquiv (κ₁ κ₂ : ℝ) :
    ⟪haldaneLattice.kEquiv ![κ₁, κ₂], haldaneLattice.a₂⟫ = 2 * Real.pi * κ₂ := by
  rw [haldaneLattice.kEquiv_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    haldaneLattice.inner_b₁_a₂, haldaneLattice.inner_b₂_a₂]
  change κ₁ * 0 + κ₂ * (2 * Real.pi) = 2 * Real.pi * κ₂
  ring

/-- Inner product of `k` with `haldaneLattice.a₂` in terms of `haldaneLattice.kEquiv.symm`. -/
theorem haldane_inner_a₂_symm (k : EuclideanSpace ℝ (Fin 2)) :
    ⟪k, haldaneLattice.a₂⟫ = 2 * Real.pi * haldaneLattice.kEquiv.symm k 1 := by
  have hk : k = haldaneLattice.kEquiv
      ![haldaneLattice.kEquiv.symm k 0, haldaneLattice.kEquiv.symm k 1] := by
    have h : ![haldaneLattice.kEquiv.symm k 0, haldaneLattice.kEquiv.symm k 1] =
        haldaneLattice.kEquiv.symm k := by
      ext i; fin_cases i <;> rfl
    rw [h, haldaneLattice.kEquiv.apply_symm_apply]
  conv_lhs => rw [hk]
  exact haldane_inner_a₂_kEquiv _ _

/-- Shift identities for `⟪·, haldaneLattice.a₁⟫` and `⟪·, haldaneLattice.a₂⟫` under
reciprocal-lattice translations `haldaneLattice.recVec m`. -/
theorem haldane_inner_recVec (k : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ) :
    ⟪k + haldaneLattice.recVec m, haldaneLattice.a₁⟫ =
        ⟪k, haldaneLattice.a₁⟫ + (m 0 : ℝ) * (2 * Real.pi) ∧
      ⟪k + haldaneLattice.recVec m, haldaneLattice.a₂⟫ =
        ⟪k, haldaneLattice.a₂⟫ + (m 1 : ℝ) * (2 * Real.pi) := by
  have h1 : ⟪haldaneLattice.recVec m, haldaneLattice.a₁⟫ = (m 0 : ℝ) * (2 * Real.pi) := by
    rw [Lattice2D.recVec_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      haldaneLattice.inner_b₁_a₁, haldaneLattice.inner_b₂_a₁]
    ring
  have h2 : ⟪haldaneLattice.recVec m, haldaneLattice.a₂⟫ = (m 1 : ℝ) * (2 * Real.pi) := by
    rw [Lattice2D.recVec_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      haldaneLattice.inner_b₁_a₂, haldaneLattice.inner_b₂_a₂]
    ring
  exact ⟨by rw [inner_add_left, h1], by rw [inner_add_left, h2]⟩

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

/-- Real part of the nearest-neighbor honeycomb hopping term
`1 + cos(k · a₁) + cos(k · a₂)`. -/
def haldaneD1 (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + Real.cos ⟪k, haldaneLattice.a₁⟫ + Real.cos ⟪k, haldaneLattice.a₂⟫

theorem haldaneD1_def (k : EuclideanSpace ℝ (Fin 2)) :
    haldaneD1 k = 1 + Real.cos ⟪k, haldaneLattice.a₁⟫ + Real.cos ⟪k, haldaneLattice.a₂⟫ := by
  rw [haldaneD1]

/-- Minus imaginary part of the nearest-neighbor honeycomb hopping term
`sin(k · a₁) + sin(k · a₂)`. -/
def haldaneD2 (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin ⟪k, haldaneLattice.a₁⟫ + Real.sin ⟪k, haldaneLattice.a₂⟫

theorem haldaneD2_def (k : EuclideanSpace ℝ (Fin 2)) :
    haldaneD2 k = Real.sin ⟪k, haldaneLattice.a₁⟫ + Real.sin ⟪k, haldaneLattice.a₂⟫ := by
  rw [haldaneD2]

theorem haldaneD1_analytic : AnalyticOnNhd ℝ haldaneD1 Set.univ := by
  have heq : haldaneD1 = fun k ↦ 1 + Real.cos ⟪k, haldaneLattice.a₁⟫ +
      Real.cos ⟪k, haldaneLattice.a₂⟫ := funext haldaneD1_def
  rw [heq]
  exact (analyticOnNhd_const.add (analyticOnNhd_realCos_inner _)).add
    (analyticOnNhd_realCos_inner _)

theorem haldaneD2_analytic : AnalyticOnNhd ℝ haldaneD2 Set.univ := by
  have heq : haldaneD2 = fun k ↦ Real.sin ⟪k, haldaneLattice.a₁⟫ +
      Real.sin ⟪k, haldaneLattice.a₂⟫ := funext haldaneD2_def
  rw [heq]
  exact (analyticOnNhd_realSin_inner _).add (analyticOnNhd_realSin_inner _)

theorem haldaneD1_periodic : haldaneLattice.IsReciprocalPeriodic haldaneD1 := by
  intro k m
  have h := haldane_inner_recVec k m
  simp only [haldaneD1_def, h.1, h.2, Real.cos_add_int_mul_two_pi _ (m 0),
    Real.cos_add_int_mul_two_pi _ (m 1)]

theorem haldaneD2_periodic : haldaneLattice.IsReciprocalPeriodic haldaneD2 := by
  intro k m
  have h := haldane_inner_recVec k m
  simp only [haldaneD2_def, h.1, h.2, Real.sin_add_int_mul_two_pi _ (m 0),
    Real.sin_add_int_mul_two_pi _ (m 1)]

private lemma cexp_neg_I_real (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
  rw [show (-Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma cexp_pos_I_real (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [show (Complex.I * (x : ℂ)) = (x : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

theorem haldaneOffDiag_eq (k : EuclideanSpace ℝ (Fin 2)) :
    1 + Complex.exp (-Complex.I * (⟪k, haldaneLattice.a₁⟫ : ℂ)) +
        Complex.exp (-Complex.I * (⟪k, haldaneLattice.a₂⟫ : ℂ)) =
      (haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ) := by
  rw [cexp_neg_I_real, cexp_neg_I_real, haldaneD1_def, haldaneD2_def]
  push_cast; ring

theorem haldaneOffDiagConj_eq (k : EuclideanSpace ℝ (Fin 2)) :
    1 + Complex.exp (Complex.I * (⟪k, haldaneLattice.a₁⟫ : ℂ)) +
        Complex.exp (Complex.I * (⟪k, haldaneLattice.a₂⟫ : ℂ)) =
      (haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ) := by
  rw [cexp_pos_I_real, cexp_pos_I_real, haldaneD1_def, haldaneD2_def]
  push_cast; ring

/-- Generic `2 × 2` Haldane-type traceless Hermitian matrix `d₁ σ_x + d₂ σ_y + d₃ σ_z`. -/
def haldaneMatrix (d₃ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(d₃ k : ℂ), (haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ);
     (haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ), -(d₃ k : ℂ)]

theorem haldaneMatrix_def (d₃ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    haldaneMatrix d₃ k =
      !![(d₃ k : ℂ), (haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ);
         (haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ), -(d₃ k : ℂ)] := by
  rw [haldaneMatrix]

theorem haldaneMatrix_isHermitian (d₃ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : (haldaneMatrix d₃ k).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [haldaneMatrix, Matrix.conjTranspose_apply, sub_eq_add_neg]

private lemma haldaneMatrix_mulVec_apply (d₃ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (w : Fin 2 → ℂ) :
    haldaneMatrix d₃ k *ᵥ w =
      ![(d₃ k : ℂ) * w 0 + ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) * w 1,
        ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) * w 0 - (d₃ k : ℂ) * w 1] := by
  ext i
  fin_cases i <;> simp [haldaneMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- Upper-patch unnormalized top eigenvector of `haldaneMatrix d₃ k`. -/
theorem haldane_vPlus_eig (d₃ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    let R := Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + d₃ k ^ 2)
    let v : Fin 2 → ℂ := ![(R + d₃ k : ℂ), (haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)]
    haldaneMatrix d₃ k *ᵥ v = (R : ℂ) • v := by
  intro R v
  have hsq : R ^ 2 = haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + d₃ k ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hid : ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) *
      ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) =
      ((R ^ 2 - d₃ k ^ 2 : ℝ) : ℂ) := by
    have hsqc : (R : ℂ) ^ 2 = (haldaneD1 k : ℂ) ^ 2 + (haldaneD2 k : ℂ) ^ 2 + (d₃ k : ℂ) ^ 2 := by
      exact_mod_cast hsq
    push_cast
    linear_combination -((haldaneD2 k : ℂ) ^ 2) * Complex.I_sq - hsqc
  rw [haldaneMatrix_mulVec_apply]
  ext i
  fin_cases i
  · change (d₃ k : ℂ) * ((R : ℂ) + (d₃ k : ℂ)) +
        ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) *
          ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) =
      (R : ℂ) * ((R : ℂ) + (d₃ k : ℂ))
    rw [hid]; push_cast; ring
  · change ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) * ((R : ℂ) + (d₃ k : ℂ)) -
        (d₃ k : ℂ) * ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) =
      (R : ℂ) * ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ))
    ring

/-- Lower-patch unnormalized top eigenvector of `haldaneMatrix d₃ k`. -/
theorem haldane_vMinus_eig (d₃ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    let R := Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + d₃ k ^ 2)
    let v : Fin 2 → ℂ := ![(haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ), (R - d₃ k : ℂ)]
    haldaneMatrix d₃ k *ᵥ v = (R : ℂ) • v := by
  intro R v
  have hsq : R ^ 2 = haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + d₃ k ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hid : ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) *
      ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) =
      ((R ^ 2 - d₃ k ^ 2 : ℝ) : ℂ) := by
    have hsqc : (R : ℂ) ^ 2 = (haldaneD1 k : ℂ) ^ 2 + (haldaneD2 k : ℂ) ^ 2 + (d₃ k : ℂ) ^ 2 := by
      exact_mod_cast hsq
    push_cast
    linear_combination -((haldaneD2 k : ℂ) ^ 2) * Complex.I_sq - hsqc
  rw [haldaneMatrix_mulVec_apply]
  ext i
  fin_cases i
  · change (d₃ k : ℂ) * ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) +
        ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) * ((R : ℂ) - (d₃ k : ℂ)) =
      (R : ℂ) * ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ))
    ring
  · change ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) *
        ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) -
        (d₃ k : ℂ) * ((R : ℂ) - (d₃ k : ℂ)) =
      (R : ℂ) * ((R : ℂ) - (d₃ k : ℂ))
    rw [hid]; push_cast; ring

/-- Simplicity of the top eigenvalue `R = √(d₁² + d₂² + d₃²)` of `haldaneMatrix d₃ k`
whenever `d₁² + d₂² + d₃² > 0`. -/
theorem haldane_isSimple {d₃ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {k : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + d₃ k ^ 2) :
    let R := Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + d₃ k ^ 2)
    (haldaneMatrix d₃ k).IsGeomSimpleEigenvalue (R : ℂ) := by
  intro R
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hpos
  have hsum_pos : 0 < (R + d₃ k) + (R - d₃ k) := by linarith
  by_cases hplus : 0 < R + d₃ k
  · let v : Fin 2 → ℂ := ![(R + d₃ k : ℂ), (haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)]
    have hne : (R : ℂ) + (d₃ k : ℂ) ≠ 0 := by exact_mod_cast hplus.ne'
    have hv_ne : v ≠ 0 := fun h0 ↦ hne (by simpa [v] using congrFun h0 0)
    have hspan : ∀ w : Fin 2 → ℂ, haldaneMatrix d₃ k *ᵥ w = (R : ℂ) • w →
        w = (w 0 / ((R : ℂ) + (d₃ k : ℂ))) • v := fun w hw ↦ by
      rw [haldaneMatrix_mulVec_apply] at hw
      have h1 := congrFun hw 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul] at h1
      have hw1 : w 1 = (w 0 / ((R : ℂ) + (d₃ k : ℂ))) *
          ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) := by
        have hsub : ((R : ℂ) + (d₃ k : ℂ)) * w 1 =
            ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) * w 0 := by
          linear_combination -h1
        rw [div_mul_eq_mul_div, mul_comm (w 0) _, ← hsub]
        field_simp [hne]
      ext i
      fin_cases i
      · change w 0 = (w 0 / ((R : ℂ) + (d₃ k : ℂ))) * ((R : ℂ) + (d₃ k : ℂ))
        rw [div_mul_cancel₀ _ hne]
      · change w 1 = (w 0 / ((R : ℂ) + (d₃ k : ℂ))) *
          ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ))
        exact hw1
    refine ⟨⟨v, hv_ne, haldane_vPlus_eig d₃ k⟩, fun w₁ w₂ hw₁ hw₂ hw₁_ne ↦ ?_⟩
    have h1 := hspan w₁ hw₁
    have h2 := hspan w₂ hw₂
    have hc1_ne : w₁ 0 ≠ 0 := fun hz ↦ by
      rw [hz, zero_div, zero_smul] at h1; exact hw₁_ne h1
    have hscalar : w₂ 0 / ((R : ℂ) + (d₃ k : ℂ)) =
        (w₂ 0 / w₁ 0) * (w₁ 0 / ((R : ℂ) + (d₃ k : ℂ))) := by
      field_simp [hc1_ne, hne]
    refine ⟨w₂ 0 / w₁ 0, ?_⟩
    calc w₂ = (w₂ 0 / ((R : ℂ) + (d₃ k : ℂ))) • v := h2
      _ = ((w₂ 0 / w₁ 0) * (w₁ 0 / ((R : ℂ) + (d₃ k : ℂ)))) • v := by rw [hscalar]
      _ = (w₂ 0 / w₁ 0) • w₁ := by rw [← smul_smul, ← h1]
  · have hminus : 0 < R - d₃ k := by linarith
    let v : Fin 2 → ℂ := ![(haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ), (R - d₃ k : ℂ)]
    have hne : (R : ℂ) - (d₃ k : ℂ) ≠ 0 := by exact_mod_cast hminus.ne'
    have hv_ne : v ≠ 0 := fun h0 ↦ hne (by simpa [v] using congrFun h0 1)
    have hspan : ∀ w : Fin 2 → ℂ, haldaneMatrix d₃ k *ᵥ w = (R : ℂ) • w →
        w = (w 1 / ((R : ℂ) - (d₃ k : ℂ))) • v := fun w hw ↦ by
      rw [haldaneMatrix_mulVec_apply] at hw
      have h0 := congrFun hw 0
      simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h0
      have hw0 : w 0 = (w 1 / ((R : ℂ) - (d₃ k : ℂ))) *
          ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) := by
        have hsub : ((R : ℂ) - (d₃ k : ℂ)) * w 0 =
            ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) * w 1 := by
          linear_combination -h0
        rw [div_mul_eq_mul_div, mul_comm (w 1) _, ← hsub]
        field_simp [hne]
      ext i
      fin_cases i
      · change w 0 = (w 1 / ((R : ℂ) - (d₃ k : ℂ))) *
          ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ))
        exact hw0
      · change w 1 = (w 1 / ((R : ℂ) - (d₃ k : ℂ))) * ((R : ℂ) - (d₃ k : ℂ))
        rw [div_mul_cancel₀ _ hne]
    refine ⟨⟨v, hv_ne, haldane_vMinus_eig d₃ k⟩, fun w₁ w₂ hw₁ hw₂ hw₁_ne ↦ ?_⟩
    have h1 := hspan w₁ hw₁
    have h2 := hspan w₂ hw₂
    have hc1_ne : w₁ 1 ≠ 0 := fun hz ↦ by
      rw [hz, zero_div, zero_smul] at h1; exact hw₁_ne h1
    have hscalar : w₂ 1 / ((R : ℂ) - (d₃ k : ℂ)) =
        (w₂ 1 / w₁ 1) * (w₁ 1 / ((R : ℂ) - (d₃ k : ℂ))) := by
      field_simp [hc1_ne, hne]
    refine ⟨w₂ 1 / w₁ 1, ?_⟩
    calc w₂ = (w₂ 1 / ((R : ℂ) - (d₃ k : ℂ))) • v := h2
      _ = ((w₂ 1 / w₁ 1) * (w₁ 1 / ((R : ℂ) - (d₃ k : ℂ)))) • v := by rw [hscalar]
      _ = (w₂ 1 / w₁ 1) • w₁ := by rw [← smul_smul, ← h1]

/-! ### 2. Example 2: Topologically Trivial Haldane Model (`sec:trivial`) -/

/-- `2 × 2` tight-binding Bloch Hamiltonian `H(k)` of the trivial Haldane model from Example 2
(`sec:trivial`, `main.tex:2724-2727`) with `t₁ = 1` and `V₀ = 0.5`. -/
def example2H (k : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0.5 : ℂ), (1 : ℂ) * (1 + Complex.exp (-Complex.I * (⟪k, haldaneLattice.a₁⟫ : ℂ)) +
       Complex.exp (-Complex.I * (⟪k, haldaneLattice.a₂⟫ : ℂ)));
     (1 : ℂ) * (1 + Complex.exp (Complex.I * (⟪k, haldaneLattice.a₁⟫ : ℂ)) +
       Complex.exp (Complex.I * (⟪k, haldaneLattice.a₂⟫ : ℂ))), -(0.5 : ℂ)]

theorem example2H_def (k : EuclideanSpace ℝ (Fin 2)) :
    let V₀ : ℝ := 0.5
    let t₁ : ℂ := 1
    example2H k = !![(V₀ : ℂ), t₁ * (1 + Complex.exp (-Complex.I * (⟪k, haldaneLattice.a₁⟫ : ℂ)) +
        Complex.exp (-Complex.I * (⟪k, haldaneLattice.a₂⟫ : ℂ)));
      t₁ * (1 + Complex.exp (Complex.I * (⟪k, haldaneLattice.a₁⟫ : ℂ)) +
        Complex.exp (Complex.I * (⟪k, haldaneLattice.a₂⟫ : ℂ))), -(V₀ : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example2H]

private lemma example2H_eq_haldaneMatrix (k : EuclideanSpace ℝ (Fin 2)) :
    example2H k = haldaneMatrix (fun _ ↦ (0.5 : ℝ)) k := by
  simp only [example2H, one_mul, haldaneOffDiag_eq, haldaneOffDiagConj_eq, haldaneMatrix]
  norm_num

/-- Isolated top energy eigenvalue `E(k)` of `example2H k` (`sec:trivial`). -/
def example2E (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + (0.5 : ℝ) ^ 2)

theorem example2E_def (k : EuclideanSpace ℝ (Fin 2)) :
    example2E k =
      Real.sqrt ((1 + Real.cos ⟪k, haldaneLattice.a₁⟫ + Real.cos ⟪k, haldaneLattice.a₂⟫) ^ 2 +
        (Real.sin ⟪k, haldaneLattice.a₁⟫ + Real.sin ⟪k, haldaneLattice.a₂⟫) ^ 2 +
        (0.5 : ℝ) ^ 2) := by
  rw [example2E, haldaneD1_def, haldaneD2_def]

private lemma example2E_ge (k : EuclideanSpace ℝ (Fin 2)) : (0.5 : ℝ) ≤ example2E k := by
  have hsq : (0.5 : ℝ) ^ 2 ≤ haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + (0.5 : ℝ) ^ 2 := by
    have hnn : 0 ≤ haldaneD1 k ^ 2 + haldaneD2 k ^ 2 := by positivity
    linarith
  have hs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by norm_num)] at hs
  exact hs

/-- Simplicity of the isolated top band `example2E` of `example2H` everywhere on `ℝ²`. -/
theorem example2_isSimple (k : EuclideanSpace ℝ (Fin 2)) :
    (example2H k).IsGeomSimpleEigenvalue (example2E k : ℂ) := by
  rw [example2H_eq_haldaneMatrix, example2E]
  exact haldane_isSimple (by positivity)

private lemma example2_H_analytic : AnalyticOnNhd ℝ example2H Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun k ↦ 1 + Complex.exp (-Complex.I * (⟪k, haldaneLattice.a₁⟫ : ℂ)) +
      Complex.exp (-Complex.I * (⟪k, haldaneLattice.a₂⟫ : ℂ))) Set.univ :=
    (analyticOnNhd_const.add
      (analyticOnNhd_cexp_I_mul (analyticOnNhd_inner_const _) (-Complex.I))).add
      (analyticOnNhd_cexp_I_mul (analyticOnNhd_inner_const _) (-Complex.I))
  have h2 : AnalyticOnNhd ℝ (fun k ↦ 1 + Complex.exp (Complex.I * (⟪k, haldaneLattice.a₁⟫ : ℂ)) +
      Complex.exp (Complex.I * (⟪k, haldaneLattice.a₂⟫ : ℂ))) Set.univ :=
    (analyticOnNhd_const.add
      (analyticOnNhd_cexp_I_mul (analyticOnNhd_inner_const _) Complex.I)).add
      (analyticOnNhd_cexp_I_mul (analyticOnNhd_inner_const _) Complex.I)
  refine analyticOnNhd_matrix_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [example2H, Matrix.of_apply]
  · exact analyticOnNhd_const
  · exact analyticOnNhd_const.mul h1
  · exact analyticOnNhd_const.mul h2
  · exact analyticOnNhd_const

private lemma example2_H_periodic : haldaneLattice.IsReciprocalPeriodic example2H := by
  intro k m
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [example2H_eq_haldaneMatrix, haldaneMatrix, Matrix.of_apply,
      haldaneD1_periodic k m, haldaneD2_periodic k m]

/-- Isolated top-band `BlochBandModel` for Example 2 (`sec:trivial`). -/
def example2Model : BlochBandModel haldaneLattice (Fin 2) where
  H := example2H
  E := example2E
  H_analytic := example2_H_analytic
  H_periodic := example2_H_periodic
  H_hermitian := fun k ↦ by
    rw [example2H_eq_haldaneMatrix]; exact haldaneMatrix_isHermitian _ k
  E_continuous := by
    have heq : example2E = fun k ↦
        Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + (0.5 : ℝ) ^ 2) := rfl
    rw [heq]
    have hc1 : Continuous haldaneD1 := haldaneD1_analytic.continuous
    have hc2 : Continuous haldaneD2 := haldaneD2_analytic.continuous
    fun_prop
  E_periodic := fun k m ↦ by
    simp only [example2E, haldaneD1_periodic k m, haldaneD2_periodic k m]
  E_simple := example2_isSimple

theorem example2Model_H_def : example2Model.H = example2H := by rw [example2Model]

theorem example2Model_E_def : example2Model.E = example2E := by rw [example2Model]

/-- Example 2 satisfies time-reversal symmetry `H(-k) = \overline{H(k)}` (`sec:trivial`). -/
theorem example2_hasTRS : HasTRS example2Model.H := by
  rw [example2Model_H_def, hasTRS_iff]
  intro k
  have hd1 : haldaneD1 (-k) = haldaneD1 k := by
    simp [haldaneD1_def, inner_neg_left, Real.cos_neg]
  have hd2 : haldaneD2 (-k) = -haldaneD2 k := by
    simp only [haldaneD2_def, inner_neg_left, Real.sin_neg]; ring
  rw [example2H_eq_haldaneMatrix, example2H_eq_haldaneMatrix]
  ext i j
  rw [matConj_apply]
  fin_cases i <;> fin_cases j
  · change star ((0.5 : ℝ) : ℂ) = ((0.5 : ℝ) : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal]
  · change star ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) =
        (haldaneD1 (-k) : ℂ) - Complex.I * (haldaneD2 (-k) : ℂ)
    rw [hd1, hd2, Complex.star_def]
    simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  · change star ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) =
        (haldaneD1 (-k) : ℂ) + Complex.I * (haldaneD2 (-k) : ℂ)
    rw [hd1, hd2, Complex.star_def]
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  · change star (-((0.5 : ℝ) : ℂ)) = -((0.5 : ℝ) : ℂ)
    rw [Complex.star_def, map_neg, Complex.conj_ofReal]

/-- Because Example 2 has time-reversal symmetry, its first Chern number vanishes (`sec:trivial`).
-/
theorem example2_chern_eq_zero :
    firstChernNumberReal example2Model = 0 ∧
      firstChernNumber12 example2Model = 0 ∧ firstChernNumber example2Model = 0 :=
  firstChernNumber_trs_eq_zero example2Model example2_hasTRS

/-- Explicit global real-analytic `Λ*`-periodic Bloch frame and optimal Wannier gauge for
Example 2 (`sec:trivial`). -/
theorem example2_optimalWannier :
    ∃ u : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ,
      IsPeriodicAnalyticBlochFrame example2Model u ∧
        let u_opt := optimalWannierGauge haldaneLattice u
        IsPeriodicAnalyticBlochFrame example2Model u_opt ∧
          (∀ k, div2D (berryConnection u_opt) k = 0) ∧
          wannierCenter haldaneLattice u_opt =
            helmholtzHarmonicPart haldaneLattice (berryConnection u) ∧
          (∀ v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ,
            IsPeriodicAnalyticBlochFrame example2Model v →
            wannierVariance haldaneLattice u_opt ≤ wannierVariance haldaneLattice v) := by
  let v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ := fun k ↦
    ![(example2Model.E k + (0.5 : ℝ) : ℂ), (haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)]
  let normSq : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦
    2 * example2Model.E k * (example2Model.E k + (0.5 : ℝ))
  let u : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ := fun k ↦ (Real.sqrt (normSq k))⁻¹ • v k
  have hE_ge : ∀ k, (0.5 : ℝ) ≤ example2Model.E k := fun k ↦ by
    rw [example2Model_E_def]; exact example2E_ge k
  have hnormSq_pos : ∀ k, 0 < normSq k := fun k ↦ by
    dsimp only [normSq]
    have h1 := hE_ge k
    positivity
  have hnormSq_an : AnalyticOnNhd ℝ normSq Set.univ := fun k hk ↦ by
    have heq : normSq = fun y ↦ 2 * example2Model.E y * (example2Model.E y + (0.5 : ℝ)) := rfl
    rw [heq]
    exact (analyticAt_const.mul (example2Model.E_analyticOnNhd k hk)).mul
      ((example2Model.E_analyticOnNhd k hk).add analyticAt_const)
  have hv_an : AnalyticOnNhd ℝ v Set.univ := fun k hk ↦ by
    have h0 : AnalyticAt ℝ (fun y ↦ ((example2Model.E y + (0.5 : ℝ) : ℝ) : ℂ)) k :=
      (Complex.ofRealCLM.analyticAt _).comp
        ((example2Model.E_analyticOnNhd k hk).add analyticAt_const)
    have h1 : AnalyticAt ℝ (fun y ↦ (haldaneD1 y : ℂ) + Complex.I * (haldaneD2 y : ℂ)) k :=
      ((Complex.ofRealCLM.analyticAt _).comp (haldaneD1_analytic k hk)).add
        (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (haldaneD2_analytic k hk)))
    have heq : v = fun y ↦
        ((example2Model.E y + (0.5 : ℝ) : ℝ) : ℂ) • ![1, 0] +
        ((haldaneD1 y : ℂ) + Complex.I * (haldaneD2 y : ℂ)) • ![0, 1] := by
      ext y i; fin_cases i <;> simp [v]
    rw [heq]
    exact (h0.smul analyticAt_const).add (h1.smul analyticAt_const)
  have hscale_an : AnalyticOnNhd ℝ (fun k ↦ (Real.sqrt (normSq k))⁻¹) Set.univ :=
    analyticOnNhd_inv_sqrt hnormSq_an (fun k _ ↦ hnormSq_pos k)
  have hu_an : AnalyticOnNhd ℝ u Set.univ := fun k hk ↦ by
    change AnalyticAt ℝ (fun y ↦ (((Real.sqrt (normSq y))⁻¹ : ℝ) : ℂ) • v y) k
    exact ((Complex.ofRealCLM.analyticAt _).comp (hscale_an k hk)).smul (hv_an k hk)
  have hv_per : haldaneLattice.IsReciprocalPeriodic v := fun k m ↦ by
    ext i; fin_cases i
    · simp [v, example2Model.E_periodic k m]
    · simp [v, haldaneD1_periodic k m, haldaneD2_periodic k m]
  have hu_per : haldaneLattice.IsReciprocalPeriodic u := fun k m ↦ by
    simp only [u, normSq, example2Model.E_periodic k m, hv_per k m]
  have hu_frame : IsBlochFrame example2Model u Set.univ :=
    (isBlochFrame_iff example2Model u Set.univ).mpr fun k _ ↦ by
      have hv_eig : example2Model.H k *ᵥ v k = (example2Model.E k : ℂ) • v k := by
        dsimp only [v]
        rw [example2Model_H_def, example2Model_E_def, example2H_eq_haldaneMatrix, example2E]
        simpa using haldane_vPlus_eig (fun _ ↦ (0.5 : ℝ)) k
      have hsq : example2Model.E k ^ 2 = haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + (0.5 : ℝ) ^ 2 := by
        rw [example2Model_E_def, example2E]
        exact Real.sq_sqrt (by positivity)
      have hv_norm : star (v k) ⬝ᵥ v k = (normSq k : ℂ) := by
        simp only [v, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hc : star ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) *
            ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) =
            ((haldaneD1 k ^ 2 + haldaneD2 k ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def]
          simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
          push_cast
          linear_combination -((haldaneD2 k : ℂ) ^ 2) * Complex.I_sq
        have hst : star ((example2Model.E k : ℂ) + ((0.5 : ℝ) : ℂ)) =
            (example2Model.E k : ℂ) + ((0.5 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_add, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_add]
        have hsqc : (example2Model.E k : ℂ) ^ 2 =
            (haldaneD1 k : ℂ) ^ 2 + (haldaneD2 k : ℂ) ^ 2 + (1 / 4 : ℂ) := by
          have h0 : example2Model.E k ^ 2 = haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + 1 / 4 := by
            linarith [hsq]
          have h1 := congrArg (fun r : ℝ ↦ (r : ℂ)) h0
          push_cast at h1
          exact h1
        rw [hc, hst]
        dsimp only [normSq]
        push_cast
        norm_num
        linear_combination -hsqc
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
          _ = (((Real.sqrt (normSq k)) ^ 2)⁻¹ : ℂ) * (normSq k : ℂ) := by rw [hcc, hv_norm]
          _ = 1 := by
              norm_cast
              rw [Real.sq_sqrt (hnormSq_pos k).le, inv_mul_cancel₀ (hnormSq_pos k).ne']
  have hu_pab : IsPeriodicAnalyticBlochFrame example2Model u :=
    (isPeriodicAnalyticBlochFrame_iff example2Model u).mpr ⟨hu_an, hu_per, hu_frame⟩
  have hopt := optimalWannierGauge_spec example2Model hu_pab
  exact ⟨u, hu_pab, hopt.2.1, hopt.2.2.1.2, hopt.2.2.2.1, fun w hw ↦ (hopt.2.2.2.2.2 w hw).1⟩

/-- Because Example 2 satisfies time-reversal symmetry, Stage 3 constructs a global optimal
real-analytic $\Lambda^*$-periodic Bloch frame whose Wannier functions are real-valued
(`sec:real`, `sec:trivial`). -/
theorem example2_real_optimalWannier :
    ∃ u_opt : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ,
      IsPeriodicAnalyticBlochFrame example2Model u_opt ∧
        (∀ k, div2D (berryConnection u_opt) k = 0) ∧
        (∀ (φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (R : Fin 2 → ℤ)
            (r : EuclideanSpace ℝ (Fin 2)),
          (wannierFunction haldaneLattice u_opt φ R r).im = 0) := by
  obtain ⟨u_opt, hu_pab, hdiv, _, _, _, _, hwf⟩ :=
    exists_real_optimal_wannier_frame_of_hasTRS example2Model example2_hasTRS
  exact ⟨u_opt, hu_pab, hdiv, hwf⟩

end Papers.arxiv_2502_08641
