module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2506_16420.SymplecticPerturbation
import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_16420.WilliamsonNormalForm
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# First-Order Derivative of Nondegenerate Symplectic Eigenvalues

Two-sided real-analytic first-order perturbation theory for the symplectic eigenvalues of
`\mathrm{blockDiag}(A_+(\eta), A_-(\eta))` when `A_\pm(0) = \mathrm{diag}(\omega_0)` has
distinct positive diagonal entries (`arXiv:2506.16420v2`, Appendix A.3), under standard Lean
axioms.

## Main declarations

* `symplecticEigenvalues_nondegenerate_hasDerivAt`: local positive definiteness and exact
  first derivative `(\dot{A}_+(0)_{kk} + \dot{A}_-(0)_{kk}) / 2` of each symplectic eigenvalue
  branch `k` around `\eta = 0`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.2
  (lines 809–810) and Appendix A.3 (lines 1154–1211).

## Formalization Notes

None.
-/

public section
open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius MatrixOrder
noncomputable section

namespace Papers.arxiv_2506_16420

private theorem taylor_order_two_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' f'' : ℝ → F} {r C : ℝ} (_hr : 0 < r) (hC : 0 ≤ C)
    (hf : ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt f' (f'' t) t)
    (hbd : ∀ t ∈ Metric.ball (0 : ℝ) r, ‖f'' t‖ ≤ C) :
    ∀ η ∈ Metric.ball (0 : ℝ) r, ‖f η - (f 0 + η • f' 0)‖ ≤ C * η ^ 2 := by
  intro η hη
  have hη_abs : |η| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hη
  let s : Set ℝ := Set.Icc (min 0 η) (max 0 η)
  have hs_sub : s ⊆ Metric.ball (0 : ℝ) r := fun t ht ↦ by
    dsimp only [s] at ht
    have htabs : |t| ≤ |η| := by
      rcases le_total 0 η with h0η | hη0
      · rw [min_eq_left h0η, max_eq_right h0η] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg h0η]; exact ht.2
      · rw [min_eq_right hη0, max_eq_left hη0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hη0]; linarith [ht.1]
    simpa [Metric.mem_ball, Real.dist_eq] using lt_of_le_of_lt htabs hη_abs
  have hf'_diff : ∀ t ∈ s, DifferentiableAt ℝ f' t := fun t ht ↦
    (hf' t (hs_sub ht)).differentiableAt
  have hf'_bd : ∀ t ∈ s, ‖deriv f' t‖ ≤ C := fun t ht ↦ by
    rw [(hf' t (hs_sub ht)).deriv]; exact hbd t (hs_sub ht)
  have hf'_mvt : ∀ t ∈ s, ‖f' t - f' 0‖ ≤ C * |η| := fun t ht ↦ by
    have hm := (convex_Icc (min 0 η) (max 0 η)).norm_image_sub_le_of_norm_deriv_le
      hf'_diff hf'_bd (⟨min_le_left 0 η, le_max_left 0 η⟩ : (0 : ℝ) ∈ s) ht
    dsimp only [s] at ht
    have htabs' : |t| ≤ |η| := by
      rcases le_total 0 η with h0η | hη0
      · rw [min_eq_left h0η, max_eq_right h0η] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg h0η]; exact ht.2
      · rw [min_eq_right hη0, max_eq_left hη0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hη0]; linarith [ht.1]
    refine hm.trans ?_
    simpa [Real.norm_eq_abs, sub_zero] using mul_le_mul_of_nonneg_left htabs' hC
  let g : ℝ → F := fun t ↦ f t - (f 0 + t • f' 0)
  have hg_deriv : ∀ t ∈ s, HasDerivAt g (f' t - f' 0) t := fun t ht ↦ by
    have h1 := (hasDerivAt_id t).smul_const (f' 0)
    rw [one_smul] at h1
    exact (hf t (hs_sub ht)).sub (h1.const_add (f 0))
  have hg_diff : ∀ t ∈ s, DifferentiableAt ℝ g t := fun t ht ↦ (hg_deriv t ht).differentiableAt
  have hg_bd : ∀ t ∈ s, ‖deriv g t‖ ≤ C * |η| := fun t ht ↦ by
    rw [(hg_deriv t ht).deriv]; exact hf'_mvt t ht
  have hm := (convex_Icc (min 0 η) (max 0 η)).norm_image_sub_le_of_norm_deriv_le
    hg_diff hg_bd (⟨min_le_left 0 η, le_max_left 0 η⟩ : (0 : ℝ) ∈ s)
    (⟨min_le_right 0 η, le_max_right 0 η⟩ : η ∈ s)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero, mul_assoc, ← sq, sq_abs] at hm
  exact hm

private theorem analyticAt_taylor_order_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ → F} (hf : AnalyticAt ℝ f 0) :
    ∃ K > 0, ∃ δ > 0, ∀ η ∈ Metric.ball (0 : ℝ) δ,
      ‖f η - (f 0 + η • deriv f 0)‖ ≤ K * η ^ 2 := by
  obtain ⟨r₁, hr₁, hball₁⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hball₂⟩ := hf.deriv.exists_ball_analyticOnNhd
  have hcont : ContinuousAt (fun t ↦ ‖deriv (deriv f) t‖) 0 := hf.deriv.deriv.continuousAt.norm
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (gt_mem_nhds (lt_add_one ‖deriv (deriv f) 0‖)))
  let K : ℝ := ‖deriv (deriv f) 0‖ + 1
  let δ : ℝ := min r₁ (min r₂ r₃)
  refine ⟨K, by positivity, δ, lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  refine taylor_order_two_of_hasDerivAt (lt_min hr₁ (lt_min hr₂ hr₃)) (by positivity)
    (fun t ht ↦
      (hball₁ t (Metric.ball_subset_ball (min_le_left _ _) ht)).differentiableAt.hasDerivAt)
    (fun t ht ↦ (hball₂ t (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_left _ _)) ht)).differentiableAt.hasDerivAt)
    (fun t ht ↦ (hball₃ (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _)) ht)).le)

private theorem exp_smul_taylor_order_two {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    ∃ K > 0, ∀ η ∈ Metric.ball (0 : ℝ) 1,
      ‖NormedSpace.exp (η • S) - (1 + η • S)‖ ≤ K * η ^ 2 := by
  let f'' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ NormedSpace.exp (t • S) * S * S
  have hf''_cont : Continuous f'' :=
    ((differentiable_exp_smul_const (𝕂 := ℝ) S).continuous.mul continuous_const).mul
      continuous_const
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hf''_cont.norm.continuousOn
  let K : ℝ := max C 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K, hK, fun η hη ↦ ?_⟩
  have hres := taylor_order_two_of_hasDerivAt zero_lt_one hK.le
    (fun t _ ↦ hasDerivAt_exp_smul_const S t)
    (fun t _ ↦ (hasDerivAt_exp_smul_const S t).mul_const S)
    (fun t ht ↦ by
      have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := by
        have ht' : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      exact (hC ⟨t, hmem, rfl⟩).trans (le_max_left _ _))
    η hη
  rwa [zero_smul, NormedSpace.exp_zero, one_mul] at hres

private theorem prod2_taylor_order_two {n : ℕ} {f g : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {F₀ F₁ G₀ G₁ : Matrix (Fin n) (Fin n) ℝ} {Kf Kg δ : ℝ}
    (hKf : 0 ≤ Kf) (hKg : 0 ≤ Kg) (_hδ : 0 < δ)
    (hf : ∀ η ∈ Set.Ico 0 δ, ‖f η - (F₀ + η • F₁)‖ ≤ Kf * η ^ 2)
    (hg : ∀ η ∈ Set.Ico 0 δ, ‖g η - (G₀ + η • G₁)‖ ≤ Kg * η ^ 2) :
    ∃ K > 0, ∀ η ∈ Set.Ico 0 (min δ 1),
      ‖f η * g η - (F₀ * G₀ + η • (F₁ * G₀ + F₀ * G₁))‖ ≤ K * η ^ 2 := by
  let BF : ℝ := ‖F₀‖ + ‖F₁‖
  let BG : ℝ := ‖G₀‖ + ‖G₁‖ + Kg
  let K : ℝ := Kf * BG + BF * Kg + ‖F₁ * G₁‖ + 1
  refine ⟨K, by positivity, fun η hη ↦ ?_⟩
  have hη0 : 0 ≤ η := hη.1
  have hη1 : η ≤ 1 := (lt_of_lt_of_le hη.2 (min_le_right _ _)).le
  have hηδ : η ∈ Set.Ico 0 δ := ⟨hη0, lt_of_lt_of_le hη.2 (min_le_left _ _)⟩
  have hη2 : η ^ 2 ≤ 1 := by nlinarith
  have hf_est := hf η hηδ
  have hg_est := hg η hηδ
  have hF1 : ‖F₀ + η • F₁‖ ≤ BF := by
    have hsm : ‖η • F₁‖ ≤ ‖F₁‖ := by
      rw [norm_smul, Real.norm_of_nonneg hη0]; exact mul_le_of_le_one_left (norm_nonneg _) hη1
    exact (norm_add_le _ _).trans (add_le_add le_rfl hsm)
  have hG1 : ‖G₀ + η • G₁‖ ≤ ‖G₀‖ + ‖G₁‖ := by
    have hsm : ‖η • G₁‖ ≤ ‖G₁‖ := by
      rw [norm_smul, Real.norm_of_nonneg hη0]; exact mul_le_of_le_one_left (norm_nonneg _) hη1
    exact (norm_add_le _ _).trans (add_le_add le_rfl hsm)
  have hg_norm : ‖g η‖ ≤ BG := by
    have h1 : ‖g η‖ ≤ ‖g η - (G₀ + η • G₁)‖ + ‖G₀ + η • G₁‖ := by
      simpa using norm_add_le (g η - (G₀ + η • G₁)) (G₀ + η • G₁)
    have hkg : Kg * η ^ 2 ≤ Kg := mul_le_of_le_one_right hKg hη2
    dsimp [BG]; linarith
  have hdecomp : f η * g η - (F₀ * G₀ + η • (F₁ * G₀ + F₀ * G₁)) =
      (f η - (F₀ + η • F₁)) * g η + (F₀ + η • F₁) * (g η - (G₀ + η • G₁)) +
        η ^ 2 • (F₁ * G₁) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_add, ← sq]
    abel
  have h1 : ‖(f η - (F₀ + η • F₁)) * g η‖ ≤ Kf * BG * η ^ 2 := by
    calc ‖(f η - (F₀ + η • F₁)) * g η‖
        ≤ ‖f η - (F₀ + η • F₁)‖ * ‖g η‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (Kf * η ^ 2) * BG := mul_le_mul hf_est hg_norm (norm_nonneg _) (by positivity)
      _ = Kf * BG * η ^ 2 := by ring
  have h2 : ‖(F₀ + η • F₁) * (g η - (G₀ + η • G₁))‖ ≤ BF * Kg * η ^ 2 := by
    calc ‖(F₀ + η • F₁) * (g η - (G₀ + η • G₁))‖
        ≤ ‖F₀ + η • F₁‖ * ‖g η - (G₀ + η • G₁)‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ BF * (Kg * η ^ 2) := mul_le_mul hF1 hg_est (norm_nonneg _) (by positivity)
      _ = BF * Kg * η ^ 2 := by ring
  have h3 : ‖η ^ 2 • (F₁ * G₁)‖ = ‖F₁ * G₁‖ * η ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg η), mul_comm]
  rw [hdecomp]
  calc ‖(f η - (F₀ + η • F₁)) * g η + (F₀ + η • F₁) * (g η - (G₀ + η • G₁)) +
          η ^ 2 • (F₁ * G₁)‖
      ≤ ‖(f η - (F₀ + η • F₁)) * g η + (F₀ + η • F₁) * (g η - (G₀ + η • G₁))‖ +
          ‖η ^ 2 • (F₁ * G₁)‖ := norm_add_le _ _
    _ ≤ (‖(f η - (F₀ + η • F₁)) * g η‖ + ‖(F₀ + η • F₁) * (g η - (G₀ + η • G₁))‖) +
          ‖η ^ 2 • (F₁ * G₁)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ Kf * BG * η ^ 2 + BF * Kg * η ^ 2 + ‖F₁ * G₁‖ * η ^ 2 := by linarith
    _ ≤ K * η ^ 2 := by
        dsimp [K]; nlinarith [sq_nonneg η]

private theorem prod3_taylor_order_two {n : ℕ} {f g h : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {F₀ F₁ G₀ G₁ H₀ H₁ : Matrix (Fin n) (Fin n) ℝ} {Kf Kg Kh δ : ℝ}
    (hKf : 0 ≤ Kf) (hKg : 0 ≤ Kg) (hKh : 0 ≤ Kh) (hδ : 0 < δ)
    (hf : ∀ η ∈ Set.Ico 0 δ, ‖f η - (F₀ + η • F₁)‖ ≤ Kf * η ^ 2)
    (hg : ∀ η ∈ Set.Ico 0 δ, ‖g η - (G₀ + η • G₁)‖ ≤ Kg * η ^ 2)
    (hh : ∀ η ∈ Set.Ico 0 δ, ‖h η - (H₀ + η • H₁)‖ ≤ Kh * η ^ 2) :
    ∃ K > 0, ∀ η ∈ Set.Ico 0 (min δ 1),
      ‖f η * g η * h η - (F₀ * G₀ * H₀ +
        η • (F₁ * G₀ * H₀ + F₀ * G₁ * H₀ + F₀ * G₀ * H₁))‖ ≤ K * η ^ 2 := by
  obtain ⟨K12, hK12, h12⟩ := prod2_taylor_order_two hKf hKg hδ hf hg
  have hδ1 : 0 < min δ 1 := lt_min hδ zero_lt_one
  obtain ⟨K, hK, h123⟩ := prod2_taylor_order_two hK12.le hKh hδ1 h12
    (fun η hη ↦ hh η ⟨hη.1, lt_of_lt_of_le hη.2 (min_le_left _ _)⟩)
  refine ⟨K, hK, fun η hη ↦ ?_⟩
  have hmin : min (min δ 1) 1 = min δ 1 := by simp
  rw [hmin] at h123
  simpa only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, add_assoc] using h123 η hη

private def nondegSqrtPert {n : ℕ} (ω₀ : Fin n → ℝ) (Bplus : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p q ↦ Bplus p q / (Real.sqrt (ω₀ p) + Real.sqrt (ω₀ q))

private def nondegSandwichPert {n : ℕ} (ω₀ : Fin n → ℝ)
    (Bplus Bminus : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let S₀ := Matrix.diagonal (Real.sqrt ∘ ω₀)
  let Cplus := nondegSqrtPert ω₀ Bplus
  Cplus * Matrix.diagonal ω₀ * S₀ + S₀ * Bminus * S₀ + S₀ * Matrix.diagonal ω₀ * Cplus

private def nondegOmega1 {n : ℕ} (ω₀ : Fin n → ℝ)
    (Bplus Bminus : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let D := nondegSandwichPert ω₀ Bplus Bminus
  Matrix.of fun p q ↦ D p q / (Real.sqrt (ω₀ p ^ 2) + Real.sqrt (ω₀ q ^ 2))

private theorem nondegOmega1_transpose {n : ℕ} (ω₀ : Fin n → ℝ)
    {Bplus Bminus : Matrix (Fin n) (Fin n) ℝ} (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus) :
    (nondegOmega1 ω₀ Bplus Bminus)ᵀ = nondegOmega1 ω₀ Bplus Bminus := by
  have hC : (nondegSqrtPert ω₀ Bplus)ᵀ = nondegSqrtPert ω₀ Bplus := by
    ext p q
    have hbp : Bplus q p = Bplus p q := congrArg (fun M ↦ M p q) hBp
    simp only [nondegSqrtPert, Matrix.transpose_apply, Matrix.of_apply, hbp,
      add_comm (Real.sqrt (ω₀ q)) (Real.sqrt (ω₀ p))]
  have hD : (nondegSandwichPert ω₀ Bplus Bminus)ᵀ = nondegSandwichPert ω₀ Bplus Bminus := by
    dsimp only [nondegSandwichPert]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose,
      hC, hBm, Matrix.mul_assoc]
    abel
  ext p q
  have hdpq : nondegSandwichPert ω₀ Bplus Bminus q p = nondegSandwichPert ω₀ Bplus Bminus p q :=
    congrArg (fun M ↦ M p q) hD
  simp only [nondegOmega1, Matrix.transpose_apply, Matrix.of_apply, hdpq,
    add_comm (Real.sqrt (ω₀ q ^ 2)) (Real.sqrt (ω₀ p ^ 2))]

private theorem nondegOmega1_diag {n : ℕ} {ω₀ : Fin n → ℝ} (hω₀_pos : ∀ k, 0 < ω₀ k)
    (Bplus Bminus : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    nondegOmega1 ω₀ Bplus Bminus k k = (Bplus k k + Bminus k k) / 2 := by
  have hk : 0 < ω₀ k := hω₀_pos k
  set r := Real.sqrt (ω₀ k)
  have hr : 0 < r := Real.sqrt_pos.mpr hk
  have hsq : ω₀ k = r ^ 2 := (Real.sq_sqrt hk.le).symm
  have hCkk : nondegSqrtPert ω₀ Bplus k k = Bplus k k / (r + r) := rfl
  have hDkk : nondegSandwichPert ω₀ Bplus Bminus k k =
      nondegSqrtPert ω₀ Bplus k k * ω₀ k * r + r * Bminus k k * r +
        r * ω₀ k * nondegSqrtPert ω₀ Bplus k k := by
    dsimp only [nondegSandwichPert]
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, r]
  have h2r : r + r ≠ 0 := by linarith
  have h2r2 : r ^ 2 + r ^ 2 ≠ 0 := by positivity
  rw [show nondegOmega1 ω₀ Bplus Bminus k k =
      nondegSandwichPert ω₀ Bplus Bminus k k / (Real.sqrt (ω₀ k ^ 2) + Real.sqrt (ω₀ k ^ 2))
      from rfl,
    Real.sqrt_sq hk.le, hDkk, hCkk, hsq]
  field_simp [h2r, h2r2]
  ring

private theorem nondeg_sqrt_first_order {n : ℕ} (ω₀ : Fin n → ℝ) (hω₀_pos : ∀ k, 0 < ω₀ k)
    (Aplus Aminus : ℝ → Matrix (Fin n) (Fin n) ℝ) (Bplus Bminus : Matrix (Fin n) (Fin n) ℝ)
    (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus) {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hAp_symm : ∀ η ∈ Set.Ico 0 δ, (Aplus η)ᵀ = Aplus η)
    (hAm_symm : ∀ η ∈ Set.Ico 0 δ, (Aminus η)ᵀ = Aminus η)
    (hAp : ∀ η ∈ Set.Ico 0 δ, ‖Aplus η - (Matrix.diagonal ω₀ + η • Bplus)‖ ≤ K * η ^ 2)
    (hAm : ∀ η ∈ Set.Ico 0 δ, ‖Aminus η - (Matrix.diagonal ω₀ + η • Bminus)‖ ≤ K * η ^ 2) :
    ∃ K_Ω > 0, ∃ δ_Ω > 0, δ_Ω ≤ δ ∧ ∀ η ∈ Set.Ico 0 δ_Ω,
      (Aplus η).PosDef ∧ (Aminus η).PosDef ∧
      (CFC.sqrt (CFC.sqrt (Aplus η) * Aminus η * CFC.sqrt (Aplus η))).PosDef ∧
      ‖CFC.sqrt (CFC.sqrt (Aplus η) * Aminus η * CFC.sqrt (Aplus η)) -
        (Matrix.diagonal ω₀ + η • nondegOmega1 ω₀ Bplus Bminus)‖ ≤ K_Ω * η ^ 2 := by
  obtain ⟨Kp, hKp, δp, hδp_pos, hδp_le, hAp_sqrt⟩ :=
    cfc_sqrt_first_order_at_diagonal ω₀ hω₀_pos Bplus hBp Aplus hK hδ hAp_symm hAp
  obtain ⟨_, _, δm, hδm_pos, hδm_le, hAm_sqrt⟩ :=
    cfc_sqrt_first_order_at_diagonal ω₀ hω₀_pos Bminus hBm Aminus hK hδ hAm_symm hAm
  let δ₀ : ℝ := min δp δm
  have hδ₀_pos : 0 < δ₀ := lt_min hδp_pos hδm_pos
  have hδ₀_le : δ₀ ≤ δ := (min_le_left _ _).trans hδp_le
  let S₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (Real.sqrt ∘ ω₀)
  let D : Matrix (Fin n) (Fin n) ℝ := nondegSandwichPert ω₀ Bplus Bminus
  have hC_symm : (nondegSqrtPert ω₀ Bplus)ᵀ = nondegSqrtPert ω₀ Bplus := by
    ext p q
    have hbp : Bplus q p = Bplus p q := congrArg (fun M ↦ M p q) hBp
    simp only [nondegSqrtPert, Matrix.transpose_apply, Matrix.of_apply, hbp,
      add_comm (Real.sqrt (ω₀ q)) (Real.sqrt (ω₀ p))]
  have hD_symm : Dᵀ = D := by
    dsimp only [D, nondegSandwichPert]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose,
      hC_symm, hBm, Matrix.mul_assoc]
    abel
  have hS₀_sq_diag : S₀ * Matrix.diagonal ω₀ * S₀ = Matrix.diagonal (fun k ↦ ω₀ k ^ 2) := by
    simp only [S₀, Matrix.diagonal_mul_diagonal]
    congr 1; ext k; rw [Function.comp_apply, mul_right_comm,
      Real.mul_self_sqrt (hω₀_pos k).le, sq]
  let W : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun η ↦ CFC.sqrt (Aplus η) * Aminus η * CFC.sqrt (Aplus η)
  obtain ⟨KW, hKW, hW_est0⟩ := prod3_taylor_order_two (f := fun η ↦ CFC.sqrt (Aplus η))
    (g := Aminus) (h := fun η ↦ CFC.sqrt (Aplus η)) hKp.le hK.le hKp.le hδ₀_pos
    (fun η hη ↦ (hAp_sqrt η ⟨hη.1, lt_of_lt_of_le hη.2 (min_le_left _ _)⟩).2)
    (fun η hη ↦ hAm η ⟨hη.1, lt_of_lt_of_le hη.2 hδ₀_le⟩)
    (fun η hη ↦ (hAp_sqrt η ⟨hη.1, lt_of_lt_of_le hη.2 (min_le_left _ _)⟩).2)
  let δ₁ : ℝ := min δ₀ 1
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos zero_lt_one
  have hδ₁_le : δ₁ ≤ δ := (min_le_left _ _).trans hδ₀_le
  have hW_symm : ∀ η ∈ Set.Ico 0 δ₁, (W η)ᵀ = W η := fun η hη ↦ by
    have hηδ : η ∈ Set.Ico 0 δ := ⟨hη.1, lt_of_lt_of_le hη.2 hδ₁_le⟩
    have hSp : (CFC.sqrt (Aplus η))ᵀ = CFC.sqrt (Aplus η) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aplus η))).isHermitian.eq
    dsimp [W]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hSp, hAm_symm η hηδ, Matrix.mul_assoc]
  have hW_est : ∀ η ∈ Set.Ico 0 δ₁,
      ‖W η - (Matrix.diagonal (fun k ↦ ω₀ k ^ 2) + η • D)‖ ≤ KW * η ^ 2 := fun η hη ↦ by
    have he := hW_est0 η hη
    rwa [hS₀_sq_diag] at he
  obtain ⟨K_Ω, hK_Ω, δ_Ω, hδ_Ω_pos, hδ_Ω_le, hW_sqrt⟩ :=
    cfc_sqrt_first_order_at_diagonal (fun k ↦ ω₀ k ^ 2)
      (fun k ↦ sq_pos_of_pos (hω₀_pos k)) D hD_symm W hKW hδ₁_pos hW_symm hW_est
  have hrt : (Real.sqrt ∘ fun k ↦ ω₀ k ^ 2) = ω₀ := by
    ext j; exact Real.sqrt_sq (hω₀_pos j).le
  refine ⟨K_Ω, hK_Ω, δ_Ω, hδ_Ω_pos, hδ_Ω_le.trans hδ₁_le, fun η hη ↦ ?_⟩
  have hη₁ : η ∈ Set.Ico 0 δ₁ := ⟨hη.1, lt_of_lt_of_le hη.2 hδ_Ω_le⟩
  have hη₀ : η ∈ Set.Ico 0 δ₀ := ⟨hη.1, lt_of_lt_of_le hη₁.2 (min_le_left _ _)⟩
  have hAp_pos : (Aplus η).PosDef :=
    (hAp_sqrt η ⟨hη.1, lt_of_lt_of_le hη₀.2 (min_le_left _ _)⟩).1
  have hAm_pos : (Aminus η).PosDef :=
    (hAm_sqrt η ⟨hη.1, lt_of_lt_of_le hη₀.2 (min_le_right _ _)⟩).1
  obtain ⟨hW_pos, hW_err⟩ := hW_sqrt η hη
  have hΩ_pos : (CFC.sqrt (W η)).PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.sqrt (W η) hW_pos.isStrictlyPositive)
  refine ⟨hAp_pos, hAm_pos, hΩ_pos, ?_⟩
  rwa [hrt] at hW_err

private theorem nondeg_weyl_step {n : ℕ} {Aplus Aminus Ωtilde U D_pert : Matrix (Fin n) (Fin n) ℝ}
    (hΩ_herm : Ωtilde.IsHermitian)
    (hM_spec : ∀ hM : (Matrix.fromBlocks Aplus 0 0 Aminus).PosDef,
      ∃ V : Matrix (Fin n) (Fin n) ℝ,
        Vᵀ * V = 1 ∧ Vᵀ * Ωtilde * V = Matrix.diagonal hM.symplecticEigenvalues)
    (hM_pos : (Matrix.fromBlocks Aplus 0 0 Aminus).PosDef) (hUTU : Uᵀ * U = 1)
    (d_pert : Fin n → ℝ) (hd_mono : Monotone d_pert) (hD_eq : D_pert = Matrix.diagonal d_pert)
    {K_rot η : ℝ} (hrot_err : ‖Uᵀ * Ωtilde * U - D_pert‖ ≤ K_rot * η ^ 2) :
    ∀ k : Fin n, |hM_pos.symplecticEigenvalues k - d_pert k| ≤ (n : ℝ) * (K_rot * η ^ 2) := by
  intro k
  obtain ⟨V, hVo, hVd⟩ := hM_spec hM_pos
  have hrot_herm : (Uᵀ * Ωtilde * U).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul U hΩ_herm
  have hD_pert_herm : D_pert.IsHermitian := by
    rw [hD_eq, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose]
  have hD_symp_herm : (Matrix.diagonal hM_pos.symplecticEigenvalues).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have heig_symp_eq : hM_pos.symplecticEigenvalues k =
      hrot_herm.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm k) := by
    have h1 : hD_symp_herm.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm k) =
        hM_pos.symplecticEigenvalues k := by
      rw [Matrix.IsHermitian.eigenvaluesInc_diagonal hM_pos.symplecticEigenvalues_mono hD_symp_herm]
      simp
    have h2 := Matrix.IsHermitian.eigenvaluesInc_congr
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hVd.symm)
      hD_symp_herm (Matrix.isHermitian_conjTranspose_mul_mul V hΩ_herm)
    have h3 := Matrix.IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hΩ_herm
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hVo)
      (Fin.cast (Fintype.card_fin n).symm k)
    have h4 := Matrix.IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hΩ_herm
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUTU)
      (Fin.cast (Fintype.card_fin n).symm k)
    have h5 := Matrix.IsHermitian.eigenvaluesInc_congr
      (by simp [Matrix.conjTranspose_eq_transpose_of_trivial]) hrot_herm
      (Matrix.isHermitian_conjTranspose_mul_mul U hΩ_herm)
    rw [← h1, congrFun h2 _, h3, ← h4, congrFun h5 _]
  have heig_pert_eq : hD_pert_herm.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm k) =
      d_pert k := by
    have hDdiag : (Matrix.diagonal d_pert).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.diagonal_transpose]
    have hcon := Matrix.IsHermitian.eigenvaluesInc_congr hD_eq hD_pert_herm hDdiag
    rw [congrFun hcon _, Matrix.IsHermitian.eigenvaluesInc_diagonal hd_mono hDdiag]
    simp
  have hweyl := Matrix.IsHermitian.abs_eigenvalues₀_sub_le_of_entry_le hrot_herm hD_pert_herm
    (ε := ‖Uᵀ * Ωtilde * U - D_pert‖)
    (fun i j ↦ Matrix.norm_apply_le_frobenius_norm (Uᵀ * Ωtilde * U - D_pert) i j)
    ((Fin.cast (Fintype.card_fin n).symm k).rev)
  rw [← Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀ hrot_herm,
    ← Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀ hD_pert_herm, Fin.rev_rev,
    ← heig_symp_eq, heig_pert_eq, Fintype.card_fin] at hweyl
  exact hweyl.trans (mul_le_mul_of_nonneg_left hrot_err (Nat.cast_nonneg n))

private theorem symplecticEigenvalues_nondegenerate_right {n : ℕ} (ω₀ : Fin n → ℝ)
    (hω₀_pos : ∀ k, 0 < ω₀ k) (hω₀_mono : StrictMono ω₀)
    (Aplus Aminus : ℝ → Matrix (Fin n) (Fin n) ℝ) (Bplus Bminus : Matrix (Fin n) (Fin n) ℝ)
    (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus) {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hAp_symm : ∀ η ∈ Set.Ico 0 δ, (Aplus η)ᵀ = Aplus η)
    (hAm_symm : ∀ η ∈ Set.Ico 0 δ, (Aminus η)ᵀ = Aminus η)
    (hAp : ∀ η ∈ Set.Ico 0 δ, ‖Aplus η - (Matrix.diagonal ω₀ + η • Bplus)‖ ≤ K * η ^ 2)
    (hAm : ∀ η ∈ Set.Ico 0 δ, ‖Aminus η - (Matrix.diagonal ω₀ + η • Bminus)‖ ≤ K * η ^ 2) :
    ∃ K_eig > 0, ∃ δ_eig > 0, δ_eig ≤ δ ∧ ∀ η ∈ Set.Ico 0 δ_eig,
      ∃ hM : (Matrix.fromBlocks (Aplus η) 0 0 (Aminus η)).PosDef,
        ∀ k : Fin n,
          |hM.symplecticEigenvalues k - (ω₀ k + η * ((Bplus k k + Bminus k k) / 2))| ≤
            K_eig * η ^ 2 := by
  obtain ⟨K_Ω, hK_Ω, δ_Ω, hδ_Ω_pos, hδ_Ω_le, hW_data⟩ :=
    nondeg_sqrt_first_order ω₀ hω₀_pos Aplus Aminus Bplus Bminus hBp hBm hK hδ
      hAp_symm hAm_symm hAp hAm
  let Ω₁ : Matrix (Fin n) (Fin n) ℝ := nondegOmega1 ω₀ Bplus Bminus
  have hΩ₁_symm : Ω₁ᵀ = Ω₁ := nondegOmega1_transpose ω₀ hBp hBm
  have hΩ₁_diag : ∀ k, Ω₁ k k = (Bplus k k + Bminus k k) / 2 :=
    nondegOmega1_diag hω₀_pos Bplus Bminus
  let S : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun p q ↦ if p = q then 0 else Ω₁ p q / (ω₀ q - ω₀ p)
  have hS_skew : Sᵀ = -S := by
    ext p q
    have hω : Ω₁ q p = Ω₁ p q := congrArg (fun M ↦ M p q) hΩ₁_symm
    by_cases hpq : p = q
    · subst hpq; simp [S]
    · simp only [S, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, hpq, Ne.symm hpq,
        ↓reduceIte, hω]
      rw [show Ω₁ p q / (ω₀ p - ω₀ q) = -(Ω₁ p q / (ω₀ q - ω₀ p)) by rw [← div_neg, neg_sub]]
  obtain ⟨KU, hKU_pos, hU_exp⟩ := exp_smul_taylor_order_two S
  obtain ⟨KUT, hKUT_pos, hUT_exp⟩ := exp_smul_taylor_order_two (-S)
  have hω_ev : ∀ᶠ η : ℝ in 𝓝 0, ∀ k l : Fin n, k < l →
      ω₀ k + η * Ω₁ k k < ω₀ l + η * Ω₁ l l := by
    rw [Filter.eventually_all]; intro k; rw [Filter.eventually_all]; intro l
    by_cases hkl : k < l
    · have hc : ContinuousAt (fun η : ℝ ↦ (ω₀ l + η * Ω₁ l l) - (ω₀ k + η * Ω₁ k k)) 0 :=
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).sub
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
      have hpos : 0 < (fun η : ℝ ↦ (ω₀ l + η * Ω₁ l l) - (ω₀ k + η * Ω₁ k k)) 0 := by
        simpa using sub_pos.mpr (hω₀_mono hkl)
      filter_upwards [hc.eventually (lt_mem_nhds hpos)] with η hη _
      linarith
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hkl
  obtain ⟨δ_ord, hδ_ord_pos, hord_ball⟩ := Metric.mem_nhds_iff.mp hω_ev
  let δ_rot_src : ℝ := min δ_Ω (min 1 δ_ord)
  have hδ_rs_pos : 0 < δ_rot_src := lt_min hδ_Ω_pos (lt_min zero_lt_one hδ_ord_pos)
  obtain ⟨K_rot, hK_rot, hrot_est0⟩ := prod3_taylor_order_two
    (f := fun η ↦ (NormedSpace.exp (η • S))ᵀ)
    (g := fun η ↦ CFC.sqrt (CFC.sqrt (Aplus η) * Aminus η * CFC.sqrt (Aplus η)))
    (h := fun η ↦ NormedSpace.exp (η • S))
    (F₀ := 1) (F₁ := -S) (G₀ := Matrix.diagonal ω₀) (G₁ := Ω₁) (H₀ := 1) (H₁ := S)
    hKUT_pos.le hK_Ω.le hKU_pos.le hδ_rs_pos
    (fun η hη ↦ by
      have h1 : η ∈ Metric.ball (0 : ℝ) 1 := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hη.1] using
          lt_of_lt_of_le hη.2 (min_le_right _ _ |>.trans (min_le_left _ _))
      rw [← Matrix.exp_transpose, Matrix.transpose_smul, hS_skew]
      exact hUT_exp η h1)
    (fun η hη ↦ (hW_data η ⟨hη.1, lt_of_lt_of_le hη.2 (min_le_left _ _)⟩).2.2.2)
    (fun η hη ↦ hU_exp η (by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hη.1] using
        lt_of_lt_of_le hη.2 (min_le_right _ _ |>.trans (min_le_left _ _))))
  let δ_eig : ℝ := min δ_rot_src 1
  have hδ_eig_pos : 0 < δ_eig := lt_min hδ_rs_pos zero_lt_one
  have hδ_eig_le : δ_eig ≤ δ := (min_le_left _ _).trans ((min_le_left _ _).trans hδ_Ω_le)
  have hdiag_cancel :
      (-S) * Matrix.diagonal ω₀ * 1 + 1 * Ω₁ * 1 + 1 * Matrix.diagonal ω₀ * S =
        Matrix.diagonal (fun j ↦ Ω₁ j j) := by
    ext p q
    simp only [Matrix.add_apply, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul,
      Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply, S,
      Matrix.of_apply]
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, zero_mul, neg_zero, mul_zero, zero_add, add_zero]
    · have hne : ω₀ q - ω₀ p ≠ 0 := sub_ne_zero.mpr (hω₀_mono.injective.ne (Ne.symm hpq))
      simp only [hpq, ↓reduceIte]
      rw [show -(Ω₁ p q / (ω₀ q - ω₀ p) * ω₀ q) + Ω₁ p q + ω₀ p * (Ω₁ p q / (ω₀ q - ω₀ p)) =
          Ω₁ p q - ((ω₀ q - ω₀ p) * Ω₁ p q / (ω₀ q - ω₀ p)) by ring,
        mul_div_cancel_left₀ _ hne, sub_self]
  let K_eig : ℝ := (n : ℝ) * K_rot + 1
  refine ⟨K_eig, by positivity, δ_eig, hδ_eig_pos, hδ_eig_le, fun η hη ↦ ?_⟩
  have hη0 : 0 ≤ η := hη.1
  have hη_rs : η ∈ Set.Ico 0 δ_rot_src := ⟨hη0, lt_of_lt_of_le hη.2 (min_le_left _ _)⟩
  have hη_ord : η ∈ Metric.ball (0 : ℝ) δ_ord := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hη0] using
      lt_of_lt_of_le hη_rs.2 ((min_le_right _ _).trans (min_le_right _ _))
  have hη_Ω : η ∈ Set.Ico 0 δ_Ω := ⟨hη0, lt_of_lt_of_le hη_rs.2 (min_le_left _ _)⟩
  obtain ⟨hAp_pos, hAm_pos, hΩ_pos, _⟩ := hW_data η hη_Ω
  obtain ⟨hM_pos, hM_spec⟩ := separable_hamiltonian_symplecticEigenvalues n hAp_pos hAm_pos
  let Ωtilde : Matrix (Fin n) (Fin n) ℝ :=
    CFC.sqrt (CFC.sqrt (Aplus η) * Aminus η * CFC.sqrt (Aplus η))
  have hΩ_herm : Ωtilde.IsHermitian := hΩ_pos.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (η • S)
  have hUT_eq : Uᵀ = NormedSpace.exp ((-η) • S) := by
    dsimp [U]; rw [← Matrix.exp_transpose, Matrix.transpose_smul, hS_skew, smul_neg, ← neg_smul]
  have hUTU : Uᵀ * U = 1 := by
    dsimp [U]
    rw [hUT_eq, ← Matrix.exp_add_of_commute _ _
        ((Commute.refl S).smul_left (-η) |>.smul_right η),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  let d_pert : Fin n → ℝ := fun j ↦ ω₀ j + η * Ω₁ j j
  let D_pert : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d_pert
  have hD_pert_eq : (1 : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal ω₀ * 1 +
      η • ((-S) * Matrix.diagonal ω₀ * 1 + 1 * Ω₁ * 1 + 1 * Matrix.diagonal ω₀ * S) = D_pert := by
    rw [hdiag_cancel, Matrix.one_mul, Matrix.mul_one]
    ext p q
    by_cases hpq : p = q <;>
      simp only [D_pert, d_pert, Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, hpq, ↓reduceIte, add_zero, mul_zero]
  have hrot_err : ‖Uᵀ * Ωtilde * U - D_pert‖ ≤ K_rot * η ^ 2 := by
    have he := hrot_est0 η hη
    rwa [hD_pert_eq] at he
  have hmono_pert : Monotone d_pert := fun a b hab ↦
    (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hord_ball hη_ord a b h).le)
  have hstep := nondeg_weyl_step hΩ_herm hM_spec hM_pos hUTU d_pert hmono_pert rfl hrot_err
  refine ⟨hM_pos, fun k ↦ ?_⟩
  have hk := hstep k
  rw [← hΩ₁_diag k]
  exact hk.trans (by dsimp [K_eig]; nlinarith [sq_nonneg η])

private theorem permMat_conj_diagonal {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → ℝ) :
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p q ↦ if σ q = p then 1 else 0
    Pᵀ * Matrix.diagonal d * P = Matrix.diagonal (d ∘ σ) := by
  intro P; ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, P, Matrix.of_apply,
    Function.comp_apply]
  rw [Finset.sum_eq_single (σ i) (fun x _ hx ↦ by
    rw [Finset.sum_eq_zero fun y _ ↦ by
      by_cases hyx : y = x <;> simp [hyx, Ne.symm hx], zero_mul])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
  rw [Finset.sum_eq_single (σ i) (fun k _ hk ↦ by simp [hk])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, σ.injective.ne (Ne.symm hij)]

private theorem deriv_transpose_eq_self_of_symm {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hf : AnalyticAt ℝ f 0) (hsymm : ∀ᶠ η in 𝓝 0, (f η)ᵀ = f η) :
    (deriv f 0)ᵀ = deriv f 0 := by
  let trCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
        map_smul' := Matrix.transpose_smul }
  have h1 : deriv (fun η ↦ (f η)ᵀ) 0 = (deriv f 0)ᵀ :=
    (trCLM.hasFDerivAt.comp_hasDerivAt 0 hf.differentiableAt.hasDerivAt).deriv
  have h2 : deriv (fun η ↦ (f η)ᵀ) 0 = deriv f 0 := Filter.EventuallyEq.deriv_eq hsymm
  exact h1.symm.trans h2

/-- Two-sided first-order derivative of the symplectic eigenvalues of
`\mathrm{blockDiag}(A_+(\eta), A_-(\eta))` around `\eta = 0` when
`A_\pm(0) = \mathrm{diag}(\omega_0)` has pairwise distinct strictly positive entries. -/
theorem symplecticEigenvalues_nondegenerate_hasDerivAt {n : ℕ} (ω₀ : Fin n → ℝ)
    (hω₀_pos : ∀ k, 0 < ω₀ k) (hω₀_inj : Function.Injective ω₀)
    (Aplus Aminus : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hAp_ana : AnalyticAt ℝ Aplus 0) (hAm_ana : AnalyticAt ℝ Aminus 0)
    (hAp_symm : ∀ᶠ η in 𝓝 0, (Aplus η)ᵀ = Aplus η)
    (hAm_symm : ∀ᶠ η in 𝓝 0, (Aminus η)ᵀ = Aminus η)
    (hAp0 : Aplus 0 = Matrix.diagonal ω₀) (hAm0 : Aminus 0 = Matrix.diagonal ω₀) :
    let σ := Tuple.sort ω₀
    ∃ freq : ℝ → Fin n → ℝ,
      (∀ᶠ η in 𝓝 (0 : ℝ),
        ∀ hM : (Matrix.fromBlocks (Aplus η) 0 0 (Aminus η)).PosDef,
          freq η = hM.symplecticEigenvalues) ∧
      (∀ᶠ η in 𝓝 (0 : ℝ), (Matrix.fromBlocks (Aplus η) 0 0 (Aminus η)).PosDef) ∧
      ∀ k : Fin n,
        freq 0 (σ.symm k) = ω₀ k ∧
        HasDerivAt (fun η ↦ freq η (σ.symm k))
          ((deriv Aplus 0 k k + deriv Aminus 0 k k) / 2) 0 := by
  classical
  intro σ
  let freq : ℝ → Fin n → ℝ := fun η idx ↦
    if h : (Matrix.fromBlocks (Aplus η) 0 0 (Aminus η)).PosDef then
      h.symplecticEigenvalues idx else 0
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p q ↦ if σ q = p then 1 else 0
  have hPT_P : Pᵀ * P = 1 := by
    simpa [P] using permMat_conj_diagonal σ 1
  have hP_PT : P * Pᵀ = 1 := mul_eq_one_comm.mp hPT_P
  let S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks P 0 0 P
  have hS_symp : S ∈ Matrix.symplecticGroup (Fin n) ℝ := by
    rw [SymplecticGroup.fromBlocks_mem_iff]; exact ⟨by simp, by simp, by simp [hPT_P]⟩
  let rotCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Pᵀ * M * P, map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun _ _ ↦ by simp }
  let Ap_rot : ℝ → Matrix (Fin n) (Fin n) ℝ := fun η ↦ rotCLM (Aplus η)
  let Am_rot : ℝ → Matrix (Fin n) (Fin n) ℝ := fun η ↦ rotCLM (Aminus η)
  have hAp_rot_ana : AnalyticAt ℝ Ap_rot 0 := (rotCLM.analyticAt _).comp hAp_ana
  have hAm_rot_ana : AnalyticAt ℝ Am_rot 0 := (rotCLM.analyticAt _).comp hAm_ana
  have hdAp_rot : deriv Ap_rot 0 = rotCLM (deriv Aplus 0) :=
    (rotCLM.hasFDerivAt.comp_hasDerivAt 0 hAp_ana.differentiableAt.hasDerivAt).deriv
  have hdAm_rot : deriv Am_rot 0 = rotCLM (deriv Aminus 0) :=
    (rotCLM.hasFDerivAt.comp_hasDerivAt 0 hAm_ana.differentiableAt.hasDerivAt).deriv
  have hAp_rot0 : Ap_rot 0 = Matrix.diagonal (ω₀ ∘ σ) := by
    change Pᵀ * Aplus 0 * P = _; rw [hAp0]; exact permMat_conj_diagonal σ ω₀
  have hAm_rot0 : Am_rot 0 = Matrix.diagonal (ω₀ ∘ σ) := by
    change Pᵀ * Aminus 0 * P = _; rw [hAm0]; exact permMat_conj_diagonal σ ω₀
  have hω_pos' : ∀ k, 0 < (ω₀ ∘ σ) k := fun k ↦ hω₀_pos (σ k)
  have hω_mono' : StrictMono (ω₀ ∘ σ) :=
    (Tuple.monotone_sort ω₀).strictMono_of_injective (hω₀_inj.comp σ.injective)
  have hAp_rot_symm : ∀ᶠ η in 𝓝 0, (Ap_rot η)ᵀ = Ap_rot η :=
    hAp_symm.mono fun η hη ↦ by
      change (Pᵀ * Aplus η * P)ᵀ = Pᵀ * Aplus η * P
      simp [Matrix.transpose_mul, hη, Matrix.mul_assoc]
  have hAm_rot_symm : ∀ᶠ η in 𝓝 0, (Am_rot η)ᵀ = Am_rot η :=
    hAm_symm.mono fun η hη ↦ by
      change (Pᵀ * Aminus η * P)ᵀ = Pᵀ * Aminus η * P
      simp [Matrix.transpose_mul, hη, Matrix.mul_assoc]
  have hBp_symm := deriv_transpose_eq_self_of_symm hAp_rot_ana hAp_rot_symm
  have hBm_symm := deriv_transpose_eq_self_of_symm hAm_rot_ana hAm_rot_symm
  obtain ⟨Kp, hKp, δp, hδp, hp_est⟩ := analyticAt_taylor_order_two hAp_rot_ana
  obtain ⟨Km, hKm, δm, hδm, hm_est⟩ := analyticAt_taylor_order_two hAm_rot_ana
  obtain ⟨δsp, hδsp, hAp_symm_ball⟩ := Metric.mem_nhds_iff.mp hAp_rot_symm
  obtain ⟨δsm, hδsm, hAm_symm_ball⟩ := Metric.mem_nhds_iff.mp hAm_rot_symm
  let δ : ℝ := min (min δp δm) (min δsp δsm)
  have hδ : 0 < δ := lt_min (lt_min hδp hδm) (lt_min hδsp hδsm)
  let K : ℝ := max Kp Km
  have hK : 0 < K := lt_of_lt_of_le hKp (le_max_left _ _)
  have mem_sub : ∀ {η δ' r : ℝ}, r ≤ δ' → 0 ≤ η → η < r → η ∈ Metric.ball (0 : ℝ) δ' :=
    fun hle h0 hlt ↦ by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg h0] using lt_of_lt_of_le hlt hle
  have mem_sub_neg : ∀ {η δ' r : ℝ}, r ≤ δ' → 0 ≤ η → η < r → -η ∈ Metric.ball (0 : ℝ) δ' :=
    fun hle h0 hlt ↦ by
      simpa [Metric.mem_ball, Real.dist_eq, abs_neg, abs_of_nonneg h0] using lt_of_lt_of_le hlt hle
  obtain ⟨K_r, hK_r, δ_r, hδ_r, _, hr_est⟩ :=
    symplecticEigenvalues_nondegenerate_right (ω₀ ∘ σ) hω_pos' hω_mono' Ap_rot Am_rot
      (deriv Ap_rot 0) (deriv Am_rot 0) hBp_symm hBm_symm hK hδ
      (fun η hη ↦ hAp_symm_ball (mem_sub ((min_le_right _ _).trans (min_le_left _ _)) hη.1 hη.2))
      (fun η hη ↦ hAm_symm_ball (mem_sub ((min_le_right _ _).trans (min_le_right _ _)) hη.1 hη.2))
      (fun η hη ↦ by
        rw [← hAp_rot0]
        exact (hp_est η (mem_sub ((min_le_left _ _).trans (min_le_left _ _)) hη.1 hη.2)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg η)))
      (fun η hη ↦ by
        rw [← hAm_rot0]
        exact (hm_est η (mem_sub ((min_le_left _ _).trans (min_le_right _ _)) hη.1 hη.2)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg η)))
  obtain ⟨K_l, hK_l, δ_l, hδ_l, _, hl_est⟩ :=
    symplecticEigenvalues_nondegenerate_right (ω₀ ∘ σ) hω_pos' hω_mono'
      (fun η ↦ Ap_rot (-η)) (fun η ↦ Am_rot (-η)) (-deriv Ap_rot 0) (-deriv Am_rot 0)
      (by rw [Matrix.transpose_neg, hBp_symm]) (by rw [Matrix.transpose_neg, hBm_symm]) hK hδ
      (fun η hη ↦
        hAp_symm_ball (mem_sub_neg ((min_le_right _ _).trans (min_le_left _ _)) hη.1 hη.2))
      (fun η hη ↦
        hAm_symm_ball (mem_sub_neg ((min_le_right _ _).trans (min_le_right _ _)) hη.1 hη.2))
      (fun η hη ↦ by
        have h :=
          hp_est (-η) (mem_sub_neg ((min_le_left _ _).trans (min_le_left _ _)) hη.1 hη.2)
        rw [hAp_rot0] at h
        have heq : Ap_rot (-η) - (Matrix.diagonal (ω₀ ∘ σ) + η • (-deriv Ap_rot 0)) =
            Ap_rot (-η) - (Matrix.diagonal (ω₀ ∘ σ) + (-η) • deriv Ap_rot 0) := by
          rw [smul_neg, neg_smul]
        rw [heq]; rw [neg_sq] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg η)))
      (fun η hη ↦ by
        have h :=
          hm_est (-η) (mem_sub_neg ((min_le_left _ _).trans (min_le_right _ _)) hη.1 hη.2)
        rw [hAm_rot0] at h
        have heq : Am_rot (-η) - (Matrix.diagonal (ω₀ ∘ σ) + η • (-deriv Am_rot 0)) =
            Am_rot (-η) - (Matrix.diagonal (ω₀ ∘ σ) + (-η) • deriv Am_rot 0) := by
          rw [smul_neg, neg_smul]
        rw [heq]; rw [neg_sq] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg η)))
  let δ_all : ℝ := min δ_r δ_l
  have hδ_all : 0 < δ_all := lt_min hδ_r hδ_l
  let K_all : ℝ := max K_r K_l
  have hpos_eig_of_rot : ∀ η : ℝ, (Matrix.fromBlocks (Ap_rot η) 0 0 (Am_rot η)).PosDef →
      ∃ hM : (Matrix.fromBlocks (Aplus η) 0 0 (Aminus η)).PosDef,
        ∀ hMrot : (Matrix.fromBlocks (Ap_rot η) 0 0 (Am_rot η)).PosDef,
          hMrot.symplecticEigenvalues = hM.symplecticEigenvalues := fun η hMrot ↦ by
    have hST_S : Sᵀ * S = 1 := by
      simp [S, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hPT_P]
    have hS_ST : S * Sᵀ = 1 := by
      simp [S, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hP_PT]
    have hMrot_eq : Matrix.fromBlocks (Ap_rot η) 0 0 (Am_rot η) =
        Sᵀ * Matrix.fromBlocks (Aplus η) 0 0 (Aminus η) * S := by
      simp [S, Ap_rot, Am_rot, rotCLM, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    have hM_eq : Matrix.fromBlocks (Aplus η) 0 0 (Aminus η) =
        (Sᵀ)ᴴ * (Matrix.fromBlocks (Ap_rot η) 0 0 (Am_rot η)) * Sᵀ := by
      rw [hMrot_eq, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      calc Matrix.fromBlocks (Aplus η) 0 0 (Aminus η)
          = 1 * Matrix.fromBlocks (Aplus η) 0 0 (Aminus η) * 1 := by
            rw [Matrix.one_mul, Matrix.mul_one]
        _ = (S * Sᵀ) * Matrix.fromBlocks (Aplus η) 0 0 (Aminus η) * (S * Sᵀ) := by
            rw [hS_ST]
        _ = S * (Sᵀ * Matrix.fromBlocks (Aplus η) 0 0 (Aminus η) * S) * Sᵀ := by
            simp only [Matrix.mul_assoc]
    have hM : (Matrix.fromBlocks (Aplus η) 0 0 (Aminus η)).PosDef := by
      rw [hM_eq]
      exact hMrot.mul_mul_conjTranspose_same fun x y hxy ↦ by
        have h1 := congrArg (Matrix.vecMul · Sᵀ) hxy
        rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
          hS_ST, Matrix.vecMul_one, Matrix.vecMul_one] at h1
        exact h1
    refine ⟨hM, fun hMrot' ↦ ?_⟩
    have h' := Matrix.PosDef.symplecticEigenvalues_transpose_mul_mul hM hS_symp (hMrot_eq ▸ hMrot')
    exact (Matrix.PosDef.symplecticEigenvalues_congr hMrot_eq hMrot'
      (hMrot_eq ▸ hMrot')).trans h'
  have hball_res : ∀ η ∈ Metric.ball (0 : ℝ) δ_all,
      ∃ hM : (Matrix.fromBlocks (Aplus η) 0 0 (Aminus η)).PosDef, ∀ idx : Fin n,
        |hM.symplecticEigenvalues idx -
          (ω₀ (σ idx) + η * ((deriv Ap_rot 0 idx idx + deriv Am_rot 0 idx idx) / 2))| ≤
          K_all * η ^ 2 := fun η hη ↦ by
    have hη_abs : |η| < δ_all := by simpa [Metric.mem_ball, Real.dist_eq] using hη
    rcases le_total 0 η with h0η | hη0
    · have hη_lt : η < δ_all := by simpa [abs_of_nonneg h0η] using hη_abs
      obtain ⟨hMrot, hMest⟩ := hr_est η ⟨h0η, hη_lt.trans_le (min_le_left _ _)⟩
      obtain ⟨hM, heq⟩ := hpos_eig_of_rot η hMrot
      refine ⟨hM, fun idx ↦ ?_⟩
      rw [← heq hMrot]
      exact (hMest idx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg η))
    · have hηpos : 0 ≤ -η := neg_nonneg.mpr hη0
      have hη_lt : -η < δ_all := by simpa [abs_of_nonpos hη0] using hη_abs
      obtain ⟨hMrot, hMest⟩ := hl_est (-η) ⟨hηpos, hη_lt.trans_le (min_le_right _ _)⟩
      have hMrot' : (Matrix.fromBlocks (Ap_rot η) 0 0 (Am_rot η)).PosDef := by
        simpa [neg_neg] using hMrot
      obtain ⟨hM, heq⟩ := hpos_eig_of_rot η hMrot'
      refine ⟨hM, fun idx ↦ ?_⟩
      rw [← heq hMrot']
      have hc := Matrix.PosDef.symplecticEigenvalues_congr (by simp [neg_neg]) hMrot hMrot'
      have h1 := hMest idx
      rw [hc] at h1
      have harith' : (ω₀ ∘ σ) idx +
            -η * (((-deriv Ap_rot 0) idx idx + (-deriv Am_rot 0) idx idx) / 2) =
          ω₀ (σ idx) + η * ((deriv Ap_rot 0 idx idx + deriv Am_rot 0 idx idx) / 2) := by
        simp only [Function.comp_apply, Matrix.neg_apply]; ring
      rw [harith', neg_sq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg η))
  have hpos_ev : ∀ᶠ η in 𝓝 (0 : ℝ), (Matrix.fromBlocks (Aplus η) 0 0 (Aminus η)).PosDef :=
    Metric.eventually_nhds_iff.mpr ⟨δ_all, hδ_all, fun η hη ↦ (hball_res η hη).1⟩
  refine ⟨freq, hpos_ev.mono fun η hη hM ↦ ?_, hpos_ev, ?_⟩
  · ext idx; dsimp only [freq]; split_ifs
    exact congrFun (Matrix.PosDef.symplecticEigenvalues_congr rfl hη hM) idx
  have hrot_diag : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (idx : Fin n),
      (rotCLM M) idx idx = M (σ idx) (σ idx) := fun M idx ↦ by
    change (Pᵀ * M * P) idx idx = M (σ idx) (σ idx)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ idx) (fun x _ hx ↦ by simp [hx.symm])
      (fun hm ↦ False.elim (hm (Finset.mem_univ _))),
      Finset.sum_eq_single (σ idx) (fun l _ hl ↦ by simp [hl.symm])
      (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
    simp
  intro k
  let idx : Fin n := σ.symm k
  have hfreq_est : ∀ η ∈ Metric.ball (0 : ℝ) δ_all,
      |freq η idx - (ω₀ k + η * ((deriv Aplus 0 k k + deriv Aminus 0 k k) / 2))| ≤
        K_all * η ^ 2 := fun η hη ↦ by
    obtain ⟨hM, hMest⟩ := hball_res η hη
    have hf : freq η idx = hM.symplecticEigenvalues idx := by
      dsimp only [freq]; split_ifs; rfl
    have he := hMest idx
    rw [← hf, hdAp_rot, hdAm_rot, hrot_diag, hrot_diag, σ.apply_symm_apply k] at he
    exact he
  have h0_eq : freq 0 idx = ω₀ k := by
    have h0 := hfreq_est 0 (Metric.mem_ball_self hδ_all)
    simpa [abs_nonpos_iff, sub_eq_zero] using h0
  refine ⟨h0_eq, ?_⟩
  rw [hasDerivAt_iff_tendsto]
  have hlim : Tendsto (fun η : ℝ ↦ K_all * |η|) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun η : ℝ ↦ K_all * |η|) 0 :=
      continuous_const.continuousAt.mul continuous_abs.continuousAt
    simpa only [abs_zero, mul_zero] using hc.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun η ↦ by positivity) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_all] with η hη
  by_cases hη0 : η = 0
  · subst hη0; simp
  · simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs]
    rw [h0_eq, show freq η idx - ω₀ k - η * ((deriv Aplus 0 k k + deriv Aminus 0 k k) / 2) =
        freq η idx - (ω₀ k + η * ((deriv Aplus 0 k k + deriv Aminus 0 k k) / 2)) by ring]
    calc |η|⁻¹ * |freq η idx - (ω₀ k + η * ((deriv Aplus 0 k k + deriv Aminus 0 k k) / 2))|
        ≤ |η|⁻¹ * (K_all * η ^ 2) := mul_le_mul_of_nonneg_left (hfreq_est η hη) (by positivity)
      _ = K_all * |η| := by
          rw [← sq_abs η, sq]; field_simp [abs_ne_zero.mpr hη0]

end Papers.arxiv_2506_16420
