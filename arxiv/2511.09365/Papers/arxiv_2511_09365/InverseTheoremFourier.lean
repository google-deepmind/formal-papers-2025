module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09365.InverseTheoremAux

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Circle Fourier and Gowers-Box Estimates for the Inverse Theorem

This module formalizes the complex dyadic Fourier supremum `complexDyadicFourierSup`, $L^{4/3}$
and $4$-variable Dirichlet-kernel estimates, and the Gowers--Peluse box-norm to Fourier-supremum
bound `gowers_box_to_complexDyadicFourierSup` (Section 5.2 of Green and Sawhney,
`arXiv:2511.09365v2`) under standard Lean axioms.

## Main declarations

* `complexDyadicFourierSup`, `norm_intFourier_dyadic_le`, `complexDyadicFourierSup_ofReal_le`:
  complex dyadic Fourier supremum $\sup_{\theta \in \mathbb{R}} |\widehat{\psi}(\theta)|$ and
  its comparison with `intFourier` and `dyadicFourierSup`.
* `dirichletKernel`, `integral_dirichletKernel_rpow_le`, `four_var_dirichletKernel_integral_le`:
  1D Dirichlet kernel average $\bigl|\mathbb{E}_{h \in [H]} e(q \alpha h)\bigr|$, its $L^{4/3}$
  bound $\le 22 / H$, and the four-variable box-kernel integral bound $\le (22 / H)^3$.
* `gowers_box_to_complexDyadicFourierSup`: lower bound
  $\frac{1}{150} \sqrt{\eta} H^{3/2} / \sqrt{X} \le \|\widehat{\psi}\|_\infty$ from a four-fold
  Gowers--Peluse box average of size $\eta$.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 5.2
(lines 663–677):
* `dirichletKernel`, `integral_dirichletKernel_rpow_le`, `four_var_dirichletKernel_integral_le`,
  `gowers_box_to_complexDyadicFourierSup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset MeasureTheory

/-! ### 1. Complex Dyadic Fourier Supremum -/

/-- Supremum over $\theta \in \mathbb{R}$ of the complex dyadic exponential sum
$\bigl\|\sum_{x \in [X, 2X)} \psi(x) e(\theta x)\bigr\|$. -/
noncomputable def complexDyadicFourierSup (X : ℝ) (ψ : ℤ → ℂ) : ℝ :=
  sSup (Set.range fun θ : ℝ ↦
    ‖∑ x ∈ dyadicInterval X, ψ (x : ℤ) * CircleMethod.stdExp (θ * (x : ℝ))‖)

/-- Definitional equality for `complexDyadicFourierSup`. -/
theorem complexDyadicFourierSup_def (X : ℝ) (ψ : ℤ → ℂ) :
    complexDyadicFourierSup X ψ =
      sSup (Set.range fun θ : ℝ ↦
        ‖∑ x ∈ dyadicInterval X, ψ (x : ℤ) * CircleMethod.stdExp (θ * (x : ℝ))‖) := by
  rfl

private lemma bddAbove_complexDyadicFourier_range (X : ℝ) (ψ : ℤ → ℂ) :
    BddAbove (Set.range fun θ : ℝ ↦
      ‖∑ x ∈ dyadicInterval X, ψ (x : ℤ) * CircleMethod.stdExp (θ * (x : ℝ))‖) := by
  refine ⟨∑ x ∈ dyadicInterval X, ‖ψ (x : ℤ)‖, ?_⟩
  rintro _ ⟨θ, rfl⟩
  calc ‖∑ x ∈ dyadicInterval X, ψ (x : ℤ) * CircleMethod.stdExp (θ * (x : ℝ))‖
      ≤ ∑ x ∈ dyadicInterval X, ‖ψ (x : ℤ) * CircleMethod.stdExp (θ * (x : ℝ))‖ :=
        norm_sum_le _ _
    _ = ∑ x ∈ dyadicInterval X, ‖ψ (x : ℤ)‖ :=
        Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, CircleMethod.norm_stdExp, mul_one]

/-- Non-negativity of `complexDyadicFourierSup`. -/
theorem complexDyadicFourierSup_nonneg (X : ℝ) (ψ : ℤ → ℂ) :
    0 ≤ complexDyadicFourierSup X ψ := by
  rw [complexDyadicFourierSup_def]
  exact (norm_nonneg _).trans (le_csSup (bddAbove_complexDyadicFourier_range X ψ) ⟨0, rfl⟩)

/-- Pointwise bound on `intFourier` over `dyadicInterval X` by `complexDyadicFourierSup`. -/
theorem norm_intFourier_dyadic_le (X : ℝ) (ψ : ℤ → ℂ) (θ : ℝ) :
    ‖intFourier ((dyadicInterval X).image (Nat.cast : ℕ → ℤ)) ψ θ‖ ≤
      complexDyadicFourierSup X ψ := by
  rw [intFourier_def]
  dsimp only
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
  have hneg : (∑ x ∈ dyadicInterval X,
      ψ (x : ℤ) * CircleMethod.stdExp (-(θ * ((x : ℤ) : ℝ)))) =
      ∑ x ∈ dyadicInterval X, ψ (x : ℤ) * CircleMethod.stdExp ((-θ) * (x : ℝ)) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [Int.cast_natCast, neg_mul]
  rw [hneg, complexDyadicFourierSup_def]
  exact le_csSup (bddAbove_complexDyadicFourier_range X ψ) ⟨-θ, rfl⟩

/-- Comparison between `complexDyadicFourierSup` of a real-valued function and
`dyadicFourierSup`. -/
theorem complexDyadicFourierSup_ofReal_le (X : ℝ) (f : ℤ → ℝ) :
    complexDyadicFourierSup X (fun n ↦ (f n : ℂ)) ≤ dyadicFourierSup X f := by
  rw [complexDyadicFourierSup_def]
  refine Real.sSup_le ?_ (dyadicFourierSup_nonneg X f)
  rintro _ ⟨θ, rfl⟩
  exact norm_sum_dyadicInterval_stdExp_le X f θ

/-! ### 2. Dirichlet Kernel and $L^{4/3}$ Bound -/

/-- Normalized 1D Dirichlet kernel $|\mathbb{E}_{h \in [H]} e(q \alpha h)|$. -/
noncomputable def dirichletKernel (H q : ℕ) (α : ℝ) : ℝ :=
  ‖unifAvg (intervalIcc H) (fun h ↦ CircleMethod.stdExp ((q : ℝ) * α * (h : ℝ)))‖

/-- Definitional equality for `dirichletKernel`. -/
theorem dirichletKernel_def (H q : ℕ) (α : ℝ) :
    dirichletKernel H q α =
      ‖unifAvg (intervalIcc H) (fun h ↦ CircleMethod.stdExp ((q : ℝ) * α * (h : ℝ)))‖ := by
  rfl

private lemma dirichletKernel_nonneg (H q : ℕ) (α : ℝ) : 0 ≤ dirichletKernel H q α :=
  norm_nonneg _

private lemma dirichletKernel_le_one (H q : ℕ) (α : ℝ) : dirichletKernel H q α ≤ 1 := by
  rw [dirichletKernel_def]
  exact norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ (CircleMethod.norm_stdExp _).le

private lemma continuous_dirichletKernel (H q : ℕ) : Continuous (dirichletKernel H q) := by
  have hfun : dirichletKernel H q = fun α : ℝ ↦
      ‖(((intervalIcc H).card : ℂ)⁻¹) *
        ∑ h ∈ intervalIcc H, CircleMethod.stdExp ((q : ℝ) * α * (h : ℝ))‖ := by
    ext α; rw [dirichletKernel_def, unifAvg_def]
  rw [hfun]
  refine Continuous.norm (continuous_const.mul (continuous_finsetSum _ fun h _ ↦ ?_))
  exact CircleMethod.continuous_stdExp.comp
    ((continuous_const.mul continuous_id).mul continuous_const)

private lemma dirichletKernel_periodic (H q : ℕ) :
    Function.Periodic (dirichletKernel H q) 1 := by
  intro α
  rw [dirichletKernel_def, dirichletKernel_def]
  congr 1; rw [unifAvg_def, unifAvg_def]; congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have harg : (q : ℝ) * (α + 1) * (h : ℝ) =
      (q : ℝ) * α * (h : ℝ) + ((q * h : ℕ) : ℤ) := by
    push_cast; ring
  rw [harg, CircleMethod.stdExp_add_intCast]

private lemma dirichletKernel_le_expSumCap_div {H : ℕ} (hH : 1 ≤ H) (q : ℕ) (α : ℝ) :
    dirichletKernel H q α ≤ Real.expSumCap (H : ℝ) ((q : ℝ) * α) / (H : ℝ) := by
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  rw [dirichletKernel_def, unifAvg_def, card_intervalIcc, norm_mul, norm_inv,
    Complex.norm_natCast, ← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ hH0.le
  have hsum : (∑ h ∈ intervalIcc H, CircleMethod.stdExp ((q : ℝ) * α * (h : ℝ))) =
      ∑ k ∈ Finset.Ioc (0 : ℤ) (H : ℤ), CircleMethod.stdExp ((k : ℝ) * ((q : ℝ) * α)) := by
    refine Finset.sum_bij (fun h _ ↦ (h : ℤ))
      (fun h hh ↦ by rw [mem_intervalIcc] at hh; rw [Finset.mem_Ioc]; omega)
      (fun _ _ _ _ h12 ↦ Int.ofNat.inj h12)
      (fun k hk ↦ ⟨k.toNat, by rw [Finset.mem_Ioc] at hk; rw [mem_intervalIcc]; omega,
        by rw [Finset.mem_Ioc] at hk; omega⟩)
      (fun h _ ↦ by rw [Int.cast_natCast, mul_comm])
  rw [hsum]
  simpa using CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (A := 0) (B := (H : ℤ))
    (by omega) ((q : ℝ) * α)

private lemma two_div_rpow_four_thirds_le : (2 : ℝ) / ((2 : ℝ) ^ (4 / 3 : ℝ)) ≤ 4 / 5 := by
  have h54_pow : (5 / 4 : ℝ) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h54 : (5 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h54_pow
  have hdiv_eq : (2 : ℝ) / ((2 : ℝ) ^ (4 / 3 : ℝ)) = ((2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
    have hsplit : (2 : ℝ) ^ (4 / 3 : ℝ) = (2 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    rw [hsplit, div_mul_eq_div_div, div_self (by norm_num), one_div]
  rw [hdiv_eq]
  exact (inv_anti₀ (by norm_num) h54).trans_eq (by norm_num)

private lemma geom_sum_four_fifths_le (n : ℕ) :
    ∑ m ∈ Finset.range n, (4 / 5 : ℝ) ^ m ≤ 5 := by
  have hrec : (1 / 5 : ℝ) * ∑ m ∈ Finset.range n, (4 / 5 : ℝ) ^ m = 1 - (4 / 5 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hnn : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ n := by positivity
  linarith

/-- $L^{4/3}$ bound on the 1D Dirichlet kernel over `[0, 1]`:
$\int_0^1 |\mathbb{E}_{h \in [H]} e(q \varphi h)|^{4/3}\,d\varphi \le 22 / H$. -/
theorem integral_dirichletKernel_rpow_le {H q : ℕ} (hH : 1 ≤ H) (hq : 1 ≤ q) :
    (∫ φ in (0 : ℝ)..1, dirichletKernel H q φ ^ (4 / 3 : ℝ)) ≤ 22 / (H : ℝ) := by
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  let f : ℝ → ℝ := fun φ ↦ dirichletKernel H q φ ^ (4 / 3 : ℝ)
  have hf_cont : Continuous f :=
    (continuous_dirichletKernel H q).rpow_const (fun _ ↦ Or.inr (by norm_num))
  have hf_nn : ∀ φ : ℝ, 0 ≤ f φ := fun φ ↦ Real.rpow_nonneg (dirichletKernel_nonneg H q φ) _
  have hf_le1 : ∀ φ : ℝ, f φ ≤ 1 := fun φ ↦
    Real.rpow_le_one (dirichletKernel_nonneg H q φ) (dirichletKernel_le_one H q φ) (by norm_num)
  let S₀ : Set ℝ := {φ ∈ Set.Ico (0 : ℝ) 1 | Real.distInt ((q : ℝ) * φ) ≤ (H : ℝ)⁻¹}
  let S : ℕ → Set ℝ := fun m ↦
    {φ ∈ Set.Ico (0 : ℝ) 1 |
      (2 : ℝ) ^ m / (H : ℝ) ≤ Real.distInt ((q : ℝ) * φ) ∧
        Real.distInt ((q : ℝ) * φ) ≤ (2 : ℝ) ^ (m + 1) / (H : ℝ)}
  have hS₀_meas : MeasurableSet S₀ := measurableSet_Ico_distInt_mul_le q (H : ℝ)⁻¹
  have hS_meas : ∀ m : ℕ, MeasurableSet (S m) := fun m ↦ by
    have hcont : Continuous (fun φ : ℝ ↦ Real.distInt ((q : ℝ) * φ)) :=
      Real.continuous_distInt.comp (continuous_const.mul continuous_id)
    exact measurableSet_Ico.inter
      ((hcont.measurable measurableSet_Ici).inter (hcont.measurable measurableSet_Iic))
  have hcov : ∀ φ ∈ Set.Ico (0 : ℝ) 1, φ ∈ S₀ ∨ ∃ m ∈ Finset.range H, φ ∈ S m := by
    intro φ hφ
    by_cases h0 : Real.distInt ((q : ℝ) * φ) ≤ (H : ℝ)⁻¹
    · exact Or.inl ⟨hφ, h0⟩
    · push Not at h0
      right
      set d : ℝ := Real.distInt ((q : ℝ) * φ)
      have hd_gt : (1 : ℝ) < (H : ℝ) * d := by
        rw [mul_comm]; exact (inv_lt_iff_one_lt_mul₀ hH0).mp h0
      have hpowH : (H : ℝ) < (2 : ℝ) ^ H := by exact_mod_cast Nat.lt_two_pow_self
      have hd_lt : (H : ℝ) * d < (2 : ℝ) ^ H := by
        have h12 : d ≤ 1 / 2 := Real.distInt_le_half _
        nlinarith
      let F : Finset ℕ := (Finset.range H).filter (fun j ↦ (2 : ℝ) ^ j ≤ (H : ℝ) * d)
      have h0F : 0 ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hH, by simpa using hd_gt.le⟩
      set m := F.max' ⟨0, h0F⟩
      obtain ⟨hm_rng, hm_le⟩ := Finset.mem_filter.mp (Finset.max'_mem F ⟨0, h0F⟩)
      rw [Finset.mem_range] at hm_rng
      have hm_hi : (H : ℝ) * d ≤ (2 : ℝ) ^ (m + 1) := by
        by_cases hlast : m + 1 = H
        · rw [hlast]; exact hd_lt.le
        · by_contra! hgt
          have hmem1 : m + 1 ∈ F := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hgt.le⟩
          have := Finset.le_max' F (m + 1) hmem1
          omega
      refine ⟨m, Finset.mem_range.mpr hm_rng, hφ, ?_, ?_⟩
      · exact (div_le_iff₀ hH0).mpr (by rw [mul_comm]; exact hm_le)
      · exact (le_div_iff₀ hH0).mpr (by rw [mul_comm]; exact hm_hi)
  let c : ℕ → ℝ := fun m ↦ (((2 : ℝ) ^ (4 / 3 : ℝ))⁻¹) ^ m
  have hc_nn : ∀ m : ℕ, 0 ≤ c m := fun m ↦ by dsimp [c]; positivity
  have hpt_Sm : ∀ m : ℕ, ∀ φ ∈ S m, f φ ≤ c m := by
    intro m φ hφ
    have hd_lo : (2 : ℝ) ^ m / (H : ℝ) ≤ Real.distInt ((q : ℝ) * φ) := hφ.2.1
    have hd_pos : 0 < Real.distInt ((q : ℝ) * φ) :=
      lt_of_lt_of_le (div_pos (by positivity) hH0) hd_lo
    have hdk : dirichletKernel H q φ ≤ ((2 : ℝ) ^ m)⁻¹ := by
      calc dirichletKernel H q φ
          ≤ Real.expSumCap (H : ℝ) ((q : ℝ) * φ) / (H : ℝ) :=
            dirichletKernel_le_expSumCap_div hH q φ
        _ ≤ (Real.distInt ((q : ℝ) * φ))⁻¹ / (H : ℝ) :=
            div_le_div_of_nonneg_right (Real.expSumCap_le_inv_distInt hd_pos) hH0.le
        _ = ((H : ℝ) * Real.distInt ((q : ℝ) * φ))⁻¹ := by
            rw [div_eq_mul_inv, mul_inv, mul_comm]
        _ ≤ ((2 : ℝ) ^ m)⁻¹ := by
            refine inv_anti₀ (by positivity) ?_
            exact (div_le_iff₀' hH0).mp hd_lo
    calc f φ = dirichletKernel H q φ ^ (4 / 3 : ℝ) := rfl
      _ ≤ (((2 : ℝ) ^ m)⁻¹) ^ (4 / 3 : ℝ) :=
          Real.rpow_le_rpow (dirichletKernel_nonneg H q φ) hdk (by norm_num)
      _ = c m := by
          dsimp [c]
          rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) m,
            ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ) (4 / 3 : ℝ),
            Real.rpow_mul (by norm_num), Real.rpow_natCast, inv_pow]
  let g : ℝ → ℝ := fun φ ↦
    S₀.indicator (fun _ ↦ (1 : ℝ)) φ + ∑ m ∈ Finset.range H, (S m).indicator (fun _ ↦ c m) φ
  let μIco : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsFiniteMeasure μIco :=
    ⟨by dsimp [μIco]; rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
  have hf_int : Integrable f μIco := by
    have hIcc : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume :=
      hf_cont.continuousOn.integrableOn_compact isCompact_Icc
    exact hIcc.mono_set Set.Ico_subset_Icc_self
  have hg_int : Integrable g μIco := by
    refine Integrable.add ((integrable_const (1 : ℝ)).indicator hS₀_meas) ?_
    exact integrable_finsetSum (Finset.range H) fun m _ ↦
      (integrable_const (c m)).indicator (hS_meas m)
  have hfg_le : ∀ φ ∈ Set.Ico (0 : ℝ) 1, f φ ≤ g φ := by
    intro φ hφ
    have hS0_nn : 0 ≤ S₀.indicator (fun _ ↦ (1 : ℝ)) φ :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.range H, (S m).indicator (fun _ ↦ c m) φ :=
      Finset.sum_nonneg fun m _ ↦ Set.indicator_nonneg (fun _ _ ↦ hc_nn m) _
    rcases hcov φ hφ with h0 | ⟨m, hm, hφm⟩
    · have hind : S₀.indicator (fun _ ↦ (1 : ℝ)) φ = 1 := Set.indicator_of_mem h0 _
      dsimp [g]; linarith [hf_le1 φ]
    · have hind : (S m).indicator (fun _ ↦ c m) φ = c m := Set.indicator_of_mem hφm _
      have hle_sum : c m ≤ ∑ j ∈ Finset.range H, (S j).indicator (fun _ ↦ c j) φ := by
        rw [← hind]
        exact Finset.single_le_sum (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ hc_nn j) _) hm
      dsimp [g]; linarith [hpt_Sm m φ hφm]
  have hfg_ae : f ≤ᵐ[μIco] g :=
    (ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall hfg_le)
  have hint_eq : (∫ φ in (0 : ℝ)..1, f φ) = ∫ φ, f φ ∂μIco := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    dsimp [μIco]
    rw [Measure.restrict_congr_set (α := ℝ) (μ := volume) Ico_ae_eq_Ioc]
  have hvol_S0 : μIco.real S₀ ≤ 2 / (H : ℝ) := by
    have hsub : S₀ ⊆ Set.Ico (0 : ℝ) 1 := fun _ h ↦ h.1
    rw [Measure.real, show μIco S₀ = volume S₀ by
      dsimp [μIco]; rw [Measure.restrict_apply hS₀_meas, Set.inter_eq_left.mpr hsub]]
    dsimp [S₀]; rw [div_eq_mul_inv]
    exact volume_Ico_distInt_mul_le hq (inv_nonneg.mpr hH0.le)
  have hvol_Sm : ∀ m : ℕ, μIco.real (S m) ≤ 4 * (2 : ℝ) ^ m / (H : ℝ) := fun m ↦ by
    have hsub : S m ⊆ Set.Ico (0 : ℝ) 1 := fun _ h ↦ h.1
    let U : Set ℝ :=
      {φ ∈ Set.Ico (0 : ℝ) 1 | Real.distInt ((q : ℝ) * φ) ≤ (2 : ℝ) ^ (m + 1) / (H : ℝ)}
    have hsub_le : S m ⊆ U := fun _ h ↦ ⟨h.1, h.2.2⟩
    have hle_vol : μIco (S m) ≤ volume U := by
      dsimp [μIco]
      rw [Measure.restrict_apply (hS_meas m), Set.inter_eq_left.mpr hsub]
      exact measure_mono hsub_le
    have hU_sub : U ⊆ Set.Ico (0 : ℝ) 1 := fun _ h ↦ h.1
    have hfin : volume U ≠ ⊤ := ((measure_mono hU_sub).trans_lt measure_Ico_lt_top).ne
    have htoReal := ENNReal.toReal_mono hfin hle_vol
    have hv := volume_Ico_distInt_mul_le hq (show (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) / (H : ℝ) by
      positivity)
    calc μIco.real (S m) ≤ 2 * ((2 : ℝ) ^ (m + 1) / (H : ℝ)) := htoReal.trans hv
      _ = 4 * (2 : ℝ) ^ m / (H : ℝ) := by rw [pow_succ]; ring
  have hg_val : ∫ φ, g φ ∂μIco =
      μIco.real S₀ * 1 + ∑ m ∈ Finset.range H, μIco.real (S m) * c m := by
    have hsum_int : Integrable (fun φ ↦ ∑ m ∈ Finset.range H, (S m).indicator (fun _ ↦ c m) φ)
        μIco :=
      integrable_finsetSum (Finset.range H) fun m _ ↦
        (integrable_const (c m)).indicator (hS_meas m)
    dsimp [g]
    rw [integral_add ((integrable_const (1 : ℝ)).indicator hS₀_meas) hsum_int,
      integral_indicator_const (1 : ℝ) hS₀_meas, smul_eq_mul]
    congr 1
    rw [integral_finsetSum (Finset.range H) fun m _ ↦
      (integrable_const (c m)).indicator (hS_meas m)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_indicator_const (c m) (hS_meas m), smul_eq_mul]
  have hsum_le : ∑ m ∈ Finset.range H, μIco.real (S m) * c m ≤ 20 / (H : ℝ) := by
    have hterm : ∀ m ∈ Finset.range H, μIco.real (S m) * c m ≤ (4 / (H : ℝ)) * (4 / 5 : ℝ) ^ m := by
      intro m _
      calc μIco.real (S m) * c m
          ≤ (4 * (2 : ℝ) ^ m / (H : ℝ)) * c m :=
            mul_le_mul_of_nonneg_right (hvol_Sm m) (hc_nn m)
        _ = (4 / (H : ℝ)) * ((2 : ℝ) / ((2 : ℝ) ^ (4 / 3 : ℝ))) ^ m := by
            dsimp [c]; rw [div_pow, inv_eq_one_div, one_div_pow, one_div]; ring
        _ ≤ (4 / (H : ℝ)) * (4 / 5 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) two_div_rpow_four_thirds_le m) (by positivity)
    calc ∑ m ∈ Finset.range H, μIco.real (S m) * c m
        ≤ ∑ m ∈ Finset.range H, (4 / (H : ℝ)) * (4 / 5 : ℝ) ^ m := Finset.sum_le_sum hterm
      _ = (4 / (H : ℝ)) * ∑ m ∈ Finset.range H, (4 / 5 : ℝ) ^ m := by rw [Finset.mul_sum]
      _ ≤ (4 / (H : ℝ)) * 5 := mul_le_mul_of_nonneg_left (geom_sum_four_fifths_le H) (by positivity)
      _ = 20 / (H : ℝ) := by ring
  calc (∫ φ in (0 : ℝ)..1, f φ) = ∫ φ, f φ ∂μIco := hint_eq
    _ ≤ ∫ φ, g φ ∂μIco := integral_mono_ae hf_int hg_int hfg_ae
    _ = μIco.real S₀ * 1 + ∑ m ∈ Finset.range H, μIco.real (S m) * c m := hg_val
    _ ≤ 2 / (H : ℝ) * 1 + 20 / (H : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hvol_S0 zero_le_one) hsum_le
    _ = 22 / (H : ℝ) := by ring

/-! ### 3. Four-Variable Dirichlet Kernel Integral -/

private lemma four_term_am_gm_pow4 (a b c d : ℝ) :
    a * b * c * d ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  have h : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 + (c ^ 2 - d ^ 2) ^ 2 + 2 * (a * b - c * d) ^ 2 := by
    positivity
  linarith

private lemma four_term_am_gm_cube {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * b * c * d ≤
      ((a * b * c) ^ (4 / 3 : ℝ) + (a * b * d) ^ (4 / 3 : ℝ) +
        (a * c * d) ^ (4 / 3 : ℝ) + (b * c * d) ^ (4 / 3 : ℝ)) / 4 := by
  have h := four_term_am_gm_pow4
    ((a * b * c) ^ (1 / 3 : ℝ)) ((a * b * d) ^ (1 / 3 : ℝ))
    ((a * c * d) ^ (1 / 3 : ℝ)) ((b * c * d) ^ (1 / 3 : ℝ))
  have hprod : (a * b * c) ^ (1 / 3 : ℝ) * (a * b * d) ^ (1 / 3 : ℝ) *
      (a * c * d) ^ (1 / 3 : ℝ) * (b * c * d) ^ (1 / 3 : ℝ) = a * b * c * d := by
    have h1 : (a * b * c) ^ (1 / 3 : ℝ) * (a * b * d) ^ (1 / 3 : ℝ) =
        ((a * b * c) * (a * b * d)) ^ (1 / 3 : ℝ) :=
      (Real.mul_rpow (by positivity) (by positivity)).symm
    have h2 : (a * c * d) ^ (1 / 3 : ℝ) * (b * c * d) ^ (1 / 3 : ℝ) =
        ((a * c * d) * (b * c * d)) ^ (1 / 3 : ℝ) :=
      (Real.mul_rpow (by positivity) (by positivity)).symm
    rw [mul_assoc _ ((a * c * d) ^ (1 / 3 : ℝ)) _, h1, h2,
      ← Real.mul_rpow (by positivity) (by positivity)]
    have hcube : (a * b * c) * (a * b * d) * ((a * c * d) * (b * c * d)) =
        (a * b * c * d) ^ (3 : ℕ) := by ring
    rw [hcube, ← Real.rpow_natCast (a * b * c * d) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hpow4 : ∀ {x : ℝ}, 0 ≤ x → ((x ^ (1 / 3 : ℝ)) ^ (4 : ℕ)) = x ^ (4 / 3 : ℝ) :=
    fun {x} hx ↦ by
      rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 4, ← Real.rpow_mul hx]
      norm_num
  rw [hprod, hpow4 (by positivity), hpow4 (by positivity), hpow4 (by positivity),
    hpow4 (by positivity)] at h
  exact h

private lemma integral_periodic_sub_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f 1) (c : ℝ) :
    (∫ x in (0 : ℝ)..1, f (x - c)) = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_sub_right, zero_sub, show (1 : ℝ) - c = -c + 1 by ring]
  simpa using hf.intervalIntegral_add_eq (-c) 0

private lemma integral_periodic_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f 1) (c : ℝ) :
    (∫ x in (0 : ℝ)..1, f (x + c)) = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 c]
  simpa using hf.intervalIntegral_add_eq c 0

private lemma integrable_continuous_unit_cube5 {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × ℝ × ℝ × ℝ × ℝ → E} (hF : Continuous F) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    Integrable F (μ.prod (μ.prod (μ.prod (μ.prod μ)))) := by
  intro μ
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod isCompact_Icc)))
  have hint_cc : IntegrableOn F (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))))
      (volume.prod (volume.prod (volume.prod (volume.prod volume)))) :=
    hF.continuousOn.integrableOn_compact hcomp
  dsimp [μ]
  rw [Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
  exact hint_cc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self
    (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))))

private lemma integrable_continuous_unit_cube4 {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × ℝ × ℝ × ℝ → E} (hF : Continuous F) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    Integrable F (μ.prod (μ.prod (μ.prod μ))) := by
  intro μ
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hint_cc : IntegrableOn F (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)))
      (volume.prod (volume.prod (volume.prod volume))) :=
    hF.continuousOn.integrableOn_compact hcomp
  dsimp [μ]
  rw [Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
  exact hint_cc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self
    (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self
      Set.Ioc_subset_Icc_self)))

private lemma integrable_continuous_unit_cube3 {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × ℝ × ℝ → E} (hF : Continuous F) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    Integrable F (μ.prod (μ.prod μ)) := by
  intro μ
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hint_cc : IntegrableOn F (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
      (volume.prod (volume.prod volume)) :=
    hF.continuousOn.integrableOn_compact hcomp
  dsimp [μ]
  rw [Measure.prod_restrict, Measure.prod_restrict]
  exact hint_cc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))

private lemma integrable_continuous_unit_cube2 {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × ℝ → E} (hF : Continuous F) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    Integrable F (μ.prod μ) := by
  intro μ
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hint_cc : IntegrableOn F (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
    hF.continuousOn.integrableOn_compact hcomp
  dsimp [μ]
  rw [Measure.prod_restrict]
  exact hint_cc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma integral_unit_periodic_sub_right {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (c : ℝ) :
    (∫ x in Set.Ioc (0 : ℝ) 1, f (x - c)) = ∫ φ in (0 : ℝ)..1, f φ := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact integral_periodic_sub_right hf_per c

private lemma integral_unit_periodic_const_sub {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (c : ℝ) :
    (∫ x in Set.Ioc (0 : ℝ) 1, f (c - x)) = ∫ φ in (0 : ℝ)..1, f φ := by
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_sub_left,
    sub_zero, show c = (c - 1) + 1 by ring]
  simpa using hf_per.intervalIntegral_add_eq (c - 1) 0

private lemma isFiniteMeasure_unit_Ioc :
    IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

private lemma volume_restrict_Ioc_real_univ :
    (volume.restrict (Set.Ioc (0 : ℝ) 1)).real Set.univ = 1 := by
  rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal zero_le_one]

private lemma integral_unit_cube4_first_const_sub {f₁ : ℝ → ℝ} (hp₁ : Function.Periodic f₁ 1)
    {H : ℝ → ℝ → ℝ × ℝ → ℝ} {c : ℝ}
    (hcont4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ f₁ (p.1 - p.2.1) * H p.1 p.2.1 p.2.2))
    (hinner : ∀ θ₁ θ₂ : ℝ,
      (∫ r : ℝ × ℝ, f₁ (θ₁ - θ₂) * H θ₁ θ₂ r
          ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
            (volume.restrict (Set.Ioc (0 : ℝ) 1)))) =
        f₁ (θ₁ - θ₂) * c) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    (∫ p : ℝ × ℝ × ℝ × ℝ, f₁ (p.1 - p.2.1) * H p.1 p.2.1 p.2.2
        ∂(μ.prod (μ.prod (μ.prod μ)))) =
      (∫ φ in (0 : ℝ)..1, f₁ φ) * c := by
  intro μ
  have := isFiniteMeasure_unit_Ioc
  rw [integral_prod _ (integrable_continuous_unit_cube4 hcont4)]
  have h3_eq : ∀ θ₁ : ℝ,
      (∫ q : ℝ × ℝ × ℝ, f₁ (θ₁ - q.1) * H θ₁ q.1 q.2 ∂(μ.prod (μ.prod μ))) =
        (∫ φ in (0 : ℝ)..1, f₁ φ) * c := fun θ₁ ↦ by
    have hcont3 : Continuous (fun q : ℝ × ℝ × ℝ ↦ f₁ (θ₁ - q.1) * H θ₁ q.1 q.2) :=
      hcont4.comp (continuous_const.prodMk continuous_id)
    rw [integral_prod _ (integrable_continuous_unit_cube3 hcont3),
      integral_congr_ae (Filter.Eventually.of_forall (hinner θ₁)), integral_mul_const,
      integral_unit_periodic_const_sub hp₁ θ₁]
  rw [integral_congr_ae (Filter.Eventually.of_forall h3_eq), integral_const,
    volume_restrict_Ioc_real_univ, one_smul]

private lemma integral_triple_prod_123 {f₁ f₂ f₃ : ℝ → ℝ}
    (hc₁ : Continuous f₁) (hc₂ : Continuous f₂) (hc₃ : Continuous f₃)
    (hp₁ : Function.Periodic f₁ 1) (hp₂ : Function.Periodic f₂ 1)
    (hp₃ : Function.Periodic f₃ 1) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    (∫ p : ℝ × ℝ × ℝ × ℝ, f₁ (p.1 - p.2.1) * f₂ (p.2.2.2 - p.2.2.1) * f₃ (p.1 - p.2.2.1)
        ∂(μ.prod (μ.prod (μ.prod μ)))) =
      (∫ φ in (0 : ℝ)..1, f₁ φ) * (∫ φ in (0 : ℝ)..1, f₂ φ) * (∫ φ in (0 : ℝ)..1, f₃ φ) := by
  intro μ
  have hrew : (fun p : ℝ × ℝ × ℝ × ℝ ↦
      f₁ (p.1 - p.2.1) * f₂ (p.2.2.2 - p.2.2.1) * f₃ (p.1 - p.2.2.1)) =
      fun p ↦ f₁ (p.1 - p.2.1) * (f₂ (p.2.2.2 - p.2.2.1) * f₃ (p.1 - p.2.2.1)) :=
    funext fun _ ↦ mul_assoc _ _ _
  rw [hrew]
  refine (integral_unit_cube4_first_const_sub hp₁
    (H := fun θ₁ _ r ↦ f₂ (r.2 - r.1) * f₃ (θ₁ - r.1))
    (c := (∫ φ in (0 : ℝ)..1, f₂ φ) * (∫ φ in (0 : ℝ)..1, f₃ φ)) ?_ ?_).trans
    (mul_assoc _ _ _).symm
  · exact (hc₁.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).mul
      ((hc₂.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
        (hc₃.comp (continuous_fst.sub
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))))
  · intro θ₁ θ₂
    have hcont2 : Continuous (fun r : ℝ × ℝ ↦ f₁ (θ₁ - θ₂) * (f₂ (r.2 - r.1) * f₃ (θ₁ - r.1))) :=
      continuous_const.mul ((hc₂.comp (continuous_snd.sub continuous_fst)).mul
        (hc₃.comp (continuous_const.sub continuous_fst)))
    rw [integral_prod _ (integrable_continuous_unit_cube2 hcont2)]
    have h1_eq : ∀ θ₃ : ℝ, (∫ θ₄, f₁ (θ₁ - θ₂) * (f₂ (θ₄ - θ₃) * f₃ (θ₁ - θ₃)) ∂μ) =
        (f₁ (θ₁ - θ₂) * (∫ φ in (0 : ℝ)..1, f₂ φ)) * f₃ (θ₁ - θ₃) := fun θ₃ ↦ by
      have hrew1 : (fun θ₄ : ℝ ↦ f₁ (θ₁ - θ₂) * (f₂ (θ₄ - θ₃) * f₃ (θ₁ - θ₃))) =
          fun θ₄ : ℝ ↦ (f₁ (θ₁ - θ₂) * f₃ (θ₁ - θ₃)) * f₂ (θ₄ - θ₃) := funext fun _ ↦ by ring
      rw [hrew1, integral_const_mul, integral_unit_periodic_sub_right hp₂ θ₃]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall h1_eq), integral_const_mul,
      integral_unit_periodic_const_sub hp₃ θ₁]
    ring

private lemma integral_triple_prod_124 {f₁ f₂ f₄ : ℝ → ℝ}
    (hc₁ : Continuous f₁) (hc₂ : Continuous f₂) (hc₄ : Continuous f₄)
    (hp₁ : Function.Periodic f₁ 1) (hp₂ : Function.Periodic f₂ 1)
    (hp₄ : Function.Periodic f₄ 1) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    (∫ p : ℝ × ℝ × ℝ × ℝ, f₁ (p.1 - p.2.1) * f₂ (p.2.2.2 - p.2.2.1) * f₄ (p.2.2.2 - p.2.1)
        ∂(μ.prod (μ.prod (μ.prod μ)))) =
      (∫ φ in (0 : ℝ)..1, f₁ φ) * (∫ φ in (0 : ℝ)..1, f₂ φ) * (∫ φ in (0 : ℝ)..1, f₄ φ) := by
  intro μ
  have hrew : (fun p : ℝ × ℝ × ℝ × ℝ ↦
      f₁ (p.1 - p.2.1) * f₂ (p.2.2.2 - p.2.2.1) * f₄ (p.2.2.2 - p.2.1)) =
      fun p ↦ f₁ (p.1 - p.2.1) * (f₂ (p.2.2.2 - p.2.2.1) * f₄ (p.2.2.2 - p.2.1)) :=
    funext fun _ ↦ mul_assoc _ _ _
  rw [hrew]
  refine (integral_unit_cube4_first_const_sub hp₁
    (H := fun _ θ₂ r ↦ f₂ (r.2 - r.1) * f₄ (r.2 - θ₂))
    (c := (∫ φ in (0 : ℝ)..1, f₂ φ) * (∫ φ in (0 : ℝ)..1, f₄ φ)) ?_ ?_).trans
    (mul_assoc _ _ _).symm
  · exact (hc₁.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).mul
      ((hc₂.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
        (hc₄.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
          (continuous_fst.comp continuous_snd))))
  · intro θ₁ θ₂
    have hcont2 : Continuous (fun r : ℝ × ℝ ↦ f₁ (θ₁ - θ₂) * (f₂ (r.2 - r.1) * f₄ (r.2 - θ₂))) :=
      continuous_const.mul ((hc₂.comp (continuous_snd.sub continuous_fst)).mul
        (hc₄.comp (continuous_snd.sub continuous_const)))
    rw [integral_prod_symm _ (integrable_continuous_unit_cube2 hcont2)]
    have h1_eq : ∀ θ₄ : ℝ, (∫ θ₃, f₁ (θ₁ - θ₂) * (f₂ (θ₄ - θ₃) * f₄ (θ₄ - θ₂)) ∂μ) =
        (f₁ (θ₁ - θ₂) * (∫ φ in (0 : ℝ)..1, f₂ φ)) * f₄ (θ₄ - θ₂) := fun θ₄ ↦ by
      have hrew1 : (fun θ₃ : ℝ ↦ f₁ (θ₁ - θ₂) * (f₂ (θ₄ - θ₃) * f₄ (θ₄ - θ₂))) =
          fun θ₃ : ℝ ↦ (f₁ (θ₁ - θ₂) * f₄ (θ₄ - θ₂)) * f₂ (θ₄ - θ₃) := funext fun _ ↦ by ring
      rw [hrew1, integral_const_mul, integral_unit_periodic_const_sub hp₂ θ₄]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall h1_eq), integral_const_mul,
      integral_unit_periodic_sub_right hp₄ θ₂]
    ring

private lemma integral_triple_prod_134 {f₁ f₃ f₄ : ℝ → ℝ}
    (hc₁ : Continuous f₁) (hc₃ : Continuous f₃) (hc₄ : Continuous f₄)
    (hp₁ : Function.Periodic f₁ 1) (hp₃ : Function.Periodic f₃ 1)
    (hp₄ : Function.Periodic f₄ 1) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    (∫ p : ℝ × ℝ × ℝ × ℝ, f₁ (p.1 - p.2.1) * f₃ (p.1 - p.2.2.1) * f₄ (p.2.2.2 - p.2.1)
        ∂(μ.prod (μ.prod (μ.prod μ)))) =
      (∫ φ in (0 : ℝ)..1, f₁ φ) * (∫ φ in (0 : ℝ)..1, f₃ φ) * (∫ φ in (0 : ℝ)..1, f₄ φ) := by
  intro μ
  have hrew : (fun p : ℝ × ℝ × ℝ × ℝ ↦
      f₁ (p.1 - p.2.1) * f₃ (p.1 - p.2.2.1) * f₄ (p.2.2.2 - p.2.1)) =
      fun p ↦ f₁ (p.1 - p.2.1) * (f₃ (p.1 - p.2.2.1) * f₄ (p.2.2.2 - p.2.1)) :=
    funext fun _ ↦ mul_assoc _ _ _
  rw [hrew]
  refine (integral_unit_cube4_first_const_sub hp₁
    (H := fun θ₁ θ₂ r ↦ f₃ (θ₁ - r.1) * f₄ (r.2 - θ₂))
    (c := (∫ φ in (0 : ℝ)..1, f₃ φ) * (∫ φ in (0 : ℝ)..1, f₄ φ)) ?_ ?_).trans
    (mul_assoc _ _ _).symm
  · exact (hc₁.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).mul
      ((hc₃.comp (continuous_fst.sub
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
        (hc₄.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
          (continuous_fst.comp continuous_snd))))
  · intro θ₁ θ₂
    have hcont2 : Continuous (fun r : ℝ × ℝ ↦ f₁ (θ₁ - θ₂) * (f₃ (θ₁ - r.1) * f₄ (r.2 - θ₂))) :=
      continuous_const.mul ((hc₃.comp (continuous_const.sub continuous_fst)).mul
        (hc₄.comp (continuous_snd.sub continuous_const)))
    rw [integral_prod _ (integrable_continuous_unit_cube2 hcont2)]
    have h1_eq : ∀ θ₃ : ℝ, (∫ θ₄, f₁ (θ₁ - θ₂) * (f₃ (θ₁ - θ₃) * f₄ (θ₄ - θ₂)) ∂μ) =
        (f₁ (θ₁ - θ₂) * (∫ φ in (0 : ℝ)..1, f₄ φ)) * f₃ (θ₁ - θ₃) := fun θ₃ ↦ by
      have hrew1 : (fun θ₄ : ℝ ↦ f₁ (θ₁ - θ₂) * (f₃ (θ₁ - θ₃) * f₄ (θ₄ - θ₂))) =
          fun θ₄ : ℝ ↦ (f₁ (θ₁ - θ₂) * f₃ (θ₁ - θ₃)) * f₄ (θ₄ - θ₂) := funext fun _ ↦ by ring
      rw [hrew1, integral_const_mul, integral_unit_periodic_sub_right hp₄ θ₂]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall h1_eq), integral_const_mul,
      integral_unit_periodic_const_sub hp₃ θ₁]
    ring

private lemma integral_triple_prod_234 {f₂ f₃ f₄ : ℝ → ℝ}
    (hc₂ : Continuous f₂) (hc₃ : Continuous f₃) (hc₄ : Continuous f₄)
    (hp₂ : Function.Periodic f₂ 1) (hp₃ : Function.Periodic f₃ 1)
    (hp₄ : Function.Periodic f₄ 1) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    (∫ p : ℝ × ℝ × ℝ × ℝ, f₂ (p.2.2.2 - p.2.2.1) * f₃ (p.1 - p.2.2.1) * f₄ (p.2.2.2 - p.2.1)
        ∂(μ.prod (μ.prod (μ.prod μ)))) =
      (∫ φ in (0 : ℝ)..1, f₂ φ) * (∫ φ in (0 : ℝ)..1, f₃ φ) * (∫ φ in (0 : ℝ)..1, f₄ φ) := by
  intro μ
  have := isFiniteMeasure_unit_Ioc
  have hcont4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦
      f₂ (p.2.2.2 - p.2.2.1) * f₃ (p.1 - p.2.2.1) * f₄ (p.2.2.2 - p.2.1)) :=
    ((hc₂.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
      (hc₃.comp (continuous_fst.sub
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
      (hc₄.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_fst.comp continuous_snd)))
  rw [integral_prod_symm _ (integrable_continuous_unit_cube4 hcont4)]
  have h1_eq : ∀ q : ℝ × ℝ × ℝ,
      (∫ θ₁, f₂ (q.2.2 - q.2.1) * f₃ (θ₁ - q.2.1) * f₄ (q.2.2 - q.1) ∂μ) =
        (∫ φ in (0 : ℝ)..1, f₃ φ) * (f₂ (q.2.2 - q.2.1) * f₄ (q.2.2 - q.1)) := fun q ↦ by
    have hrew : (fun θ₁ : ℝ ↦ f₂ (q.2.2 - q.2.1) * f₃ (θ₁ - q.2.1) * f₄ (q.2.2 - q.1)) =
        fun θ₁ : ℝ ↦ (f₂ (q.2.2 - q.2.1) * f₄ (q.2.2 - q.1)) * f₃ (θ₁ - q.2.1) :=
      funext fun _ ↦ by ring
    rw [hrew, integral_const_mul, integral_unit_periodic_sub_right hp₃ q.2.1]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h1_eq), integral_const_mul]
  have hcont3 : Continuous (fun q : ℝ × ℝ × ℝ ↦ f₂ (q.2.2 - q.2.1) * f₄ (q.2.2 - q.1)) :=
    (hc₂.comp ((continuous_snd.comp continuous_snd).sub
      (continuous_fst.comp continuous_snd))).mul
      (hc₄.comp ((continuous_snd.comp continuous_snd).sub continuous_fst))
  rw [integral_prod_symm _ (integrable_continuous_unit_cube3 hcont3)]
  have h2_eq : ∀ r : ℝ × ℝ, (∫ θ₂, f₂ (r.2 - r.1) * f₄ (r.2 - θ₂) ∂μ) =
      (∫ φ in (0 : ℝ)..1, f₄ φ) * f₂ (r.2 - r.1) := fun r ↦ by
    rw [integral_const_mul, integral_unit_periodic_const_sub hp₄ r.2]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h2_eq), integral_const_mul]
  have hcont2 : Continuous (fun r : ℝ × ℝ ↦ f₂ (r.2 - r.1)) :=
    hc₂.comp (continuous_snd.sub continuous_fst)
  rw [integral_prod _ (integrable_continuous_unit_cube2 hcont2)]
  have h3_eq : ∀ θ₃ : ℝ, (∫ θ₄, f₂ (θ₄ - θ₃) ∂μ) = ∫ φ in (0 : ℝ)..1, f₂ φ := fun θ₃ ↦
    integral_unit_periodic_sub_right hp₂ θ₃
  rw [integral_congr_ae (Filter.Eventually.of_forall h3_eq), integral_const,
    volume_restrict_Ioc_real_univ, one_smul]
  ring

/-- Four-variable Dirichlet-kernel integral bound:
$\int_{[0,1]^4} K(\theta_1, \theta_2, \theta_3, \theta_4)\,d\theta \le (22 / H)^3$. -/
theorem four_var_dirichletKernel_integral_le {H q₁ q₂ : ℕ} (hH : 1 ≤ H) (hq₁ : 1 ≤ q₁)
    (hq₂ : 1 ≤ q₂) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    (∫ p : ℝ × ℝ × ℝ × ℝ,
        dirichletKernel H q₁ (p.1 - p.2.1) *
          dirichletKernel H q₁ (p.2.2.2 - p.2.2.1) *
          dirichletKernel H q₂ (p.1 - p.2.2.1) *
          dirichletKernel H q₂ (p.2.2.2 - p.2.1)
        ∂(μ.prod (μ.prod (μ.prod μ)))) ≤
      (22 / (H : ℝ)) ^ 3 := by
  intro μ
  have := isFiniteMeasure_unit_Ioc
  let f₁ : ℝ → ℝ := fun φ ↦ dirichletKernel H q₁ φ ^ (4 / 3 : ℝ)
  let f₂ : ℝ → ℝ := fun φ ↦ dirichletKernel H q₂ φ ^ (4 / 3 : ℝ)
  have hc₁ : Continuous f₁ :=
    (continuous_dirichletKernel H q₁).rpow_const (fun _ ↦ Or.inr (by norm_num))
  have hc₂ : Continuous f₂ :=
    (continuous_dirichletKernel H q₂).rpow_const (fun _ ↦ Or.inr (by norm_num))
  have hp₁ : Function.Periodic f₁ 1 := fun x ↦ by dsimp [f₁]; rw [dirichletKernel_periodic]
  have hp₂ : Function.Periodic f₂ 1 := fun x ↦ by dsimp [f₂]; rw [dirichletKernel_periodic]
  let K : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦
    dirichletKernel H q₁ (p.1 - p.2.1) * dirichletKernel H q₁ (p.2.2.2 - p.2.2.1) *
      dirichletKernel H q₂ (p.1 - p.2.2.1) * dirichletKernel H q₂ (p.2.2.2 - p.2.1)
  have hK_cont : Continuous K :=
    ((((continuous_dirichletKernel H q₁).comp
      (continuous_fst.sub (continuous_fst.comp continuous_snd))).mul
      ((continuous_dirichletKernel H q₁).comp
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
      ((continuous_dirichletKernel H q₂).comp
        (continuous_fst.sub (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
      ((continuous_dirichletKernel H q₂).comp
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
          (continuous_fst.comp continuous_snd)))
  let T₁ : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦
    f₁ (p.1 - p.2.1) * f₁ (p.2.2.2 - p.2.2.1) * f₂ (p.1 - p.2.2.1)
  let T₂ : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦
    f₁ (p.1 - p.2.1) * f₁ (p.2.2.2 - p.2.2.1) * f₂ (p.2.2.2 - p.2.1)
  let T₃ : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦
    f₁ (p.1 - p.2.1) * f₂ (p.1 - p.2.2.1) * f₂ (p.2.2.2 - p.2.1)
  let T₄ : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦
    f₁ (p.2.2.2 - p.2.2.1) * f₂ (p.1 - p.2.2.1) * f₂ (p.2.2.2 - p.2.1)
  have hT₁_cont : Continuous T₁ :=
    ((hc₁.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).mul
      (hc₁.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
      (hc₂.comp (continuous_fst.sub (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have hT₂_cont : Continuous T₂ :=
    ((hc₁.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).mul
      (hc₁.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
      (hc₂.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_fst.comp continuous_snd)))
  have hT₃_cont : Continuous T₃ :=
    ((hc₁.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).mul
      (hc₂.comp (continuous_fst.sub
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
      (hc₂.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_fst.comp continuous_snd)))
  have hT₄_cont : Continuous T₄ :=
    ((hc₁.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
      (hc₂.comp (continuous_fst.sub
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
      (hc₂.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_fst.comp continuous_snd)))
  have hpt : ∀ p, K p ≤ (T₁ p + T₂ p + T₃ p + T₄ p) / 4 := fun p ↦ by
    have hgm := four_term_am_gm_cube
      (dirichletKernel_nonneg H q₁ (p.1 - p.2.1))
      (dirichletKernel_nonneg H q₁ (p.2.2.2 - p.2.2.1))
      (dirichletKernel_nonneg H q₂ (p.1 - p.2.2.1))
      (dirichletKernel_nonneg H q₂ (p.2.2.2 - p.2.1))
    have hr : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
        (x * y * z) ^ (4 / 3 : ℝ) = x ^ (4 / 3 : ℝ) * y ^ (4 / 3 : ℝ) * z ^ (4 / 3 : ℝ) :=
      fun x y z hx hy hz ↦ by
        rw [Real.mul_rpow (mul_nonneg hx hy) hz, Real.mul_rpow hx hy]
    rw [hr _ _ _ (dirichletKernel_nonneg _ _ _) (dirichletKernel_nonneg _ _ _)
        (dirichletKernel_nonneg _ _ _),
      hr _ _ _ (dirichletKernel_nonneg _ _ _) (dirichletKernel_nonneg _ _ _)
        (dirichletKernel_nonneg _ _ _),
      hr _ _ _ (dirichletKernel_nonneg _ _ _) (dirichletKernel_nonneg _ _ _)
        (dirichletKernel_nonneg _ _ _),
      hr _ _ _ (dirichletKernel_nonneg _ _ _) (dirichletKernel_nonneg _ _ _)
        (dirichletKernel_nonneg _ _ _)] at hgm
    exact hgm
  let μ₄ := μ.prod (μ.prod (μ.prod μ))
  have hIntK := integrable_continuous_unit_cube4 hK_cont
  have hInt1 := integrable_continuous_unit_cube4 hT₁_cont
  have hInt2 := integrable_continuous_unit_cube4 hT₂_cont
  have hInt3 := integrable_continuous_unit_cube4 hT₃_cont
  have hInt4 := integrable_continuous_unit_cube4 hT₄_cont
  have hInt12 : Integrable (fun p ↦ T₁ p + T₂ p) μ₄ := hInt1.add hInt2
  have hInt123 : Integrable (fun p ↦ T₁ p + T₂ p + T₃ p) μ₄ := hInt12.add hInt3
  have hIntRHS : Integrable (fun p ↦ (T₁ p + T₂ p + T₃ p + T₄ p) / 4) μ₄ :=
    (hInt123.add hInt4).div_const 4
  have hmono :
      ∫ p, K p ∂μ₄ ≤ (∫ p, T₁ p ∂μ₄ + ∫ p, T₂ p ∂μ₄ + ∫ p, T₃ p ∂μ₄ + ∫ p, T₄ p ∂μ₄) / 4 := by
    calc ∫ p, K p ∂μ₄
        ≤ ∫ p, (T₁ p + T₂ p + T₃ p + T₄ p) / 4 ∂μ₄ := integral_mono hIntK hIntRHS hpt
      _ = (∫ p, T₁ p + T₂ p + T₃ p + T₄ p ∂μ₄) / 4 := integral_div 4 _
      _ = (∫ p, T₁ p ∂μ₄ + ∫ p, T₂ p ∂μ₄ + ∫ p, T₃ p ∂μ₄ + ∫ p, T₄ p ∂μ₄) / 4 := by
          rw [integral_add hInt123 hInt4, integral_add hInt12 hInt3, integral_add hInt1 hInt2]
  have hI1 : (∫ φ in (0 : ℝ)..1, f₁ φ) ≤ 22 / (H : ℝ) := integral_dirichletKernel_rpow_le hH hq₁
  have hI2 : (∫ φ in (0 : ℝ)..1, f₂ φ) ≤ 22 / (H : ℝ) := integral_dirichletKernel_rpow_le hH hq₂
  have hI1_nn : 0 ≤ ∫ φ in (0 : ℝ)..1, f₁ φ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hI2_nn : 0 ≤ ∫ φ in (0 : ℝ)..1, f₂ φ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hT1_val := integral_triple_prod_123 hc₁ hc₁ hc₂ hp₁ hp₁ hp₂
  have hT2_val := integral_triple_prod_124 hc₁ hc₁ hc₂ hp₁ hp₁ hp₂
  have hT3_val := integral_triple_prod_134 hc₁ hc₂ hc₂ hp₁ hp₂ hp₂
  have hT4_val := integral_triple_prod_234 hc₁ hc₂ hc₂ hp₁ hp₂ hp₂
  have hB : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      a ≤ 22 / (H : ℝ) → b ≤ 22 / (H : ℝ) → c ≤ 22 / (H : ℝ) →
      a * b * c ≤ (22 / (H : ℝ)) ^ 3 := fun {a b c} ha hb hc ha' hb' hc' ↦ by
    calc a * b * c ≤ (22 / (H : ℝ)) * (22 / (H : ℝ)) * (22 / (H : ℝ)) :=
          mul_le_mul (mul_le_mul ha' hb' hb (by positivity)) hc' hc (by positivity)
      _ = (22 / (H : ℝ)) ^ 3 := by ring
  have h1_bd : ∫ p, T₁ p ∂μ₄ ≤ (22 / (H : ℝ)) ^ 3 := by
    rw [hT1_val]; exact hB hI1_nn hI1_nn hI2_nn hI1 hI1 hI2
  have h2_bd : ∫ p, T₂ p ∂μ₄ ≤ (22 / (H : ℝ)) ^ 3 := by
    rw [hT2_val]; exact hB hI1_nn hI1_nn hI2_nn hI1 hI1 hI2
  have h3_bd : ∫ p, T₃ p ∂μ₄ ≤ (22 / (H : ℝ)) ^ 3 := by
    rw [hT3_val]; exact hB hI1_nn hI2_nn hI2_nn hI1 hI2 hI2
  have h4_bd : ∫ p, T₄ p ∂μ₄ ≤ (22 / (H : ℝ)) ^ 3 := by
    rw [hT4_val]; exact hB hI1_nn hI2_nn hI2_nn hI1 hI2 hI2
  linarith

/-! ### 4. Gowers-Box to Dyadic Fourier Supremum Bound -/

private lemma mul_integral_eq_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν₁ : Measure α} {ν₂ : Measure β} [SFinite ν₁] [SFinite ν₂]
    {f : α → ℂ} {g : β → ℂ} (hf : Integrable f ν₁) (hg : Integrable g ν₂) :
    (∫ x, f x ∂ν₁) * (∫ y, g y ∂ν₂) = ∫ p, f p.1 * g p.2 ∂(ν₁.prod ν₂) := by
  rw [integral_prod _ (hf.mul_prod hg)]
  symm
  calc ∫ x, ∫ y, f x * g y ∂ν₂ ∂ν₁
      = ∫ x, f x * ∫ y, g y ∂ν₂ ∂ν₁ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        exact integral_const_mul (f x) g
    _ = (∫ x, f x ∂ν₁) * ∫ y, g y ∂ν₂ := integral_mul_const _ _

private lemma card_dyadicInterval_le_two_mul {X : ℝ} (hX : 2 ≤ X) :
    ((dyadicInterval X).card : ℝ) ≤ 2 * X := by
  have hc1_lo : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have hc2_hi : (⌈2 * X⌉₊ : ℝ) < 2 * X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hle : ⌈X⌉₊ ≤ ⌈2 * X⌉₊ := Nat.ceil_mono (by linarith)
  rw [dyadicInterval_def, Nat.card_Ico, Nat.cast_sub hle]
  linarith

private lemma four_fold_periodic_shift {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hp₁ : ∀ θ₁ θ₂ θ₃ θ₄, G (θ₁ + 1) θ₂ θ₃ θ₄ = G θ₁ θ₂ θ₃ θ₄)
    (hp₂ : ∀ θ₁ θ₂ θ₃ θ₄, G θ₁ (θ₂ + 1) θ₃ θ₄ = G θ₁ θ₂ θ₃ θ₄)
    (hp₃ : ∀ θ₁ θ₂ θ₃ θ₄, G θ₁ θ₂ (θ₃ + 1) θ₄ = G θ₁ θ₂ θ₃ θ₄)
    (hp₄ : ∀ θ₁ θ₂ θ₃ θ₄, G θ₁ θ₂ θ₃ (θ₄ + 1) = G θ₁ θ₂ θ₃ θ₄)
    (hG : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)) (t : ℝ) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    (∫ p : ℝ × ℝ × ℝ × ℝ, G p.1 p.2.1 p.2.2.1 p.2.2.2 ∂(μ.prod (μ.prod (μ.prod μ)))) =
      ∫ p : ℝ × ℝ × ℝ × ℝ, G (p.1 + t) (p.2.1 + t) (p.2.2.1 + t) (p.2.2.2 + t)
        ∂(μ.prod (μ.prod (μ.prod μ))) := by
  intro μ
  have := isFiniteMeasure_unit_Ioc
  let G' : ℝ → ℝ → ℝ → ℝ → ℝ := fun θ₁ θ₂ θ₃ θ₄ ↦ G (θ₁ + t) (θ₂ + t) (θ₃ + t) (θ₄ + t)
  have hG' : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ G' p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    hG.comp ((continuous_fst.add continuous_const).prodMk
      (((continuous_fst.comp continuous_snd).add continuous_const).prodMk
        (((continuous_fst.comp (continuous_snd.comp continuous_snd)).add continuous_const).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_snd)).add continuous_const))))
  have hL : (∫ p : ℝ × ℝ × ℝ × ℝ, G p.1 p.2.1 p.2.2.1 p.2.2.2 ∂(μ.prod (μ.prod (μ.prod μ)))) =
      ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, ∫ θ₃ in (0 : ℝ)..1, ∫ θ₄ in (0 : ℝ)..1,
        G θ₁ θ₂ θ₃ θ₄ := by
    rw [integral_prod _ (integrable_continuous_unit_cube4 hG)]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ₁ ↦ ?_)
    dsimp only
    have h3 : Continuous (fun q : ℝ × ℝ × ℝ ↦ G θ₁ q.1 q.2.1 q.2.2) :=
      hG.comp (continuous_const.prodMk continuous_id)
    rw [integral_prod _ (integrable_continuous_unit_cube3 h3)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ₂ ↦ ?_)
    dsimp only
    have h2 : Continuous (fun r : ℝ × ℝ ↦ G θ₁ θ₂ r.1 r.2) :=
      hG.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact integral_prod _ (integrable_continuous_unit_cube2 h2)
  have hR : (∫ p : ℝ × ℝ × ℝ × ℝ, G' p.1 p.2.1 p.2.2.1 p.2.2.2 ∂(μ.prod (μ.prod (μ.prod μ)))) =
      ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, ∫ θ₃ in (0 : ℝ)..1, ∫ θ₄ in (0 : ℝ)..1,
        G' θ₁ θ₂ θ₃ θ₄ := by
    rw [integral_prod _ (integrable_continuous_unit_cube4 hG')]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ₁ ↦ ?_)
    dsimp only
    have h3 : Continuous (fun q : ℝ × ℝ × ℝ ↦ G' θ₁ q.1 q.2.1 q.2.2) :=
      hG'.comp (continuous_const.prodMk continuous_id)
    rw [integral_prod _ (integrable_continuous_unit_cube3 h3)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ₂ ↦ ?_)
    dsimp only
    have h2 : Continuous (fun r : ℝ × ℝ ↦ G' θ₁ θ₂ r.1 r.2) :=
      hG'.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact integral_prod _ (integrable_continuous_unit_cube2 h2)
  rw [hL, hR]
  have s1 : (∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, ∫ θ₃ in (0 : ℝ)..1, ∫ θ₄ in (0 : ℝ)..1,
        G θ₁ θ₂ θ₃ θ₄) =
      ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, ∫ θ₃ in (0 : ℝ)..1, ∫ θ₄ in (0 : ℝ)..1,
        G (θ₁ + t) θ₂ θ₃ θ₄ := by
    let F₁ : ℝ → ℝ := fun θ₁ ↦
      ∫ θ₂ in (0 : ℝ)..1, ∫ θ₃ in (0 : ℝ)..1, ∫ θ₄ in (0 : ℝ)..1, G θ₁ θ₂ θ₃ θ₄
    have hpF₁ : Function.Periodic F₁ 1 := fun θ₁ ↦ by
      dsimp [F₁]; congr 1; ext θ₂; congr 1; ext θ₃; congr 1; ext θ₄; exact hp₁ θ₁ θ₂ θ₃ θ₄
    exact (integral_periodic_add_right hpF₁ t).symm
  have s2 : (∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, ∫ θ₃ in (0 : ℝ)..1, ∫ θ₄ in (0 : ℝ)..1,
        G (θ₁ + t) θ₂ θ₃ θ₄) =
      ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, ∫ θ₃ in (0 : ℝ)..1, ∫ θ₄ in (0 : ℝ)..1,
        G (θ₁ + t) (θ₂ + t) θ₃ θ₄ := by
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
    let F₂ : ℝ → ℝ := fun θ₂ ↦
      ∫ θ₃ in (0 : ℝ)..1, ∫ θ₄ in (0 : ℝ)..1, G (θ₁ + t) θ₂ θ₃ θ₄
    have hpF₂ : Function.Periodic F₂ 1 := fun θ₂ ↦ by
      dsimp [F₂]; congr 1; ext θ₃; congr 1; ext θ₄; exact hp₂ (θ₁ + t) θ₂ θ₃ θ₄
    exact (integral_periodic_add_right hpF₂ t).symm
  have s3 : (∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, ∫ θ₃ in (0 : ℝ)..1, ∫ θ₄ in (0 : ℝ)..1,
        G (θ₁ + t) (θ₂ + t) θ₃ θ₄) =
      ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, ∫ θ₃ in (0 : ℝ)..1, ∫ θ₄ in (0 : ℝ)..1,
        G (θ₁ + t) (θ₂ + t) (θ₃ + t) θ₄ := by
    refine intervalIntegral.integral_congr fun θ₁ _ ↦
      intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
    let F₃ : ℝ → ℝ := fun θ₃ ↦ ∫ θ₄ in (0 : ℝ)..1, G (θ₁ + t) (θ₂ + t) θ₃ θ₄
    have hpF₃ : Function.Periodic F₃ 1 := fun θ₃ ↦ by
      dsimp [F₃]; congr 1; ext θ₄; exact hp₃ (θ₁ + t) (θ₂ + t) θ₃ θ₄
    exact (integral_periodic_add_right hpF₃ t).symm
  have s4 : (∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, ∫ θ₃ in (0 : ℝ)..1, ∫ θ₄ in (0 : ℝ)..1,
        G (θ₁ + t) (θ₂ + t) (θ₃ + t) θ₄) =
      ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, ∫ θ₃ in (0 : ℝ)..1, ∫ θ₄ in (0 : ℝ)..1,
        G' θ₁ θ₂ θ₃ θ₄ := by
    refine intervalIntegral.integral_congr fun θ₁ _ ↦
      intervalIntegral.integral_congr fun θ₂ _ ↦
        intervalIntegral.integral_congr fun θ₃ _ ↦ ?_
    exact (integral_periodic_add_right (f := G (θ₁ + t) (θ₂ + t) (θ₃ + t))
      (fun θ₄ ↦ hp₄ (θ₁ + t) (θ₂ + t) (θ₃ + t) θ₄) t).symm
  exact s1.trans (s2.trans (s3.trans s4))

private lemma unifAvg_integral {α Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (S : Finset α) (F : α → Ω → ℂ) (hF : ∀ a ∈ S, Integrable (F a) ν) :
    unifAvg S (fun a ↦ ∫ ω, F a ω ∂ν) = ∫ ω, unifAvg S (fun a ↦ F a ω) ∂ν := by
  simp only [unifAvg_def]
  rw [← integral_finsetSum S hF, ← integral_const_mul]

private lemma integrable_unifAvg {α Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (S : Finset α) (F : α → Ω → ℂ) (hF : ∀ a ∈ S, Integrable (F a) ν) :
    Integrable (fun ω ↦ unifAvg S (fun a ↦ F a ω)) ν := by
  simp only [unifAvg_def]
  exact (integrable_finsetSum S hF).const_mul _

private lemma unifAvg_mul_const {α : Type*} (S : Finset α) (f : α → ℂ) (c : ℂ) :
    unifAvg S (fun a ↦ f a * c) = unifAvg S f * c := by
  simp only [unifAvg_def, ← Finset.sum_mul]; ring

private lemma unifAvg_box_factor_eq {α β : Type*} (S : Finset α) (T : Finset β)
    (c : ℂ) (fn : α → ℂ) (g₁₁ g₁₂ g₂₁ g₂₂ : β → ℂ) :
    unifAvg S (fun n ↦ unifAvg (T ×ˢ T) (fun h₁ ↦ unifAvg (T ×ˢ T) (fun h₂ ↦
      c * (fn n * g₁₁ h₁.1 * g₁₂ h₁.2 * g₂₁ h₂.1 * g₂₂ h₂.2)))) =
      c * unifAvg S fn * unifAvg T g₁₁ * unifAvg T g₁₂ * unifAvg T g₂₁ * unifAvg T g₂₂ := by
  have h2 : ∀ n h₁₁ h₁₂,
      unifAvg (T ×ˢ T) (fun h₂ ↦
        c * (fn n * g₁₁ h₁₁ * g₁₂ h₁₂ * g₂₁ h₂.1 * g₂₂ h₂.2)) =
        (c * fn n * (g₁₁ h₁₁ * g₁₂ h₁₂)) * (unifAvg T g₂₁ * unifAvg T g₂₂) := by
    intro n h₁₁ h₁₂
    have hrew : (fun h₂ : β × β ↦ c * (fn n * g₁₁ h₁₁ * g₁₂ h₁₂ * g₂₁ h₂.1 * g₂₂ h₂.2)) =
        fun h₂ ↦ (c * fn n * (g₁₁ h₁₁ * g₁₂ h₁₂)) * (g₂₁ h₂.1 * g₂₂ h₂.2) :=
      funext fun _ ↦ by ring
    rw [hrew, unifAvg_const_mul, unifAvg_product T T (fun a b ↦ g₂₁ a * g₂₂ b)]
    simp_rw [unifAvg_const_mul, unifAvg_mul_const]
  simp_rw [h2, unifAvg_mul_const]
  have h1 : ∀ n,
      unifAvg (T ×ˢ T) (fun h₁ ↦ c * fn n * (g₁₁ h₁.1 * g₁₂ h₁.2)) =
        (c * fn n) * (unifAvg T g₁₁ * unifAvg T g₁₂) := fun n ↦ by
    rw [unifAvg_const_mul, unifAvg_product T T (fun a b ↦ g₁₁ a * g₁₂ b)]
    simp_rw [unifAvg_const_mul, unifAvg_mul_const]
  simp_rw [h1, unifAvg_mul_const, unifAvg_const_mul]
  ring

private lemma diffOpScaled_eq_integral_cube4 {I : Finset ℤ} {ψ : ℤ → ℂ}
    (hψ_supp : ∀ m : ℤ, m ∉ I → ψ m = 0) {q₁ q₂ n : ℕ} {h₁ h₂ : ℕ × ℕ} :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    let wh : ℝ → ℂ := intFourier I ψ
    diffOpScaled (q₁ : ℤ) h₁.1 h₁.2 (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ) =
      ∫ p : ℝ × ℝ × ℝ × ℝ,
        (wh p.1 * starRingEnd ℂ (wh p.2.1) * starRingEnd ℂ (wh p.2.2.1) * wh p.2.2.2) *
          (CircleMethod.stdExp ((p.1 - p.2.1 - p.2.2.1 + p.2.2.2) * (n : ℝ)) *
            CircleMethod.stdExp ((q₁ : ℝ) * (p.1 - p.2.1) * (h₁.1 : ℝ)) *
            CircleMethod.stdExp ((q₁ : ℝ) * (p.2.2.2 - p.2.2.1) * (h₁.2 : ℝ)) *
            CircleMethod.stdExp ((q₂ : ℝ) * (p.1 - p.2.2.1) * (h₂.1 : ℝ)) *
            CircleMethod.stdExp ((q₂ : ℝ) * (p.2.2.2 - p.2.1) * (h₂.2 : ℝ)))
        ∂(μ.prod (μ.prod (μ.prod μ))) := by
  intro μ wh
  have hwh_cont : Continuous wh := continuous_intFourier I ψ
  have hinv_pos : ∀ m : ℤ, ψ m = ∫ θ, wh θ * CircleMethod.stdExp (θ * (m : ℝ)) ∂μ := by
    intro m
    have hif : (if m ∈ I then ψ m else 0) = ψ m := by
      split_ifs with hm
      · rfl
      · exact (hψ_supp m hm).symm
    rw [← hif, ← integral_intFourier_mul_stdExp I ψ m, intervalIntegral.integral_of_le zero_le_one]
  have hinv_conj : ∀ m : ℤ,
      starRingEnd ℂ (ψ m) =
        ∫ θ, starRingEnd ℂ (wh θ) * CircleMethod.stdExp (-(θ * (m : ℝ))) ∂μ := by
    intro m
    have h1 := congrArg (starRingEnd ℂ) (hinv_pos m)
    rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.intervalIntegral_conj,
      intervalIntegral.integral_of_le zero_le_one] at h1
    refine h1.trans (integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_))
    dsimp only
    rw [map_mul, ← Complex.star_def, CircleMethod.star_stdExp]
  have hcont_pos : ∀ m : ℤ, Continuous (fun θ : ℝ ↦ wh θ * CircleMethod.stdExp (θ * (m : ℝ))) :=
    fun m ↦ hwh_cont.mul (CircleMethod.continuous_stdExp.comp (continuous_id.mul continuous_const))
  have hcont_neg : ∀ m : ℤ,
      Continuous (fun θ : ℝ ↦ starRingEnd ℂ (wh θ) * CircleMethod.stdExp (-(θ * (m : ℝ)))) :=
    fun m ↦ (Complex.continuous_conj.comp hwh_cont).mul
      (CircleMethod.continuous_stdExp.comp (continuous_id.mul continuous_const).neg)
  have hint_pos : ∀ m : ℤ, Integrable (fun θ : ℝ ↦ wh θ * CircleMethod.stdExp (θ * (m : ℝ))) μ :=
    fun m ↦ ((hcont_pos m).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hint_neg : ∀ m : ℤ,
      Integrable (fun θ : ℝ ↦ starRingEnd ℂ (wh θ) * CircleMethod.stdExp (-(θ * (m : ℝ)))) μ :=
    fun m ↦ ((hcont_neg m).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  let m₁ : ℤ := (n : ℤ) + (q₁ : ℤ) * h₁.1 + (q₂ : ℤ) * h₂.1
  let m₂ : ℤ := (n : ℤ) + (q₁ : ℤ) * h₁.1 + (q₂ : ℤ) * h₂.2
  let m₃ : ℤ := (n : ℤ) + (q₁ : ℤ) * h₁.2 + (q₂ : ℤ) * h₂.1
  let m₄ : ℤ := (n : ℤ) + (q₁ : ℤ) * h₁.2 + (q₂ : ℤ) * h₂.2
  have hsplit : diffOpScaled (q₁ : ℤ) h₁.1 h₁.2 (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ) =
      ψ m₁ * (starRingEnd ℂ (ψ m₂) * (starRingEnd ℂ (ψ m₃) * ψ m₄)) := by
    simp only [diffOpScaled_apply, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      m₁, m₂, m₃, m₄]
    ring_nf
  rw [hsplit, hinv_pos m₁, hinv_conj m₂, hinv_conj m₃, hinv_pos m₄]
  have h34 := mul_integral_eq_prod (hint_neg m₃) (hint_pos m₄)
  have h234 := mul_integral_eq_prod (hint_neg m₂) ((hint_neg m₃).mul_prod (hint_pos m₄))
  have h1234 := mul_integral_eq_prod (hint_pos m₁)
    ((hint_neg m₂).mul_prod ((hint_neg m₃).mul_prod (hint_pos m₄)))
  rw [h34, h234, h1234]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  have hexp_eq :
      CircleMethod.stdExp (p.1 * (m₁ : ℝ)) * CircleMethod.stdExp (-(p.2.1 * (m₂ : ℝ))) *
          CircleMethod.stdExp (-(p.2.2.1 * (m₃ : ℝ))) * CircleMethod.stdExp (p.2.2.2 * (m₄ : ℝ)) =
        CircleMethod.stdExp ((p.1 - p.2.1 - p.2.2.1 + p.2.2.2) * (n : ℝ)) *
          CircleMethod.stdExp ((q₁ : ℝ) * (p.1 - p.2.1) * (h₁.1 : ℝ)) *
          CircleMethod.stdExp ((q₁ : ℝ) * (p.2.2.2 - p.2.2.1) * (h₁.2 : ℝ)) *
          CircleMethod.stdExp ((q₂ : ℝ) * (p.1 - p.2.2.1) * (h₂.1 : ℝ)) *
          CircleMethod.stdExp ((q₂ : ℝ) * (p.2.2.2 - p.2.1) * (h₂.2 : ℝ)) := by
    dsimp [m₁, m₂, m₃, m₄]
    rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add,
      ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add,
      ← CircleMethod.stdExp_add]
    congr 1; push_cast; ring
  calc wh p.1 * CircleMethod.stdExp (p.1 * (m₁ : ℝ)) *
        (starRingEnd ℂ (wh p.2.1) * CircleMethod.stdExp (-(p.2.1 * (m₂ : ℝ))) *
          (starRingEnd ℂ (wh p.2.2.1) * CircleMethod.stdExp (-(p.2.2.1 * (m₃ : ℝ))) *
            (wh p.2.2.2 * CircleMethod.stdExp (p.2.2.2 * (m₄ : ℝ)))))
      = (wh p.1 * starRingEnd ℂ (wh p.2.1) * starRingEnd ℂ (wh p.2.2.1) * wh p.2.2.2) *
          (CircleMethod.stdExp (p.1 * (m₁ : ℝ)) * CircleMethod.stdExp (-(p.2.1 * (m₂ : ℝ))) *
            CircleMethod.stdExp (-(p.2.2.1 * (m₃ : ℝ))) *
            CircleMethod.stdExp (p.2.2.2 * (m₄ : ℝ))) := by ring
    _ = _ := by rw [hexp_eq]

private lemma four_fold_shift_avg_eq {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_per : Function.Periodic w 1)
    {K : ℝ × ℝ × ℝ × ℝ → ℝ} (hK_cont : Continuous K)
    (hpK1 : ∀ θ₁ θ₂ θ₃ θ₄, K (θ₁ + 1, θ₂, θ₃, θ₄) = K (θ₁, θ₂, θ₃, θ₄))
    (hpK2 : ∀ θ₁ θ₂ θ₃ θ₄, K (θ₁, θ₂ + 1, θ₃, θ₄) = K (θ₁, θ₂, θ₃, θ₄))
    (hpK3 : ∀ θ₁ θ₂ θ₃ θ₄, K (θ₁, θ₂, θ₃ + 1, θ₄) = K (θ₁, θ₂, θ₃, θ₄))
    (hpK4 : ∀ θ₁ θ₂ θ₃ θ₄, K (θ₁, θ₂, θ₃, θ₄ + 1) = K (θ₁, θ₂, θ₃, θ₄))
    (hK_diag : ∀ p : ℝ × ℝ × ℝ × ℝ, ∀ t : ℝ,
      K (p.1 + t, p.2.1 + t, p.2.2.1 + t, p.2.2.2 + t) = K p) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    (∫ p : ℝ × ℝ × ℝ × ℝ, ((w p.1 + w p.2.1 + w p.2.2.1 + w p.2.2.2) / 4) * K p
        ∂(μ.prod (μ.prod (μ.prod μ)))) =
      (∫ t in (0 : ℝ)..1, w t) *
        ∫ p : ℝ × ℝ × ℝ × ℝ, K p ∂(μ.prod (μ.prod (μ.prod μ))) := by
  intro μ
  have := isFiniteMeasure_unit_Ioc
  let G : ℝ → ℝ → ℝ → ℝ → ℝ := fun θ₁ θ₂ θ₃ θ₄ ↦
    ((w θ₁ + w θ₂ + w θ₃ + w θ₄) / 4) * K (θ₁, θ₂, θ₃, θ₄)
  have hW_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦
      (w p.1 + w p.2.1 + w p.2.2.1 + w p.2.2.2) / 4) :=
    ((((hw_cont.comp continuous_fst).add
      (hw_cont.comp (continuous_fst.comp continuous_snd))).add
      (hw_cont.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).add
      (hw_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).div_const 4
  have hG_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    hW_cont.mul hK_cont
  have hshift : ∀ t : ℝ,
      (∫ p : ℝ × ℝ × ℝ × ℝ, G p.1 p.2.1 p.2.2.1 p.2.2.2 ∂(μ.prod (μ.prod (μ.prod μ)))) =
        ∫ p : ℝ × ℝ × ℝ × ℝ, G (p.1 + t) (p.2.1 + t) (p.2.2.1 + t) (p.2.2.2 + t)
          ∂(μ.prod (μ.prod (μ.prod μ))) := fun t ↦
    four_fold_periodic_shift (G := G)
      (fun θ₁ θ₂ θ₃ θ₄ ↦ by dsimp [G]; rw [hw_per θ₁, hpK1])
      (fun θ₁ θ₂ θ₃ θ₄ ↦ by dsimp [G]; rw [hw_per θ₂, hpK2])
      (fun θ₁ θ₂ θ₃ θ₄ ↦ by dsimp [G]; rw [hw_per θ₃, hpK3])
      (fun θ₁ θ₂ θ₃ θ₄ ↦ by dsimp [G]; rw [hw_per θ₄, hpK4])
      hG_cont t
  have hG_joint_cont : Continuous (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      G (q.2.1 + q.1) (q.2.2.1 + q.1) (q.2.2.2.1 + q.1) (q.2.2.2.2 + q.1)) := by
    have hmap : Continuous (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        (q.2.1 + q.1, (q.2.2.1 + q.1, (q.2.2.2.1 + q.1, q.2.2.2.2 + q.1)))) :=
      ((continuous_fst.comp continuous_snd).add continuous_fst).prodMk
        (((continuous_fst.comp (continuous_snd.comp continuous_snd)).add continuous_fst).prodMk
          (((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).add
            continuous_fst).prodMk
            ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).add
              continuous_fst)))
    exact hG_cont.comp hmap
  have hG_joint_int : Integrable (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      G (q.2.1 + q.1) (q.2.2.1 + q.1) (q.2.2.2.1 + q.1) (q.2.2.2.2 + q.1))
      (μ.prod (μ.prod (μ.prod (μ.prod μ)))) :=
    integrable_continuous_unit_cube5 hG_joint_cont
  have hconst_t :
      (∫ p : ℝ × ℝ × ℝ × ℝ, G p.1 p.2.1 p.2.2.1 p.2.2.2 ∂(μ.prod (μ.prod (μ.prod μ)))) =
        ∫ t, (∫ p : ℝ × ℝ × ℝ × ℝ, G (p.1 + t) (p.2.1 + t) (p.2.2.1 + t) (p.2.2.2 + t)
          ∂(μ.prod (μ.prod (μ.prod μ)))) ∂μ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (hshift t).symm), integral_const,
      volume_restrict_Ioc_real_univ, one_smul]
  rw [show (∫ p : ℝ × ℝ × ℝ × ℝ, ((w p.1 + w p.2.1 + w p.2.2.1 + w p.2.2.2) / 4) * K p
      ∂(μ.prod (μ.prod (μ.prod μ)))) =
      ∫ p : ℝ × ℝ × ℝ × ℝ, G p.1 p.2.1 p.2.2.1 p.2.2.2 ∂(μ.prod (μ.prod (μ.prod μ))) from rfl]
  rw [hconst_t, integral_integral_swap hG_joint_int]
  have hinner_t : ∀ p : ℝ × ℝ × ℝ × ℝ,
      (∫ t, G (p.1 + t) (p.2.1 + t) (p.2.2.1 + t) (p.2.2.2 + t) ∂μ) =
        (∫ t in (0 : ℝ)..1, w t) * K p := fun p ↦ by
    have hK_shift : ∀ t : ℝ, G (p.1 + t) (p.2.1 + t) (p.2.2.1 + t) (p.2.2.2 + t) =
        ((w (p.1 + t) + w (p.2.1 + t) + w (p.2.2.1 + t) + w (p.2.2.2 + t)) / 4) * K p :=
      fun t ↦ by dsimp [G]; rw [hK_diag p t]
    simp_rw [hK_shift, integral_mul_const]
    congr 1
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div]
    have hint_t : ∀ c : ℝ, IntervalIntegrable (fun t : ℝ ↦ w (c + t)) volume 0 1 :=
      fun c ↦ (hw_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 1
    have hsh : ∀ c : ℝ, (∫ t in (0 : ℝ)..1, w (c + t)) = ∫ t in (0 : ℝ)..1, w t := fun c ↦ by
      simp_rw [add_comm c]; exact integral_periodic_add_right hw_per c
    rw [intervalIntegral.integral_add (((hint_t _).add (hint_t _)).add (hint_t _)) (hint_t _),
      intervalIntegral.integral_add ((hint_t _).add (hint_t _)) (hint_t _),
      intervalIntegral.integral_add (hint_t _) (hint_t _), hsh, hsh, hsh, hsh]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner_t), integral_const_mul]

/-- Passing from a four-fold Gowers--Peluse box average over `[⌊2X⌋₊]` and `[H]` of size `η`
to a lower bound on the complex dyadic Fourier supremum `complexDyadicFourierSup X ψ` for
1-bounded `ψ` supported on `dyadicInterval X`. -/
theorem gowers_box_to_complexDyadicFourierSup {X η : ℝ} {H q₁ q₂ : ℕ} {ψ : ℤ → ℂ}
    (hX : 2 ≤ X) (hH : 1 ≤ H) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hψ : IsOneBounded ψ)
    (hψ_supp : ∀ n : ℤ, (∀ x ∈ dyadicInterval X, n ≠ (x : ℤ)) → ψ n = 0)
    (hbox : η ≤ (unifAvg (intervalIcc ⌊2 * X⌋₊) (fun n ↦
      unifAvg (intervalIcc H ×ˢ intervalIcc H) (fun h₁ ↦
        unifAvg (intervalIcc H ×ˢ intervalIcc H) (fun h₂ ↦
          diffOpScaled (q₁ : ℤ) h₁.1 h₁.2
            (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ))))).re) :
    (1 / 150 : ℝ) * Real.sqrt η * (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt X ≤
      complexDyadicFourierSup X ψ := by
  by_cases hη0 : η ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hη0]; simp only [mul_zero, zero_mul, zero_div]
    exact complexDyadicFourierSup_nonneg X ψ
  push Not at hη0
  have hX0 : 0 < X := by linarith
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  let I : Finset ℤ := (dyadicInterval X).image (Nat.cast : ℕ → ℤ)
  let wh : ℝ → ℂ := intFourier I ψ
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let μ₄ := μ.prod (μ.prod (μ.prod μ))
  have hwh_cont : Continuous wh := continuous_intFourier I ψ
  have hwh_per : Function.Periodic wh 1 := intFourier_periodic I ψ
  have hψ_suppI : ∀ m : ℤ, m ∉ I → ψ m = 0 := fun m hm ↦
    hψ_supp m fun x hx heq ↦ hm (Finset.mem_image.mpr ⟨x, hx, heq.symm⟩)
  let Φ : ℝ × ℝ × ℝ × ℝ → ℂ := fun p ↦
    wh p.1 * starRingEnd ℂ (wh p.2.1) * starRingEnd ℂ (wh p.2.2.1) * wh p.2.2.2
  let E : ℕ → ℕ × ℕ → ℕ × ℕ → ℝ × ℝ × ℝ × ℝ → ℂ := fun n h₁ h₂ p ↦
    CircleMethod.stdExp ((p.1 - p.2.1 - p.2.2.1 + p.2.2.2) * (n : ℝ)) *
      CircleMethod.stdExp ((q₁ : ℝ) * (p.1 - p.2.1) * (h₁.1 : ℝ)) *
      CircleMethod.stdExp ((q₁ : ℝ) * (p.2.2.2 - p.2.2.1) * (h₁.2 : ℝ)) *
      CircleMethod.stdExp ((q₂ : ℝ) * (p.1 - p.2.2.1) * (h₂.1 : ℝ)) *
      CircleMethod.stdExp ((q₂ : ℝ) * (p.2.2.2 - p.2.1) * (h₂.2 : ℝ))
  have hΦ_cont : Continuous Φ :=
    (((hwh_cont.comp continuous_fst).mul
      (Complex.continuous_conj.comp (hwh_cont.comp (continuous_fst.comp continuous_snd)))).mul
      (Complex.continuous_conj.comp
        (hwh_cont.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
      (hwh_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hE_cont : ∀ n h₁ h₂, Continuous (E n h₁ h₂) := fun n h₁ h₂ ↦ by
    have hs : ∀ (c : ℝ) (L : ℝ × ℝ × ℝ × ℝ → ℝ), Continuous L →
        Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ CircleMethod.stdExp (L p * c)) := fun c L hL ↦
      CircleMethod.continuous_stdExp.comp (hL.mul continuous_const)
    have hp1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
    have hp2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
    have hp3 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hp4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    exact ((((hs (n : ℝ) _ (((hp1.sub hp2).sub hp3).add hp4)).mul
      (CircleMethod.continuous_stdExp.comp
        ((continuous_const.mul (hp1.sub hp2)).mul continuous_const))).mul
      (CircleMethod.continuous_stdExp.comp
        ((continuous_const.mul (hp4.sub hp3)).mul continuous_const))).mul
      (CircleMethod.continuous_stdExp.comp
        ((continuous_const.mul (hp1.sub hp3)).mul continuous_const))).mul
      (CircleMethod.continuous_stdExp.comp
        ((continuous_const.mul (hp4.sub hp2)).mul continuous_const))
  have hint_ΦE : ∀ n h₁ h₂, Integrable (fun p ↦ Φ p * E n h₁ h₂ p) μ₄ := fun n h₁ h₂ ↦
    integrable_continuous_unit_cube4 (hΦ_cont.mul (hE_cont n h₁ h₂))
  let P : Finset (ℕ × ℕ) := intervalIcc H ×ˢ intervalIcc H
  let N₂ : ℕ := ⌊2 * X⌋₊
  have hbox_int :
      unifAvg (intervalIcc N₂) (fun n ↦ unifAvg P (fun h₁ ↦ unifAvg P (fun h₂ ↦
        diffOpScaled (q₁ : ℤ) h₁.1 h₁.2 (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ)))) =
      ∫ p, unifAvg (intervalIcc N₂) (fun n ↦ unifAvg P (fun h₁ ↦ unifAvg P (fun h₂ ↦
        Φ p * E n h₁ h₂ p))) ∂μ₄ := by
    have hdiff : ∀ (n : ℕ) (h₁ h₂ : ℕ × ℕ),
        diffOpScaled (q₁ : ℤ) h₁.1 h₁.2 (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ) =
          ∫ p, Φ p * E n h₁ h₂ p ∂μ₄ :=
      fun _ _ _ ↦ diffOpScaled_eq_integral_cube4 hψ_suppI
    simp_rw [hdiff]
    have h1 : ∀ n h₁,
        unifAvg P (fun h₂ ↦ ∫ p, Φ p * E n h₁ h₂ p ∂μ₄) =
          ∫ p, unifAvg P (fun h₂ ↦ Φ p * E n h₁ h₂ p) ∂μ₄ := fun n h₁ ↦
      unifAvg_integral P (fun h₂ p ↦ Φ p * E n h₁ h₂ p) (fun h₂ _ ↦ hint_ΦE n h₁ h₂)
    simp_rw [h1]
    have h2 : ∀ n,
        unifAvg P (fun h₁ ↦ ∫ p, unifAvg P (fun h₂ ↦ Φ p * E n h₁ h₂ p) ∂μ₄) =
          ∫ p, unifAvg P (fun h₁ ↦ unifAvg P (fun h₂ ↦ Φ p * E n h₁ h₂ p)) ∂μ₄ := fun n ↦
      unifAvg_integral P _ fun h₁ _ ↦ integrable_unifAvg P _ fun h₂ _ ↦ hint_ΦE n h₁ h₂
    simp_rw [h2]
    exact unifAvg_integral (intervalIcc N₂) _ fun n _ ↦
      integrable_unifAvg P _ fun h₁ _ ↦ integrable_unifAvg P _ fun h₂ _ ↦ hint_ΦE n h₁ h₂
  let A_n : (ℝ × ℝ × ℝ × ℝ) → ℂ := fun p ↦
    unifAvg (intervalIcc N₂) (fun n ↦
      CircleMethod.stdExp ((p.1 - p.2.1 - p.2.2.1 + p.2.2.2) * (n : ℝ)))
  let A₁₁ : (ℝ × ℝ × ℝ × ℝ) → ℂ := fun p ↦
    unifAvg (intervalIcc H) (fun h₁₁ ↦ CircleMethod.stdExp ((q₁ : ℝ) * (p.1 - p.2.1) * (h₁₁ : ℝ)))
  let A₁₂ : (ℝ × ℝ × ℝ × ℝ) → ℂ := fun p ↦
    unifAvg (intervalIcc H) (fun h₁₂ ↦
      CircleMethod.stdExp ((q₁ : ℝ) * (p.2.2.2 - p.2.2.1) * (h₁₂ : ℝ)))
  let A₂₁ : (ℝ × ℝ × ℝ × ℝ) → ℂ := fun p ↦
    unifAvg (intervalIcc H) (fun h₂₁ ↦
      CircleMethod.stdExp ((q₂ : ℝ) * (p.1 - p.2.2.1) * (h₂₁ : ℝ)))
  let A₂₂ : (ℝ × ℝ × ℝ × ℝ) → ℂ := fun p ↦
    unifAvg (intervalIcc H) (fun h₂₂ ↦
      CircleMethod.stdExp ((q₂ : ℝ) * (p.2.2.2 - p.2.1) * (h₂₂ : ℝ)))
  have hfac : ∀ p : ℝ × ℝ × ℝ × ℝ,
      unifAvg (intervalIcc N₂) (fun n ↦ unifAvg P (fun h₁ ↦ unifAvg P (fun h₂ ↦
        Φ p * E n h₁ h₂ p))) =
      Φ p * A_n p * A₁₁ p * A₁₂ p * A₂₁ p * A₂₂ p := fun p ↦ by
    dsimp [P, A_n, A₁₁, A₁₂, A₂₁, A₂₂, E]
    exact unifAvg_box_factor_eq (intervalIcc N₂) (intervalIcc H) (Φ p)
      (fun n ↦ CircleMethod.stdExp ((p.1 - p.2.1 - p.2.2.1 + p.2.2.2) * (n : ℝ)))
      (fun h₁₁ ↦ CircleMethod.stdExp ((q₁ : ℝ) * (p.1 - p.2.1) * (h₁₁ : ℝ)))
      (fun h₁₂ ↦ CircleMethod.stdExp ((q₁ : ℝ) * (p.2.2.2 - p.2.2.1) * (h₁₂ : ℝ)))
      (fun h₂₁ ↦ CircleMethod.stdExp ((q₂ : ℝ) * (p.1 - p.2.2.1) * (h₂₁ : ℝ)))
      (fun h₂₂ ↦ CircleMethod.stdExp ((q₂ : ℝ) * (p.2.2.2 - p.2.1) * (h₂₂ : ℝ)))
  let K : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦
    dirichletKernel H q₁ (p.1 - p.2.1) * dirichletKernel H q₁ (p.2.2.2 - p.2.2.1) *
      dirichletKernel H q₂ (p.1 - p.2.2.1) * dirichletKernel H q₂ (p.2.2.2 - p.2.1)
  have hK_cont : Continuous K :=
    ((((continuous_dirichletKernel H q₁).comp
      (continuous_fst.sub (continuous_fst.comp continuous_snd))).mul
      ((continuous_dirichletKernel H q₁).comp
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
      ((continuous_dirichletKernel H q₂).comp
        (continuous_fst.sub (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
      ((continuous_dirichletKernel H q₂).comp
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
          (continuous_fst.comp continuous_snd)))
  let w : ℝ → ℝ := fun θ ↦ ‖wh θ‖ ^ 4
  have hw_cont : Continuous w := (hwh_cont.norm).pow 4
  have hw_per : Function.Periodic w 1 := fun θ ↦ by dsimp [w]; rw [hwh_per θ]
  let W : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦ (w p.1 + w p.2.1 + w p.2.2.1 + w p.2.2.2) / 4
  have hW_cont : Continuous W :=
    ((((hw_cont.comp continuous_fst).add
      (hw_cont.comp (continuous_fst.comp continuous_snd))).add
      (hw_cont.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).add
      (hw_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).div_const 4
  have hnorm_pt : ∀ p : ℝ × ℝ × ℝ × ℝ,
      ‖Φ p * A_n p * A₁₁ p * A₁₂ p * A₂₁ p * A₂₂ p‖ ≤ W p * K p := fun p ↦ by
    have hAn : ‖A_n p‖ ≤ 1 :=
      norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ (CircleMethod.norm_stdExp _).le
    have hΦ_n : ‖Φ p‖ = ‖wh p.1‖ * ‖wh p.2.1‖ * ‖wh p.2.2.1‖ * ‖wh p.2.2.2‖ := by
      dsimp [Φ]; simp only [norm_mul, Complex.norm_conj]
    have hgm := four_term_am_gm_pow4 ‖wh p.1‖ ‖wh p.2.1‖ ‖wh p.2.2.1‖ ‖wh p.2.2.2‖
    have hK_nn : 0 ≤ K p := mul_nonneg (mul_nonneg (mul_nonneg
      (dirichletKernel_nonneg _ _ _) (dirichletKernel_nonneg _ _ _))
      (dirichletKernel_nonneg _ _ _)) (dirichletKernel_nonneg _ _ _)
    calc ‖Φ p * A_n p * A₁₁ p * A₁₂ p * A₂₁ p * A₂₂ p‖
        = ‖Φ p‖ * ‖A_n p‖ * ‖A₁₁ p‖ * ‖A₁₂ p‖ * ‖A₂₁ p‖ * ‖A₂₂ p‖ := by
          simp only [norm_mul]
      _ = ‖Φ p‖ * ‖A_n p‖ * K p := by
          dsimp [K, A₁₁, A₁₂, A₂₁, A₂₂, dirichletKernel]; ring
      _ ≤ ‖Φ p‖ * 1 * K p := by gcongr
      _ = (‖wh p.1‖ * ‖wh p.2.1‖ * ‖wh p.2.2.1‖ * ‖wh p.2.2.2‖) * K p := by
          rw [hΦ_n, mul_one]
      _ ≤ W p * K p := mul_le_mul_of_nonneg_right hgm hK_nn
  have hint_integrand : Integrable (fun p ↦ Φ p * A_n p * A₁₁ p * A₁₂ p * A₂₁ p * A₂₂ p) μ₄ := by
    have hrew : (fun p : ℝ × ℝ × ℝ × ℝ ↦ Φ p * A_n p * A₁₁ p * A₁₂ p * A₂₁ p * A₂₂ p) =
        fun p ↦ unifAvg (intervalIcc N₂) (fun n ↦ unifAvg P (fun h₁ ↦ unifAvg P (fun h₂ ↦
          Φ p * E n h₁ h₂ p))) := funext fun p ↦ (hfac p).symm
    rw [hrew]
    exact integrable_unifAvg (intervalIcc N₂) _ fun n _ ↦
      integrable_unifAvg P _ fun h₁ _ ↦ integrable_unifAvg P _ fun h₂ _ ↦ hint_ΦE n h₁ h₂
  have hη_le_WK : η ≤ ∫ p, W p * K p ∂μ₄ := by
    have h1 : η ≤ ‖∫ p, Φ p * A_n p * A₁₁ p * A₁₂ p * A₂₁ p * A₂₂ p ∂μ₄‖ := by
      calc η ≤ (unifAvg (intervalIcc N₂) (fun n ↦ unifAvg P (fun h₁ ↦ unifAvg P (fun h₂ ↦
            diffOpScaled (q₁ : ℤ) h₁.1 h₁.2
              (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ))))).re := hbox
        _ ≤ ‖unifAvg (intervalIcc N₂) (fun n ↦ unifAvg P (fun h₁ ↦ unifAvg P (fun h₂ ↦
            diffOpScaled (q₁ : ℤ) h₁.1 h₁.2
              (diffOpScaled (q₂ : ℤ) h₂.1 h₂.2 ψ) (n : ℤ))))‖ := Complex.re_le_norm _
        _ = ‖∫ p, Φ p * A_n p * A₁₁ p * A₁₂ p * A₂₁ p * A₂₂ p ∂μ₄‖ := by
            rw [hbox_int]; simp_rw [hfac]
    exact h1.trans ((norm_integral_le_integral_norm _).trans
      (integral_mono hint_integrand.norm (integrable_continuous_unit_cube4 (hW_cont.mul hK_cont))
        hnorm_pt))
  have hper1 : ∀ (q : ℕ) (α : ℝ), dirichletKernel H q (α - 1) = dirichletKernel H q α :=
    fun q α ↦ by
      have := (dirichletKernel_periodic H q (α - 1)).symm; rwa [sub_add_cancel] at this
  have hWK_eq : (∫ p, W p * K p ∂μ₄) = (∫ t in (0 : ℝ)..1, w t) * ∫ p, K p ∂μ₄ := by
    refine four_fold_shift_avg_eq hw_cont hw_per hK_cont ?_ ?_ ?_ ?_ ?_
    · intro θ₁ θ₂ θ₃ θ₄
      dsimp [K]
      rw [show (θ₁ + 1) - θ₂ = (θ₁ - θ₂) + 1 by ring,
        show (θ₁ + 1) - θ₃ = (θ₁ - θ₃) + 1 by ring,
        dirichletKernel_periodic, dirichletKernel_periodic]
    · intro θ₁ θ₂ θ₃ θ₄
      dsimp [K]
      rw [show θ₁ - (θ₂ + 1) = (θ₁ - θ₂) - 1 by ring,
        show θ₄ - (θ₂ + 1) = (θ₄ - θ₂) - 1 by ring, hper1, hper1]
    · intro θ₁ θ₂ θ₃ θ₄
      dsimp [K]
      rw [show θ₄ - (θ₃ + 1) = (θ₄ - θ₃) - 1 by ring,
        show θ₁ - (θ₃ + 1) = (θ₁ - θ₃) - 1 by ring, hper1, hper1]
    · intro θ₁ θ₂ θ₃ θ₄
      dsimp [K]
      rw [show (θ₄ + 1) - θ₃ = (θ₄ - θ₃) + 1 by ring,
        show (θ₄ + 1) - θ₂ = (θ₄ - θ₂) + 1 by ring,
        dirichletKernel_periodic, dirichletKernel_periodic]
    · intro p t; dsimp [K]; ring_nf
  have hI4_le : (∫ t in (0 : ℝ)..1, w t) ≤ complexDyadicFourierSup X ψ ^ 2 * (2 * X) := by
    have hcont2 : Continuous (fun t : ℝ ↦ complexDyadicFourierSup X ψ ^ 2 * ‖wh t‖ ^ 2) :=
      continuous_const.mul ((hwh_cont.norm).pow 2)
    have hpt4 : ∀ t : ℝ, w t ≤ complexDyadicFourierSup X ψ ^ 2 * ‖wh t‖ ^ 2 := fun t ↦ by
      have hb := norm_intFourier_dyadic_le X ψ t
      have hsq : ‖wh t‖ ^ 2 ≤ complexDyadicFourierSup X ψ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
      calc w t = ‖wh t‖ ^ 2 * ‖wh t‖ ^ 2 := by dsimp [w]; ring
        _ ≤ complexDyadicFourierSup X ψ ^ 2 * ‖wh t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hmono4 : (∫ t in (0 : ℝ)..1, w t) ≤
        ∫ t in (0 : ℝ)..1, complexDyadicFourierSup X ψ ^ 2 * ‖wh t‖ ^ 2 :=
      intervalIntegral.integral_mono_on zero_le_one (hw_cont.intervalIntegrable 0 1)
        (hcont2.intervalIntegrable 0 1) (fun t _ ↦ hpt4 t)
    rw [intervalIntegral.integral_const_mul] at hmono4
    have hparseval : (∫ t in (0 : ℝ)..1, ‖wh t‖ ^ 2) = ∑ m ∈ I, ‖ψ m‖ ^ 2 :=
      integral_norm_intFourier_sq I ψ
    have hsum_bd : ∑ m ∈ I, ‖ψ m‖ ^ 2 ≤ 2 * X := by
      rw [show I = (dyadicInterval X).image (Nat.cast : ℕ → ℤ) from rfl,
        Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
      calc ∑ x ∈ dyadicInterval X, ‖ψ (x : ℤ)‖ ^ 2
          ≤ ∑ _x ∈ dyadicInterval X, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have h1 := hψ (x : ℤ)
            have : ‖ψ (x : ℤ)‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            linarith
        _ = ((dyadicInterval X).card : ℝ) := by simp
        _ ≤ 2 * X := card_dyadicInterval_le_two_mul hX
    calc (∫ t in (0 : ℝ)..1, w t)
        ≤ complexDyadicFourierSup X ψ ^ 2 * ∑ m ∈ I, ‖ψ m‖ ^ 2 := hmono4.trans_eq
          (congrArg _ hparseval)
      _ ≤ complexDyadicFourierSup X ψ ^ 2 * (2 * X) :=
          mul_le_mul_of_nonneg_left hsum_bd (sq_nonneg _)
  have hK4_le : ∫ p, K p ∂μ₄ ≤ (22 / (H : ℝ)) ^ 3 :=
    four_var_dirichletKernel_integral_le hH hq₁ hq₂
  have hK4_nn : 0 ≤ ∫ p, K p ∂μ₄ :=
    integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
      (dirichletKernel_nonneg _ _ _) (dirichletKernel_nonneg _ _ _))
      (dirichletKernel_nonneg _ _ _)) (dirichletKernel_nonneg _ _ _)
  have hη_bd : η ≤ complexDyadicFourierSup X ψ ^ 2 * (22500 * X / (H : ℝ) ^ 3) := by
    calc η ≤ (∫ t in (0 : ℝ)..1, w t) * ∫ p, K p ∂μ₄ := hη_le_WK.trans_eq hWK_eq
      _ ≤ (complexDyadicFourierSup X ψ ^ 2 * (2 * X)) * ((22 / (H : ℝ)) ^ 3) :=
          mul_le_mul hI4_le hK4_le hK4_nn (by positivity)
      _ = complexDyadicFourierSup X ψ ^ 2 * (21296 * X / (H : ℝ) ^ 3) := by ring
      _ ≤ complexDyadicFourierSup X ψ ^ 2 * (22500 * X / (H : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hX0.le)
              (by positivity))
            (sq_nonneg _)
  have hsq_le : ((1 / 150 : ℝ) * Real.sqrt η * (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt X) ^ 2 ≤
      complexDyadicFourierSup X ψ ^ 2 := by
    have hH3 : ((H : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (H : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((H : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hH0.le]
      norm_num
    have hLHS_eq :
        ((1 / 150 : ℝ) * Real.sqrt η * (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt X) ^ 2 =
          η * ((H : ℝ) ^ 3 / (22500 * X)) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hη0.le, Real.sq_sqrt hX0.le, hH3]
      ring
    rw [hLHS_eq]
    calc η * ((H : ℝ) ^ 3 / (22500 * X))
        ≤ (complexDyadicFourierSup X ψ ^ 2 * (22500 * X / (H : ℝ) ^ 3)) *
            ((H : ℝ) ^ 3 / (22500 * X)) :=
          mul_le_mul_of_nonneg_right hη_bd (by positivity)
      _ = complexDyadicFourierSup X ψ ^ 2 := by
          field_simp [hH0.ne', hX0.ne']
  exact le_of_sq_le_sq hsq_le (complexDyadicFourierSup_nonneg X ψ)

end Papers.arxiv_2511_09365
