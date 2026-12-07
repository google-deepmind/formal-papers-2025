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

public import Papers.arxiv_2502_08641.DiscreteFourier

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Spectral Differentiation via DFT in 1D and 2D (Section 4.2)

This file formalizes spectral differentiation via DFT and its uniform exponential convergence
from Section 4.2 (`sec:dft`, `eq:zpfour`, `eq:ddftg`) of Hanwen Zhang, *"Constructing optimal
Wannier functions via potential theory: isolated single band for matrix models"*
(`arXiv:2502.08641v3`):

* `spectralDiff1D`, `spectralDeriv1D`, `spectralDiff1`, `spectralDiff2`, `spectralPartial1`,
  `spectralPartial2`: 1D and 2D spectral differentiation operators.
* `spectralPartial1_exp_convergence`, `spectralPartial2_exp_convergence`: uniform exponential
  convergence of 2D spectral partial derivatives to `kappaDeriv1` and `kappaDeriv2`.
* `spectralDeriv1D_exp_convergence`: uniform exponential convergence of 1D spectral differentiation.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

/-! ### 1. Spectral Differentiation Operators (`sec:dft`, `eq:zpfour`, `eq:ddftg`) -/

/-- Fourier-space 1D differentiation multiplier `2π i m` (`eq:zpfour`). -/
def spectralDiff1D (zhat : ℤ → ℂ) (m : ℤ) : ℂ :=
  (2 * Real.pi * Complex.I * (m : ℂ)) * zhat m

theorem spectralDiff1D_def (zhat : ℤ → ℂ) (m : ℤ) :
    spectralDiff1D zhat m = (2 * Real.pi * Complex.I * (m : ℂ)) * zhat m := by
  rw [spectralDiff1D]

/-- One-dimensional spectral derivative `z'^{(j)}` via DFT (`eq:zpfour`). -/
def spectralDeriv1D (N : ℕ) (z : ℤ → ℂ) (j : ℤ) : ℂ :=
  idft1D N (spectralDiff1D (dft1D N z)) j

theorem spectralDeriv1D_def (N : ℕ) (z : ℤ → ℂ) (j : ℤ) :
    spectralDeriv1D N z j = idft1D N (spectralDiff1D (dft1D N z)) j := by
  rw [spectralDeriv1D]

/-- Fourier-space spectral differentiation operator `𝒟₁` (`eq:ddftg`). -/
def spectralDiff1 (ghat : ℤ × ℤ → ℂ) (m : ℤ × ℤ) : ℂ :=
  (2 * Real.pi * Complex.I * (m.1 : ℂ)) * ghat m

theorem spectralDiff1_def (ghat : ℤ × ℤ → ℂ) (m : ℤ × ℤ) :
    spectralDiff1 ghat m = (2 * Real.pi * Complex.I * (m.1 : ℂ)) * ghat m := by
  rw [spectralDiff1]

/-- Fourier-space spectral differentiation operator `𝒟₂` (`eq:ddftg`). -/
def spectralDiff2 (ghat : ℤ × ℤ → ℂ) (m : ℤ × ℤ) : ℂ :=
  (2 * Real.pi * Complex.I * (m.2 : ℂ)) * ghat m

theorem spectralDiff2_def (ghat : ℤ × ℤ → ℂ) (m : ℤ × ℤ) :
    spectralDiff2 ghat m = (2 * Real.pi * Complex.I * (m.2 : ℂ)) * ghat m := by
  rw [spectralDiff2]

/-- Spectral approximation to `∂_{κ₁}`: `ℱ_N^{-1} 𝒟₁ ℱ_N(g)` (`eq:ddftg`). -/
def spectralPartial1 (N : ℕ) (g : ℤ × ℤ → ℂ) (j : ℤ × ℤ) : ℂ :=
  idft2D N (spectralDiff1 (dft2D N g)) j

theorem spectralPartial1_def (N : ℕ) (g : ℤ × ℤ → ℂ) (j : ℤ × ℤ) :
    spectralPartial1 N g j = idft2D N (spectralDiff1 (dft2D N g)) j := by
  rw [spectralPartial1]

/-- Spectral approximation to `∂_{κ₂}`: `ℱ_N^{-1} 𝒟₂ ℱ_N(g)` (`eq:ddftg`). -/
def spectralPartial2 (N : ℕ) (g : ℤ × ℤ → ℂ) (j : ℤ × ℤ) : ℂ :=
  idft2D N (spectralDiff2 (dft2D N g)) j

theorem spectralPartial2_def (N : ℕ) (g : ℤ × ℤ → ℂ) (j : ℤ × ℤ) :
    spectralPartial2 N g j = idft2D N (spectralDiff2 (dft2D N g)) j := by
  rw [spectralPartial2]

/-! ### 2. Termwise `κ`-Differentiation and 2D Spectral Error (`eq:ddftg`) -/

private lemma kappaDeriv_fourierSeriesSum_eq (L : Lattice2D) {c : (Fin 2 → ℤ) → ℂ}
    (hc : ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m, ‖c m‖ ≤ C * Real.exp (-α * ‖L.vec m‖))
    (k : EuclideanSpace ℝ (Fin 2)) :
    kappaDeriv1 L (Fourier.fourierSeriesSum L c) k = ∑' m : Fin 2 → ℤ,
      (2 * Real.pi * Complex.I * (m 0 : ℂ)) * c m * Complex.exp (Complex.I * (⟪L.vec m, k⟫ : ℂ)) ∧
    kappaDeriv2 L (Fourier.fourierSeriesSum L c) k = ∑' m : Fin 2 → ℤ,
      (2 * Real.pi * Complex.I * (m 1 : ℂ)) * c m *
        Complex.exp (Complex.I * (⟪L.vec m, k⟫ : ℂ)) := by
  have hx := Fourier.kDerivX_fourierSeriesSum L hc k
  have hy := Fourier.kDerivY_fourierSeriesSum L hc k
  have hsum_coord : ∀ i : Fin 2, Summable (fun m : Fin 2 → ℤ ↦
      (Complex.I * (L.vec m i : ℂ) * c m) * Complex.exp (Complex.I * (⟪L.vec m, k⟫ : ℂ))) :=
    fun i ↦ Summable.of_norm_bounded (Fourier.summable_norm_vec_pow_mul_of_exp_decay L hc 1)
      fun m ↦ by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          show Complex.I * (⟪L.vec m, k⟫ : ℂ) = (⟪L.vec m, k⟫ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, pow_one, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (L.vec m) i) (norm_nonneg _)
  constructor
  · rw [Fourier.kappaDeriv1_eq_kDeriv, hx, hy, Complex.real_smul, Complex.real_smul,
      ← tsum_mul_left, ← tsum_mul_left,
      ← ((hsum_coord 0).mul_left _).tsum_add ((hsum_coord 1).mul_left _)]
    refine tsum_congr fun m ↦ ?_
    have hid := L.inner_vec_kEquiv m ![1, 0]
    rw [show L.kEquiv ![1, 0] = L.b₁ by rw [L.kEquiv_apply]; simp, PiLp.inner_apply,
      Fin.sum_univ_two] at hid
    have hdotc : (L.vec m 0 : ℂ) * (L.b₁ 0 : ℂ) + (L.vec m 1 : ℂ) * (L.b₁ 1 : ℂ) =
        2 * Real.pi * (m 0 : ℂ) := by
      exact_mod_cast (by simpa [RCLike.inner_apply, mul_comm] using hid)
    calc _ = Complex.I * ((L.vec m 0 : ℂ) * (L.b₁ 0 : ℂ) + (L.vec m 1 : ℂ) * (L.b₁ 1 : ℂ)) *
              c m * Complex.exp (Complex.I * (⟪L.vec m, k⟫ : ℂ)) := by ring
      _ = _ := by rw [hdotc]; ring
  · rw [Fourier.kappaDeriv2_eq_kDeriv, hx, hy, Complex.real_smul, Complex.real_smul,
      ← tsum_mul_left, ← tsum_mul_left,
      ← ((hsum_coord 0).mul_left _).tsum_add ((hsum_coord 1).mul_left _)]
    refine tsum_congr fun m ↦ ?_
    have hid := L.inner_vec_kEquiv m ![0, 1]
    rw [show L.kEquiv ![0, 1] = L.b₂ by rw [L.kEquiv_apply]; simp, PiLp.inner_apply,
      Fin.sum_univ_two] at hid
    have hdotc : (L.vec m 0 : ℂ) * (L.b₂ 0 : ℂ) + (L.vec m 1 : ℂ) * (L.b₂ 1 : ℂ) =
        2 * Real.pi * (m 1 : ℂ) := by
      exact_mod_cast (by simpa [RCLike.inner_apply, mul_comm] using hid)
    calc _ = Complex.I * ((L.vec m 0 : ℂ) * (L.b₂ 0 : ℂ) + (L.vec m 1 : ℂ) * (L.b₂ 1 : ℂ)) *
              c m * Complex.exp (Complex.I * (⟪L.vec m, k⟫ : ℂ)) := by ring
      _ = _ := by rw [hdotc]; ring

private lemma norm_two_pi_I_mul_int (m : ℤ) :
    ‖(2 * Real.pi * Complex.I * (m : ℂ))‖ = 2 * Real.pi * |(m : ℝ)| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one, Complex.norm_intCast]

private lemma spectralPartial_exp_convergence_aux (L : Lattice2D)
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : AnalyticOnNhd ℝ g Set.univ)
    (hper : L.IsReciprocalPeriodic g) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 0 < N → Even N → ∀ j₁ j₂ : ℤ,
      ‖spectralPartial1 N (sampleGrid L N g) (j₁, j₂) -
          kappaDeriv1 L g (L.kEquiv ![(j₁ : ℝ) / N, (j₂ : ℝ) / N])‖ < C * Real.exp (-a * N) ∧
      ‖spectralPartial2 N (sampleGrid L N g) (j₁, j₂) -
          kappaDeriv2 L g (L.kEquiv ![(j₁ : ℝ) / N, (j₂ : ℝ) / N])‖ < C * Real.exp (-a * N) := by
  obtain ⟨C₀, hC₀, α, hα, hdecay⟩ :=
    Fourier.exists_exp_decay_fourierCoeff_abs_sum_of_analytic_periodic L hg hper
  obtain ⟨C₁, hC₁, α₁, hα₁, hdecay_vec⟩ :=
    Fourier.exists_exp_decay_fourierCoeff_of_analytic_periodic L hg hper
  let c := L.fourierCoeff g
  have hsum_c : Summable c :=
    Summable.of_norm_bounded ((summable_exp_neg_abs_sum hα).mul_left C₀) fun p ↦ by
      simpa [mul_comm] using hdecay p
  have hsum_mul_c : Summable (fun p : Fin 2 → ℤ ↦ (|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1) * ‖c p‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ by
      simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (hdecay p)
        (by positivity : (0 : ℝ) ≤ |(p 0 : ℝ)| + |(p 1 : ℝ)| + 1))
      ((summable_norm_add_one_mul_exp_neg_abs_sum hα).mul_left C₀)
  let Cbound : ℝ := (4 * Real.pi * C₀ * (∑' p : Fin 2 → ℤ,
    (|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1) * Real.exp (-(α / 2) * (|(p 0 : ℝ)| + |(p 1 : ℝ)|))) + 1)
  refine ⟨Cbound, by positivity, α / 4, by positivity, fun N hN hNeven j₁ j₂ ↦ ?_⟩
  have hc_eq : Fourier.fourierSeriesSum L c = g :=
    funext fun k ↦ Fourier.fourierSeriesSum_fourierCoeff_eq L hg hper k
  have hk_deriv := kappaDeriv_fourierSeriesSum_eq L ⟨C₁, hC₁, α₁, hα₁, hdecay_vec⟩
    (L.kEquiv ![(j₁ : ℝ) / N, (j₂ : ℝ) / N])
  rw [hc_eq] at hk_deriv
  have hpart : ∀ (coord : Fin 2) (specVal exactVal : ℂ),
      (specVal = ∑ m₁ ∈ gridIndex N, ∑ m₂ ∈ gridIndex N,
        Complex.exp (2 * Real.pi * Complex.I * ((m₁ : ℂ) * j₁ + (m₂ : ℂ) * j₂) / (N : ℂ)) *
          ((2 * Real.pi * Complex.I * (if coord = 0 then (m₁ : ℂ) else (m₂ : ℂ))) *
            dft2D N (sampleGrid L N g) (m₁, m₂))) →
      (exactVal = ∑' p : Fin 2 → ℤ, (2 * Real.pi * Complex.I * (p coord : ℂ)) * c p *
        Complex.exp (2 * Real.pi * Complex.I * ((p 0 : ℂ) * j₁ + (p 1 : ℂ) * j₂) / (N : ℂ))) →
      ‖specVal - exactVal‖ < Cbound * Real.exp (-(α / 4) * N) := by
    intro coord specVal exactVal hspec hexact
    let ePhase : ℤ → ℤ → ℂ := fun a b ↦
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * j₁ + (b : ℂ) * j₂) / (N : ℂ))
    have hePhase_norm : ∀ a b : ℤ, ‖ePhase a b‖ = 1 := fun a b ↦ by
      simpa [ePhase, mul_div_assoc] using norm_cexp_two_pi_I (((a : ℝ) * j₁ + (b : ℝ) * j₂) / N)
    have hePhase_mod : ∀ a b : ℤ, ePhase (wrapGrid N a) (wrapGrid N b) = ePhase a b := fun a b ↦ by
      have ha := cexp_eq_of_dvd hN (a := wrapGrid N a) (b := a) (j := j₁)
        (by simpa [neg_sub] using (dvd_sub_wrapGrid N a).neg_right)
      have hb := cexp_eq_of_dvd hN (a := wrapGrid N b) (b := b) (j := j₂)
        (by simpa [neg_sub] using (dvd_sub_wrapGrid N b).neg_right)
      have hs : ∀ u v : ℤ, ePhase u v =
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * j₁ / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * j₂ / (N : ℂ)) := fun u v ↦ by
        dsimp only [ePhase]; rw [← Complex.exp_add]; congr 1; ring
      rw [hs, hs, ha, hb]
    have hsum_exact : Summable (fun p : Fin 2 → ℤ ↦
        (2 * Real.pi * Complex.I * (p coord : ℂ)) * c p * ePhase (p 0) (p 1)) :=
      Summable.of_norm_bounded (hsum_mul_c.mul_left (2 * Real.pi)) fun p ↦ by
        rw [norm_mul, norm_mul, hePhase_norm, mul_one, norm_two_pi_I_mul_int]
        have hpc : |(p coord : ℝ)| ≤ |(p 0 : ℝ)| + |(p 1 : ℝ)| + 1 := by
          fin_cases coord <;> dsimp <;> linarith [abs_nonneg (p 0 : ℝ), abs_nonneg (p 1 : ℝ)]
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
    have hsum_term : ∀ m₁ ∈ gridIndex N, ∀ m₂ ∈ gridIndex N, Summable (fun p : Fin 2 → ℤ ↦
        ePhase m₁ m₂ * ((2 * Real.pi * Complex.I * (if coord = 0 then (m₁ : ℂ) else (m₂ : ℂ))) *
          (if (N : ℤ) ∣ (p 0 - m₁) ∧ (N : ℤ) ∣ (p 1 - m₂) then c p else 0))) := fun m₁ _ m₂ _ ↦
      Summable.of_norm_bounded (hsum_c.norm.mul_left
        (2 * Real.pi * ‖if coord = 0 then (m₁ : ℂ) else (m₂ : ℂ)‖)) fun p ↦ by
        rw [norm_mul, hePhase_norm, one_mul, norm_mul]
        have hmn : ‖2 * Real.pi * Complex.I * (if coord = 0 then (m₁ : ℂ) else (m₂ : ℂ))‖ =
            2 * Real.pi * ‖if coord = 0 then (m₁ : ℂ) else (m₂ : ℂ)‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
            Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one]
        rw [hmn]
        by_cases hd : (N : ℤ) ∣ (p 0 - m₁) ∧ (N : ℤ) ∣ (p 1 - m₂)
        · simp only [hd, mul_assoc]; exact le_rfl
        · simp only [hd, ↓reduceIte, norm_zero, mul_zero]; positivity
    have hspec_eq : specVal = ∑' p : Fin 2 → ℤ,
        (2 * Real.pi * Complex.I * (wrapGrid N (p coord) : ℂ)) * c p * ePhase (p 0) (p 1) := by
      rw [hspec]; simp_rw [dft2D_sampleGrid_eq_tsum L hg hper hN hNeven hsum_c, ← tsum_mul_left]
      rw [sum_sum_tsum (gridIndex N) (gridIndex N) _ hsum_term]
      refine tsum_congr fun p ↦ ?_
      have huniq : ∀ m₁ ∈ gridIndex N, ∀ m₂ ∈ gridIndex N,
          ((N : ℤ) ∣ (p 0 - m₁) ∧ (N : ℤ) ∣ (p 1 - m₂)) ↔
            m₁ = wrapGrid N (p 0) ∧ m₂ = wrapGrid N (p 1) := fun m₁ hm₁ m₂ hm₂ ↦
        ⟨fun h ↦ ⟨eq_wrapGrid_of_mem_gridIndex_of_dvd hNeven hm₁ h.1,
            eq_wrapGrid_of_mem_gridIndex_of_dvd hNeven hm₂ h.2⟩,
          fun h ↦ ⟨h.1 ▸ dvd_sub_wrapGrid N (p 0), h.2 ▸ dvd_sub_wrapGrid N (p 1)⟩⟩
      have hcol : (∑ m₁ ∈ gridIndex N, ∑ m₂ ∈ gridIndex N,
          ePhase m₁ m₂ * ((2 * Real.pi * Complex.I *
            (if coord = 0 then (m₁ : ℂ) else (m₂ : ℂ))) *
            (if (N : ℤ) ∣ (p 0 - m₁) ∧ (N : ℤ) ∣ (p 1 - m₂) then c p else 0))) =
          ePhase (wrapGrid N (p 0)) (wrapGrid N (p 1)) * ((2 * Real.pi * Complex.I *
            (if coord = 0 then (wrapGrid N (p 0) : ℂ) else (wrapGrid N (p 1) : ℂ))) * c p) := by
        calc
          _ = ∑ m₁ ∈ gridIndex N, ∑ m₂ ∈ gridIndex N,
                ePhase m₁ m₂ * ((2 * Real.pi * Complex.I *
                  (if coord = 0 then (m₁ : ℂ) else (m₂ : ℂ))) *
                  (if m₁ = wrapGrid N (p 0) ∧ m₂ = wrapGrid N (p 1) then c p else 0)) := by
              refine Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
              simp_rw [huniq m₁ hm₁ m₂ hm₂]
          _ = _ := by
              rw [Finset.sum_eq_single (wrapGrid N (p 0))
                (fun m₁ _ hm₁ ↦ Finset.sum_eq_zero fun m₂ _ ↦ by simp [hm₁])
                (fun hm₁ ↦ absurd (wrapGrid_mem_gridIndex hN hNeven (p 0)) hm₁)]
              rw [Finset.sum_eq_single (wrapGrid N (p 1))
                (fun m₂ _ hm₂ ↦ by simp [hm₂])
                (fun hm₂ ↦ absurd (wrapGrid_mem_gridIndex hN hNeven (p 1)) hm₂)]
              simp
      rw [hcol, hePhase_mod]; fin_cases coord <;> dsimp <;> ring
    have hsum_spec : Summable (fun p : Fin 2 → ℤ ↦
        (2 * Real.pi * Complex.I * (wrapGrid N (p coord) : ℂ)) * c p * ePhase (p 0) (p 1)) :=
      Summable.of_norm_bounded (hsum_c.norm.mul_left (2 * Real.pi * (N : ℝ) / 2)) fun p ↦ by
        rw [norm_mul, norm_mul, hePhase_norm, mul_one, norm_two_pi_I_mul_int]
        have hw := abs_le_half_of_mem_gridIndex hNeven (wrapGrid_mem_gridIndex hN hNeven (p coord))
        calc 2 * Real.pi * |(wrapGrid N (p coord) : ℝ)| * ‖c p‖ ≤
            2 * Real.pi * ((N : ℝ) / 2) * ‖c p‖ := by gcongr
          _ = _ := by ring
    rw [hspec_eq, hexact, ← hsum_spec.tsum_sub hsum_exact]
    refine exp_decay_tail_sum_bound hC₀ hα (by positivity) hdecay N (fun p ↦ ?_) (fun p hp ↦ ?_)
    · rw [show (2 * Real.pi * Complex.I * (wrapGrid N (p coord) : ℂ)) * c p * ePhase (p 0) (p 1) -
          (2 * Real.pi * Complex.I * (p coord : ℂ)) * c p * ePhase (p 0) (p 1) =
          (2 * Real.pi * Complex.I * ((wrapGrid N (p coord) - p coord : ℤ) : ℂ)) * c p *
            ePhase (p 0) (p 1) by push_cast; ring,
        norm_mul, norm_mul, hePhase_norm, mul_one, norm_two_pi_I_mul_int]
      have hdiff : |(wrapGrid N (p coord) - p coord : ℝ)| ≤
          2 * (|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1) := by
        have hw := abs_le_half_of_mem_gridIndex hNeven (wrapGrid_mem_gridIndex hN hNeven (p coord))
        have htri := abs_sub (wrapGrid N (p coord) : ℝ) (p coord : ℝ)
        by_cases hmem : p 0 ∈ gridIndex N ∧ p 1 ∈ gridIndex N
        · have hpc : p coord ∈ gridIndex N := by fin_cases coord <;> [exact hmem.1; exact hmem.2]
          rw [(eq_wrapGrid_of_mem_gridIndex_of_dvd hNeven hpc (by simp)).symm, sub_self, abs_zero]
          positivity
        · have hge : (N : ℝ) / 2 ≤ |(p 0 : ℝ)| + |(p 1 : ℝ)| := by
            by_cases h0 : p 0 ∈ gridIndex N
            · linarith [half_le_abs_of_not_mem_gridIndex hNeven (fun h1 ↦ hmem ⟨h0, h1⟩),
                abs_nonneg (p 0 : ℝ)]
            · linarith [half_le_abs_of_not_mem_gridIndex hNeven h0, abs_nonneg (p 1 : ℝ)]
          have hpc : |(p coord : ℝ)| ≤ |(p 0 : ℝ)| + |(p 1 : ℝ)| := by
            fin_cases coord <;> simp [abs_nonneg]
          linarith
      calc 2 * Real.pi * |((wrapGrid N (p coord) - p coord : ℤ) : ℝ)| * ‖c p‖
          ≤ 2 * Real.pi * (2 * (|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1)) * ‖c p‖ := by
            gcongr; simpa [Int.cast_sub, Int.cast_abs] using hdiff
        _ = _ := by ring
    · by_contra hge
      have hlt : |(p 0 : ℝ)| + |(p 1 : ℝ)| < (N : ℝ) / 2 := lt_of_not_ge hge
      have hmem0 : p 0 ∈ gridIndex N := by
        by_contra h0; linarith [half_le_abs_of_not_mem_gridIndex hNeven h0, abs_nonneg (p 1 : ℝ)]
      have hmem1 : p 1 ∈ gridIndex N := by
        by_contra h1; linarith [half_le_abs_of_not_mem_gridIndex hNeven h1, abs_nonneg (p 0 : ℝ)]
      have hpc : p coord ∈ gridIndex N := by fin_cases coord <;> [exact hmem0; exact hmem1]
      apply hp; rw [(eq_wrapGrid_of_mem_gridIndex_of_dvd hNeven hpc (by simp)).symm, sub_self]
  have hexact_eq : ∀ coord : Fin 2,
      (∑' p : Fin 2 → ℤ, (2 * Real.pi * Complex.I * (p coord : ℂ)) * c p *
        Complex.exp (Complex.I * (⟪L.vec p, L.kEquiv ![(j₁ : ℝ) / N, (j₂ : ℝ) / N]⟫ : ℂ))) =
      ∑' p : Fin 2 → ℤ, (2 * Real.pi * Complex.I * (p coord : ℂ)) * c p *
        Complex.exp (2 * Real.pi * Complex.I * ((p 0 : ℂ) * j₁ + (p 1 : ℂ) * j₂) / (N : ℂ)) :=
    fun coord ↦ tsum_congr fun p ↦ by
      rw [L.inner_vec_kEquiv p ![(j₁ : ℝ) / N, (j₂ : ℝ) / N]]
      congr 2; simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine ⟨hpart 0 (spectralPartial1 N (sampleGrid L N g) (j₁, j₂))
      (kappaDeriv1 L g (L.kEquiv ![(j₁ : ℝ) / N, (j₂ : ℝ) / N]))
      (by
        rw [spectralPartial1_def, idft2D_def]
        exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ by
          simp [spectralDiff1_def])
      (by rw [hk_deriv.1]; exact hexact_eq 0),
    hpart 1 (spectralPartial2 N (sampleGrid L N g) (j₁, j₂))
      (kappaDeriv2 L g (L.kEquiv ![(j₁ : ℝ) / N, (j₂ : ℝ) / N]))
      (by
        rw [spectralPartial2_def, idft2D_def]
        exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ by
          simp [spectralDiff2_def])
      (by rw [hk_deriv.2]; exact hexact_eq 1)⟩

/-- Uniform exponential convergence of `ℱ_N^{-1} 𝒟₁ ℱ_N(g)` to `∂_{κ₁} g` (`eq:ddftg`). -/
theorem spectralPartial1_exp_convergence (L : Lattice2D) {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : AnalyticOnNhd ℝ g Set.univ) (hper : L.IsReciprocalPeriodic g) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 0 < N → Even N →
      ∀ j₁ ∈ gridIndex N, ∀ j₂ ∈ gridIndex N,
        ‖spectralPartial1 N (sampleGrid L N g) (j₁, j₂) -
            kappaDeriv1 L g (L.kEquiv ![(j₁ : ℝ) / N, (j₂ : ℝ) / N])‖ <
          C * Real.exp (-a * N) := by
  obtain ⟨C, hC, a, ha, h⟩ := spectralPartial_exp_convergence_aux L hg hper
  exact ⟨C, hC, a, ha, fun N hN hNeven j₁ _ j₂ _ ↦ (h N hN hNeven j₁ j₂).1⟩

/-- Uniform exponential convergence of `ℱ_N^{-1} 𝒟₂ ℱ_N(g)` to `∂_{κ₂} g` (`eq:ddftg`). -/
theorem spectralPartial2_exp_convergence (L : Lattice2D) {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : AnalyticOnNhd ℝ g Set.univ) (hper : L.IsReciprocalPeriodic g) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 0 < N → Even N →
      ∀ j₁ ∈ gridIndex N, ∀ j₂ ∈ gridIndex N,
        ‖spectralPartial2 N (sampleGrid L N g) (j₁, j₂) -
            kappaDeriv2 L g (L.kEquiv ![(j₁ : ℝ) / N, (j₂ : ℝ) / N])‖ <
          C * Real.exp (-a * N) := by
  obtain ⟨C, hC, a, ha, h⟩ := spectralPartial_exp_convergence_aux L hg hper
  exact ⟨C, hC, a, ha, fun N hN hNeven j₁ _ j₂ _ ↦ (h N hN hNeven j₁ j₂).2⟩

/-! ### 3. Exponential Convergence of 1D Spectral Differentiation (`eq:zpfour`) -/

/-- Uniform exponential convergence of 1D spectral differentiation (`eq:zpfour`) for analytic
1-periodic functions. -/
theorem spectralDeriv1D_exp_convergence {z : ℝ → ℂ} (hz : AnalyticOnNhd ℝ z Set.univ)
    (hper : Function.Periodic z 1) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 0 < N → Even N → ∀ j ∈ gridIndex N,
      ‖spectralDeriv1D N (fun j₁ ↦ z ((j₁ : ℝ) / N)) j - deriv z ((j : ℝ) / N)‖ <
        C * Real.exp (-a * N) := by
  let gz : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦ z (squareLattice2D.kEquiv.symm k 0)
  obtain ⟨hgz_ana, hgz_per⟩ := lift1D_analytic_periodic hz hper
  obtain ⟨C, hC, a, ha, hconv⟩ := spectralPartial1_exp_convergence squareLattice2D hgz_ana hgz_per
  refine ⟨C, hC, a, ha, fun N hN hNeven j hj ↦ ?_⟩
  have hj0 : (0 : ℤ) ∈ gridIndex N := by
    rw [gridIndex_def, Finset.mem_Ico]; rcases hNeven with ⟨half, rfl⟩; omega
  have hdft_col : ∀ m₁ m₂ : ℤ, m₂ ∈ gridIndex N →
      dft2D N (sampleGrid squareLattice2D N gz) (m₁, m₂) =
        if m₂ = 0 then dft1D N (fun j₁ ↦ z ((j₁ : ℝ) / N)) m₁ else 0 := fun m₁ m₂ hm₂ ↦ by
    rw [dft2D_def]
    have hterm : ∀ k₁ k₂ : ℤ,
        Complex.exp (-2 * Real.pi * Complex.I * ((m₁ : ℂ) * k₁ + (m₂ : ℂ) * k₂) / (N : ℂ)) *
          sampleGrid squareLattice2D N gz (k₁, k₂) =
        (Complex.exp (-2 * Real.pi * Complex.I * (m₁ : ℂ) * k₁ / (N : ℂ)) * z ((k₁ : ℝ) / N)) *
          Complex.exp (2 * Real.pi * Complex.I * ((-m₂ : ℤ) : ℂ) * k₂ / (N : ℂ)) := fun k₁ k₂ ↦ by
      have hval : sampleGrid squareLattice2D N gz (k₁, k₂) = z ((k₁ : ℝ) / N) := by
        rw [sampleGrid_def]; dsimp only [gz]
        rw [squareLattice2D.kEquiv.symm_apply_apply]; rfl
      rw [hval, show Complex.exp (-2 * Real.pi * Complex.I *
          ((m₁ : ℂ) * k₁ + (m₂ : ℂ) * k₂) / (N : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (m₁ : ℂ) * k₁ / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((-m₂ : ℤ) : ℂ) * k₂ / (N : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sum_gridIndex_cexp_eq hN hNeven (-m₂)]
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hdvd : (N : ℤ) ∣ (-m₂) ↔ m₂ = 0 := by
      rw [dvd_neg]; simpa using dvd_sub_iff_eq_of_mem_gridIndex hNeven hm₂ hj0
    simp_rw [hdvd, dft1D_def]
    by_cases hm₂0 : m₂ = 0
    · simp only [hm₂0, ↓reduceIte]; field_simp [hNc]
    · simp [hm₂0]
  have hspec_eq : spectralPartial1 N (sampleGrid squareLattice2D N gz) (j, 0) =
      spectralDeriv1D N (fun j₁ ↦ z ((j₁ : ℝ) / N)) j := by
    rw [spectralPartial1_def, idft2D_def, spectralDeriv1D_def, idft1D_def]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    trans ∑ m₂ ∈ gridIndex N, if m₂ = 0 then
        Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * j / (N : ℂ)) *
          spectralDiff1D (dft1D N (fun j₁ ↦ z ((j₁ : ℝ) / N))) m₁ else 0
    · refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
      rw [spectralDiff1_def, hdft_col m₁ m₂ hm₂]
      split_ifs with h0
      · subst h0
        simp only [Int.cast_zero, zero_mul, add_zero, spectralDiff1D_def]
        congr 2; ring
      · simp
    · simp [hj0]
  have hderiv_eq : kappaDeriv1 squareLattice2D gz
      (squareLattice2D.kEquiv ![(j : ℝ) / N, ((0 : ℤ) : ℝ) / N]) = deriv z ((j : ℝ) / N) := by
    rw [Fourier.kappaDeriv1_def]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • squareLattice2D.b₁
    have hγ : HasDerivAt γ squareLattice2D.b₁ ((j : ℝ) / N) := by
      simpa using (hasDerivAt_id ((j : ℝ) / N)).smul_const squareLattice2D.b₁
    have hgzγ : gz ∘ γ = z := funext fun s ↦ by
      have hs : γ s = squareLattice2D.kEquiv ![s, 0] := by
        rw [squareLattice2D.kEquiv_apply]; simp [γ]
      dsimp only [Function.comp_apply, gz]
      rw [hs, squareLattice2D.kEquiv.symm_apply_apply]; rfl
    have hdiff := (hgz_ana (γ ((j : ℝ) / N)) trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt
      ((j : ℝ) / N) hγ
    rw [hgzγ] at hdiff
    rw [show squareLattice2D.kEquiv ![(j : ℝ) / N, ((0 : ℤ) : ℝ) / N] = γ ((j : ℝ) / N) by
      rw [squareLattice2D.kEquiv_apply]; simp [γ], hdiff.deriv]
  rw [← hspec_eq, ← hderiv_eq]; exact hconv N hN hNeven j hj 0 hj0

end Papers.arxiv_2502_08641
