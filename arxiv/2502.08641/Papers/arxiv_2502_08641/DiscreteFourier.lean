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

public import Papers.arxiv_2502_08641.TrapezoidalRule

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Discrete Fourier Transform in 1D and 2D (Section 4.2)

This file formalizes the discrete Fourier transform (DFT) definitions, exact inversion identities,
and uniform exponential convergence from Section 4.2 (`sec:dft`, `eq:dft`, `eq:889`, `eq:zfour`) of
Hanwen Zhang, *"Constructing optimal Wannier functions via potential theory: isolated single band
for matrix models"* (`arXiv:2502.08641v3`):

* `gridIndex`, `gridKappa`, `gridPoints`, `wrapGrid`: centered `N × N` equispaced grid and
  modular wrap.
* `dft1D`, `idft1D`, `dft2D`, `idft2D`, `sampleGrid`: 1D and 2D DFT / inverse DFT operators.
* `idft1D_dft1D`, `dft1D_idft1D`, `idft2D_dft2D`, `dft2D_idft2D`: exact finite-grid inversions.
* `dft2D_exp_convergence`, `dft1D_exp_convergence`: uniform exponential convergence for analytic
  periodic functions.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

/-! ### 1. Centered Equispaced Grid and Discrete Fourier Transforms (`sec:dft`, `eq:dft`) -/

/-- Equispaced centered index set `{-N/2, ..., N/2 - 1}` for even `N` (`sec:dft`). -/
def gridIndex (N : ℕ) : Finset ℤ :=
  Finset.Ico (-((N : ℤ) / 2)) ((N : ℤ) / 2)

theorem gridIndex_def (N : ℕ) :
    gridIndex N = Finset.Ico (-((N : ℤ) / 2)) ((N : ℤ) / 2) := by
  rw [gridIndex]

theorem card_gridIndex_of_even {N : ℕ} (hN : Even N) : (gridIndex N).card = N := by
  rw [gridIndex, Int.card_Ico]; rcases hN with ⟨k, rfl⟩; omega

theorem gridIndex_eq_centered_of_even {N : ℕ} (hN : Even N) :
    gridIndex N = Finset.Ico (-((N : ℤ) / 2)) ((N + 1 : ℤ) / 2) := by
  rw [gridIndex]; rcases hN with ⟨k, rfl⟩; congr 1; omega

/-- Equispaced reduced coordinates `(κ₁^{(j₁)}, κ₂^{(j₂)}) = (j₁ h, j₂ h)` with `h = 1 / N`
(`eq:npts`). -/
def gridKappa (N : ℕ) (j₁ j₂ : ℤ) : Fin 2 → ℝ :=
  ![(j₁ : ℝ) / N, (j₂ : ℝ) / N]

theorem gridKappa_def (N : ℕ) (j₁ j₂ : ℤ) :
    gridKappa N j₁ j₂ = ![(j₁ : ℝ) / N, (j₂ : ℝ) / N] := by
  rw [gridKappa]

/-- Equispaced reciprocal-space grid points `k^{(j₁, j₂)} = κ₁^{(j₁)} b₁ + κ₂^{(j₂)} b₂`
(`eq:nkpts`). -/
def gridPoints (L : Lattice2D) (N : ℕ) (j₁ j₂ : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  L.kEquiv (gridKappa N j₁ j₂)

theorem gridPoints_def (L : Lattice2D) (N : ℕ) (j₁ j₂ : ℤ) :
    gridPoints L N j₁ j₂ = L.kEquiv (gridKappa N j₁ j₂) := by
  rw [gridPoints]

theorem gridPoints_eq (L : Lattice2D) (N : ℕ) (j₁ j₂ : ℤ) :
    gridPoints L N j₁ j₂ = ((j₁ : ℝ) / N) • L.b₁ + ((j₂ : ℝ) / N) • L.b₂ := by
  rw [gridPoints_def, gridKappa_def, L.kEquiv_apply]; simp

/-- One-dimensional discrete Fourier transform `ℱ_N^{(1)}` (`eq:zfour`). -/
def dft1D (N : ℕ) (z : ℤ → ℂ) (m : ℤ) : ℂ :=
  (1 / (N : ℂ)) * ∑ j ∈ gridIndex N,
    Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (N : ℂ)) * z j

theorem dft1D_def (N : ℕ) (z : ℤ → ℂ) (m : ℤ) :
    dft1D N z m = (1 / (N : ℂ)) * ∑ j ∈ gridIndex N,
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (N : ℂ)) * z j := by
  rw [dft1D]

/-- One-dimensional inverse discrete Fourier transform `ℱ_N^{-1}` (`eq:zpfour`). -/
def idft1D (N : ℕ) (zhat : ℤ → ℂ) (j : ℤ) : ℂ :=
  ∑ m ∈ gridIndex N,
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (N : ℂ)) * zhat m

theorem idft1D_def (N : ℕ) (zhat : ℤ → ℂ) (j : ℤ) :
    idft1D N zhat j = ∑ m ∈ gridIndex N,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (N : ℂ)) * zhat m := by
  rw [idft1D]

/-- Two-dimensional discrete Fourier transform `ℱ_N` (`eq:dft`, correcting the repeated `m₁ j₁`
print typo in `main.tex` to `m₂ j₂`). -/
def dft2D (N : ℕ) (g : ℤ × ℤ → ℂ) (m : ℤ × ℤ) : ℂ :=
  (1 / (N : ℂ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
    Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * j₁ + (m.2 : ℂ) * j₂) / (N : ℂ)) *
      g (j₁, j₂)

theorem dft2D_def (N : ℕ) (g : ℤ × ℤ → ℂ) (m : ℤ × ℤ) :
    dft2D N g m = (1 / (N : ℂ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
      Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * j₁ + (m.2 : ℂ) * j₂) / (N : ℂ)) *
        g (j₁, j₂) := by
  rw [dft2D]

/-- Two-dimensional inverse discrete Fourier transform `ℱ_N^{-1}` (`eq:889`). -/
def idft2D (N : ℕ) (ghat : ℤ × ℤ → ℂ) (j : ℤ × ℤ) : ℂ :=
  ∑ m₁ ∈ gridIndex N, ∑ m₂ ∈ gridIndex N,
    Complex.exp (2 * Real.pi * Complex.I * ((m₁ : ℂ) * j.1 + (m₂ : ℂ) * j.2) / (N : ℂ)) *
      ghat (m₁, m₂)

theorem idft2D_def (N : ℕ) (ghat : ℤ × ℤ → ℂ) (j : ℤ × ℤ) :
    idft2D N ghat j = ∑ m₁ ∈ gridIndex N, ∑ m₂ ∈ gridIndex N,
      Complex.exp (2 * Real.pi * Complex.I * ((m₁ : ℂ) * j.1 + (m₂ : ℂ) * j.2) / (N : ℂ)) *
        ghat (m₁, m₂) := by
  rw [idft2D]

/-- Equispaced grid sampling of a function `g` on the reciprocal torus `D*` (`eq:nkpts`). -/
def sampleGrid (L : Lattice2D) (N : ℕ) (g : EuclideanSpace ℝ (Fin 2) → ℂ) (j : ℤ × ℤ) : ℂ :=
  g (L.kEquiv ![(j.1 : ℝ) / N, (j.2 : ℝ) / N])

theorem sampleGrid_def (L : Lattice2D) (N : ℕ) (g : EuclideanSpace ℝ (Fin 2) → ℂ) (j : ℤ × ℤ) :
    sampleGrid L N g j = g (L.kEquiv ![(j.1 : ℝ) / N, (j.2 : ℝ) / N]) := by
  rw [sampleGrid]

/-! ### 2. Exact Finite-Grid DFT Inversions (`sec:dft`, `eq:889`) -/

theorem sum_gridIndex_cexp_eq {N : ℕ} (hN : 0 < N) (hNeven : Even N) (a : ℤ) :
    ∑ j ∈ gridIndex N, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (j : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ a then (N : ℂ) else 0 := by
  have hcexp := Fourier.trapezoidalIntegralCentered_cexp one_pos hN a
  rw [Fourier.trapezoidalIntegralCentered_def, ← gridIndex_eq_centered_of_even hNeven] at hcexp
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : (1 / (N : ℂ)) * ∑ j ∈ gridIndex N,
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (j : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ a then (1 : ℂ) else 0 := by
    simp only [Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_intCast, Complex.ofReal_natCast] at hcexp
    rw [← hcexp]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ring
  have h2 := congrArg ((N : ℂ) * ·) h1
  rwa [← mul_assoc, mul_one_div_cancel hNc, one_mul, mul_ite, mul_one, mul_zero] at h2

theorem dvd_sub_iff_eq_of_mem_gridIndex {N : ℕ} (hNeven : Even N) {a b : ℤ}
    (ha : a ∈ gridIndex N) (hb : b ∈ gridIndex N) : (N : ℤ) ∣ (a - b) ↔ a = b := by
  simp only [gridIndex, Finset.mem_Ico] at ha hb
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ h ▸ by simp⟩
  rcases hNeven with ⟨half, rfl⟩
  have h2 : (↑(half + half) : ℤ) = 2 * ↑half := by push_cast; ring
  have h2d : (↑(half + half) : ℤ) / 2 = ↑half := by omega
  rw [h2d] at ha hb; rw [h2] at hq
  have hq0 : q = 0 := by nlinarith
  subst hq0; omega

/-- Exact inversion `ℱ_N^{-1}(ℱ_N(z)) = z` on the 1D grid (`sec:dft`). -/
theorem idft1D_dft1D {N : ℕ} (hN : 0 < N) (hNeven : Even N) (z : ℤ → ℂ)
    {j : ℤ} (hj : j ∈ gridIndex N) : idft1D N (dft1D N z) j = z j := by
  rw [idft1D_def]; simp_rw [dft1D_def, Finset.mul_sum]; rw [Finset.sum_comm]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  calc
    ∑ k ∈ gridIndex N, ∑ m ∈ gridIndex N,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (N : ℂ)) * ((1 / (N : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (N : ℂ)) * z k))
        = ∑ k ∈ gridIndex N, ((1 / (N : ℂ)) * ∑ m ∈ gridIndex N,
            Complex.exp (2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * (m : ℂ) / (N : ℂ))) *
            z k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_right_comm (1 / (N : ℂ)) _ (z k), Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [show Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (N : ℂ)) *
              ((1 / (N : ℂ)) * (Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) /
                (N : ℂ)) * z k)) =
              (1 / (N : ℂ) * z k) *
              (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (N : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (N : ℂ))) by ring,
            ← Complex.exp_add]
          congr 2; push_cast; ring
      _ = ∑ k ∈ gridIndex N, (if k = j then z k else 0) :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp_rw [sum_gridIndex_cexp_eq hN hNeven (j - k),
              dvd_sub_iff_eq_of_mem_gridIndex hNeven hj hk, eq_comm]
            split_ifs <;> simp [hNc]
      _ = z j := by simp [hj]

/-- Exact inversion `ℱ_N(ℱ_N^{-1}(\hat{z})) = \hat{z}` on the 1D Fourier grid (`sec:dft`). -/
theorem dft1D_idft1D {N : ℕ} (hN : 0 < N) (hNeven : Even N) (zhat : ℤ → ℂ)
    {m : ℤ} (hm : m ∈ gridIndex N) : dft1D N (idft1D N zhat) m = zhat m := by
  rw [dft1D_def, Finset.mul_sum]; simp_rw [idft1D_def, Finset.mul_sum]; rw [Finset.sum_comm]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  calc
    ∑ k ∈ gridIndex N, ∑ j ∈ gridIndex N,
        (1 / (N : ℂ)) * (Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (N : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) * zhat k))
        = ∑ k ∈ gridIndex N, ((1 / (N : ℂ)) * ∑ j ∈ gridIndex N,
            Complex.exp (2 * Real.pi * Complex.I * ((k - m : ℤ) : ℂ) * (j : ℂ) / (N : ℂ))) *
            zhat k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_right_comm (1 / (N : ℂ)) _ (zhat k), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show (1 / (N : ℂ)) * (Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) /
                (N : ℂ)) * (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) /
                (N : ℂ)) * zhat k)) =
              (1 / (N : ℂ) * zhat k) *
              (Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (N : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ))) by ring,
            ← Complex.exp_add]
          congr 2; push_cast; ring
      _ = ∑ k ∈ gridIndex N, (if k = m then zhat k else 0) :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp_rw [sum_gridIndex_cexp_eq hN hNeven (k - m),
              dvd_sub_iff_eq_of_mem_gridIndex hNeven hk hm]
            split_ifs <;> simp [hNc]
      _ = zhat m := by simp [hm]

/-- Exact inversion `ℱ_N^{-1}(ℱ_N(g)) = g` on the 2D grid (`eq:889`). -/
theorem idft2D_dft2D {N : ℕ} (hN : 0 < N) (hNeven : Even N) (g : ℤ × ℤ → ℂ)
    {j₁ j₂ : ℤ} (hj₁ : j₁ ∈ gridIndex N) (hj₂ : j₂ ∈ gridIndex N) :
    idft2D N (dft2D N g) (j₁, j₂) = g (j₁, j₂) := by
  have hsplit : ∀ m₁ m₂, dft2D N g (m₁, m₂) = (1 / (N : ℂ)) * ∑ k₁ ∈ gridIndex N,
      Complex.exp (-2 * Real.pi * Complex.I * (m₁ : ℂ) * (k₁ : ℂ) / (N : ℂ)) *
        dft1D N (fun k₂ ↦ g (k₁, k₂)) m₂ := fun m₁ m₂ ↦ by
    rw [dft2D_def, show (1 / (N : ℂ) ^ 2) = (1 / (N : ℂ)) * (1 / (N : ℂ)) by ring,
      mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [dft1D_def, Finset.mul_sum, mul_left_comm (Complex.exp _), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [show Complex.exp (-2 * Real.pi * Complex.I * ((m₁ : ℂ) * k₁ + (m₂ : ℂ) * k₂) / N) =
        Complex.exp (-2 * Real.pi * Complex.I * (m₁ : ℂ) * (k₁ : ℂ) / N) *
        Complex.exp (-2 * Real.pi * Complex.I * (m₂ : ℂ) * (k₂ : ℂ) / N) by
      rw [← Complex.exp_add]; congr 1; ring]; ring
  rw [idft2D_def]
  trans ∑ m₁ ∈ gridIndex N, Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * j₁ / (N : ℂ)) *
      dft1D N (fun k₁ ↦ g (k₁, j₂)) m₁
  · refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    calc
      ∑ m₂ ∈ gridIndex N,
          Complex.exp (2 * Real.pi * Complex.I * ((m₁ : ℂ) * j₁ + (m₂ : ℂ) * j₂) / (N : ℂ)) *
            dft2D N g (m₁, m₂)
          = Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * j₁ / (N : ℂ)) * ((1 / (N : ℂ)) *
              ∑ k₁ ∈ gridIndex N,
                Complex.exp (-2 * Real.pi * Complex.I * (m₁ : ℂ) * k₁ / (N : ℂ)) *
                  idft1D N (dft1D N (fun k₂ ↦ g (k₁, k₂))) j₂) := by
            have hr : Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * j₁ / (N : ℂ)) *
                ((1 / (N : ℂ)) * ∑ k₁ ∈ gridIndex N,
                  Complex.exp (-2 * Real.pi * Complex.I * (m₁ : ℂ) * k₁ / (N : ℂ)) *
                    idft1D N (dft1D N (fun k₂ ↦ g (k₁, k₂))) j₂) =
                ∑ k₁ ∈ gridIndex N, ∑ m₂ ∈ gridIndex N,
                  Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * j₁ / (N : ℂ)) *
                  ((1 / (N : ℂ)) * (Complex.exp (-2 * Real.pi * Complex.I * (m₁ : ℂ) * k₁ /
                    (N : ℂ)) * (Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) * j₂ /
                    (N : ℂ)) * dft1D N (fun k₂ ↦ g (k₁, k₂)) m₂))) := by
              rw [← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
              rw [idft1D_def, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m₂ _ ↦ by ring
            rw [hr]
            simp_rw [hsplit m₁, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
            rw [show Complex.exp (2 * Real.pi * Complex.I *
                ((m₁ : ℂ) * j₁ + (m₂ : ℂ) * j₂) / (N : ℂ)) =
                Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * j₁ / (N : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) * j₂ / (N : ℂ)) by
              rw [← Complex.exp_add]; congr 1; ring]; ring
      _ = _ := by
            congr 1; rw [dft1D_def]; congr 1; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
            rw [idft1D_dft1D hN hNeven _ hj₂]
  · simpa [idft1D_def] using idft1D_dft1D hN hNeven (fun k₁ ↦ g (k₁, j₂)) hj₁

/-- Exact inversion `ℱ_N(ℱ_N^{-1}(\hat{g})) = \hat{g}` on the 2D Fourier grid (`sec:dft`). -/
theorem dft2D_idft2D {N : ℕ} (hN : 0 < N) (hNeven : Even N) (ghat : ℤ × ℤ → ℂ)
    {m₁ m₂ : ℤ} (hm₁ : m₁ ∈ gridIndex N) (hm₂ : m₂ ∈ gridIndex N) :
    dft2D N (idft2D N ghat) (m₁, m₂) = ghat (m₁, m₂) := by
  have h1 : ∀ j₁, dft1D N (fun j₂ ↦ idft2D N ghat (j₁, j₂)) m₂ = ∑ k₁ ∈ gridIndex N,
      Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * j₁ / (N : ℂ)) * ghat (k₁, m₂) := by
    intro j₁
    have hid : (fun j₂ ↦ idft2D N ghat (j₁, j₂)) = fun j₂ ↦ idft1D N (fun k₂ ↦ ∑ k₁ ∈ gridIndex N,
        Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * j₁ / (N : ℂ)) * ghat (k₁, k₂)) j₂ := by
      ext j₂; rw [idft2D_def, idft1D_def, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [show Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * j₁ + (k₂ : ℂ) * j₂) / (N : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * j₂ / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * j₁ / (N : ℂ)) by
        rw [← Complex.exp_add]; congr 1; ring]; ring
    rw [hid, dft1D_idft1D hN hNeven _ hm₂]
  rw [dft2D_def, show (1 / (N : ℂ) ^ 2) = (1 / (N : ℂ)) * (1 / (N : ℂ)) by ring, mul_assoc]
  trans (1 / (N : ℂ)) * ∑ j₁ ∈ gridIndex N,
      Complex.exp (-2 * Real.pi * Complex.I * (m₁ : ℂ) * j₁ / (N : ℂ)) *
        dft1D N (fun j₂ ↦ idft2D N ghat (j₁, j₂)) m₂
  · rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [dft1D_def, Finset.mul_sum, mul_left_comm (Complex.exp _), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [show Complex.exp (-2 * Real.pi * Complex.I * ((m₁ : ℂ) * j₁ + (m₂ : ℂ) * j₂) / (N : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (m₁ : ℂ) * j₁ / (N : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (m₂ : ℂ) * j₂ / (N : ℂ)) by
      rw [← Complex.exp_add]; congr 1; ring]; ring
  · simp_rw [h1]
    simpa [dft1D_def, idft1D_def] using dft1D_idft1D hN hNeven (fun k₁ ↦ ghat (k₁, m₂)) hm₁

/-! ### 3. Modular Grid Wrapping and Exponential Convergence of DFT (`sec:dft`, `eq:zfour`) -/

/-- Wrap an integer index `k` modulo `N` into the centered range `gridIndex N`. -/
def wrapGrid (N : ℕ) (k : ℤ) : ℤ :=
  (k + (N : ℤ) / 2) % (N : ℤ) - (N : ℤ) / 2

theorem wrapGrid_def (N : ℕ) (k : ℤ) :
    wrapGrid N k = (k + (N : ℤ) / 2) % (N : ℤ) - (N : ℤ) / 2 := by
  rw [wrapGrid]

theorem wrapGrid_mem_gridIndex {N : ℕ} (hN : 0 < N) (hNeven : Even N) (k : ℤ) :
    wrapGrid N k ∈ gridIndex N := by
  rw [wrapGrid_def, gridIndex, Finset.mem_Ico]
  have hNp : (0 : ℤ) < (N : ℤ) := by omega
  have h1 := Int.emod_nonneg (k + (N : ℤ) / 2) hNp.ne'
  have h2 := Int.emod_lt_of_pos (k + (N : ℤ) / 2) hNp
  rcases hNeven with ⟨half, rfl⟩; omega

theorem dvd_sub_wrapGrid (N : ℕ) (k : ℤ) : (N : ℤ) ∣ (k - wrapGrid N k) := by
  rw [wrapGrid_def, Int.emod_def]
  exact ⟨(k + (N : ℤ) / 2) / (N : ℤ), by ring⟩

theorem eq_wrapGrid_of_mem_gridIndex_of_dvd {N : ℕ} (hNeven : Even N) {k m : ℤ}
    (hm : m ∈ gridIndex N) (hdvd : (N : ℤ) ∣ (k - m)) : m = wrapGrid N k := by
  rw [wrapGrid_def]; rw [gridIndex, Finset.mem_Ico] at hm
  rcases hdvd with ⟨q, hq⟩; rcases hNeven with ⟨half, rfl⟩
  rw [show k + ↑(half + half) / 2 = m + ↑(half + half) / 2 + ↑(half + half) * q by omega,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem cexp_eq_of_dvd {N : ℕ} (hN : 0 < N) {a b j : ℤ} (hdvd : (N : ℤ) ∣ (a - b)) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (j : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (j : ℂ) / (N : ℂ)) := by
  rcases hdvd with ⟨q, hq⟩
  have ha : (a : ℂ) = (b : ℂ) + (N : ℂ) * (q : ℂ) := by exact_mod_cast (by omega : a = b + N * q)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [ha, show 2 * Real.pi * Complex.I * ((b : ℂ) + (N : ℂ) * (q : ℂ)) * (j : ℂ) / (N : ℂ) =
      2 * Real.pi * Complex.I * (b : ℂ) * (j : ℂ) / (N : ℂ) +
        ((q * j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNc],
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem abs_le_half_of_mem_gridIndex {N : ℕ} (hNeven : Even N) {m : ℤ}
    (hm : m ∈ gridIndex N) : |(m : ℝ)| ≤ (N : ℝ) / 2 := by
  rw [gridIndex, Finset.mem_Ico] at hm; rcases hNeven with ⟨half, rfl⟩
  rw [show ((half + half : ℕ) : ℝ) / 2 = (half : ℝ) by push_cast; ring, abs_le]
  exact ⟨by exact_mod_cast (by omega : -(half : ℤ) ≤ m), by exact_mod_cast (by omega : m ≤ half)⟩

theorem half_le_abs_of_not_mem_gridIndex {N : ℕ} (hNeven : Even N) {k : ℤ}
    (hk : k ∉ gridIndex N) : (N : ℝ) / 2 ≤ |(k : ℝ)| := by
  rw [gridIndex, Finset.mem_Ico] at hk; rcases hNeven with ⟨half, rfl⟩
  rw [show ((half + half : ℕ) : ℝ) / 2 = (half : ℝ) by push_cast; ring]
  rcases (by omega : k < -(half : ℤ) ∨ (half : ℤ) ≤ k) with hlt | hge
  · exact (show (half : ℝ) ≤ -(k : ℝ) by exact_mod_cast (by omega : (half : ℤ) ≤ -k)).trans
      (neg_le_abs _)
  · exact (show (half : ℝ) ≤ (k : ℝ) by exact_mod_cast hge).trans (le_abs_self _)

theorem dft2D_sampleGrid_eq_tsum (L : Lattice2D) {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : AnalyticOnNhd ℝ g Set.univ) (hper : L.IsReciprocalPeriodic g)
    {N : ℕ} (hN : 0 < N) (hNeven : Even N) {m₁ m₂ : ℤ} (hsum_c : Summable (L.fourierCoeff g)) :
    dft2D N (sampleGrid L N g) (m₁, m₂) = ∑' p : Fin 2 → ℤ,
      if (N : ℤ) ∣ (p 0 - m₁) ∧ (N : ℤ) ∣ (p 1 - m₂) then L.fourierCoeff g p else 0 := by
  let c := L.fourierCoeff g
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hexp_grid : ∀ k₁ k₂ : ℤ, g (L.kEquiv ![(k₁ : ℝ) / N, (k₂ : ℝ) / N]) = ∑' p : Fin 2 → ℤ,
      c p * Complex.exp (2 * Real.pi * Complex.I *
        ((p 0 : ℂ) * k₁ + (p 1 : ℂ) * k₂) / (N : ℂ)) :=
    fun k₁ k₂ ↦ by
      have hsum := Fourier.fourierSeriesSum_fourierCoeff_eq L hg hper
        (L.kEquiv ![(k₁ : ℝ) / N, (k₂ : ℝ) / N])
      rw [Fourier.fourierSeriesSum_def] at hsum; rw [← hsum]
      refine tsum_congr fun p ↦ ?_
      rw [L.inner_vec_kEquiv p ![(k₁ : ℝ) / N, (k₂ : ℝ) / N]]
      congr 2; simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have htsum : ∀ k₁ ∈ gridIndex N, ∀ k₂ ∈ gridIndex N, Summable (fun p : Fin 2 → ℤ ↦ c p *
      Complex.exp (2 * Real.pi * Complex.I *
        (((p 0 - m₁ : ℤ) : ℂ) * k₁ + ((p 1 - m₂ : ℤ) : ℂ) * k₂) / (N : ℂ))) := fun k₁ _ k₂ _ ↦
    Summable.of_norm_bounded hsum_c.norm fun p ↦ by
      have hn := norm_cexp_two_pi_I ((((p 0 - m₁ : ℤ) : ℝ) * k₁ + ((p 1 - m₂ : ℤ) : ℝ) * k₂) / N)
      rw [norm_mul, show ‖Complex.exp (2 * Real.pi * Complex.I * (((p 0 - m₁ : ℤ) : ℂ) * k₁ +
          ((p 1 - m₂ : ℤ) : ℂ) * k₂) / (N : ℂ))‖ = 1 by simpa [mul_div_assoc] using hn, mul_one]
  have hinner : ∀ k₁ k₂ : ℤ,
      Complex.exp (-2 * Real.pi * Complex.I * ((m₁ : ℂ) * k₁ + (m₂ : ℂ) * k₂) / (N : ℂ)) *
        g (L.kEquiv ![(k₁ : ℝ) / N, (k₂ : ℝ) / N]) = ∑' p : Fin 2 → ℤ, c p *
          Complex.exp (2 * Real.pi * Complex.I *
            (((p 0 - m₁ : ℤ) : ℂ) * k₁ + ((p 1 - m₂ : ℤ) : ℂ) * k₂) / (N : ℂ)) := fun k₁ k₂ ↦ by
    rw [hexp_grid k₁ k₂, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; field_simp [hNc]; ring
  rw [dft2D_def]; simp only [sampleGrid_def]
  calc
    (1 / (N : ℂ) ^ 2) * ∑ k₁ ∈ gridIndex N, ∑ k₂ ∈ gridIndex N,
        Complex.exp (-2 * Real.pi * Complex.I * ((m₁ : ℂ) * k₁ + (m₂ : ℂ) * k₂) / (N : ℂ)) *
          g (L.kEquiv ![(k₁ : ℝ) / N, (k₂ : ℝ) / N])
        = (1 / (N : ℂ) ^ 2) * ∑' p : Fin 2 → ℤ, ∑ k₁ ∈ gridIndex N, ∑ k₂ ∈ gridIndex N, c p *
            Complex.exp (2 * Real.pi * Complex.I *
              (((p 0 - m₁ : ℤ) : ℂ) * k₁ + ((p 1 - m₂ : ℤ) : ℂ) * k₂) / (N : ℂ)) := by
          simp_rw [hinner]; rw [sum_sum_tsum (gridIndex N) (gridIndex N) _ htsum]
    _ = ∑' p : Fin 2 → ℤ,
          c p * ((1 / (N : ℂ)) * ∑ k₁ ∈ gridIndex N,
            Complex.exp (2 * Real.pi * Complex.I * ((p 0 - m₁ : ℤ) : ℂ) * k₁ / (N : ℂ))) *
          ((1 / (N : ℂ)) * ∑ k₂ ∈ gridIndex N,
            Complex.exp (2 * Real.pi * Complex.I * ((p 1 - m₂ : ℤ) : ℂ) * k₂ / (N : ℂ))) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun p ↦ ?_
          have hr : c p * ((1 / (N : ℂ)) * ∑ k₁ ∈ gridIndex N,
                Complex.exp (2 * Real.pi * Complex.I * ((p 0 - m₁ : ℤ) : ℂ) * k₁ / (N : ℂ))) *
              ((1 / (N : ℂ)) * ∑ k₂ ∈ gridIndex N,
                Complex.exp (2 * Real.pi * Complex.I * ((p 1 - m₂ : ℤ) : ℂ) * k₂ / (N : ℂ))) =
              (1 / (N : ℂ) ^ 2) * ∑ k₁ ∈ gridIndex N, ∑ k₂ ∈ gridIndex N, c p *
                Complex.exp (2 * Real.pi * Complex.I *
                  (((p 0 - m₁ : ℤ) : ℂ) * k₁ + ((p 1 - m₂ : ℤ) : ℂ) * k₂) / (N : ℂ)) := by
            rw [show c p * ((1 / (N : ℂ)) * ∑ k₁ ∈ gridIndex N,
                  Complex.exp (2 * Real.pi * Complex.I * ((p 0 - m₁ : ℤ) : ℂ) * k₁ / (N : ℂ))) *
                ((1 / (N : ℂ)) * ∑ k₂ ∈ gridIndex N,
                  Complex.exp (2 * Real.pi * Complex.I * ((p 1 - m₂ : ℤ) : ℂ) * k₂ / (N : ℂ))) =
                (1 / (N : ℂ) ^ 2) * (c p * ((∑ k₁ ∈ gridIndex N,
                  Complex.exp (2 * Real.pi * Complex.I * ((p 0 - m₁ : ℤ) : ℂ) * k₁ / (N : ℂ))) *
                (∑ k₂ ∈ gridIndex N,
                  Complex.exp (2 * Real.pi * Complex.I * ((p 1 - m₂ : ℤ) : ℂ) * k₂ / (N : ℂ)))))
                by ring,
              Finset.sum_mul_sum, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
            rw [← Complex.exp_add]; congr 2; ring
          exact hr.symm
    _ = _ := by
          refine tsum_congr fun p ↦ ?_
          rw [sum_gridIndex_cexp_eq hN hNeven (p 0 - m₁),
            sum_gridIndex_cexp_eq hN hNeven (p 1 - m₂)]
          by_cases h1 : (N : ℤ) ∣ (p 0 - m₁) <;> by_cases h2 : (N : ℤ) ∣ (p 1 - m₂) <;>
            simp [c, h1, h2, hNc]

/-- Uniform exponential convergence of the 2D DFT `ℱ_N(g)` to `L.fourierCoeff g` (`eq:dft`). -/
theorem dft2D_exp_convergence (L : Lattice2D) {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : AnalyticOnNhd ℝ g Set.univ) (hper : L.IsReciprocalPeriodic g) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 0 < N → Even N →
      ∀ m₁ ∈ gridIndex N, ∀ m₂ ∈ gridIndex N,
        ‖dft2D N (sampleGrid L N g) (m₁, m₂) - L.fourierCoeff g ![m₁, m₂]‖ <
          C * Real.exp (-a * N) := by
  obtain ⟨C₀, hC₀, α, hα, hdecay⟩ :=
    Fourier.exists_exp_decay_fourierCoeff_abs_sum_of_analytic_periodic L hg hper
  let c := L.fourierCoeff g
  have hsum_c : Summable c :=
    Summable.of_norm_bounded ((summable_exp_neg_abs_sum hα).mul_left C₀) fun p ↦ by
      simpa [mul_comm] using hdecay p
  let Cbound : ℝ := (1 * C₀ * (∑' p : Fin 2 → ℤ, (|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1) *
    Real.exp (-(α / 2) * (|(p 0 : ℝ)| + |(p 1 : ℝ)|))) + 1)
  refine ⟨Cbound, by positivity, α / 4, by positivity, fun N hN hNeven m₁ hm₁ m₂ hm₂ ↦ ?_⟩
  rw [dft2D_sampleGrid_eq_tsum L hg hper hN hNeven hsum_c]
  have hsum_term : Summable (fun p : Fin 2 → ℤ ↦
      if (N : ℤ) ∣ (p 0 - m₁) ∧ (N : ℤ) ∣ (p 1 - m₂) then c p else 0) :=
    Summable.of_norm_bounded hsum_c.norm fun p ↦ by split_ifs <;> simp
  rw [hsum_term.tsum_eq_add_tsum_ite ![m₁, m₂]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, dvd_zero, and_self, ↓reduceIte]
  rw [add_sub_cancel_left]
  refine exp_decay_tail_sum_bound hC₀ hα zero_le_one hdecay N (fun p ↦ ?_) (fun p hp ↦ ?_)
  · split_ifs
    · rw [norm_zero]; positivity
    · simpa using le_mul_of_one_le_left (norm_nonneg (c p))
        (by linarith [abs_nonneg (p 0 : ℝ), abs_nonneg (p 1 : ℝ)] :
          (1 : ℝ) ≤ |(p 0 : ℝ)| + |(p 1 : ℝ)| + 1)
    · rw [norm_zero]; positivity
  · by_cases hpm : p = ![m₁, m₂]
    · simp [hpm] at hp
    · by_cases hd : (N : ℤ) ∣ (p 0 - m₁) ∧ (N : ℤ) ∣ (p 1 - m₂)
      · have hnz : p 0 ≠ m₁ ∨ p 1 ≠ m₂ := by
          by_contra h; push Not at h; apply hpm; ext i; fin_cases i <;> simp [h.1, h.2]
        rcases hnz with h0 | h1
        · rcases hd.1 with ⟨q, hq⟩
          have hq0 : q ≠ 0 := fun hq0 ↦ h0 (by simp [hq0] at hq; omega)
          have hp0 : (N : ℝ) ≤ |(p 0 - m₁ : ℤ)| := by
            exact_mod_cast (by
              rw [hq, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ N)]
              exact le_mul_of_one_le_right (by omega) (Int.one_le_abs hq0) :
              (N : ℤ) ≤ |p 0 - m₁|)
          have htri : |(p 0 - m₁ : ℤ)| ≤ |(p 0 : ℝ)| + |(m₁ : ℝ)| := by
            simpa [Int.cast_sub, Int.cast_abs] using abs_sub (p 0 : ℝ) (m₁ : ℝ)
          linarith [abs_le_half_of_mem_gridIndex hNeven hm₁, abs_nonneg (p 1 : ℝ)]
        · rcases hd.2 with ⟨q, hq⟩
          have hq0 : q ≠ 0 := fun hq0 ↦ h1 (by simp [hq0] at hq; omega)
          have hp1 : (N : ℝ) ≤ |(p 1 - m₂ : ℤ)| := by
            exact_mod_cast (by
              rw [hq, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ N)]
              exact le_mul_of_one_le_right (by omega) (Int.one_le_abs hq0) :
              (N : ℤ) ≤ |p 1 - m₂|)
          have htri : |(p 1 - m₂ : ℤ)| ≤ |(p 1 : ℝ)| + |(m₂ : ℝ)| := by
            simpa [Int.cast_sub, Int.cast_abs] using abs_sub (p 1 : ℝ) (m₂ : ℝ)
          linarith [abs_le_half_of_mem_gridIndex hNeven hm₂, abs_nonneg (p 0 : ℝ)]
      · exfalso; apply hp; simp [hpm, hd]

theorem lift1D_analytic_periodic {z : ℝ → ℂ} (hz : AnalyticOnNhd ℝ z Set.univ)
    (hper : Function.Periodic z 1) :
    AnalyticOnNhd ℝ (fun k ↦ z (squareLattice2D.kEquiv.symm k 0)) Set.univ ∧
      squareLattice2D.IsReciprocalPeriodic (fun k ↦ z (squareLattice2D.kEquiv.symm k 0)) := by
  let phi : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp squareLattice2D.kEquiv.symm.toContinuousLinearMap
  refine ⟨fun k _ ↦ (hz (phi k) trivial).comp (phi.analyticAt k), fun k m ↦ ?_⟩
  have hk : squareLattice2D.kEquiv.symm (k + squareLattice2D.recVec m) =
      squareLattice2D.kEquiv.symm k + fun i ↦ (m i : ℝ) := by
    rw [map_add, ← squareLattice2D.kEquiv_int_eq_recVec, squareLattice2D.kEquiv.symm_apply_apply]
  simp only [hk, Pi.add_apply]
  rw [show squareLattice2D.kEquiv.symm k 0 + (m 0 : ℝ) =
      squareLattice2D.kEquiv.symm k 0 + ((m 0 : ℤ) : ℝ) * 1 by ring]
  exact hper.int_mul (m 0) _

/-- Uniform exponential convergence of the 1D DFT (`eq:zfour`) for analytic
1-periodic functions. -/
theorem dft1D_exp_convergence {z : ℝ → ℂ} (hz : AnalyticOnNhd ℝ z Set.univ)
    (hper : Function.Periodic z 1) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 0 < N → Even N → ∀ m ∈ gridIndex N,
      ‖dft1D N (fun j ↦ z ((j : ℝ) / N)) m -
          ∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * m * t) * z t‖ <
        C * Real.exp (-a * N) := by
  let gz : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦ z (squareLattice2D.kEquiv.symm k 0)
  obtain ⟨hgz_ana, hgz_per⟩ := lift1D_analytic_periodic hz hper
  obtain ⟨C, hC, a, ha, hconv⟩ := dft2D_exp_convergence squareLattice2D hgz_ana hgz_per
  refine ⟨C, hC, a, ha, fun N hN hNeven m hm ↦ ?_⟩
  have hm0 : (0 : ℤ) ∈ gridIndex N := by
    rw [gridIndex, Finset.mem_Ico]; rcases hNeven with ⟨half, rfl⟩; omega
  have hdft_eq : dft2D N (sampleGrid squareLattice2D N gz) (m, 0) =
      dft1D N (fun j ↦ z ((j : ℝ) / N)) m := by
    rw [dft2D_def, dft1D_def]
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hcard : ((gridIndex N).card : ℂ) = (N : ℂ) := by
      exact_mod_cast card_gridIndex_of_even hNeven
    have hsum2 : ∀ x : ℤ, (∑ j₂ ∈ gridIndex N,
        Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) * x + (0 : ℤ) * j₂) / (N : ℂ)) *
          sampleGrid squareLattice2D N gz (x, j₂)) =
        (N : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * x / (N : ℂ)) *
          z ((x : ℝ) / N)) := fun x ↦ by
      have hterm : ∀ j₂ : ℤ,
          Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) * x + (0 : ℤ) * j₂) / (N : ℂ)) *
            sampleGrid squareLattice2D N gz (x, j₂) =
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * x / (N : ℂ)) *
            z ((x : ℝ) / N) := fun j₂ ↦ by
        dsimp only [sampleGrid, gz]
        rw [squareLattice2D.kEquiv.symm_apply_apply]
        simp [mul_assoc]
      simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, hcard]
    simp_rw [hsum2, ← Finset.mul_sum, ← mul_assoc]; congr 1; field_simp [hNc]
  have hfc_eq : squareLattice2D.fourierCoeff gz ![m, 0] =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * m * t) * z t := by
    have hcont : Continuous (fun k ↦ Complex.exp (-Complex.I *
        (⟪squareLattice2D.vec ![m, 0], k⟫ : ℂ)) * gz k) :=
      (Continuous.cexp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).mul hgz_ana.continuous
    rw [squareLattice2D.fourierCoeff_def,
      Fourier.integral_recCell_eq squareLattice2D hcont.continuousOn]
    simp only [real_smul, Complex.real_smul, Fourier.squareLattice2D_cellArea, div_one, one_div]
    push_cast
    rw [← mul_assoc, show (1 : ℂ) / (2 * Real.pi : ℂ) ^ 2 * (2 * Real.pi : ℂ) ^ 2 = 1 by
      field_simp [Real.pi_ne_zero], one_mul]
    refine intervalIntegral.integral_congr fun κ₁ _ ↦ ?_
    have hinner : ∀ κ₂ : ℝ, Complex.exp (-Complex.I * (⟪squareLattice2D.vec ![m, 0],
        squareLattice2D.kEquiv ![κ₁, κ₂]⟫ : ℂ)) * gz (squareLattice2D.kEquiv ![κ₁, κ₂]) =
        Complex.exp (-2 * Real.pi * Complex.I * m * κ₁) * z κ₁ := fun κ₂ ↦ by
      rw [squareLattice2D.inner_vec_kEquiv ![m, 0] ![κ₁, κ₂]]
      dsimp only [gz]
      rw [squareLattice2D.kEquiv.symm_apply_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul, add_zero]
      congr 1; push_cast; ring
    simp_rw [hinner, intervalIntegral.integral_const]; norm_num
  rw [← hdft_eq, ← hfc_eq]; exact hconv N hN hNeven m hm 0 hm0

end Papers.arxiv_2502_08641
