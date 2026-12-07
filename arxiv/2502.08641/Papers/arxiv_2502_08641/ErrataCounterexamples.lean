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
public import Papers.arxiv_2502_08641.RungeKuttaAlgo

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2502.08641v3`

This file formalizes concrete, non-degenerate genuine-carrier counterexamples for seven compiled
statement discrepancies in Hanwen Zhang, *"Constructing optimal Wannier functions via potential
theory: isolated single band for matrix models"* (`arXiv:2502.08641v3`), corresponding to
`Papers/arxiv_2502_08641/README.md` (`## Formalization Notes`; an eighth, concerning the omitted
orientation sign `sgn(det(a₁, a₂))` in `eq:chernt` and Example 3, is proved in
`ExamplesHaldaneChern.example3_chern_eq` and
`GaugeChern.firstChernNumber12_eq_signed_firstChernNumberReal`):

1. `erratum_wannier_prefactor`: inverted Brillouin-zone volume factor `(2π)^2 / V_puc` vs
   `V_puc / (2π)^2` in `main.tex:453` (`sec:wannier`) compared to `eq:copy`/`eq:wannn`.
2. `erratum_dft2d_index_typo`: repeated `m₁ j₁` phase factor instead of `m₂ j₂` in the 2D DFT
   formula `eq:dft` (`main.tex:979`).
3. `erratum_phi2int_missing_boundary_phase`: missing Stage-2 boundary Zak phase `-i log z(-1/2)`
   in `eq:phi2int` (`lem:even`, `main.tex:1949`), witnessed by a time-reversal symmetric `2 × 2`
   Bloch model with zero Berry curvature and Zak phase `π`.
4. `erratum_discrete_berry_conn_missing_I`: omitted leading imaginary unit `i` in `eq:na12`
   (`main.tex:2215`) relative to `eq:bckform`.
5. `erratum_algo1A_step4_sign`: omitted leading minus sign in Step 4 of Algorithm 1A
   (`main.tex:2409`) relative to the Kato parallel-transport pseudoinverse formula `eq:evecpert`.
6. `erratum_method2_phase_sign_and_harmonic_scale`: opposite boundary phase sign in `eq:h1diff` /
   `eq:h2diff` (`main.tex:3066, 3095`) and incorrect `b₁, b₂` scaling of the harmonic shift in
   `main.tex:3042`.
7. `erratum_helmholtz_F_sign`: erroneous leading minus sign in the Helmholtz stream potential `F`
   in `eq:F` (`main.tex:691`), negating `(∂F/∂k_y, -∂F/∂k_x)` in `eq:hhd` and flipping the sign in
   `eq:poif` (`Δ F = -curl f`).
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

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

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} {k v : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f k) :
    HasDerivAt (fun t : ℝ ↦ f (k + t • v)) (fderiv ℝ f k v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ k + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add k
  have hf' : HasFDerivAt f (fderiv ℝ f k) (k + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 hline

private lemma hasDerivAt_const_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} {k v : EuclideanSpace ℝ (Fin 2)}
    (hf_const : ∀ t : ℝ, f (k + t • v) = f k) :
    HasDerivAt (fun t : ℝ ↦ f (k + t • v)) 0 0 :=
  (hasDerivAt_const (0 : ℝ) (f k)).congr_of_eventuallyEq (Eventually.of_forall hf_const)

private lemma hasDerivAt_cexp_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {ψ : ℝ → ℂ} {ψ' : ℂ} {t₀ : ℝ} (hψ : HasDerivAt ψ ψ' t₀) (v : E) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (ψ t) • v) ((ψ' * Complex.exp (ψ t₀)) • v) t₀ := by
  simpa [mul_comm] using hψ.cexp.smul_const v

/-- Unit square Bravais lattice (`a₁ = (1, 0), a₂ = (0, 1)`) used in explicit errata
counterexamples. -/
def erratumSquareLattice : Lattice2D where
  a₁ := WithLp.toLp 2 ![1, 0]
  a₂ := WithLp.toLp 2 ![0, 1]
  linIndep := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hc
    fin_cases i <;> simpa [Fin.sum_univ_two] using h0

@[simp]
theorem erratumSquareLattice_a₁ : erratumSquareLattice.a₁ = WithLp.toLp 2 ![1, 0] := by
  rw [erratumSquareLattice]

@[simp]
theorem erratumSquareLattice_a₂ : erratumSquareLattice.a₂ = WithLp.toLp 2 ![0, 1] := by
  rw [erratumSquareLattice]

@[simp]
theorem erratumSquareLattice_det : erratumSquareLattice.det = 1 := by
  simp [Lattice2D.det_def]

private lemma erratumSquareLattice_b₁ :
    erratumSquareLattice.b₁ = WithLp.toLp 2 ![2 * Real.pi, 0] := by
  ext i
  fin_cases i <;> simp [Lattice2D.b₁_apply_zero, Lattice2D.b₁_apply_one]

private lemma erratumSquareLattice_b₂ :
    erratumSquareLattice.b₂ = WithLp.toLp 2 ![0, 2 * Real.pi] := by
  ext i
  fin_cases i <;> simp [Lattice2D.b₂_apply_zero, Lattice2D.b₂_apply_one]

private lemma erratumSquareLattice_recVec_zero (m : Fin 2 → ℤ) :
    erratumSquareLattice.recVec m 0 = (m 0 : ℝ) * (2 * Real.pi) := by
  rw [Lattice2D.recVec_def, erratumSquareLattice_b₁, erratumSquareLattice_b₂]
  simp

private lemma erratumSquareLattice_recVec_one (m : Fin 2 → ℤ) :
    erratumSquareLattice.recVec m 1 = (m 1 : ℝ) * (2 * Real.pi) := by
  rw [Lattice2D.recVec_def, erratumSquareLattice_b₁, erratumSquareLattice_b₂]
  simp

/-! ### 1. Inverted Volume Prefactor in Wannier Function Integral (`main.tex:453`) -/

/-- Counterexample to the printed prefactor `(2π)^2 / V_puc` in `main.tex:453` (`sec:wannier`) vs
the true prefactor `V_puc / (2π)^2` in `eq:wannn`/`eq:wann2`. On `squareLattice2D` (`V_puc = 1`),
taking the constant normalized Bloch coefficient `u = 1` and delta atomic orbital `φ₀(r) = 1`
at `r = 0`, the true prefactor recovers `wannierFunction L u φ 0 0 = 1`, whereas the printed
formula evaluates to `(2π)^4 ≠ 1`. -/
theorem erratum_wannier_prefactor :
    let L := squareLattice2D
    let u : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℂ := fun _ _ ↦ 1
    let φ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ r ↦ if r = 0 then 1 else 0
    let R : Fin 2 → ℤ := 0
    let r : EuclideanSpace ℝ (Fin 2) := 0
    let integralTerm : ℂ := ∫ k in L.recCell,
      Complex.exp (-Complex.I * (⟪k, L.vec R⟫ : ℂ)) *
        ∑ i : Fin 1, u k i * blochLikeFunction L (φ i) k r
    wannierFunction L u φ R r = 1 ∧
      ((L.cellArea / (2 * Real.pi) ^ 2 : ℝ) : ℂ) * integralTerm = wannierFunction L u φ R r ∧
      (((2 * Real.pi) ^ 2 / L.cellArea : ℝ) : ℂ) * integralTerm = ((2 * Real.pi) ^ 4 : ℂ) ∧
      (((2 * Real.pi) ^ 2 / L.cellArea : ℝ) : ℂ) * integralTerm ≠
        wannierFunction L u φ R r := by
  intro L u φ R r integralTerm
  have hbloch : ∀ k : EuclideanSpace ℝ (Fin 2), blochLikeFunction L (φ 0) k r = 1 := fun k ↦ by
    rw [blochLikeFunction_def]
    have hterm : (fun m : Fin 2 → ℤ ↦
        Complex.exp (-Complex.I * ⟪k, L.vec m⟫) * (φ 0 (r + L.vec m) : ℂ)) =
        fun m ↦ if m = 0 then (1 : ℂ) else 0 := funext fun m ↦ by
      have hz : r + L.vec m = 0 ↔ m = 0 := by simp [r, L.vec_eq_zero_iff]
      by_cases hm : m = 0
      · subst hm; simp [r, φ]
      · have hne : r + L.vec m ≠ 0 := mt hz.mp hm
        simp [φ, hne, hm]
    rw [hterm, tsum_ite_eq]
  have hint_eq : integralTerm = ((2 * Real.pi) ^ 2 / L.cellArea : ℂ) := by
    have hfn : (fun k : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-Complex.I * (⟪k, L.vec R⟫ : ℂ)) *
          ∑ i : Fin 1, u k i * blochLikeFunction L (φ i) k r) = fun _ ↦ (1 : ℂ) := by
      ext k
      simp [R, L.vec_zero, u, hbloch k]
    dsimp only [integralTerm]
    rw [hfn, integral_recCell_const, Complex.real_smul, mul_one]
    push_cast; rfl
  have hu0 : uCoeff L u 0 0 = 1 := by
    rw [uCoeff_def]
    have hch : (fun k : EuclideanSpace ℝ (Fin 2) ↦ u k 0) =
        fun k ↦ Complex.exp (Complex.I * ⟪L.vec 0, k⟫) := by
      ext k; simp [u]
    rw [hch, fourierCoeff_character L 0 0]
    simp
  have hwann : wannierFunction L u φ R r = 1 := by
    rw [wannierFunction_def]
    have hterm : (fun m : Fin 2 → ℤ ↦ uCoeff L u 0 m * (φ 0 (r - L.vec R + L.vec m) : ℂ)) =
        fun m ↦ if m = 0 then (1 : ℂ) else 0 := funext fun m ↦ by
      have hz : r - L.vec R + L.vec m = 0 ↔ m = 0 := by simp [r, R, L.vec_eq_zero_iff]
      by_cases hm : m = 0
      · subst hm; simp [r, R, φ, hu0]
      · have hne : r - L.vec R + L.vec m ≠ 0 := mt hz.mp hm
        simp [φ, hne, hm]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [hterm, tsum_ite_eq]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  have harea : L.cellArea = 1 := squareLattice2D_cellArea
  have hgood : ((L.cellArea / (2 * Real.pi) ^ 2 : ℝ) : ℂ) * integralTerm = 1 := by
    rw [hint_eq, harea]
    push_cast
    field_simp [h2pi_ne]
  have hbad :
      (((2 * Real.pi) ^ 2 / L.cellArea : ℝ) : ℂ) * integralTerm = ((2 * Real.pi) ^ 4 : ℂ) := by
    rw [hint_eq, harea]
    push_cast
    ring
  have hne : ((2 * Real.pi) ^ 4 : ℂ) ≠ 1 := by
    intro h
    have hgt : (1 : ℝ) < (2 * Real.pi) ^ 4 :=
      one_lt_pow₀ (by linarith [Real.two_le_pi]) (by norm_num)
    norm_cast at h
    linarith
  exact ⟨hwann, hgood.trans hwann.symm, hbad, by rw [hbad, hwann]; exact hne⟩

/-! ### 2. Index Typo in 2D Discrete Fourier Transform (`eq:dft`, `main.tex:979`) -/

/-- Literal printed 2D DFT formula from `eq:dft` (`main.tex:979`), containing the repeated phase
factor `exp(-2π i m₁ j₁ / N) * exp(-2π i m₁ j₁ / N)` instead of `m₂ j₂`. -/
def dft2DTypo (N : ℕ) (g : ℤ × ℤ → ℂ) (m : ℤ × ℤ) : ℂ :=
  (1 / (N : ℂ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
    Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (j₁ : ℂ) / (N : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (j₁ : ℂ) / (N : ℂ)) * g (j₁, j₂)

theorem dft2DTypo_def (N : ℕ) (g : ℤ × ℤ → ℂ) (m : ℤ × ℤ) :
    dft2DTypo N g m = (1 / (N : ℂ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
      Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (j₁ : ℂ) / (N : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (j₁ : ℂ) / (N : ℂ)) *
          g (j₁, j₂) := by
  rw [dft2DTypo]

/-- Counterexample to `eq:dft` (`main.tex:979`): at `N = 2` on `g (j₁, j₂) = (-1)^|j₂|`, the
printed typo kills all frequency modes (`dft2DTypo 2 g m = 0`), breaking exact DFT inversion at
`(0, 1)`, while the corrected `dft2D` recovers `dft2D 2 g (0, 1) = 1` and `idft2D 2 (dft2D 2 g) =
g` on `gridIndex 2 ×ˢ gridIndex 2`. -/
theorem erratum_dft2d_index_typo :
    let g : ℤ × ℤ → ℂ := fun j ↦ (-1 : ℂ) ^ j.2.natAbs
    (∀ m : ℤ × ℤ, dft2DTypo 2 g m = 0) ∧
      dft2DTypo 2 g (0, 1) ≠ dft2D 2 g (0, 1) ∧
      idft2D 2 (dft2DTypo 2 g) (0, 1) ≠ g (0, 1) ∧
      (∀ j₁ ∈ gridIndex 2, ∀ j₂ ∈ gridIndex 2, idft2D 2 (dft2D 2 g) (j₁, j₂) = g (j₁, j₂)) := by
  intro g
  have hgrid2 : gridIndex 2 = ({-1, 0} : Finset ℤ) := by rw [gridIndex_def]; decide
  have hsum2 : ∑ j₂ ∈ gridIndex 2, (-1 : ℂ) ^ j₂.natAbs = 0 := by
    rw [hgrid2]
    norm_num
  have htypo_zero : ∀ m : ℤ × ℤ, dft2DTypo 2 g m = 0 := fun m ↦ by
    rw [dft2DTypo_def, Finset.sum_eq_zero, mul_zero]
    intro j₁ _
    rw [← Finset.mul_sum]
    change _ * ∑ j₂ ∈ gridIndex 2, (-1 : ℂ) ^ j₂.natAbs = 0
    rw [hsum2, mul_zero]
  have hdft_01 : dft2D 2 g (0, 1) = 1 := by
    rw [dft2D_def, hgrid2]
    have hsum_j2 : ∀ j₁ : ℤ, ∑ j₂ ∈ ({-1, 0} : Finset ℤ),
        Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℂ) * ↑j₁ + (1 : ℂ) * ↑j₂) / (2 : ℂ)) *
          g (j₁, j₂) = 2 := fun j₁ ↦ by
      rw [Finset.sum_pair (by decide)]
      have harg : -2 * Real.pi * Complex.I * ((0 : ℂ) * ↑j₁ + (1 : ℂ) * ↑(-1 : ℤ)) / (2 : ℂ) =
          Real.pi * Complex.I := by push_cast; ring
      have harg0 : -2 * Real.pi * Complex.I * ((0 : ℂ) * ↑j₁ + (1 : ℂ) * ↑(0 : ℤ)) / (2 : ℂ) =
          0 := by push_cast; ring
      simp only [g, Int.natAbs_neg, Int.natAbs_one, pow_one, Int.natAbs_zero, pow_zero]
      rw [harg, harg0, Complex.exp_pi_mul_I, Complex.exp_zero]
      norm_num
    simp only [Int.cast_zero, Int.cast_one, Nat.cast_ofNat]
    simp_rw [hsum_j2]
    norm_num
  have hidft_typo : idft2D 2 (dft2DTypo 2 g) (0, 1) = 0 := by
    rw [idft2D_def]
    simp [htypo_zero]
  refine ⟨htypo_zero, ?_, ?_, fun j₁ hj₁ j₂ hj₂ ↦
    idft2D_dft2D (by norm_num) (by decide) g hj₁ hj₂⟩
  · rw [htypo_zero, hdft_01]; exact zero_ne_one
  · rw [hidft_typo]; norm_num [g]

/-! ### 3. Missing Boundary Zak Phase in `eq:phi2int` (`main.tex:1949`) -/

private lemma erratum3_cexp_periodic (s : ℤ) (k : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ) :
    Complex.exp ((s : ℂ) * Complex.I * ((k + erratumSquareLattice.recVec m) 1 : ℂ)) =
      Complex.exp ((s : ℂ) * Complex.I * (k 1 : ℂ)) := by
  have h1 : ((k + erratumSquareLattice.recVec m) 1 : ℂ) =
      (k 1 : ℂ) + (m 1 : ℂ) * (2 * Real.pi : ℂ) := by
    simp only [PiLp.add_apply, erratumSquareLattice_recVec_one]
    push_cast; ring
  have harg : (s : ℂ) * Complex.I * ((k + erratumSquareLattice.recVec m) 1 : ℂ) =
      (s : ℂ) * Complex.I * (k 1 : ℂ) + ((s * m 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [h1]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Counterexample to `eq:phi2int` (`lem:even`, `main.tex:1949`): the time-reversal symmetric
`2 × 2` Bloch Hamiltonian `H(k) = !![0, exp(-i k_y); exp(i k_y), 0]` on the unit square lattice
with isolated band `E(k) = 1` has `berryCurvature12 M = 0` everywhere, so the double integral
`∫ s in (-1/2)..(-1/2), ∫ κ₂ in (-1/2)..(1/2), Ω₁₂` vanishes, yet exact Stage-1 / Stage-2 Kato
parallel transport from the real corner eigenvector `v⁰ = (1/√2) (1, -1)` yields `z(-1/2) = -1`
and nonzero boundary Zak phase `φ₂(-1/2) = π ≠ 0`. -/
theorem erratum_phi2int_missing_boundary_phase :
    let L := erratumSquareLattice
    let H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
      !![(0 : ℂ), Complex.exp (-Complex.I * (k 1 : ℂ));
         Complex.exp (Complex.I * (k 1 : ℂ)), (0 : ℂ)]
    ∃ M : BlochBandModel L (Fin 2),
      M.H = H ∧ (∀ k, M.E k = 1) ∧ HasTRS M.H ∧ (∀ k, berryCurvature12 M k = 0) ∧
        let v0 : Fin 2 → ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • ![1, -1]
        let γ0 : ℝ → EuclideanSpace ℝ (Fin 2) := fun κ₁ ↦ L.kEquiv ![κ₁, -1 / 2]
        let γ2 : ℝ → EuclideanSpace ℝ (Fin 2) := fun κ₂ ↦ L.kEquiv ![-1 / 2, κ₂]
        let u2 : ℝ → Fin 2 → ℂ := fun κ₂ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) •
          ![Complex.exp (-Complex.I * Real.pi * (κ₂ + 1 / 2)),
            -Complex.exp (Complex.I * Real.pi * (κ₂ + 1 / 2))]
        (∀ i : Fin 2, (v0 i).im = 0) ∧ star v0 ⬝ᵥ v0 = 1 ∧
          M.H (γ0 (-1 / 2)) *ᵥ v0 = (M.E (γ0 (-1 / 2)) : ℂ) • v0 ∧
          (∀ w : ℝ → Fin 2 → ℂ, w (-1 / 2) = v0 →
            (∀ t : ℝ, HasDerivAt w (deriv (M.projector ∘ γ0) t *ᵥ w t) t) →
            w (1 / 2) = v0) ∧
          u2 (-1 / 2) = v0 ∧
          (∀ t : ℝ, M.H (γ2 t) *ᵥ u2 t = (M.E (γ2 t) : ℂ) • u2 t) ∧
          (∀ t : ℝ, HasDerivAt u2 (deriv (M.projector ∘ γ2) t *ᵥ u2 t) t) ∧
          (∀ w : ℝ → Fin 2 → ℂ, w (-1 / 2) = v0 →
            (∀ t : ℝ, HasDerivAt w (deriv (M.projector ∘ γ2) t *ᵥ w t) t) →
            star (w (-1 / 2)) ⬝ᵥ w (1 / 2) = -1) ∧
          star (u2 (-1 / 2)) ⬝ᵥ u2 (1 / 2) = -1 ∧
          (-Complex.I * Complex.log (star (u2 (-1 / 2)) ⬝ᵥ u2 (1 / 2))).re = Real.pi ∧
          (Complex.log (star (u2 (-1 / 2)) ⬝ᵥ u2 (1 / 2))).im = Real.pi ∧
          (∀ φ : ℝ, Complex.exp (Complex.I * (φ : ℂ)) =
            star (u2 (-1 / 2)) ⬝ᵥ u2 (1 / 2) → φ ≠ 0) ∧
          (∫ s in (-1 / 2 : ℝ)..(-1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
            berryCurvature12 M (L.kEquiv ![s, κ₂])) = 0 := by
  intro L H
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have hp₁ : AnalyticOnNhd ℝ (fun k : EuclideanSpace ℝ (Fin 2) ↦ (k 1 : ℂ)) Set.univ :=
    fun k _ ↦ p₁.analyticAt k
  have hexp_neg : AnalyticOnNhd ℝ
      (fun k : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-Complex.I * (k 1 : ℂ))) Set.univ :=
    fun k _ ↦ ((AnalyticAt.cexp (analyticAt_id (𝕜 := ℂ))).restrictScalars (𝕜 := ℝ)).comp
      (analyticAt_const.mul (hp₁ k trivial))
  have hexp_pos : AnalyticOnNhd ℝ
      (fun k : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (Complex.I * (k 1 : ℂ))) Set.univ :=
    fun k _ ↦ ((AnalyticAt.cexp (analyticAt_id (𝕜 := ℂ))).restrictScalars (𝕜 := ℝ)).comp
      (analyticAt_const.mul (hp₁ k trivial))
  have hH_ana : AnalyticOnNhd ℝ H Set.univ := analyticOnNhd_matrix_entries fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [H, Matrix.of_apply]
    · exact analyticOnNhd_const
    · exact hexp_neg
    · exact hexp_pos
    · exact analyticOnNhd_const
  have hH_per : L.IsReciprocalPeriodic H := fun k m ↦ by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [H]
    · simpa [H, L, neg_mul] using erratum3_cexp_periodic (-1) k m
    · simpa [H, L] using erratum3_cexp_periodic 1 k m
    · simp [H]
  have hH_herm : ∀ k, (H k).IsHermitian := fun k ↦ Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr
      ⟨by simp [H], by
          simp only [H, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, RCLike.star_def, ← Complex.exp_conj]
          simp⟩,
     Fin.forall_fin_two.mpr
      ⟨by
          simp only [H, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, RCLike.star_def, ← Complex.exp_conj]
          simp, by simp [H]⟩⟩
  have hE_simple : ∀ k, (H k).IsGeomSimpleEigenvalue ((1 : ℝ) : ℂ) := fun k ↦ by
    refine ⟨⟨![1, Complex.exp (Complex.I * (k 1 : ℂ))], ?_, ?_⟩, ?_⟩
    · intro h0
      have h := congrFun h0 0
      simp at h
    · ext i; fin_cases i
      · simp [H, Matrix.mulVec, dotProduct, ← Complex.exp_add]
      · simp [H, Matrix.mulVec, dotProduct]
    · intro v₁ v₂ hv₁ hv₂ hv₁_ne
      have hrow : ∀ v : Fin 2 → ℂ, H k *ᵥ v = (1 : ℂ) • v →
          v 1 = Complex.exp (Complex.I * (k 1 : ℂ)) * v 0 := fun v hv ↦ by
        have h1 := congrFun hv 1
        simpa [H, Matrix.mulVec, dotProduct] using h1.symm
      have hv₁_1 := hrow v₁ hv₁
      have hv₂_1 := hrow v₂ hv₂
      have hv₁_0 : v₁ 0 ≠ 0 := fun h0 ↦ hv₁_ne <| funext fun i ↦ by
        fin_cases i
        · exact h0
        · change v₁ 1 = 0; simp [hv₁_1, h0]
      refine ⟨v₂ 0 / v₁ 0, funext fun i ↦ ?_⟩
      fin_cases i
      · simp [div_mul_cancel₀ _ hv₁_0]
      · change v₂ 1 = (v₂ 0 / v₁ 0) * v₁ 1
        rw [hv₁_1, hv₂_1]
        field_simp [hv₁_0]
  let M : BlochBandModel L (Fin 2) :=
    { H := H
      E := fun _ ↦ 1
      H_analytic := hH_ana
      H_periodic := hH_per
      H_hermitian := hH_herm
      E_continuous := continuous_const
      E_periodic := fun _ _ ↦ rfl
      E_simple := hE_simple }
  have hTRS : HasTRS M.H := (hasTRS_iff M.H).mpr fun k ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, H, ← Complex.exp_conj]
  have hcurv0 : ∀ k, berryCurvature12 M k = 0 := fun k ↦ by
    have hshift : ∀ t : ℝ, M.projector (k + t • L.b₁) = M.projector k := fun t ↦ by
      have hH_eq : M.H (k + t • L.b₁) = M.H k := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M, H, L, erratumSquareLattice_b₁]
      have hEk : M.E (k + t • L.b₁) = M.E k := rfl
      rw [BlochBandModel.projector_def, BlochBandModel.projector_def, hH_eq, hEk]
    have hder : HasDerivAt (fun t : ℝ ↦ M.projector (k + t • L.b₁))
        (kappaDeriv1 L M.projector k) 0 := by
      rw [kappaDeriv1_def]
      exact hasDerivAt_line (M.projector_analyticOnNhd k trivial).differentiableAt
    have hder0 : HasDerivAt (fun t : ℝ ↦ M.projector (k + t • L.b₁)) 0 0 :=
      hasDerivAt_const_line hshift
    have hk1 : kappaDeriv1 L M.projector k = 0 := hder.unique hder0
    simp [berryCurvature12_def, hk1]
  let v0 : Fin 2 → ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • ![1, -1]
  let γ0 : ℝ → EuclideanSpace ℝ (Fin 2) := fun κ₁ ↦ L.kEquiv ![κ₁, -1 / 2]
  let γ2 : ℝ → EuclideanSpace ℝ (Fin 2) := fun κ₂ ↦ L.kEquiv ![-1 / 2, κ₂]
  let u2 : ℝ → Fin 2 → ℂ := fun κ₂ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    ![Complex.exp (-Complex.I * Real.pi * (κ₂ + 1 / 2)),
      -Complex.exp (Complex.I * Real.pi * (κ₂ + 1 / 2))]
  have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hγ0_one : ∀ t : ℝ, γ0 t 1 = -Real.pi := fun t ↦ by
    simp only [γ0, L, Lattice2D.kEquiv_apply, erratumSquareLattice_b₁, erratumSquareLattice_b₂,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hγ2_one : ∀ t : ℝ, γ2 t 1 = 2 * Real.pi * t := fun t ↦ by
    simp only [γ2, L, Lattice2D.kEquiv_apply, erratumSquareLattice_b₁, erratumSquareLattice_b₂,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hγ0_ana : AnalyticOnNhd ℝ γ0 Set.univ := fun t _ ↦ by
    have heq : γ0 = fun x : ℝ ↦ x • L.b₁ + (-1 / 2 : ℝ) • L.b₂ := by
      ext x i; simp [γ0, Lattice2D.kEquiv_apply]
    rw [heq]
    exact (analyticAt_id.smul analyticAt_const).add analyticAt_const
  have hγ2_ana : AnalyticOnNhd ℝ γ2 Set.univ := fun t _ ↦ by
    have heq : γ2 = fun x : ℝ ↦ (-1 / 2 : ℝ) • L.b₁ + x • L.b₂ := by
      ext x i; simp [γ2, Lattice2D.kEquiv_apply]
    rw [heq]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hv0_im : ∀ i : Fin 2, (v0 i).im = 0 := fun i ↦ by fin_cases i <;> simp [v0]
  have hv0_norm : star v0 ⬝ᵥ v0 = 1 := by
    simp only [v0, dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, Complex.conj_ofReal, mul_one,
      map_neg, mul_neg]
    have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
      push_cast
      rw [one_div_mul_one_div, ← sq, hsqrt2]
    linear_combination 2 * h2
  have hv0_eig : M.H (γ0 (-1 / 2)) *ᵥ v0 = (M.E (γ0 (-1 / 2)) : ℂ) • v0 := by
    have hH0 : M.H (γ0 (-1 / 2)) = !![(0 : ℂ), -1; -1, 0] := by
      have h01 : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [mul_comm, Complex.exp_pi_mul_I]
      have h10 : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
        rw [Complex.exp_neg, h01]; norm_num
      ext i j
      fin_cases i <;> fin_cases j
      · simp [M, H, hγ0_one]
      · simp [M, H, hγ0_one, h01]
      · simp [M, H, hγ0_one, h10]
      · simp [M, H, hγ0_one]
    rw [hH0]
    ext i; fin_cases i <;> simp [v0, M, Matrix.mulVec, dotProduct]
  have hP0_const : ∀ t : ℝ, M.projector (γ0 t) = M.projector (γ0 (-1 / 2)) := fun t ↦ by
    have hHt : M.H (γ0 t) = M.H (γ0 (-1 / 2)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, H, hγ0_one]
    have hEt : M.E (γ0 t) = M.E (γ0 (-1 / 2)) := rfl
    rw [BlochBandModel.projector_def, BlochBandModel.projector_def, hHt, hEt]
  have hu1_uniq : ∀ w : ℝ → Fin 2 → ℂ, w (-1 / 2) = v0 →
      (∀ t : ℝ, HasDerivAt w (deriv (M.projector ∘ γ0) t *ᵥ w t) t) → w (1 / 2) = v0 := by
    intro w hw0 hw_der
    obtain ⟨v, _, _, _, hv_der, _, _, hv_uniq⟩ :=
      exists_unique_kato_curve M isOpen_univ convex_univ (Set.mem_univ (-1 / 2 : ℝ)) hγ0_ana
        hv0_eig
    have hconst_der : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ v0)
        (deriv (M.projector ∘ γ0) t *ᵥ v0) t := fun t ↦ by
      have hd0 : deriv (M.projector ∘ γ0) t = 0 := by
        rw [show M.projector ∘ γ0 = fun _ ↦ M.projector (γ0 (-1 / 2)) from funext hP0_const]
        exact deriv_const t _
      rw [hd0, Matrix.zero_mulVec]
      exact hasDerivAt_const t v0
    have hwv := hv_uniq w hw0 (fun t _ ↦ hw_der t) (Set.mem_univ (1 / 2 : ℝ))
    have hcv := hv_uniq (fun _ ↦ v0) rfl (fun t _ ↦ hconst_der t) (Set.mem_univ (1 / 2 : ℝ))
    exact hwv.trans hcv.symm
  have hu2_init : u2 (-1 / 2) = v0 := by
    ext i; fin_cases i <;> simp [u2, v0] <;> norm_num
  have hu2_end : u2 (1 / 2) = -v0 := by
    have hhalf : ((1 / 2 : ℝ) : ℂ) + 1 / 2 = 1 := by norm_num
    ext i; fin_cases i <;> simp only [u2, v0, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hhalf]
    · rw [show -Complex.I * Real.pi * 1 = -(Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    · rw [show Complex.I * Real.pi * 1 = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
      norm_num
  have hu2_eig : ∀ t : ℝ, M.H (γ2 t) *ᵥ u2 t = (M.E (γ2 t) : ℂ) • u2 t := fun t ↦ by
    have he1 : Complex.exp (-(Complex.I * (2 * Real.pi * (t : ℂ)))) *
        (-Complex.exp (Complex.I * (Real.pi : ℂ) * ((t : ℂ) + 1 / 2))) =
        Complex.exp (-(Complex.I * (Real.pi : ℂ) * ((t : ℂ) + 1 / 2))) := by
      rw [mul_neg, ← Complex.exp_add]
      have harg : -(Complex.I * (2 * Real.pi * (t : ℂ))) +
            Complex.I * Real.pi * ((t : ℂ) + 1 / 2) =
          -(Complex.I * Real.pi * ((t : ℂ) + 1 / 2)) + Real.pi * Complex.I := by ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have he2 : Complex.exp (Complex.I * (2 * Real.pi * (t : ℂ))) *
        Complex.exp (-(Complex.I * (Real.pi : ℂ) * ((t : ℂ) + 1 / 2))) =
        -Complex.exp (Complex.I * (Real.pi : ℂ) * ((t : ℂ) + 1 / 2)) := by
      rw [← Complex.exp_add]
      have harg : Complex.I * (2 * Real.pi * (t : ℂ)) +
            -(Complex.I * Real.pi * ((t : ℂ) + 1 / 2)) =
          Complex.I * Real.pi * ((t : ℂ) + 1 / 2) - Real.pi * Complex.I := by ring
      rw [harg, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
    ext i; fin_cases i
    · simp only [M, H, u2, hγ2_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      push_cast
      calc _ = (Real.sqrt 2 : ℂ)⁻¹ * (Complex.exp (-(Complex.I * (2 * Real.pi * (t : ℂ)))) *
              (-Complex.exp (Complex.I * (Real.pi : ℂ) * ((t : ℂ) + 1 / 2)))) := by ring
        _ = _ := by rw [he1]; ring
    · simp only [M, H, u2, hγ2_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      push_cast
      calc _ = (Real.sqrt 2 : ℂ)⁻¹ * (Complex.exp (Complex.I * (2 * Real.pi * (t : ℂ))) *
              Complex.exp (-(Complex.I * (Real.pi : ℂ) * ((t : ℂ) + 1 / 2)))) := by ring
        _ = _ := by rw [he2]; ring
  have hu2_der : ∀ t : ℝ, HasDerivAt u2 (deriv (M.projector ∘ γ2) t *ᵥ u2 t) t := fun t ↦ by
    let u2' : ℝ → Fin 2 → ℂ := fun s ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      ![-Complex.I * Real.pi * Complex.exp (-Complex.I * Real.pi * (s + 1 / 2)),
        -Complex.I * Real.pi * Complex.exp (Complex.I * Real.pi * (s + 1 / 2))]
    have hd_u2 : HasDerivAt u2 (u2' t) t := by
      have hd_arg : ∀ c : ℂ, HasDerivAt (fun s : ℝ ↦ c * ((s : ℂ) + 1 / 2)) c t := fun c ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + 1 / 2) 1 t := by
          simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).add_const
            (1 / 2 : ℂ)
        simpa using h1.const_mul c
      have hd0 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * Real.pi * (s + 1 / 2)))
          (-Complex.I * Real.pi * Complex.exp (-Complex.I * Real.pi * (t + 1 / 2))) t := by
        simpa [mul_comm, mul_assoc] using (hd_arg (-Complex.I * Real.pi)).cexp
      have hd1 : HasDerivAt (fun s : ℝ ↦ -Complex.exp (Complex.I * Real.pi * (s + 1 / 2)))
          (-Complex.I * Real.pi * Complex.exp (Complex.I * Real.pi * (t + 1 / 2))) t := by
        have h := (hd_arg (Complex.I * Real.pi)).cexp.neg
        change HasDerivAt (fun s : ℝ ↦ -Complex.exp (Complex.I * Real.pi * ((s : ℂ) + 1 / 2)))
          (-(Complex.exp (Complex.I * Real.pi * ((t : ℂ) + 1 / 2)) * (Complex.I * Real.pi))) t at h
        exact h.congr_deriv (by ring)
      have hvec : HasDerivAt (fun s : ℝ ↦
          ![Complex.exp (-Complex.I * Real.pi * (s + 1 / 2)),
            -Complex.exp (Complex.I * Real.pi * (s + 1 / 2))])
          ![-Complex.I * Real.pi * Complex.exp (-Complex.I * Real.pi * (t + 1 / 2)),
            -Complex.I * Real.pi * Complex.exp (Complex.I * Real.pi * (t + 1 / 2))] t :=
        hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨hd0, hd1⟩)
      exact (hvec.const_smul ((1 / Real.sqrt 2 : ℝ) : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by ext i; fin_cases i <;> rfl)
    have hP_der : HasDerivAt (M.projector ∘ γ2) (deriv (M.projector ∘ γ2) t) t :=
      ((M.projector_analyticOnNhd (γ2 t) trivial).comp
        (hγ2_ana t trivial)).differentiableAt.hasDerivAt
    have hu2_ne : u2 t ≠ 0 := fun h0 ↦ by
      have h := congrFun h0 0
      simp only [u2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Pi.zero_apply,
        mul_eq_zero, Complex.ofReal_eq_zero, one_div, inv_eq_zero, Real.sqrt_eq_zero',
        Complex.exp_ne_zero, or_false] at h
      linarith
    have horth : star (u2 t) ⬝ᵥ u2' t = 0 := by
      simp only [u2, u2', dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', map_neg, RCLike.star_def,
        Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_add, map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal]
      have he0 : Complex.exp (-(Complex.I * (Real.pi : ℂ)) * (-1 / 2) -
            -(Complex.I * (Real.pi : ℂ)) * (t : ℂ)) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (-1 / 2) -
            Complex.I * (Real.pi : ℂ) * (t : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have hz : -(Complex.I * (Real.pi : ℂ)) * (-1 / 2) -
              -(Complex.I * (Real.pi : ℂ)) * (t : ℂ) +
            (Complex.I * (Real.pi : ℂ) * (-1 / 2) -
              Complex.I * (Real.pi : ℂ) * (t : ℂ)) = 0 := by ring
        rw [hz, Complex.exp_zero]
      have he1 : Complex.exp (Complex.I * (Real.pi : ℂ) * (1 / 2) +
            Complex.I * (Real.pi : ℂ) * (t : ℂ)) *
          Complex.exp (-(Complex.I * (Real.pi : ℂ)) * (1 / 2) +
            -(Complex.I * (Real.pi : ℂ)) * (t : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have hz : Complex.I * (Real.pi : ℂ) * (1 / 2) + Complex.I * (Real.pi : ℂ) * (t : ℂ) +
            (-(Complex.I * (Real.pi : ℂ)) * (1 / 2) +
              -(Complex.I * (Real.pi : ℂ)) * (t : ℂ)) = 0 := by ring
        rw [hz, Complex.exp_zero]
      calc _ = -(((Real.sqrt 2 : ℂ)⁻¹ ^ 2 * Complex.I * (Real.pi : ℂ)) *
              (Complex.exp (-(Complex.I * (Real.pi : ℂ)) * (-1 / 2) -
                  -(Complex.I * (Real.pi : ℂ)) * (t : ℂ)) *
                Complex.exp (Complex.I * (Real.pi : ℂ) * (-1 / 2) -
                  Complex.I * (Real.pi : ℂ) * (t : ℂ)))) +
            ((Real.sqrt 2 : ℂ)⁻¹ ^ 2 * Complex.I * (Real.pi : ℂ)) *
              (Complex.exp (Complex.I * (Real.pi : ℂ) * (1 / 2) +
                  Complex.I * (Real.pi : ℂ) * (t : ℂ)) *
                Complex.exp (-(Complex.I * (Real.pi : ℂ)) * (1 / 2) +
                  -(Complex.I * (Real.pi : ℂ)) * (t : ℂ))) := by ring
        _ = 0 := by rw [he0, he1]; ring
    have heq := Matrix.deriv_eq_deriv_eigenprojector_mulVec_of_horizontal hP_der hd_u2
      (Eventually.of_forall fun s ↦ ⟨M.H_hermitian (γ2 s), M.E_simple (γ2 s),
        M.projector_def (γ2 s), hu2_eig s⟩)
      hu2_ne horth
    rwa [← heq]
  have hu2_uniq : ∀ w : ℝ → Fin 2 → ℂ, w (-1 / 2) = v0 →
      (∀ t : ℝ, HasDerivAt w (deriv (M.projector ∘ γ2) t *ᵥ w t) t) →
      star (w (-1 / 2)) ⬝ᵥ w (1 / 2) = -1 := by
    intro w hw0 hw_der
    obtain ⟨v, _, _, _, hv_der, _, _, hv_uniq⟩ :=
      exists_unique_kato_curve M isOpen_univ convex_univ (Set.mem_univ (-1 / 2 : ℝ)) hγ2_ana
        (by simpa [hu2_init] using hu2_eig (-1 / 2))
    have hw1 := hv_uniq w hw0 (fun t _ ↦ hw_der t) (Set.mem_univ (1 / 2 : ℝ))
    have hu1 := hv_uniq u2 hu2_init (fun t _ ↦ hu2_der t) (Set.mem_univ (1 / 2 : ℝ))
    have hw_half : w (1 / 2) = u2 (1 / 2) := hw1.trans hu1.symm
    rw [hw0, hw_half, hu2_end, dotProduct_neg, hv0_norm]
  have hz_neg : star (u2 (-1 / 2)) ⬝ᵥ u2 (1 / 2) = -1 := by
    rw [hu2_init, hu2_end, dotProduct_neg, hv0_norm]
  have hlog_im : (Complex.log (star (u2 (-1 / 2)) ⬝ᵥ u2 (1 / 2))).im = Real.pi := by
    rw [hz_neg, Complex.log_neg_one]
    simp
  have hphi_re : (-Complex.I * Complex.log (star (u2 (-1 / 2)) ⬝ᵥ u2 (1 / 2))).re = Real.pi := by
    rw [hz_neg, Complex.log_neg_one]
    simp
  have hphi_ne : ∀ φ : ℝ, Complex.exp (Complex.I * (φ : ℂ)) =
      star (u2 (-1 / 2)) ⬝ᵥ u2 (1 / 2) → φ ≠ 0 := fun φ hφ h0 ↦ by
    rw [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hz_neg] at hφ
    norm_num at hφ
  have hint0 : (∫ s in (-1 / 2 : ℝ)..(-1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
      berryCurvature12 M (L.kEquiv ![s, κ₂])) = 0 := by
    simp [hcurv0]
  exact ⟨M, rfl, fun _ ↦ rfl, hTRS, hcurv0,
    hv0_im, hv0_norm, hv0_eig, hu1_uniq, hu2_init, hu2_eig, hu2_der, hu2_uniq, hz_neg,
    hphi_re, hlog_im, hphi_ne, hint0⟩

/-! ### 4. Missing Factor `i` in Discrete Berry Connection (`eq:na12`, `main.tex:2215`) -/

/-- Counterexample to `eq:na12` (`main.tex:2215`): on `N = 4` with the unit periodic Bloch mode
`uGrid (j₁, j₂) = ![exp(2π i j₁ / 4)]`, the printed sum without leading `Complex.I` evaluates to
`2π i` (real part `0`), whereas `discreteBerryConn1 4 uGrid (0, 0) = -2π` (real part `-2π ≠ 0`).
-/
theorem erratum_discrete_berry_conn_missing_I :
    let uGrid : ℤ × ℤ → Fin 1 → ℂ := fun j _ ↦
      Complex.exp (Complex.I * 2 * Real.pi * (j.1 : ℂ) / 4)
    let printedA1 : ℂ :=
      ∑ i : Fin 1, star (uGrid (0, 0) i) * spectralPartial1 4 (fun p ↦ uGrid p i) (0, 0)
    (∀ j : ℤ × ℤ, star (uGrid j) ⬝ᵥ uGrid j = 1) ∧
      printedA1 = 2 * Real.pi * Complex.I ∧
      printedA1.re = 0 ∧
      discreteBerryConn1 4 uGrid (0, 0) = -(2 * Real.pi : ℂ) ∧
      (discreteBerryConn1 4 uGrid (0, 0)).re = -(2 * Real.pi) ∧
      printedA1 ≠ discreteBerryConn1 4 uGrid (0, 0) := by
  intro uGrid printedA1
  have hnorm : ∀ j : ℤ × ℤ, star (uGrid j) ⬝ᵥ uGrid j = 1 := fun j ↦ by
    simp only [uGrid, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Pi.star_apply]
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hsum : starRingEnd ℂ (Complex.I * 2 * Real.pi * (j.1 : ℂ) / 4) +
        Complex.I * 2 * Real.pi * (j.1 : ℂ) / 4 = 0 := by
      simp only [map_div₀, map_mul, Complex.conj_I, map_ofNat, Complex.conj_ofReal,
        map_intCast]
      ring
    rw [hsum, Complex.exp_zero]
  let delta : ℤ × ℤ → ℂ := fun m ↦ if m = (1, 0) then 1 else 0
  have h1_mem : (1 : ℤ) ∈ gridIndex 4 := by rw [gridIndex_def]; decide
  have h0_mem : (0 : ℤ) ∈ gridIndex 4 := by rw [gridIndex_def]; decide
  have hid : (fun j : ℤ × ℤ ↦ uGrid j 0) = idft2D 4 delta := by
    ext j
    rw [idft2D_def]
    have hcol : ∑ m₁ ∈ gridIndex 4, ∑ m₂ ∈ gridIndex 4,
        Complex.exp (2 * Real.pi * Complex.I * ((m₁ : ℂ) * j.1 + (m₂ : ℂ) * j.2) / (4 : ℂ)) *
          delta (m₁, m₂) =
        Complex.exp (2 * Real.pi * Complex.I * ((1 : ℂ) * j.1 + (0 : ℂ) * j.2) / (4 : ℂ)) := by
      rw [Finset.sum_eq_single (1 : ℤ)
        (fun m₁ _ hm₁ ↦ Finset.sum_eq_zero fun m₂ _ ↦ by
          simp [delta, Prod.ext_iff, hm₁])
        (fun hm₁ ↦ absurd h1_mem hm₁)]
      rw [Finset.sum_eq_single (0 : ℤ)
        (fun m₂ _ hm₂ ↦ by simp [delta, Prod.ext_iff, hm₂])
        (fun hm₂ ↦ absurd h0_mem hm₂)]
      simp [delta]
    norm_cast at hcol ⊢
    rw [hcol]
    dsimp only [uGrid]
    congr 1; push_cast; ring
  have hdft_eq : ∀ m₁ ∈ gridIndex 4, ∀ m₂ ∈ gridIndex 4,
      dft2D 4 (fun p ↦ uGrid p 0) (m₁, m₂) = delta (m₁, m₂) := fun m₁ hm₁ m₂ hm₂ ↦ by
    rw [hid]
    exact dft2D_idft2D (by norm_num) (by decide) delta hm₁ hm₂
  have hspec : spectralPartial1 4 (fun p ↦ uGrid p 0) (0, 0) = 2 * Real.pi * Complex.I := by
    rw [spectralPartial1_def, idft2D_def]
    rw [Finset.sum_eq_single (1 : ℤ)
      (fun m₁ hm₁ hm₁_ne ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦ by
        rw [spectralDiff1_def, hdft_eq m₁ hm₁ m₂ hm₂]
        simp [delta, Prod.ext_iff, hm₁_ne])
      (fun hm₁ ↦ absurd h1_mem hm₁)]
    rw [Finset.sum_eq_single (0 : ℤ)
      (fun m₂ hm₂ hm₂_ne ↦ by
        rw [spectralDiff1_def, hdft_eq 1 h1_mem m₂ hm₂]
        simp [delta, Prod.ext_iff, hm₂_ne])
      (fun hm₂ ↦ absurd h0_mem hm₂)]
    rw [spectralDiff1_def, hdft_eq 1 h1_mem 0 h0_mem]
    simp [delta]
  have hprinted : printedA1 = 2 * Real.pi * Complex.I := by
    simp [printedA1, uGrid, hspec]
  have hconn : discreteBerryConn1 4 uGrid (0, 0) = -(2 * Real.pi : ℂ) := by
    rw [discreteBerryConn1_def]
    change Complex.I * printedA1 = _
    rw [hprinted]
    linear_combination (2 * (Real.pi : ℂ)) * Complex.I_sq
  have hne : printedA1 ≠ discreteBerryConn1 4 uGrid (0, 0) := by
    intro h
    have hre := congrArg Complex.re h
    rw [hprinted, hconn] at hre
    simp at hre
  refine ⟨hnorm, hprinted, by simp [hprinted], hconn, by simp [hconn], hne⟩

/-! ### 5. Missing Minus Sign in Algorithm 1A Step 4 (`main.tex:2409`) -/

/-- Counterexample to Step 4 of Algorithm 1A (`main.tex:2409`): on the rotating Pauli family
`M(s) = cos(2s) σ_z + sin(2s) σ_x` with simple eigenvalue `1` and Kato parallel-transported
eigenvector `v(s) = (cos s, sin s)`, at `s = 0` an explicit SVD `M(0) - I = U Σ Vᴴ` yields the
exact derivative `algo1Adu = -V Σ⁺ Uᴴ (M'(0) v(0)) = (0, 1) = v'(0)`, whereas Step 4 as printed
omits the leading minus sign and returns `(0, -1) = -algo1Adu ≠ v'(0)`. -/
theorem erratum_algo1A_step4_sign :
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
      !![(Real.cos (2 * s) : ℂ), (Real.sin (2 * s) : ℂ);
         (Real.sin (2 * s) : ℂ), -(Real.cos (2 * s) : ℂ)]
    let v : ℝ → (Fin 2 → ℂ) := fun s ↦ ![(Real.cos s : ℂ), (Real.sin s : ℂ)]
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; -1, 0]
    let V : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
    let σ : Fin 2 → ℝ := ![2, 0]
    let dH := deriv M 0
    let printedStep4 : Fin 2 → ℂ :=
      (V * Matrix.diagonal (fun i ↦ if σ i = 0 then (0 : ℂ) else (σ i : ℂ)⁻¹) * Uᴴ) *ᵥ
        (dH *ᵥ v 0)
    (M 0).IsHermitian ∧ (M 0).IsGeomSimpleEigenvalue 1 ∧
      dH ≠ 0 ∧ HasDerivAt v (deriv (fun s ↦ (M s).eigenprojector 1) 0 *ᵥ v 0) 0 ∧
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      M 0 - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ ∧
      printedStep4 = -algo1Adu (M 0) dH (v 0) 1 ∧
      printedStep4 ≠ deriv v 0 ∧
      algo1Adu (M 0) dH (v 0) 1 = deriv v 0 := by
  intro M v U V σ dH printedStep4
  obtain ⟨hM_ana, hM_props, _, hv_props, _⟩ :=
    Matrix.exists_pauli_rotation_kato_parallel_transport_witness
  have hM0_herm : (M 0).IsHermitian := (hM_props 0).1
  have hM0_simp : (M 0).IsGeomSimpleEigenvalue 1 := (hM_props 0).2.1
  have hv0_norm : star (v 0) ⬝ᵥ v 0 = 1 := (hv_props 0).1
  have hv0_eig : M 0 *ᵥ v 0 = (1 : ℂ) • v 0 := (hv_props 0).2.1
  have hv0_P : HasDerivAt v (deriv (fun s ↦ (M s).eigenprojector 1) 0 *ᵥ v 0) 0 := by
    convert (hv_props 0).2.2.2.2.1
  have hM_der0 : HasDerivAt M !![(0 : ℂ), 2; 2, 0] 0 := by
    have hdc : HasDerivAt (fun s : ℝ ↦ (Real.cos (2 * s) : ℂ)) 0 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) 0 0 :=
        ((Real.hasDerivAt_cos (2 * (0 : ℝ))).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_mul 2)).congr_deriv (by simp)
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).congr_deriv (by simp)
    have hds : HasDerivAt (fun s : ℝ ↦ (Real.sin (2 * s) : ℂ)) 2 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) 2 0 :=
        ((Real.hasDerivAt_sin (2 * (0 : ℝ))).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_mul 2)).congr_deriv (by simp)
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).congr_deriv (by simp)
    have h00 : HasDerivAt (fun s : ℝ ↦ M s 0 0) 0 0 := by
      simpa [M] using hdc
    have h01 : HasDerivAt (fun s : ℝ ↦ M s 0 1) 2 0 := by
      simpa [M] using hds
    have h10 : HasDerivAt (fun s : ℝ ↦ M s 1 0) 2 0 := by
      simpa [M] using hds
    have h11 : HasDerivAt (fun s : ℝ ↦ M s 1 1) 0 0 := by
      have hn : HasDerivAt (fun s : ℝ ↦ -(Real.cos (2 * s) : ℂ)) 0 0 := by
        simpa using hdc.fun_neg
      simpa [M] using hn
    have heq : M = fun s ↦
        (M s 0 0) • !![(1 : ℂ), 0; 0, 0] + (M s 0 1) • !![(0 : ℂ), 1; 0, 0] +
          (M s 1 0) • !![(0 : ℂ), 0; 1, 0] + (M s 1 1) • !![(0 : ℂ), 0; 0, 1] := by
      ext s i j; fin_cases i <;> fin_cases j <;> simp [M]
    have hsum :=
      (((h00.smul_const !![(1 : ℂ), 0; 0, 0]).add (h01.smul_const !![(0 : ℂ), 1; 0, 0])).add
        (h10.smul_const !![(0 : ℂ), 0; 1, 0])).add (h11.smul_const !![(0 : ℂ), 0; 0, 1])
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · exact congrFun heq s
    · ext i j; fin_cases i <;> fin_cases j <;> simp
  have hdH_eq : dH = !![(0 : ℂ), 2; 2, 0] := hM_der0.deriv
  have hdH_ne : dH ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 1) (hdH_eq.symm.trans h0)
    norm_num at h
  have hU_unit : U * Uᴴ = 1 ∧ Uᴴ * U = 1 :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply]⟩
  have hV_unit : V * Vᴴ = 1 ∧ Vᴴ * V = 1 :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply]⟩
  have hSVD : M 0 - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, U, V, σ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    norm_num
  have hA_herm : (M 0 - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hM0_herm.eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]
    simp
  have hsvd_id := algo1Adu_eq_truncated_svd (dH := dH) hA_herm hU_unit hV_unit hSVD (v 0)
  have hprinted_neg : printedStep4 = -algo1Adu (M 0) dH (v 0) 1 := by
    dsimp only [printedStep4]
    rw [← hsvd_id, Matrix.neg_mulVec, neg_neg]
  have hd_v : HasDerivAt v ![(0 : ℂ), 1] 0 := by
    have hdc : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) 0 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_cos 0)).congr_deriv
        (by simp)
    have hds : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ)) 1 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_sin 0)).congr_deriv
        (by simp)
    refine hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simpa [v] using hdc
    · simpa [v] using hds
  have halgo_deriv : algo1Adu (M 0) dH (v 0) 1 = deriv v 0 := by
    have hM_der0' : HasDerivAt M dH 0 := hdH_eq ▸ hM_der0
    have hrhs := (algo1ARhs_eq_katoParallelTransport isOpen_univ hM_ana
      (fun t _ ↦ (hM_props t).1) continuousOn_const (fun t _ ↦ (hM_props t).2.1)
      (Set.mem_univ (0 : ℝ)) hM_der0' hv0_eig hv0_norm hv0_P).2
    have huniq := hrhs.unique hd_v
    rw [algo1ARhs_def] at huniq
    exact huniq.trans hd_v.deriv.symm
  have hne : printedStep4 ≠ deriv v 0 := by
    rw [hprinted_neg, halgo_deriv, hd_v.deriv]
    intro h0
    have h1 := congrFun h0 1
    norm_num at h1
  exact ⟨hM0_herm, hM0_simp, hdH_ne, hv0_P, hU_unit.1, hU_unit.2, hV_unit.1, hV_unit.2,
    hSVD, hprinted_neg, hne, halgo_deriv⟩

/-! ### 6. Phase Sign and Harmonic Scaling in Appendix Section 10.1 (`main.tex:3042, 3066`) -/

/-- Counterexamples to both Appendix Method 2 errors (`main.tex:3042, 3066, 3095`):
1. The printed boundary condition `ũ(-1/2) = e^{i h₁} ũ(1/2)` (`eq:h1diff`, `eq:h2diff`) has the
   opposite phase sign for `eq:h1stage3` (`-i log(ũ*(-1/2) ũ(1/2)) = -h₁ ≠ h₁`) and breaks
   periodicity of `e^{-i h₁ κ₁} ũ(κ₁)` in `eq:gth1`, whereas `ũ(1/2) = e^{i h₁} ũ(-1/2)` makes
   both hold.
2. Writing `(h_x, h_y) = h₁ b₁ + h₂ b₂` (`main.tex:3042`) instead of `(h₁/(2π)) a₁ + (h₂/(2π)) a₂`
   scales the Berry connection shift by `⟪b₁, b₁⟫ = (2π)^2 ≠ 1` on the unit square lattice,
   violating `Ã₁ = A₁ + h₁` (`eq:tbck`). -/
theorem erratum_method2_phase_sign_and_harmonic_scale :
    let h₁ : ℝ := 1
    let uPrinted : ℝ → Fin 1 → ℂ := fun κ ↦
      Complex.exp (Complex.I * ((-κ - 1 / 2 : ℝ) : ℂ)) • ![1]
    let uTrue : ℝ → Fin 1 → ℂ := fun κ ↦
      Complex.exp (Complex.I * ((κ + 1 / 2 : ℝ) : ℂ)) • ![1]
    let L := erratumSquareLattice
    let u₀ : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℂ := fun _ _ ↦ 1
    let φPrinted : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ ⟪h₁ • L.b₁, k⟫
    let φTrue : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ ⟪(h₁ / (2 * Real.pi)) • L.a₁, k⟫
    uPrinted (-1 / 2) = Complex.exp (Complex.I * (h₁ : ℂ)) • uPrinted (1 / 2) ∧
      Complex.exp (-Complex.I * (h₁ : ℂ) * (1 / 2 : ℝ)) • uPrinted (1 / 2) ≠
        Complex.exp (-Complex.I * (h₁ : ℂ) * (-1 / 2 : ℝ)) • uPrinted (-1 / 2) ∧
      (-Complex.I * Complex.log (star (uPrinted (-1 / 2)) ⬝ᵥ uPrinted (1 / 2))).re ≠ h₁ ∧
      uTrue (1 / 2) = Complex.exp (Complex.I * (h₁ : ℂ)) • uTrue (-1 / 2) ∧
      Complex.exp (-Complex.I * (h₁ : ℂ) * (1 / 2 : ℝ)) • uTrue (1 / 2) =
        Complex.exp (-Complex.I * (h₁ : ℂ) * (-1 / 2 : ℝ)) • uTrue (-1 / 2) ∧
      (-Complex.I * Complex.log (star (uTrue (-1 / 2)) ⬝ᵥ uTrue (1 / 2))).re = h₁ ∧
      ⟪L.b₁, h₁ • L.b₁⟫ = (2 * Real.pi) ^ 2 ∧
      ⟪L.b₁, h₁ • L.b₁⟫ ≠ h₁ ∧
      berryConnection1 L (gaugeTransform φPrinted u₀) 0 ≠ berryConnection1 L u₀ 0 + h₁ ∧
      ⟪L.b₁, (h₁ / (2 * Real.pi)) • L.a₁⟫ = h₁ ∧
      berryConnection1 L (gaugeTransform φTrue u₀) 0 = berryConnection1 L u₀ 0 + h₁ := by
  intro h₁ uPrinted uTrue L u₀ φPrinted φTrue
  have hpr_diff : uPrinted (-1 / 2) = Complex.exp (Complex.I * (h₁ : ℂ)) • uPrinted (1 / 2) := by
    ext i
    simp only [uPrinted, h₁, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hpr_per : Complex.exp (-Complex.I * (h₁ : ℂ) * (1 / 2 : ℝ)) • uPrinted (1 / 2) ≠
      Complex.exp (-Complex.I * (h₁ : ℂ) * (-1 / 2 : ℝ)) • uPrinted (-1 / 2) := by
    intro heq
    have h0 := congrFun heq 0
    simp only [uPrinted, h₁, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
    rw [← Complex.exp_add, ← Complex.exp_add] at h0
    have hl : (-Complex.I * ((1 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) +
          Complex.I * (((-(1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ))) =
        (-Complex.I * ((1 : ℝ) : ℂ) * (((-1 / 2 : ℝ) : ℂ)) +
          Complex.I * (((-(-1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ))) + (-2 * Complex.I) := by
      push_cast; ring
    have h0' : Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) +
          Complex.I * (((-(1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ))) =
        Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (((-1 / 2 : ℝ) : ℂ)) +
          Complex.I * (((-(-1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ))) := by
      convert h0 using 2
    rw [hl, Complex.exp_add] at h0'
    have hexp_eq : Complex.exp (-2 * Complex.I) = 1 := by
      have hne : Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (((-1 / 2 : ℝ) : ℂ)) +
          Complex.I * (((-(-1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ))) ≠ 0 := Complex.exp_ne_zero _
      exact mul_right_cancel₀ hne (by simpa [one_mul] using h0')
    have h2 : (-2 : ℂ) * Complex.I = (((-2 : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h2, Complex.exp_eq_one_iff] at hexp_eq
    rcases hexp_eq with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_one, mul_zero, add_zero, zero_add, sub_zero] at him
    have hk_ne : k ≠ 0 := fun hk0 ↦ by simp [hk0] at him
    rcases Int.lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have hpi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      nlinarith
    · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith [Real.pi_pos]
  have hpr_log : (-Complex.I * Complex.log (star (uPrinted (-1 / 2)) ⬝ᵥ uPrinted (1 / 2))).re ≠
      h₁ := by
    have hdot : star (uPrinted (-1 / 2)) ⬝ᵥ uPrinted (1 / 2) = Complex.exp (-Complex.I) := by
      simp only [uPrinted, dotProduct, Fin.sum_univ_one, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, mul_one, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    rw [hdot, show (-Complex.I : ℂ) = (-1 : ℝ) * Complex.I by push_cast; ring,
      Complex.log_exp (by simp; linarith [Real.two_le_pi]) (by simp; linarith [Real.pi_pos])]
    simp [h₁]
    norm_num
  have htr_diff : uTrue (1 / 2) = Complex.exp (Complex.I * (h₁ : ℂ)) • uTrue (-1 / 2) := by
    ext i
    simp only [uTrue, h₁, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have htr_per : Complex.exp (-Complex.I * (h₁ : ℂ) * (1 / 2 : ℝ)) • uTrue (1 / 2) =
      Complex.exp (-Complex.I * (h₁ : ℂ) * (-1 / 2 : ℝ)) • uTrue (-1 / 2) := by
    ext i
    simp only [uTrue, h₁, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  have htr_log : (-Complex.I * Complex.log (star (uTrue (-1 / 2)) ⬝ᵥ uTrue (1 / 2))).re = h₁ := by
    have hdot : star (uTrue (-1 / 2)) ⬝ᵥ uTrue (1 / 2) = Complex.exp (Complex.I) := by
      simp only [uTrue, dotProduct, Fin.sum_univ_one, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, mul_one, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    rw [hdot, show (Complex.I : ℂ) = (1 : ℝ) * Complex.I by push_cast; ring,
      Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.two_le_pi])]
    simp [h₁]
  have hb₁_sq : ⟪L.b₁, h₁ • L.b₁⟫ = (2 * Real.pi) ^ 2 := by
    dsimp only [h₁, L]
    rw [one_smul, real_inner_self_eq_norm_sq, erratumSquareLattice_b₁]
    simp [EuclideanSpace.norm_sq_eq]
  have hb₁_ne : ⟪L.b₁, h₁ • L.b₁⟫ ≠ h₁ := by
    rw [hb₁_sq]
    have h4 : (4 : ℝ) < (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
    dsimp only [h₁]
    linarith
  have ha₁_eq : ⟪L.b₁, (h₁ / (2 * Real.pi)) • L.a₁⟫ = h₁ := by
    rw [inner_smul_right, L.inner_b₁_a₁]
    field_simp [Real.pi_ne_zero]
  have hconn_u0 : berryConnection1 L u₀ 0 = 0 := by
    simp [berryConnection1_def, kappaDeriv1_def, u₀]
  have hconn_linear : ∀ w : EuclideanSpace ℝ (Fin 2),
      berryConnection1 L (gaugeTransform (fun k ↦ ⟪w, k⟫) u₀) 0 = ⟪L.b₁, w⟫ := fun w ↦ by
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ ⟪w, k⟫
    have hφ_diff : DifferentiableAt ℝ φ 0 := (innerSL ℝ w).differentiableAt
    have harg : HasDerivAt (fun t : ℝ ↦ -Complex.I * (φ (t • L.b₁) : ℂ))
        (-Complex.I * (⟪w, L.b₁⟫ : ℂ)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ φ (t • L.b₁)) ⟪w, L.b₁⟫ 0 := by
        simpa [φ] using ((hasDerivAt_id (0 : ℝ)).const_mul ⟪w, L.b₁⟫).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by simp [inner_smul_right, mul_comm])
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hlin).const_mul (-Complex.I)
    have hgt_der : HasDerivAt (fun t : ℝ ↦ gaugeTransform φ u₀ (t • L.b₁))
        ((-Complex.I * (⟪w, L.b₁⟫ : ℂ)) • (![1] : Fin 1 → ℂ)) 0 := by
      have hc := hasDerivAt_cexp_smul_const harg (![1] : Fin 1 → ℂ)
      have h0 : φ ((0 : ℝ) • L.b₁) = 0 := by simp [φ]
      rw [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hc
      refine hc.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      ext i; simp [gaugeTransform_def, u₀]
    have hgt_fd : HasDerivAt (fun t : ℝ ↦ gaugeTransform φ u₀ (t • L.b₁))
        (kappaDeriv1 L (gaugeTransform φ u₀) 0) 0 := by
      have hdiff : DifferentiableAt ℝ (gaugeTransform φ u₀) 0 := by
        have hcomp : gaugeTransform φ u₀ = fun k ↦
            (Complex.exp (-Complex.I * (φ k : ℂ))) • (fun _ : Fin 1 ↦ (1 : ℂ)) :=
          funext fun k ↦ gaugeTransform_def φ u₀ k
        rw [hcomp]
        exact (((Complex.ofRealCLM.differentiableAt.comp 0 hφ_diff).const_mul
          (-Complex.I)).cexp).smul (differentiableAt_const _)
      rw [kappaDeriv1_def]
      simpa using hasDerivAt_line (k := 0) (v := L.b₁) hdiff
    have hk_eq := hgt_fd.unique hgt_der
    rw [berryConnection1_def, hk_eq]
    have hg0 : star (gaugeTransform φ u₀ 0) = u₀ 0 := by
      ext i; simp [gaugeTransform_def, φ, u₀]
    rw [hg0]
    simp [u₀, dotProduct, real_inner_comm, ← mul_assoc]
  have hbc_pr : berryConnection1 L (gaugeTransform φPrinted u₀) 0 = (2 * Real.pi) ^ 2 := by
    simpa [φPrinted] using (hconn_linear (h₁ • L.b₁)).trans hb₁_sq
  have hbc_tr : berryConnection1 L (gaugeTransform φTrue u₀) 0 = h₁ := by
    simpa [φTrue] using (hconn_linear ((h₁ / (2 * Real.pi)) • L.a₁)).trans ha₁_eq
  refine ⟨hpr_diff, hpr_per, hpr_log, htr_diff, htr_per, htr_log, hb₁_sq, hb₁_ne, ?_,
    ha₁_eq, ?_⟩
  · rw [hbc_pr, hconn_u0, zero_add]; exact hb₁_sq ▸ hb₁_ne
  · rw [hbc_tr, hconn_u0, zero_add]

/-! ### 7. Erroneous Leading Minus Sign in Helmholtz Stream Potential `F` (`eq:F`,
  `main.tex:691`) -/

/-- Counterexample to the leading minus sign in the printed formula `eq:F` (`main.tex:691`) for
the divergence-free Helmholtz stream potential `F`: on `erratumSquareLattice` and the concrete
real-analytic reciprocal-periodic field `f k = (0, sin(k_x))`, the repaired potential
`Φ = helmholtzDivFreePotential L f` (without the leading minus sign) satisfies both `eq:hhd`
(`f = -grad2D ψ + perpGrad2D Φ + h`) and `eq:poif` (`laplacian2D Φ = -curl2D f`), whereas the
printed formula `F_printed = -Φ` violates both equations. -/
theorem erratum_helmholtz_F_sign :
    let L := erratumSquareLattice
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 ![0, Real.sin (k 0)]
    let ψ := helmholtzCurlFreePotential L f
    let Φ := helmholtzDivFreePotential L f
    let h := helmholtzHarmonicPart L f
    let F_printed := fun k ↦ -Φ k
    AnalyticOnNhd ℝ f Set.univ ∧
      L.IsReciprocalPeriodic f ∧
      (∀ k, f k = -grad2D ψ k + perpGrad2D Φ k + h) ∧
      (∀ k, laplacian2D Φ k = -curl2D f k) ∧
      (∃ k, f k ≠ -grad2D ψ k + perpGrad2D F_printed k + h) ∧
      (∃ k, laplacian2D F_printed k ≠ -curl2D f k) := by
  intro L f ψ Φ h F_printed
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf_smul : f = fun k ↦
      Real.sin (p₀ k) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
    ext k i; fin_cases i <;> simp [f, p₀]
  have hf_an : AnalyticOnNhd ℝ f Set.univ := fun k _ ↦ by
    rw [hf_smul]
    exact (Real.analyticAt_sin.comp (p₀.analyticAt k)).smul analyticAt_const
  have hf_per : L.IsReciprocalPeriodic f := fun k m ↦ by
    ext i; fin_cases i
    · simp [f]
    · simp [f, L, erratumSquareLattice_recVec_zero m, Real.sin_add_int_mul_two_pi]
  have hdec := helmholtz_hodge_decomposition L hf_an hf_per
  have hhhd_ok : ∀ k, f k = -grad2D ψ k + perpGrad2D Φ k + h := hdec.2.2.2.1
  have hpoif_ok : ∀ k, laplacian2D Φ k = -curl2D f k := hdec.2.2.2.2.1.2
  have hcurl0 : curl2D f 0 = 1 := by
    have hd1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x 1)
        ((Real.cos (p₀ 0)) • p₀) 0 := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x 1) = fun x ↦ Real.sin (p₀ x) := rfl
      rw [heq]
      exact (Real.hasDerivAt_sin (p₀ 0)).comp_hasFDerivAt 0 p₀.hasFDerivAt
    have hd0 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x 0) 0 = 0 := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x 0) = fun _ ↦ (0 : ℝ) := rfl
      rw [heq]
      simp
    rw [curl2D_def, kDerivX_def, kDerivY_def, hd1.fderiv, hd0]
    simp [p₀]
  have hlap_neg : laplacian2D F_printed 0 = -laplacian2D Φ 0 := by
    have hdx : kDerivX F_printed = -kDerivX Φ := by
      ext x
      change kDerivX (-Φ) x = -kDerivX Φ x
      simp [kDerivX_def, fderiv_neg]
    have hdy : kDerivY F_printed = -kDerivY Φ := by
      ext x
      change kDerivY (-Φ) x = -kDerivY Φ x
      simp [kDerivY_def, fderiv_neg]
    rw [laplacian2D_def, hdx, hdy]
    simp only [laplacian2D_def, kDerivX_def, kDerivY_def, fderiv_neg, neg_apply]
    ring
  have hhhd_bad : ∃ k, f k ≠ -grad2D ψ k + perpGrad2D F_printed k + h := by
    by_contra h_all
    push Not at h_all
    have hψ_c2 : ContDiff ℝ 2 ψ := hdec.1.1.contDiff (n := 2)
    have hΦ_c2 : ContDiff ℝ 2 Φ := hdec.1.2.contDiff (n := 2)
    have hF_c2 : ContDiff ℝ 2 F_printed := hΦ_c2.neg
    have hF_per : L.IsReciprocalPeriodic F_printed := hdec.2.1.2.neg
    obtain ⟨_, _, _, _, c₂, hc₂⟩ :=
      hdec.2.2.2.2.2.2.2 ψ F_printed h hψ_c2 hdec.2.1.1 hF_c2 hF_per h_all
    have hΦ_const : Φ = fun _ ↦ -(c₂ / 2) := funext fun k ↦ by
      have hk := hc₂ k
      dsimp only [F_printed] at hk
      linarith
    have hkdx : kDerivX (fun _ : EuclideanSpace ℝ (Fin 2) ↦ -(c₂ / 2)) = fun _ ↦ 0 := by
      ext x; simp [kDerivX_def]
    have hkdy : kDerivY (fun _ : EuclideanSpace ℝ (Fin 2) ↦ -(c₂ / 2)) = fun _ ↦ 0 := by
      ext x; simp [kDerivY_def]
    have hlap0 : laplacian2D Φ 0 = 0 := by
      rw [hΦ_const, laplacian2D_def, hkdx, hkdy]
      simp [kDerivX_def, kDerivY_def]
    have hlap1 : laplacian2D Φ 0 = -1 := by rw [hpoif_ok 0, hcurl0]
    linarith
  have hpoif_bad : ∃ k, laplacian2D F_printed k ≠ -curl2D f k := ⟨0, by
    rw [hlap_neg, hpoif_ok 0, hcurl0]
    norm_num⟩
  exact ⟨hf_an, hf_per, hhhd_ok, hpoif_ok, hhhd_bad, hpoif_bad⟩

end Papers.arxiv_2502_08641
