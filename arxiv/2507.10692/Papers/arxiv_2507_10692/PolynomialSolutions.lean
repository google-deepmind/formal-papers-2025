module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwar Al Ghabra, Benjamin Piché, Vasilisa
   Shramchenko, "Triangular isomonodromic solutions to a Fuchsian system from superelliptic
   curves", arXiv:2507.10692 (v3), https://arxiv.org/abs/2507.10692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.RiemannSurfaceIntegral
public import PaperLib.Analysis.Complex.SuperellipticCurve
public import PaperLib.Analysis.Complex.SuperellipticResidue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2507_10692.PartitionMatrix
public import Papers.arxiv_2507_10692.Schlesinger

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Polynomial Schlesinger and Fuchsian Solutions for Positive `n` (`arXiv:2507.10692v3`)

Formalization of the Section 5 introduction and Section 5.1 (`\label{sect_rat1}`) of Anwar
Al Ghabra, Benjamin Piché, and Vasilisa Shramchenko, *Triangular isomonodromic solutions to a
Fuchsian system from superelliptic curves*, `arXiv:2507.10692v3`, under standard Lean axioms.

## Source correspondence

* Section 5 introduction (L887): `residue_omegaDiff_inftyPt_eq_zero_of_coprime`,
  `polySchlesingerMatrix_offDiag_eq_zero_of_coprime`.
* Section 5.1 (`\label{sect_rat1}`), Eq. `\label{omegab}`: `residue_omegaDiff_inftyPt_of_not_dvd`,
  `residue_omegaDiff_inftyPt_of_dvd`, `residue_omegaDiff_inftyPt_div_factor_indep_alpha`,
  `omegabPaperPrefactor`, `omegab_prefactor_counterexample`.
* Section 5.1, Eq. `\label{polySchlesinger}`: `polySchlesingerMatrix`,
  `polySchlesingerMatrix_eq_schlesingerMatrix`, `isSchlesingerSolution_polySchlesingerMatrix`.
* Section 5.1, Corollary 10 (`\label{cor_rat1}`), Eq. `\label{Rj}`: `polyR`,
  `polyR_eq_contourIntegral`, `isFundamentalFuchsianSolution_polyR`.
* Section 5.1, Example 11: `example11_polySchlesingerMatrix_zero`,
  `example11_polySchlesingerMatrix_one`, `example11_polyR_one`, `example11_fundamentalSolution`.
-/

public section

namespace Papers.arxiv_2507_10692

open Complex Filter IsManifold MeasureTheory Metric RiemannSurface Set Topology
open TauCeti.RiemannSurface (OneForm)
open scoped BigOperators Interval Manifold

/-! ### Divisibility helpers and shared Fuchsian / Schlesinger engines -/

/-- Under `Nat.Coprime n m`, divisibility of `(j * n) * (N / gcd m N)` by `m / gcd m N` is
equivalent to divisibility of `j` by `m / gcd m N`. -/
theorem dvd_mul_div_gcd_iff {m N j n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime n m) :
    (m / Nat.gcd m N) ∣ (j * n) * (N / Nat.gcd m N) ↔ (m / Nat.gcd m N) ∣ j := by
  have hcop_mN := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left N hm)
  have hcop_mn := hcop.symm.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m N))
  rw [mul_assoc]; exact (hcop_mn.mul_right hcop_mN).dvd_mul_right


private lemma omegaDiff_eq_superellipticForm {m N : ℕ} {a : Fin N → ℂ} (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (j : ℕ) (n : ℤ) (i : Fin N) :
    omegaDiff hm hN ha j n i = superellipticForm hm hN ha ((j : ℤ) * n) (a i) := by
  rw [omegaDiff_def, superellipticForm_def]

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero


/-- A family agreeing locally near every point of `D` with a Schlesinger solution solves the
Schlesinger system on `D`. -/
theorem isSchlesingerSolution_of_local_agree {N p : ℕ} {D : Set (Fin N → ℂ)}
    {F : (Fin N → ℂ) → Fin N → Matrix (Fin p) (Fin p) ℂ}
    (hloc : ∀ a₀ ∈ D, ∃ U B, IsOpen U ∧ a₀ ∈ U ∧ IsSchlesingerSolution U B ∧
      ∀ b ∈ U, F b = B b) : IsSchlesingerSolution D F := by
  rw [isSchlesingerSolution_iff]; intro a₀ ha₀ i k l
  obtain ⟨U, B, hU, ha₀U, hB, hagree⟩ := hloc a₀ ha₀
  have hBat := (isSchlesingerSolution_iff _ _).mp hB a₀ ha₀U i k l
  have hupd : ∀ r : Fin N, (fun t ↦ F (Function.update a₀ r t) i k l) =ᶠ[𝓝 (a₀ r)]
      fun t ↦ B (Function.update a₀ r t) i k l := fun r ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU a₀ ha₀U
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (a₀ r) hδ) fun t ht ↦ ?_
    have hmem : Function.update a₀ r t ∈ U :=
      hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun s ↦ by
        rcases eq_or_ne s r with rfl | hsr
        · simpa [Function.update_self] using Metric.mem_ball.mp ht
        · simp [Function.update_of_ne hsr, hδ]))
    exact congrFun (congrFun (congrFun (hagree _ hmem) i) k) l
  rw [hagree a₀ ha₀U]
  exact ⟨fun j hji ↦ (hBat.1 j hji).congr_of_eventuallyEq (hupd j),
    hBat.2.congr_of_eventuallyEq (hupd i)⟩

/-- Local contour-integral representations of `κ_d` and `B^{(i)}_{k,l}` on affine `1`-cycles
imply that `Φ(z) = M(z) D(z)` is a fundamental Fuchsian solution on `U`. -/
theorem isFundamentalFuchsianSolution_of_local_cycles {m N p : ℕ} {a : Fin N → ℂ}
    (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) {n : ℤ} (hn : n ≠ 0)
    (θ : Fin N → ℂ) (U : Set ℂ) (L : Fin N → ℂ → ℂ)
    (hU_ne : ∀ z ∈ U, ∀ i : Fin N, z ≠ a i)
    (hL_deriv : ∀ i : Fin N, ∀ z ∈ U, HasDerivAt (L i) (z - a i)⁻¹ z)
    (B : Fin N → Matrix (Fin p) (Fin p) ℂ) (κ : ℕ → ℂ → ℂ)
    (hB_lt : ∀ i : Fin N, ∀ k l : Fin p, l < k → B i k l = 0)
    (hB_diag : ∀ i : Fin N, ∀ k : Fin p, B i k k = exponent θ n m k i)
    (hlocal : ∀ z₀ ∈ U, ∀ d ∈ Finset.Icc 1 (p - 1),
      ∃ (Γ : ComplexCycle (SuperellipticSurface hm hN ha)) (r : ℝ),
        0 < r ∧ IsAffineCycle Γ ∧
        (∀ w ∈ Metric.ball z₀ r, w ∉ zeta '' Γ.trace ∧
          κ d w = -((m : ℂ) / ((d : ℂ) * (n : ℂ))) *
            ComplexCycle.integral (superellipticForm hm hN ha ((d : ℤ) * n) w) Γ) ∧
        (∀ i : Fin N, ∀ k l : Fin p, k < l → (l : ℕ) - (k : ℕ) = d →
          B i k l = ComplexCycle.integral (omegaDiff hm hN ha d n i) Γ)) :
    IsFundamentalFuchsianSolution a B U
      (fun z ↦ upperTriangularM p (fun j ↦ κ j z) * diagonalD L θ n m p z) := by
  rw [isFundamentalFuchsianSolution_iff]
  refine ⟨(isFuchsianSolution_iff _ _ _ _).mpr fun z₀ hz₀ k l ↦ ?_,
    fun z _ ↦ (isUnit_upperTriangularM p _).mul (isUnit_diagonalD L θ n m p z)⟩
  have hstep : ∀ d ∈ Finset.Icc 1 (p - 1), ∃ κ'd : ℂ, HasDerivAt (κ d) κ'd z₀ ∧
      ∀ k' l' : Fin p, k' < l' → (l' : ℕ) - (k' : ℕ) = d →
        κ'd - ((d : ℂ) * (n : ℂ) / (m : ℂ)) * κ d z₀ * (∑ i : Fin N, (z₀ - a i)⁻¹) =
          ∑ i : Fin N, (z₀ - a i)⁻¹ * B i k' l' := by
    intro d hd
    obtain ⟨Γ, r, hr, hΓ, hball, hB_eq⟩ := hlocal z₀ hz₀ d hd
    have hΓ_tr := (isAffineCycle_iff Γ).mp hΓ
    have hcont_w : ContinuousOn
        (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ ((d : ℤ) * n)) Γ.trace :=
      (mdifferentiableOn_wFun_range_affineIncl.continuousOn.mono hΓ_tr).zpow₀ _ fun P hP ↦
        Or.inl (by obtain ⟨q, rfl⟩ := hΓ_tr hP; exact wFun_ne_zero_affineIncl q)
    have hhol_dz : ∀ x ∈ Γ.trace,
        OneForm.HolomorphicAt (mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)) x :=
      fun _ hx ↦ by obtain ⟨q, rfl⟩ := hΓ_tr hx; exact holomorphicAt_mvfderiv_zeta_affineIncl q
    have hz₀_mem : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
    have hderiv_int : HasDerivAt
        (fun w ↦ ComplexCycle.integral (superellipticForm hm hN ha ((d : ℤ) * n) w) Γ)
        (ComplexCycle.integral (superellipticFormSq hm hN ha ((d : ℤ) * n) z₀) Γ) z₀ := by
      rw [show (fun w ↦ ComplexCycle.integral (superellipticForm hm hN ha ((d : ℤ) * n) w) Γ) =
            fun w ↦ ComplexCycle.integral (fun x : SuperellipticSurface hm hN ha ↦
              (wFun x ^ ((d : ℤ) * n) / (zeta x - w)) • mvfderiv 𝓘(ℂ) zeta x) Γ by
          ext w; exact ComplexCycle.integral_congr fun x _ ↦ superellipticForm_apply hm hN ha _ w x,
        show ComplexCycle.integral (superellipticFormSq hm hN ha ((d : ℤ) * n) z₀) Γ =
            ComplexCycle.integral (fun x : SuperellipticSurface hm hN ha ↦
              (wFun x ^ ((d : ℤ) * n) / (zeta x - z₀) ^ 2) • mvfderiv 𝓘(ℂ) zeta x) Γ from
          ComplexCycle.integral_congr fun x _ ↦ superellipticFormSq_apply hm hN ha _ z₀ x]
      exact Γ.hasDerivAt_integral_smul_inv_sub hcont_w hhol_dz
        (mdifferentiableOn_zeta_range_affineIncl.continuousOn.mono hΓ_tr) (hball z₀ hz₀_mem).1
    have hderiv_κ := (hderiv_int.const_mul (-((m : ℂ) / ((d : ℂ) * (n : ℂ))))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr) fun w hw ↦ (hball w hw).2)
    refine ⟨_, hderiv_κ, fun k' l' hk'l' hsub ↦ ?_⟩
    have hz₀_a : z₀ ∉ Set.range a := by rintro ⟨i, hi⟩; exact hU_ne z₀ hz₀ i hi.symm
    have hexact := integral_superellipticForm_exact_identity (hm := hm) (hN := hN) (ha := ha)
      Γ hΓ_tr (hball z₀ hz₀_mem).1 hz₀_a ((d : ℤ) * n)
    have hdn0 : (d : ℂ) * (n : ℂ) ≠ 0 := mul_ne_zero
      (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)) (Int.cast_ne_zero.mpr hn)
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hB_sum : ∑ i : Fin N, (z₀ - a i)⁻¹ * B i k' l' =
        ∑ i : Fin N, (z₀ - a i)⁻¹ *
          ComplexCycle.integral (superellipticForm hm hN ha ((d : ℤ) * n) (a i)) Γ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hB_eq i k' l' hk'l' hsub, omegaDiff_eq_superellipticForm]
    rw [(hball z₀ hz₀_mem).2, hB_sum]
    push_cast at hexact
    calc -((m : ℂ) / ((d : ℂ) * (n : ℂ))) *
            ComplexCycle.integral (superellipticFormSq hm hN ha ((d : ℤ) * n) z₀) Γ -
          (d : ℂ) * (n : ℂ) / (m : ℂ) *
            (-((m : ℂ) / ((d : ℂ) * (n : ℂ))) *
              ComplexCycle.integral (superellipticForm hm hN ha ((d : ℤ) * n) z₀) Γ) *
            ∑ i : Fin N, (z₀ - a i)⁻¹
        = ((m : ℂ) / ((d : ℂ) * (n : ℂ))) *
            (((d : ℂ) * (n : ℂ) / (m : ℂ)) * (∑ i : Fin N, (z₀ - a i)⁻¹) *
                ComplexCycle.integral (superellipticForm hm hN ha ((d : ℤ) * n) z₀) Γ -
              ComplexCycle.integral (superellipticFormSq hm hN ha ((d : ℤ) * n) z₀) Γ) := by
          field_simp [hm0, hdn0]; ring
      _ = ((m : ℂ) / ((d : ℂ) * (n : ℂ))) *
            (((d : ℂ) * (n : ℂ) / (m : ℂ)) * ∑ i : Fin N, (z₀ - a i)⁻¹ *
              ComplexCycle.integral (superellipticForm hm hN ha ((d : ℤ) * n) (a i)) Γ) := by
          rw [hexact]
      _ = _ := by
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
        have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
        rw [← mul_assoc]; field_simp [hm0, hd0, hn0]
  classical
  let κ' : ℕ → ℂ := fun d ↦ if hd : d ∈ Finset.Icc 1 (p - 1) then (hstep d hd).choose else 0
  have hκ'_deriv : ∀ d ∈ Finset.Icc 1 (p - 1), HasDerivAt (κ d) (κ' d) z₀ := fun d hd ↦ by
    simp only [κ', hd, ↓reduceDIte]; exact (hstep d hd).choose_spec.1
  let Mz := upperTriangularM p (fun j ↦ κ j z₀)
  let M'z := upperTriangularMDeriv p (fun j ↦ κ j z₀) κ'
  let Dz := diagonalD L θ n m p z₀
  let D'z := diagonalDDeriv a L θ n m p z₀
  have hprod_deriv : HasDerivAt
      (fun w ↦ (upperTriangularM p (fun j ↦ κ j w) * diagonalD L θ n m p w) k l)
      ((M'z * Dz + Mz * D'z) k l) z₀ := by
    simp_rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    convert (hasDerivAt_upperTriangularM_apply p κ κ' z₀ hκ'_deriv k r).mul
      (hasDerivAt_diagonalD_apply a L θ n m p z₀ (fun i ↦ hL_deriv i z₀ hz₀) r l) using 1
    dsimp only [Mz, M'z, Dz, D'z]; rw [diagonalDDeriv_apply]
  have hmat_eq : M'z * Dz + Mz * D'z = (∑ i : Fin N, (z₀ - a i)⁻¹ • B i) * (Mz * Dz) := by
    have hM_inv : Mz⁻¹ * Mz = 1 := by
      dsimp only [Mz]; rw [upperTriangularM_inv]; exact upperTriangularM_neg_mul p _
    have hD_inv : Dz⁻¹ * Dz = 1 := by
      dsimp only [Dz]; rw [diagonalD_inv_eq]; exact diagonalD_inv_mul L θ n m p z₀
    have hfac : M'z * Dz + Mz * D'z = (M'z * Mz⁻¹ + Mz * D'z * Dz⁻¹ * Mz⁻¹) * (Mz * Dz) := by
      rw [add_mul, Matrix.mul_assoc M'z Mz⁻¹, ← Matrix.mul_assoc Mz⁻¹ Mz Dz, hM_inv, Matrix.one_mul,
        Matrix.mul_assoc (Mz * D'z * Dz⁻¹) Mz⁻¹, ← Matrix.mul_assoc Mz⁻¹ Mz Dz, hM_inv,
        Matrix.one_mul, Matrix.mul_assoc (Mz * D'z) Dz⁻¹ Dz, hD_inv, Matrix.mul_one]
    rw [hfac]; congr 1; ext k' l'
    rw [Matrix.add_apply, Matrix.sum_apply,
      show (∑ i : Fin N, ((z₀ - a i)⁻¹ • B i) k' l') =
        ∑ i : Fin N, (z₀ - a i)⁻¹ * B i k' l' from Finset.sum_congr rfl fun _ _ ↦ rfl]
    have h1 := upperTriangularMDeriv_mul_inv p (fun j ↦ κ j z₀) κ' k' l'
    rw [← upperTriangularM_inv] at h1
    have h2 := upperTriangularM_conj_diagonalDDeriv_mul_inv a L θ n m p z₀ (fun j ↦ κ j z₀) k' l'
    dsimp only [M'z, Mz, D'z, Dz]; rw [h1, h2]
    rcases lt_trichotomy k' l' with hkl | rfl | hlk
    · have hkl_nat : (k' : ℕ) < (l' : ℕ) := Fin.lt_def.mp hkl
      have hd_mem : (l' : ℕ) - (k' : ℕ) ∈ Finset.Icc 1 (p - 1) :=
        Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hkl_nat, by omega⟩
      have hsub_cast : (((l' : ℕ) : ℂ) - ((k' : ℕ) : ℂ)) = (((l' : ℕ) - (k' : ℕ) : ℕ) : ℂ) := by
        rw [Nat.cast_sub hkl_nat.le]
      simp only [hkl_nat, ↓reduceIte, not_lt.mpr hkl_nat.le, ne_of_lt hkl, hsub_cast]
      have hκ'_eq : κ' ((l' : ℕ) - (k' : ℕ)) = (hstep _ hd_mem).choose := by
        simp only [κ', hd_mem, ↓reduceDIte]
      rw [hκ'_eq, ← (hstep _ hd_mem).choose_spec.2 k' l' hkl rfl]; ring
    · simp only [lt_irrefl, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hB_diag i k', div_eq_inv_mul]
    · have hlk_nat : (l' : ℕ) < (k' : ℕ) := Fin.lt_def.mp hlk
      simp only [not_lt.mpr hlk_nat.le, hlk_nat, ↓reduceIte, add_zero]
      exact (Finset.sum_eq_zero fun i _ ↦ by rw [hB_lt i k' l' hlk, mul_zero]).symm
  rw [← hmat_eq]; exact hprod_deriv

/-! ### Small-circle and chart helpers on `SuperellipticSurface` -/

private lemma chartAt_inftyPt_symm_mem_range {m N : ℕ} {a : Fin N → ℂ} {hm : 0 < m} {hN : 0 < N}
    {ha : Function.Injective a} (α : Fin (Nat.gcd m N)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    (chartAt ℂ (inftyPt hm hN ha α)).symm z ∈ Set.range (affineIncl hm hN ha) := by
  have hzeta := chartAt_inftyPt_symm_zeta (hm := hm) (hN := hN) (ha := ha) α hz
  refine RiemannSurface.induction (hm := hm) (hN := hN) (ha := ha)
    (P := fun P ↦ zeta P = (inftyRadius a : ℂ) / z ^ (m / Nat.gcd m N) →
      P ∈ Set.range (affineIncl hm hN ha))
    (fun q _ ↦ ⟨q, rfl⟩) (fun k hk ↦ ?_) (fun β hβ ↦ ?_) _ hzeta
  · exfalso; rw [zeta_finiteBranchPt] at hk
    have hnorm := congrArg (‖·‖) hk
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (inftyRadius_pos a).le, norm_pow] at hnorm
    have hgt : inftyRadius a < inftyRadius a / ‖z‖ ^ (m / Nat.gcd m N) := by
      rw [lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hz.2) _)]
      have hpow_lt : ‖z‖ ^ (m / Nat.gcd m N) < 1 :=
        pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz.1)
          (Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m N))
            (Nat.gcd_pos_of_pos_left N hm)).ne'
      nlinarith [inftyRadius_pos a]
    linarith [norm_add_two_lt_inftyRadius a k]
  · exfalso; rw [zeta_inftyPt] at hβ
    exact (div_ne_zero (Complex.ofReal_ne_zero.mpr (inftyRadius_pos a).ne') (pow_ne_zero _ hz.2))
      hβ.symm

/-- Two closed curves with the same domain and pointwise equal values have equal integrals. -/
theorem integral_congr_curve {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {γ₁ γ₂ : ClosedCurve X} (ha : γ₁.a = γ₂.a) (hb : γ₁.b = γ₂.b)
    (heq : ∀ t ∈ Set.Icc γ₁.a γ₁.b, γ₁ t = γ₂ t) (ω : OneForm X) :
    γ₁.integral ω = γ₂.integral ω := by
  rw [ClosedCurve.integral_def, ClosedCurve.integral_def, ← ha, ← hb]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton γ₁.b)] with t htb ht_ioc
  rw [Set.uIoc_of_le γ₁.lt.le] at ht_ioc
  have ht_ioo : t ∈ Set.Ioo γ₁.a γ₁.b := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 htb⟩
  have hev : (γ₁ : ℝ → X) =ᶠ[𝓝 t] (γ₂ : ℝ → X) :=
    Filter.eventually_of_mem (Icc_mem_nhds ht_ioo.1 ht_ioo.2) fun _ hs ↦ heq _ hs
  rw [ClosedCurve.pullbackForm_def, ClosedCurve.pullbackForm_def,
    Filter.EventuallyEq.curveVelocity_eq (I := 𝓘(ℝ, ℂ)) hev]
  exact congrArg (fun P ↦ ω P ((tangentSpaceCastModel 𝓘(ℂ) P).symm
    (tangentSpaceCastModel 𝓘(ℝ, ℂ) P (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ₂ t))))
    (heq t (Set.Ioo_subset_Icc_self ht_ioo))

/-- Two affine points of a superelliptic surface with equal `(ζ, w)` coordinates are equal. -/
theorem affineIncl_eq_of_zeta_wFun {m N : ℕ} {a : Fin N → ℂ} {hm : 0 < m} {hN : 0 < N}
    {ha : Function.Injective a} {P₁ P₂ : SuperellipticSurface hm hN ha}
    (h₁ : P₁ ∈ Set.range (affineIncl hm hN ha)) (h₂ : P₂ ∈ Set.range (affineIncl hm hN ha))
    (hz : zeta P₁ = zeta P₂) (hw : wFun P₁ = wFun P₂) : P₁ = P₂ := by
  obtain ⟨q₁, rfl⟩ := h₁; obtain ⟨q₂, rfl⟩ := h₂
  rw [zeta_affineIncl, zeta_affineIncl] at hz; rw [wFun_affineIncl, wFun_affineIncl] at hw
  congr 1; exact Subtype.ext (Prod.ext (Subtype.ext hz) hw)

/-! ### Section 5.1: Positive values of `n` (`\label{sect_rat1}`) -/

section PositiveN

variable {m N : ℕ} {a : Fin N → ℂ}

/-- For `n` coprime to `m`, the residue of `Ω_i^{(j)}` at `∞_α` vanishes whenever
`m / gcd(m, N) ∤ j` (Section 5.1, Eq. `\label{omegab}`). -/
theorem residue_omegaDiff_inftyPt_of_not_dvd (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) {n : ℕ} (hcop : Nat.Coprime n m) (j : ℕ) (i : Fin N)
    (α : Fin (Nat.gcd m N)) (hdvd : ¬ (m / Nat.gcd m N) ∣ j) :
    (omegaDiff hm hN ha j (n : ℤ) i).residue (inftyPt hm hN ha α) = 0 := by
  rw [omegaDiff_eq_superellipticForm, ← Nat.cast_mul]
  exact residue_superellipticForm_inftyPt_of_not_dvd (j * n) α (a i)
    (mt (dvd_mul_div_gcd_iff hm hcop).mp hdvd)

/-- Exact residue of `Ω_i^{(j)}` at `∞_α` when `m / gcd(m, N) ∣ j` and `Nat.Coprime n m`
(Section 5.1, Eq. `\label{omegab}`). -/
theorem residue_omegaDiff_inftyPt_of_dvd (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    {n : ℕ} (hcop : Nat.Coprime n m) (j : ℕ) (i : Fin N) (α : Fin (Nat.gcd m N))
    (hdvd : (m / Nat.gcd m N) ∣ j) :
    (omegaDiff hm hN ha j (n : ℤ) i).residue (inftyPt hm hN ha α) =
      inftyResidueFactor m N (j * n) α *
        inftyResiduePoly m a (j * n)
          (j * n * (N / Nat.gcd m N) / (m / Nat.gcd m N)) (a i) := by
  rw [omegaDiff_eq_superellipticForm, ← Nat.cast_mul]
  exact residue_superellipticForm_inftyPt_of_dvd (j * n) α (a i)
    ((dvd_mul_div_gcd_iff hm hcop).mpr hdvd)

/-- Dividing the residue of `Ω_i^{(j)}` at `∞_α` by `inftyResidueFactor m N (j * n) α` cancels
all `α`-dependence and recovers the polynomial factor in Eq. `\label{polySchlesinger}`. -/
theorem residue_omegaDiff_inftyPt_div_factor_indep_alpha (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) {n : ℕ} (hcop : Nat.Coprime n m) (j : ℕ) (i : Fin N)
    (α : Fin (Nat.gcd m N)) (hdvd : (m / Nat.gcd m N) ∣ j) :
    (inftyResidueFactor m N (j * n) α)⁻¹ *
        (omegaDiff hm hN ha j (n : ℤ) i).residue (inftyPt hm hN ha α) =
      inftyResiduePoly m a (j * n)
        (j * n * (N / Nat.gcd m N) / (m / Nat.gcd m N)) (a i) := by
  rw [residue_omegaDiff_inftyPt_of_dvd hm hN ha hcop j i α hdvd,
    inv_mul_cancel_left₀ (inftyResidueFactor_ne_zero hm (j * n) α)]

/-- When `m` and `N` are coprime (`s = 1`), the residue of `Ω_i^{(j)}` at the unique point at
infinity vanishes for every `j > 0`, `n > 0` coprime to `m` (Section 5 introduction). -/
theorem residue_omegaDiff_inftyPt_eq_zero_of_coprime (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (hcop_mN : Nat.Coprime m N) {n : ℕ} (hn : 0 < n)
    (hcop_nm : Nat.Coprime n m) {j : ℕ} (hj : 0 < j) (i : Fin N) (α : Fin (Nat.gcd m N)) :
    (omegaDiff hm hN ha j (n : ℤ) i).residue (inftyPt hm hN ha α) = 0 := by
  have hs : Nat.gcd m N = 1 := hcop_mN
  by_cases hdvd : m ∣ j
  · obtain ⟨q, hq⟩ := dvd_mul_of_dvd_left hdvd n
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · exfalso; simp only [mul_zero] at hq; exact (Nat.mul_pos hj hn).ne' hq
      · exact h
    let P : Polynomial ℂ :=
      (Polynomial.X - Polynomial.C (a i)) ^ (q - 1) *
        ∏ h ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a h)) ^ q
    let Q : ℂ → ℂ := fun w ↦ ∑ d ∈ P.support, (P.coeff d / ((d : ℂ) + 1)) * w ^ (d + 1)
    have hQ_deriv : ∀ z : ℂ, HasDerivAt Q (P.eval z) z := fun z ↦ by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      refine HasDerivAt.fun_sum fun d _ ↦ ?_
      have hd1 : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
      convert (hasDerivAt_pow (d + 1) z).const_mul (P.coeff d / ((d : ℂ) + 1)) using 1
      push_cast; field_simp [hd1]
    obtain ⟨γ, htr, _, hint⟩ := exists_smallCircle_inftyPt hm hN ha α ‖a i‖
    have hres_int := hint ((j * n : ℕ) : ℤ) (le_rfl (a := ‖a i‖))
    have hexact : γ.integral (superellipticForm hm hN ha ((j * n : ℕ) : ℤ) (a i)) =
        γ.integral (mvfderiv 𝓘(ℂ) (fun x : SuperellipticSurface hm hN ha ↦ Q (zeta x))) := by
      refine ClosedCurve.integral_congr fun x hx ↦ ?_
      obtain ⟨q₀, rfl⟩ := htr hx
      have hcomp : mvfderiv 𝓘(ℂ) (fun x : SuperellipticSurface hm hN ha ↦ Q (zeta x))
          (affineIncl hm hN ha q₀) =
          P.eval (zeta (affineIncl hm hN ha q₀)) •
            mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)
              (affineIncl hm hN ha q₀) := by
        change mvfderiv 𝓘(ℂ) (Q ∘ zeta) (affineIncl hm hN ha q₀) = _
        rw [TauCeti.mvfderiv_scalar_comp (mdifferentiableAt_zeta_affineIncl q₀)
          (hQ_deriv _).differentiableAt, (hQ_deriv _).deriv]
      rw [hcomp, superellipticForm_apply]; congr 1
      have hne : zeta (affineIncl hm hN ha q₀) - a i ≠ 0 :=
        sub_ne_zero.mpr (zeta_ne_a_affineIncl (hm := hm) (hN := hN) (ha := ha) q₀ i)
      have hpow : wFun (affineIncl hm hN ha q₀) ^ ((j * n : ℕ) : ℤ) =
          (∏ h : Fin N, (zeta (affineIncl hm hN ha q₀) - a h)) ^ q := by
        rw [zpow_natCast, hq, pow_mul, wFun_pow_m_affineIncl q₀]
      have hP_eval : P.eval (zeta (affineIncl hm hN ha q₀)) =
          (zeta (affineIncl hm hN ha q₀) - a i) ^ (q - 1) *
            ∏ h ∈ Finset.univ.erase i, (zeta (affineIncl hm hN ha q₀) - a h) ^ q := by
        simp [P, Polynomial.eval_prod]
      have hqpow : (zeta (affineIncl hm hN ha q₀) - a i) ^ q =
          (zeta (affineIncl hm hN ha q₀) - a i) ^ (q - 1) *
            (zeta (affineIncl hm hN ha q₀) - a i) := by
        rw [← pow_succ, Nat.sub_add_cancel hq_pos]
      rw [hpow, hP_eval, ← Finset.mul_prod_erase Finset.univ
        (fun h ↦ zeta (affineIncl hm hN ha q₀) - a h) (Finset.mem_univ i), mul_pow,
        Finset.prod_pow, hqpow]
      field_simp [hne]
    have hzero : γ.integral (mvfderiv 𝓘(ℂ) (fun x : SuperellipticSurface hm hN ha ↦
        Q (zeta x))) = 0 :=
      γ.integral_mvfderiv_eq_zero_of_mdifferentiableOn
        (isOpenEmbedding_affineIncl hm hN ha).isOpen_range htr fun x hx ↦ by
          obtain ⟨q₀, rfl⟩ := hx
          exact (((hQ_deriv _).differentiableAt.mdifferentiableAt).comp
            (affineIncl hm hN ha q₀) (mdifferentiableAt_zeta_affineIncl q₀)).mdifferentiableWithinAt
    rw [omegaDiff_eq_superellipticForm, ← Nat.cast_mul]
    rw [hexact, hzero] at hres_int
    exact (mul_eq_zero.mp hres_int.symm).resolve_left two_pi_I_ne_zero
  · exact residue_omegaDiff_inftyPt_of_not_dvd hm hN ha hcop_nm j i α (by simpa [hs] using hdvd)

/-! #### Source discrepancy counterexample for Eq. `\label{omegab}` -/

/-- The prefactor `A_j^{(α)}` written in Eq. `\label{omegab}` (L900, L909) with denominator
`s = gcd(m, N)` instead of `m`. -/
noncomputable def omegabPaperPrefactor (m N j n : ℕ) (α : Fin (Nat.gcd m N)) : ℂ :=
  (-1 : ℂ) ^ (j * n * (N / Nat.gcd m N) / (m / Nat.gcd m N)) *
    (-(↑(m / Nat.gcd m N) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (n : ℂ) * (α : ℂ) /
        (Nat.gcd m N : ℂ)))

theorem omegabPaperPrefactor_def (m N j n : ℕ) (α : Fin (Nat.gcd m N)) :
    omegabPaperPrefactor m N j n α =
      (-1 : ℂ) ^ (j * n * (N / Nat.gcd m N) / (m / Nat.gcd m N)) *
        (-(↑(m / Nat.gcd m N) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (n : ℂ) * (α : ℂ) /
            (Nat.gcd m N : ℂ))) := by rfl

private lemma simplexFinset_two_zero : simplexFinset 2 0 = {![0, 0]} := by
  ext f
  simp only [mem_simplexFinset, Fin.sum_univ_two, Finset.mem_singleton, funext_iff,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

private lemma simplexFinset_two_one : simplexFinset 2 1 = {![1, 0], ![0, 1]} := by
  ext f
  simp only [mem_simplexFinset, Fin.sum_univ_two, Finset.mem_insert, Finset.mem_singleton,
    funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  omega

private lemma simplexFinsetOn_erase_one_two_one :
    simplexFinsetOn (Finset.univ.erase (1 : Fin 2)) 1 = {![1, 0]} := by
  ext f
  have her : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [mem_simplexFinsetOn, her, Finset.sum_singleton, Finset.mem_singleton]
  simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, h1⟩, h0⟩; exact ⟨h0, h1 (by decide)⟩
  · rintro ⟨h0, h1⟩; exact ⟨⟨fun h ↦ (h trivial).elim, fun _ ↦ h1⟩, h0⟩

private lemma inftyResiduePoly_two_one (m K : ℕ) (a : Fin 2 → ℂ) (c : ℂ) :
    inftyResiduePoly m a K 1 c = ((K : ℂ) / (m : ℂ)) * (a 0 + a 1) - c := by
  rw [inftyResiduePoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, simplexFinset_two_one, simplexFinset_two_zero]
  have hne : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := fun h ↦ by have := congrFun h 0; simp at this
  rw [Finset.sum_pair hne, Finset.sum_singleton]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Ring.choose_zero_right, Ring.choose_one_right, pow_zero, pow_one, mul_one, one_mul]
  ring

/-- **Source discrepancy counterexample for Section 5.1, Eq. `\label{omegab}` (`\nu_{jn\alpha}`)**:
on `w^4 = (\zeta - 0)(\zeta - 1)` (`m = 4, N = 2, s = 2, m_1 = 2, N_1 = 1`) with `n = 1, j = 2`
and `\alpha = 2` (0-indexed `1`), the true residue of `\Omega_2^{(2)}` at `\infty_2` is `1`,
whereas using `\nu_{jn\alpha} = -m_1 e^{2\pi i j n (\alpha - 1) / s}` yields `-1`. -/
theorem omegab_prefactor_counterexample :
    let a : Fin 2 → ℂ := ![0, 1]
    let ha : Function.Injective a := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
    let hm : 0 < 4 := by decide
    let hN : 0 < 2 := by decide
    let α : Fin (Nat.gcd 4 2) := ⟨1, by decide⟩
    (omegaDiff hm hN ha 2 1 1).residue (inftyPt hm hN ha α) = 1 ∧
      inftyResiduePoly 4 a 2 1 (a 1) = -1 / 2 ∧
      omegabPaperPrefactor 4 2 2 1 α * inftyResiduePoly 4 a 2 1 (a 1) = -1 ∧
      (omegaDiff hm hN ha 2 1 1).residue (inftyPt hm hN ha α) ≠
        omegabPaperPrefactor 4 2 2 1 α * inftyResiduePoly 4 a 2 1 (a 1) := by
  intro a ha hm hN α
  have hm1 : 4 / Nat.gcd 4 2 = 2 := by decide
  have hpow : 2 * 1 * (2 / Nat.gcd 4 2) / (4 / Nat.gcd 4 2) = 1 := by decide
  have hgcdC : (Nat.gcd 4 2 : ℂ) = 2 := by exact_mod_cast (by decide : Nat.gcd 4 2 = 2)
  have hpoly : inftyResiduePoly 4 a 2 1 (a 1) = -1 / 2 := by
    rw [inftyResiduePoly_two_one]; simp [a]; norm_num
  have hres : (omegaDiff hm hN ha 2 1 1).residue (inftyPt hm hN ha α) = 1 := by
    have h := residue_omegaDiff_inftyPt_of_dvd hm hN ha (n := 1) (Nat.coprime_one_left 4) 2 1 α
      (by decide)
    rw [show ((1 : ℕ) : ℤ) = 1 from rfl] at h
    rw [h, inftyResidueFactor_def, hpow, hm1, show 2 * 1 = 2 from rfl, hpoly]
    have hexp_arg : 2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) * ((α : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
        (Real.pi : ℂ) * Complex.I := by
      simp [α]; ring
    rw [hexp_arg, Complex.exp_pi_mul_I]; norm_num
  have hpaper : omegabPaperPrefactor 4 2 2 1 α * inftyResiduePoly 4 a 2 1 (a 1) = -1 := by
    rw [omegabPaperPrefactor_def, hpoly, hpow, hm1, hgcdC]
    have hexp_arg : 2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) * ((1 : ℕ) : ℂ) * ((α : ℕ) : ℂ) /
        (2 : ℂ) = 2 * Real.pi * Complex.I := by
      simp [α]
    rw [hexp_arg, Complex.exp_two_pi_mul_I]; norm_num
  exact ⟨hres, hpoly, hpaper, by rw [hres, hpaper]; norm_num⟩

/-! #### Polynomial Schlesinger matrices (`\label{polySchlesinger}`) -/

/-- Polynomial upper-triangular Schlesinger matrix `B^{(i)}(a)` for `n > 0`
(Eq. `\label{polySchlesinger}`). -/
noncomputable def polySchlesingerMatrix {N : ℕ} (m p : ℕ) (θ : Fin N → ℂ) (n : ℕ)
    (c : ℕ → ℂ) (a : Fin N → ℂ) (i : Fin N) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun k l : Fin p ↦
    if (k : ℕ) < (l : ℕ) then
      if (m / Nat.gcd m N) ∣ ((l : ℕ) - (k : ℕ)) then
        c ((l : ℕ) - (k : ℕ)) *
          inftyResiduePoly m a (((l : ℕ) - (k : ℕ)) * n)
            ((((l : ℕ) - (k : ℕ)) * n * (N / Nat.gcd m N)) / (m / Nat.gcd m N)) (a i)
      else 0
    else if k = l then exponent θ (n : ℤ) m k i else 0

theorem polySchlesingerMatrix_def {N : ℕ} (m p : ℕ) (θ : Fin N → ℂ) (n : ℕ)
    (c : ℕ → ℂ) (a : Fin N → ℂ) (i : Fin N) :
    polySchlesingerMatrix m p θ n c a i = Matrix.of fun k l : Fin p ↦
      if (k : ℕ) < (l : ℕ) then
        if (m / Nat.gcd m N) ∣ ((l : ℕ) - (k : ℕ)) then
          c ((l : ℕ) - (k : ℕ)) *
            inftyResiduePoly m a (((l : ℕ) - (k : ℕ)) * n)
              ((((l : ℕ) - (k : ℕ)) * n * (N / Nat.gcd m N)) / (m / Nat.gcd m N)) (a i)
        else 0
      else if k = l then exponent θ (n : ℤ) m k i else 0 := by rfl

theorem polySchlesingerMatrix_apply {N : ℕ} (m p : ℕ) (θ : Fin N → ℂ) (n : ℕ)
    (c : ℕ → ℂ) (a : Fin N → ℂ) (i : Fin N) (k l : Fin p) :
    polySchlesingerMatrix m p θ n c a i k l =
      if (k : ℕ) < (l : ℕ) then
        if (m / Nat.gcd m N) ∣ ((l : ℕ) - (k : ℕ)) then
          c ((l : ℕ) - (k : ℕ)) *
            inftyResiduePoly m a (((l : ℕ) - (k : ℕ)) * n)
              ((((l : ℕ) - (k : ℕ)) * n * (N / Nat.gcd m N)) / (m / Nat.gcd m N)) (a i)
        else 0
      else if k = l then exponent θ (n : ℤ) m k i else 0 := by rfl

@[simp] theorem polySchlesingerMatrix_apply_of_lt {N : ℕ} (m p : ℕ) (θ : Fin N → ℂ) (n : ℕ)
    (c : ℕ → ℂ) (a : Fin N → ℂ) (i : Fin N) {k l : Fin p} (h : l < k) :
    polySchlesingerMatrix m p θ n c a i k l = 0 := by
  rw [polySchlesingerMatrix_apply]; simp [not_lt.mpr (Fin.lt_def.mp h).le, ne_of_gt h]

@[simp] theorem polySchlesingerMatrix_apply_diag {N : ℕ} (m p : ℕ) (θ : Fin N → ℂ) (n : ℕ)
    (c : ℕ → ℂ) (a : Fin N → ℂ) (i : Fin N) {k l : Fin p} (h : k = l) :
    polySchlesingerMatrix m p θ n c a i k l = exponent θ (n : ℤ) m k i := by
  subst h; simp [polySchlesingerMatrix_apply]

theorem polySchlesingerMatrix_apply_of_gt {N : ℕ} (m p : ℕ) (θ : Fin N → ℂ) (n : ℕ)
    (c : ℕ → ℂ) (a : Fin N → ℂ) (i : Fin N) {k l : Fin p} (h : k < l) :
    polySchlesingerMatrix m p θ n c a i k l =
      if (m / Nat.gcd m N) ∣ ((l : ℕ) - (k : ℕ)) then
        c ((l : ℕ) - (k : ℕ)) *
          inftyResiduePoly m a (((l : ℕ) - (k : ℕ)) * n)
            ((((l : ℕ) - (k : ℕ)) * n * (N / Nat.gcd m N)) / (m / Nat.gcd m N)) (a i)
      else 0 := by
  rw [polySchlesingerMatrix_apply]; simp [Fin.lt_def.mp h]

/-- Evaluating `schlesingerMatrix` on scaled small circles `(c_d / (2πi A_d^{(α)})) • γ_0` around
`∞_α` reproduces `polySchlesingerMatrix` (Eq. `\label{polySchlesinger}`). -/
theorem polySchlesingerMatrix_eq_schlesingerMatrix_of_smallCircle (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) {n : ℕ} (hcop : Nat.Coprime n m)
    (c : ℕ → ℂ) (α : Fin (Nat.gcd m N)) (γ₀ : ClosedCurve (SuperellipticSurface hm hN ha))
    (hγ₀ : ∀ (k : ℤ) (i : Fin N), γ₀.integral (superellipticForm hm hN ha k (a i)) =
      2 * Real.pi * Complex.I *
        (superellipticForm hm hN ha k (a i)).residue (inftyPt hm hN ha α)) :
    polySchlesingerMatrix m p θ n c a =
      schlesingerMatrix hm hN ha p θ (n : ℤ)
        (fun d ↦ Finsupp.single γ₀
          (c d / (2 * Real.pi * Complex.I * inftyResidueFactor m N (d * n) α))) := by
  funext i; ext k l
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · rw [polySchlesingerMatrix_apply_of_gt m p θ n c a i hkl,
      schlesingerMatrix_apply_of_gt hm hN ha p θ (n : ℤ) _ i hkl, ComplexCycle.integral_single,
      omegaDiff_eq_superellipticForm, hγ₀, ← Nat.cast_mul]
    set d := (l : ℕ) - (k : ℕ)
    by_cases hdvd : (m / Nat.gcd m N) ∣ d
    · simp only [hdvd, ↓reduceIte]
      rw [residue_superellipticForm_inftyPt_of_dvd (d * n) α (a i)
        ((dvd_mul_div_gcd_iff hm hcop).mpr hdvd)]
      field_simp [two_pi_I_ne_zero, inftyResidueFactor_ne_zero hm (d * n) α]
    · simp only [hdvd, ↓reduceIte]
      rw [residue_superellipticForm_inftyPt_of_not_dvd (d * n) α (a i)
        (mt (dvd_mul_div_gcd_iff hm hcop).mp hdvd), mul_zero, mul_zero]
  · simp
  · simp [hlk]

/-- Existence of affine `1`-cycles realizing `polySchlesingerMatrix` as `schlesingerMatrix`
(Eq. `\label{polySchlesinger}`). -/
theorem polySchlesingerMatrix_eq_schlesingerMatrix (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) {n : ℕ} (hcop : Nat.Coprime n m)
    (c : ℕ → ℂ) (α : Fin (Nat.gcd m N)) :
    ∃ γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha),
      (∀ d : ℕ, IsAffineCycle (γ d)) ∧
      polySchlesingerMatrix m p θ n c a = schlesingerMatrix hm hN ha p θ (n : ℤ) γ := by
  obtain ⟨γ₀, htr, _, hint⟩ := exists_smallCircle_inftyPt hm hN ha α (∑ i : Fin N, ‖a i‖)
  refine ⟨fun d ↦ Finsupp.single γ₀
      (c d / (2 * Real.pi * Complex.I * inftyResidueFactor m N (d * n) α)),
    fun d ↦ (isAffineCycle_iff _).mpr ((ComplexCycle.trace_single_subset γ₀ _).trans htr),
    polySchlesingerMatrix_eq_schlesingerMatrix_of_smallCircle hm hN ha p θ hcop c α γ₀
      fun k i ↦ hint k (Finset.single_le_sum (fun j _ ↦ norm_nonneg (a j)) (Finset.mem_univ i))⟩

/-- When `m` and `N` are coprime, `polySchlesingerMatrix` is diagonal (Section 5 introduction). -/
theorem polySchlesingerMatrix_offDiag_eq_zero_of_coprime (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (hcop_mN : Nat.Coprime m N) (p : ℕ) (θ : Fin N → ℂ) {n : ℕ}
    (hn : 0 < n) (hcop_nm : Nat.Coprime n m) (c : ℕ → ℂ) (i : Fin N) {k l : Fin p}
    (hkl : k ≠ l) : polySchlesingerMatrix m p θ n c a i k l = 0 := by
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · rw [polySchlesingerMatrix_apply_of_gt m p θ n c a i hlt]
    split_ifs with hdvd
    · let α : Fin (Nat.gcd m N) := ⟨0, Nat.gcd_pos_of_pos_left N hm⟩
      have hdiv := residue_omegaDiff_inftyPt_div_factor_indep_alpha hm hN ha hcop_nm
        ((l : ℕ) - (k : ℕ)) i α hdvd
      rw [residue_omegaDiff_inftyPt_eq_zero_of_coprime hm hN ha hcop_mN hn hcop_nm
        (Nat.sub_pos_of_lt (Fin.lt_def.mp hlt)) i α, mul_zero] at hdiv
      rw [← hdiv, mul_zero]
    · rfl
  · exact polySchlesingerMatrix_apply_of_lt m p θ n c a i hgt

private lemma clog_mul_of_norm_one_sub_lt_one {w₁ w₂ : ℂ} (h₁ : ‖1 - w₁‖ < 1) (h₂ : ‖1 - w₂‖ < 1) :
    Complex.log (w₁ * w₂) = Complex.log w₁ + Complex.log w₂ := by
  have hre (w : ℂ) (hw : ‖1 - w‖ < 1) : 0 < w.re := by
    have hle : 1 - w.re ≤ ‖1 - w‖ := by
      simpa [Complex.sub_re, Complex.one_re] using Complex.re_le_norm (1 - w)
    linarith
  have h1re := hre w₁ h₁; have h2re := hre w₂ h₂
  have ha1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1re))
  have ha2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2re))
  exact Complex.log_mul (fun h ↦ by simp [h] at h1re) (fun h ↦ by simp [h] at h2re)
    ⟨by linarith, by linarith⟩

private lemma infty_chartCircle_ball (hm : 0 < m) (hN : 0 < N) {a₀ : Fin N → ℂ}
    (ha₀ : Function.Injective a₀) (α : Fin (Nat.gcd m N)) :
    Metric.closedBall (chartAt ℂ (inftyPt hm hN ha₀ α) (inftyPt hm hN ha₀ α))
      (2 * ((N : ℝ) + 2))⁻¹ ⊆ (chartAt ℂ (inftyPt hm hN ha₀ α)).target := by
  rw [chartAt_inftyPt_apply_center, chartAt_inftyPt_target]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact Metric.closedBall_subset_ball (inv_lt_one_of_one_lt₀ (by linarith))

private noncomputable def inftyChartCircle (hm : 0 < m) (hN : 0 < N) {a₀ : Fin N → ℂ}
    (ha₀ : Function.Injective a₀) (α : Fin (Nat.gcd m N)) :
    ClosedCurve (SuperellipticSurface hm hN ha₀) :=
  ClosedCurve.ofChartCircle (chartAt ℂ (inftyPt hm hN ha₀ α)) (chart_mem_maximalAtlas _)
    (inv_pos.mpr (by positivity)) (infty_chartCircle_ball hm hN ha₀ α)

private lemma isAffineCurve_inftyChartCircle (hm : 0 < m) (hN : 0 < N) {a₀ : Fin N → ℂ}
    (ha₀ : Function.Injective a₀) (α : Fin (Nat.gcd m N)) :
    IsAffineCurve (inftyChartCircle hm hN ha₀ α) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hρ_pos : (0 : ℝ) < (2 * ((N : ℝ) + 2))⁻¹ := inv_pos.mpr (by positivity)
  rw [isAffineCurve_iff, inftyChartCircle, ClosedCurve.ofChartCircle_trace,
    chartAt_inftyPt_apply_center]
  rintro _ ⟨z, hz, rfl⟩
  exact chartAt_inftyPt_symm_mem_range α
    ⟨Metric.closedBall_subset_ball (inv_lt_one_of_one_lt₀ (by linarith))
        (Metric.sphere_subset_closedBall hz),
      norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz).symm ▸ hρ_pos.ne')⟩

private lemma deformClosedCurve_inftyChartCircle_integral (hm : 0 < m) (hN : 0 < N)
    {a₀ b : Fin N → ℂ} (ha₀ : Function.Injective a₀) (hb : Function.Injective b)
    (α : Fin (Nat.gcd m N)) (hb_ball : b ∈ Metric.ball a₀ (1 / 2))
    (hclose : ∀ x ∈ (inftyChartCircle hm hN ha₀ α).trace, ∀ k : Fin N,
      ‖b k - a₀ k‖ < ‖zeta x - a₀ k‖) (d n : ℕ) (i : Fin N) :
    (deformClosedCurve (inftyChartCircle hm hN ha₀ α)
        (isAffineCurve_inftyChartCircle hm hN ha₀ α) hb hclose).integral
        (omegaDiff hm hN hb d (n : ℤ) i) =
      2 * Real.pi * Complex.I *
        (omegaDiff hm hN hb d (n : ℤ) i).residue (inftyPt hm hN hb α) := by
  let ρ : ℝ := (2 * ((N : ℝ) + 2))⁻¹
  have hρ_pos : 0 < ρ := inv_pos.mpr (by positivity)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hρ_lt : ρ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let m₁ := m / Nat.gcd m N; let N₁ := N / Nat.gcd m N
  have hgcd_pos : 0 < Nat.gcd m N := Nat.gcd_pos_of_pos_left N hm
  have hm₁_pos : 0 < m₁ := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m N)) hgcd_pos
  let R₀ := inftyRadius a₀; let Rb := inftyRadius b
  have hR₀_pos : 0 < R₀ := inftyRadius_pos a₀; have hRb_pos : 0 < Rb := inftyRadius_pos b
  let lam : ℝ := (Rb / R₀) ^ ((m₁ : ℝ)⁻¹)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (div_pos hRb_pos hR₀_pos) _
  have hRb_le : Rb ≤ R₀ + (N : ℝ) / 2 := by
    have hsum : ∑ k : Fin N, ‖b k‖ ≤ ∑ k : Fin N, (‖a₀ k‖ + 1 / 2) :=
      Finset.sum_le_sum fun k _ ↦ by
        have hbk : ‖b k - a₀ k‖ < 1 / 2 := by
          simpa [dist_eq_norm] using (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp
            (Metric.mem_ball.mp hb_ball) k
        linarith [norm_sub_norm_le (b k) (a₀ k)]
    simp only [Rb, R₀, inftyRadius_def] at hsum ⊢
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum; linarith
  have hR₀_ge : 3 ≤ R₀ := by
    simp only [R₀, inftyRadius_def]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N)))
      (fun k _ ↦ norm_nonneg (a₀ k))]
  have hlam_le : lam ≤ (N : ℝ) + 1 := by
    by_cases h1 : Rb / R₀ ≤ 1
    · exact (Real.rpow_le_one (div_pos hRb_pos hR₀_pos).le h1 (by positivity)).trans (by linarith)
    · have hm₁_ge : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁_pos
      calc lam ≤ (Rb / R₀) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1)
            (inv_le_one_of_one_le₀ hm₁_ge)
        _ = Rb / R₀ := Real.rpow_one _
        _ ≤ (N : ℝ) + 1 := (div_le_iff₀ hR₀_pos).mpr (by nlinarith)
  have hlamρ_lt : lam * ρ < 1 :=
    (mul_le_mul_of_nonneg_right hlam_le hρ_pos.le).trans_lt
      (by rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith)
  let eb := chartAt ℂ (inftyPt hm hN hb α)
  have hballb : Metric.closedBall (eb (inftyPt hm hN hb α)) (lam * ρ) ⊆ eb.target := by
    rw [chartAt_inftyPt_apply_center, chartAt_inftyPt_target]
    exact Metric.closedBall_subset_ball hlamρ_lt
  let γ₀ := inftyChartCircle hm hN ha₀ α
  let γb := ClosedCurve.ofChartCircle eb (chart_mem_maximalAtlas _) (mul_pos hlam_pos hρ_pos) hballb
  have hlam_pow : (lam : ℂ) ^ m₁ = (Rb : ℂ) / (R₀ : ℂ) := by
    exact_mod_cast (show lam ^ m₁ = Rb / R₀ by
      dsimp only [lam]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hRb_pos hR₀_pos).le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm₁_pos.ne'), Real.rpow_one])
  have hcurve_eq : ∀ t ∈ Set.Icc (deformClosedCurve γ₀
      (isAffineCurve_inftyChartCircle hm hN ha₀ α) hb hclose).a
      (deformClosedCurve γ₀ (isAffineCurve_inftyChartCircle hm hN ha₀ α) hb hclose).b,
      deformClosedCurve γ₀ (isAffineCurve_inftyChartCircle hm hN ha₀ α) hb hclose t = γb t := by
    intro t ht
    rw [deformClosedCurve_a, deformClosedCurve_b] at ht
    have hγ₀_eq : γ₀ t = (chartAt ℂ (inftyPt hm hN ha₀ α)).symm (circleMap 0 ρ t) := by
      have h := ClosedCurve.ofChartCircle_apply_eq_circleMap (chartAt ℂ (inftyPt hm hN ha₀ α))
        (chart_mem_maximalAtlas _) hρ_pos (infty_chartCircle_ball hm hN ha₀ α) t
      rwa [chartAt_inftyPt_apply_center] at h
    have hγb_eq : γb t = eb.symm (circleMap 0 (lam * ρ) t) := by
      have h := ClosedCurve.ofChartCircle_apply_eq_circleMap eb (chart_mem_maximalAtlas _)
        (mul_pos hlam_pos hρ_pos) hballb t
      rwa [chartAt_inftyPt_apply_center] at h
    set z := circleMap (0 : ℂ) ρ t
    have hlamz : circleMap (0 : ℂ) (lam * ρ) t = (lam : ℂ) * z := by simp [circleMap, z]; ring
    have hz_norm : ‖z‖ = ρ := by simp [z, abs_of_pos hρ_pos]
    have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
      ⟨mem_ball_zero_iff.mpr (hz_norm.symm ▸ hρ_lt), norm_ne_zero_iff.mp (hz_norm ▸ hρ_pos.ne')⟩
    have hlamz_mem : (lam : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
      ⟨mem_ball_zero_iff.mpr (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, hz_norm]
          exact hlamρ_lt),
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam_pos.ne') hz_mem.2⟩
    refine affineIncl_eq_of_zeta_wFun
      ((isAffineCurve_iff _).mp (deformClosedCurve_trace_subset γ₀ _ hb hclose)
        (ClosedCurve.apply_mem_trace _ (by simpa using ht)))
      (by rw [hγb_eq, hlamz]; exact chartAt_inftyPt_symm_mem_range α hlamz_mem) ?_ ?_
    · rw [zeta_deformClosedCurve γ₀ _ hb hclose ht, hγ₀_eq, hγb_eq, hlamz,
        chartAt_inftyPt_symm_zeta α hz_mem, chartAt_inftyPt_symm_zeta α hlamz_mem]
      change (R₀ : ℂ) / z ^ m₁ = (Rb : ℂ) / ((lam : ℂ) * z) ^ m₁
      rw [mul_pow, hlam_pow]
      have hRb0 : (Rb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRb_pos.ne'
      have hR₀0 : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀_pos.ne'
      have hzm0 : z ^ m₁ ≠ 0 := pow_ne_zero _ hz_mem.2
      field_simp [hRb0, hR₀0, hzm0]
    · rw [wFun_deformClosedCurve γ₀ _ hb hclose ht, hγ₀_eq, hγb_eq, hlamz,
        chartAt_inftyPt_symm_zeta α hz_mem, chartAt_inftyPt_symm_wFun α hz_mem,
        chartAt_inftyPt_symm_wFun α hlamz_mem, deformFactor_def, mul_zpow]
      have hrad : Complex.exp ((N : ℂ) / (m : ℂ) * Complex.log (Rb : ℂ)) *
          (lam : ℂ) ^ (-(N₁ : ℤ)) =
          Complex.exp ((N : ℂ) / (m : ℂ) * Complex.log (R₀ : ℂ)) := by
        have hratio_Nm : (N₁ : ℝ) / (m₁ : ℝ) = (N : ℝ) / (m : ℝ) := by
          have hmN : N₁ * m = N * m₁ := Nat.eq_of_mul_eq_mul_left hgcd_pos (by
            have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left m N)
            have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right m N)
            calc Nat.gcd m N * (N₁ * m) = (Nat.gcd m N * N₁) * m := by ring
              _ = N * m := by rw [h2]
              _ = N * (Nat.gcd m N * m₁) := by rw [h1]
              _ = Nat.gcd m N * (N * m₁) := by ring)
          rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hm₁_pos.ne') (Nat.cast_ne_zero.mpr hm.ne')]
          exact_mod_cast hmN
        have hlam_zpow : (lam : ℂ) ^ (-(N₁ : ℤ)) =
            Complex.exp (-((N : ℂ) / (m : ℂ)) * (Complex.log (Rb : ℂ) - Complex.log (R₀ : ℂ))) := by
          rw [zpow_neg, zpow_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
            ← Complex.ofReal_log hRb_pos.le, ← Complex.ofReal_log hR₀_pos.le]
          have hr : (lam ^ N₁)⁻¹ =
              Real.exp (-((N : ℝ) / (m : ℝ)) * (Real.log Rb - Real.log R₀)) := by
            rw [← Real.rpow_natCast, show lam = (Rb / R₀) ^ ((m₁ : ℝ)⁻¹) from rfl,
              ← Real.rpow_mul (div_pos hRb_pos hR₀_pos).le,
              ← Real.rpow_neg (div_pos hRb_pos hR₀_pos).le,
              Real.rpow_def_of_pos (div_pos hRb_pos hR₀_pos), Real.log_div hRb_pos.ne' hR₀_pos.ne']
            congr 1; rw [← hratio_Nm]; ring
          rw [hr, Complex.ofReal_exp]; push_cast; ring
        rw [hlam_zpow, ← Complex.exp_add]; congr 1; ring
      have hprod : (∏ k : Fin N, Complex.exp ((1 / (m : ℂ)) *
            Complex.log (1 - a₀ k / (R₀ : ℂ) * z ^ m₁))) *
          (∏ k : Fin N, Complex.exp ((1 / (m : ℂ)) *
            Complex.log (1 - (b k - a₀ k) / ((R₀ : ℂ) / z ^ m₁ - a₀ k)))) =
          ∏ k : Fin N, Complex.exp ((1 / (m : ℂ)) *
            Complex.log (1 - b k / (Rb : ℂ) * ((lam : ℂ) * z) ^ m₁)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [← Complex.exp_add, ← mul_add]
        have hx := hclose (γ₀ t) (γ₀.apply_mem_trace ht) k
        rw [hγ₀_eq, chartAt_inftyPt_symm_zeta α hz_mem] at hx
        have h1 : ‖1 - (1 - a₀ k / (R₀ : ℂ) * z ^ m₁)‖ < 1 := by
          rw [sub_sub_cancel, norm_mul, norm_div, Complex.norm_real,
            Real.norm_of_nonneg hR₀_pos.le, norm_pow]
          have hpow : ‖z‖ ^ m₁ < 1 := pow_lt_one₀ (norm_nonneg z) (hz_norm.symm ▸ hρ_lt) hm₁_pos.ne'
          calc ‖a₀ k‖ / R₀ * ‖z‖ ^ m₁ < 1 * 1 :=
                mul_lt_mul'' (norm_div_inftyRadius_lt_one a₀ k) hpow (by positivity) (by positivity)
            _ = 1 := one_mul 1
        have h2 : ‖1 - (1 - (b k - a₀ k) / ((R₀ : ℂ) / z ^ m₁ - a₀ k))‖ < 1 := by
          rw [sub_sub_cancel, norm_div]
          exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) hx)).mpr hx
        rw [← clog_mul_of_norm_one_sub_lt_one h1 h2]
        have harg : (1 - a₀ k / (R₀ : ℂ) * z ^ m₁) *
            (1 - (b k - a₀ k) / ((R₀ : ℂ) / z ^ m₁ - a₀ k)) =
            1 - b k / (Rb : ℂ) * ((lam : ℂ) * z) ^ m₁ := by
          have hR₀0 : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀_pos.ne'
          have hRb0 : (Rb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRb_pos.ne'
          have hzm0 : z ^ m₁ ≠ 0 := pow_ne_zero _ hz_mem.2
          have hden0 : (R₀ : ℂ) / z ^ m₁ - a₀ k ≠ 0 :=
            norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hx)
          have hfac1 : 1 - a₀ k / (R₀ : ℂ) * z ^ m₁ =
              ((R₀ : ℂ) / z ^ m₁ - a₀ k) * (z ^ m₁ / (R₀ : ℂ)) := by
            field_simp [hR₀0, hzm0]
          have hfac2 : 1 - (b k - a₀ k) / ((R₀ : ℂ) / z ^ m₁ - a₀ k) =
              ((R₀ : ℂ) / z ^ m₁ - b k) / ((R₀ : ℂ) / z ^ m₁ - a₀ k) := by
            rw [one_sub_div hden0]; ring
          rw [hfac1, hfac2, mul_pow, hlam_pow]
          calc ((R₀ : ℂ) / z ^ m₁ - a₀ k) * (z ^ m₁ / (R₀ : ℂ)) *
                (((R₀ : ℂ) / z ^ m₁ - b k) / ((R₀ : ℂ) / z ^ m₁ - a₀ k))
              = ((R₀ : ℂ) / z ^ m₁ - b k) * (z ^ m₁ / (R₀ : ℂ)) := by
                rw [mul_comm (((R₀ : ℂ) / z ^ m₁ - a₀ k)) (z ^ m₁ / (R₀ : ℂ)), mul_assoc,
                  mul_div_cancel₀ _ hden0]; ring
            _ = 1 - b k / (Rb : ℂ) * ((Rb : ℂ) / (R₀ : ℂ) * z ^ m₁) := by
                field_simp [hR₀0, hRb0, hzm0]
        rw [harg]
      dsimp only [m₁, N₁, R₀, Rb] at hrad hprod ⊢
      calc _ = Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) / (m : ℂ)) *
            Complex.exp ((N : ℂ) / (m : ℂ) * Complex.log (inftyRadius a₀ : ℂ)) *
            z ^ (-(↑(N / Nat.gcd m N) : ℤ)) *
            ((∏ k : Fin N, Complex.exp ((1 / (m : ℂ)) *
                Complex.log (1 - a₀ k / (inftyRadius a₀ : ℂ) * z ^ (m / Nat.gcd m N)))) *
              (∏ k : Fin N, Complex.exp ((1 / (m : ℂ)) *
                Complex.log (1 - (b k - a₀ k) /
                  ((inftyRadius a₀ : ℂ) / z ^ (m / Nat.gcd m N) - a₀ k))))) := by ring
        _ = Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) / (m : ℂ)) *
            (Complex.exp ((N : ℂ) / (m : ℂ) * Complex.log (inftyRadius b : ℂ)) *
              (lam : ℂ) ^ (-(↑(N / Nat.gcd m N) : ℤ))) *
            z ^ (-(↑(N / Nat.gcd m N) : ℤ)) *
            ∏ k : Fin N, Complex.exp ((1 / (m : ℂ)) *
              Complex.log (1 - b k / (inftyRadius b : ℂ) *
                ((lam : ℂ) * z) ^ (m / Nat.gcd m N))) := by
            rw [hprod, ← hrad]
        _ = _ := by ring
  rw [integral_congr_curve (by simp [γ₀, inftyChartCircle, γb])
    (by simp [γ₀, inftyChartCircle, γb]) hcurve_eq, omegaDiff_eq_superellipticForm]
  refine ClosedCurve.integral_ofChartCircle_eq_two_pi_I_mul_residue eb (chart_mem_maximalAtlas _)
    (mem_chart_source ℂ _) (mul_pos hlam_pos hρ_pos) hballb
    (meromorphicAt_superellipticForm _ _ _) ?_
  rintro y ⟨w, hw, rfl⟩
  rw [chartAt_inftyPt_apply_center] at hw
  obtain ⟨q, hq⟩ := chartAt_inftyPt_symm_mem_range (hm := hm) (hN := hN) (ha := hb) α
    ⟨Metric.closedBall_subset_ball hlamρ_lt hw.1, hw.2⟩
  rw [← hq]
  exact holomorphicAt_superellipticForm_affineIncl q _
    (by rw [← zeta_affineIncl (hm := hm) (hN := hN) (ha := hb) q]; exact zeta_ne_a_affineIncl q i)

/-- **Theorem 3 of Dragović–Gontsov–Shramchenko (`\label{polySchlesinger}`)**:
`polySchlesingerMatrix` solves the Schlesinger system on the configuration space of distinct
branch points `{a : Fin N → ℂ | Function.Injective a}`. -/
theorem isSchlesingerSolution_polySchlesingerMatrix (hm : 0 < m) (hN : 0 < N) (p : ℕ)
    (θ : Fin N → ℂ) {n : ℕ} (hcop : Nat.Coprime n m) (c : ℕ → ℂ) :
    IsSchlesingerSolution {a : Fin N → ℂ | Function.Injective a}
      (polySchlesingerMatrix m p θ n c) := by
  refine isSchlesingerSolution_of_local_agree fun a₀ ha₀ ↦ ?_
  let α : Fin (Nat.gcd m N) := ⟨0, Nat.gcd_pos_of_pos_left N hm⟩
  let γ₀ := inftyChartCircle hm hN ha₀ α
  let γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha₀) := fun d ↦
    Finsupp.single γ₀ (c d / (2 * Real.pi * Complex.I * inftyResidueFactor m N (d * n) α))
  have hγ_aff : ∀ d ∈ Finset.Icc 1 (p - 1), IsAffineCycle (γ d) := fun d _ ↦
    (isAffineCycle_iff _).mpr ((ComplexCycle.trace_single_subset γ₀ _).trans
      ((isAffineCurve_iff γ₀).mp (isAffineCurve_inftyChartCircle hm hN ha₀ α)))
  obtain ⟨D, B, hD_open, ha₀D, hD_inj, hD_close, _, hB_eq, hB_schl⟩ :=
    schlesingerMatrix_isSchlesingerSolution hm hN ha₀ p θ (n : ℤ) γ hγ_aff
  refine ⟨D ∩ Metric.ball a₀ (1 / 2), B, hD_open.inter Metric.isOpen_ball,
    ⟨ha₀D, Metric.mem_ball_self (by norm_num)⟩,
    (isSchlesingerSolution_iff _ _).mpr fun b hb ↦
      (isSchlesingerSolution_iff _ _).mp hB_schl b hb.1, fun b hb ↦ ?_⟩
  rw [hB_eq b hb.1 (hD_inj b hb.1) (hD_close b hb.1)]
  funext i'; ext k' l'
  rcases lt_trichotomy k' l' with hk'l' | rfl | hl'k'
  · set d := (l' : ℕ) - (k' : ℕ)
    have hd_mem : d ∈ Finset.Icc 1 (p - 1) :=
      Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt (Fin.lt_def.mp hk'l'), by omega⟩
    rw [polySchlesingerMatrix_apply_of_gt m p θ n c b i' hk'l',
      schlesingerMatrix_apply_of_gt hm hN (hD_inj b hb.1) p θ (n : ℤ) _ i' hk'l']
    simp only [d, hd_mem, ↓reduceDIte]
    rw [integral_deformComplexCycle_eq_sum]
    by_cases hc0 : c d = 0
    · have hγd0 : (γ d).support = ∅ := by simp [γ, hc0]
      have hlhs : (if (m / Nat.gcd m N) ∣ d then
          c d * inftyResiduePoly m b (d * n) (d * n * (N / Nat.gcd m N) / (m / Nat.gcd m N)) (b i')
        else 0) = 0 := by simp [hc0]
      rw [hlhs]
      exact (Finset.sum_eq_zero fun g _ ↦ by
        have hg : g.1 ∈ (∅ : Finset _) := hγd0 ▸ g.2
        exact absurd hg (Finset.notMem_empty _)).symm
    · have hcoeff_ne : c d / (2 * Real.pi * Complex.I * inftyResidueFactor m N (d * n) α) ≠ 0 :=
        div_ne_zero hc0 (mul_ne_zero two_pi_I_ne_zero (inftyResidueFactor_ne_zero hm (d * n) α))
      have hsupp : (γ d).support = {γ₀} := by simp [γ, Finsupp.support_single, hcoeff_ne]
      have hγ₀_mem : γ₀ ∈ (γ d).support := hsupp ▸ Finset.mem_singleton_self γ₀
      rw [Finset.sum_eq_single (⟨γ₀, hγ₀_mem⟩ : {g // g ∈ (γ d).support})
        (fun g _ hg ↦ (hg (Subtype.ext (Finset.mem_singleton.mp (hsupp ▸ g.2)))).elim)
        (fun h ↦ (h (Finset.mem_attach _ _)).elim)]
      dsimp only
      have hval_γ₀ : (γ d) γ₀ =
          c d / (2 * Real.pi * Complex.I * inftyResidueFactor m N (d * n) α) :=
        Finsupp.single_eq_same
      rw [hval_γ₀,
        deformClosedCurve_inftyChartCircle_integral hm hN ha₀ (hD_inj b hb.1) α hb.2 _ d n i']
      by_cases hdvd : (m / Nat.gcd m N) ∣ d
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h),
          residue_omegaDiff_inftyPt_of_dvd hm hN (hD_inj b hb.1) hcop d i' α hdvd]
        field_simp [two_pi_I_ne_zero, inftyResidueFactor_ne_zero hm (d * n) α]; rfl
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd),
          residue_omegaDiff_inftyPt_of_not_dvd hm hN (hD_inj b hb.1) hcop d i' α hdvd,
          mul_zero, mul_zero]
  · simp
  · simp [hl'k']

/-! #### Polynomial `polyR` and Corollary 10 (`\label{cor_rat1}`, Eq. `\label{Rj}`) -/

/-- The polynomial `R_j(z)` appearing in the upper-triangular matrix `M(z)` of Corollary 10
(Eq. `\label{Rj}`). -/
noncomputable def polyR {N : ℕ} (m : ℕ) (a : Fin N → ℂ) (n : ℕ) (c : ℕ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  if (m / Nat.gcd m N) ∣ j then
    -((m : ℂ) * c j / ((j : ℂ) * (n : ℂ))) *
      inftyResiduePoly m a (j * n) (j * n * (N / Nat.gcd m N) / (m / Nat.gcd m N)) z
  else 0

theorem polyR_def {N : ℕ} (m : ℕ) (a : Fin N → ℂ) (n : ℕ) (c : ℕ → ℂ) (j : ℕ) (z : ℂ) :
    polyR m a n c j z =
      if (m / Nat.gcd m N) ∣ j then
        -((m : ℂ) * c j / ((j : ℂ) * (n : ℂ))) *
          inftyResiduePoly m a (j * n) (j * n * (N / Nat.gcd m N) / (m / Nat.gcd m N)) z
      else 0 := by rfl

/-- Contour-integral evaluation in the proof of Corollary 10 (L976–993): integrating
`-(m / (j n)) (w^{jn} / (ζ - z)) dζ` over `(c_j / (2πi A_j^{(α)})) • γ_{∞_α}` yields `polyR`. -/
theorem polyR_eq_contourIntegral (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    {n : ℕ} (hcop : Nat.Coprime n m) (c : ℕ → ℂ) (j : ℕ) (z : ℂ) (α : Fin (Nat.gcd m N))
    (γ₀ : ClosedCurve (SuperellipticSurface hm hN ha))
    (hγ₀ : γ₀.integral (superellipticForm hm hN ha ((j : ℤ) * (n : ℤ)) z) =
      2 * Real.pi * Complex.I *
        (superellipticForm hm hN ha ((j : ℤ) * (n : ℤ)) z).residue (inftyPt hm hN ha α)) :
    -((m : ℂ) / ((j : ℂ) * (n : ℂ))) *
        ComplexCycle.integral (superellipticForm hm hN ha ((j : ℤ) * (n : ℤ)) z)
          (Finsupp.single γ₀
            (c j / (2 * Real.pi * Complex.I * inftyResidueFactor m N (j * n) α))) =
      polyR m a n c j z := by
  rw [ComplexCycle.integral_single, hγ₀, show ((j : ℤ) * (n : ℤ)) = ((j * n : ℕ) : ℤ) from
    (Nat.cast_mul j n).symm, polyR_def]
  by_cases hdvd : (m / Nat.gcd m N) ∣ j
  · simp only [hdvd, ↓reduceIte]
    rw [residue_superellipticForm_inftyPt_of_dvd (j * n) α z
      ((dvd_mul_div_gcd_iff hm hcop).mpr hdvd)]
    have hfac := inftyResidueFactor_ne_zero hm (j * n) α
    have hcancel : c j / (2 * Real.pi * Complex.I * inftyResidueFactor m N (j * n) α) *
        (2 * Real.pi * Complex.I * (inftyResidueFactor m N (j * n) α *
          inftyResiduePoly m a (j * n) (j * n * (N / Nat.gcd m N) / (m / Nat.gcd m N)) z)) =
        c j * inftyResiduePoly m a (j * n) (j * n * (N / Nat.gcd m N) / (m / Nat.gcd m N)) z := by
      field_simp [two_pi_I_ne_zero, hfac]
    rw [hcancel]; ring
  · simp only [hdvd, ↓reduceIte]
    rw [residue_superellipticForm_inftyPt_of_not_dvd (j * n) α z
      (mt (dvd_mul_div_gcd_iff hm hcop).mp hdvd), mul_zero, mul_zero, mul_zero]

/-- **Corollary 10 (`\label{cor_rat1}`)**: `Φ(z) = M(z) D(z)` with `M` built from `polyR` is a
fundamental solution to the Fuchsian system with polynomial Schlesinger matrices
`polySchlesingerMatrix` (generalized to all `p : ℕ` and all `gcd(m, N) ≥ 1`). -/
theorem isFundamentalFuchsianSolution_polyR (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) {n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n m)
    (p : ℕ) (θ : Fin N → ℂ) (c : ℕ → ℂ) (U : Set ℂ) (L : Fin N → ℂ → ℂ)
    (hU_ne : ∀ z ∈ U, ∀ i : Fin N, z ≠ a i)
    (hL_deriv : ∀ i : Fin N, ∀ z ∈ U, HasDerivAt (L i) (z - a i)⁻¹ z) :
    IsFundamentalFuchsianSolution a (polySchlesingerMatrix m p θ n c a) U
      (fun z ↦ upperTriangularM p (fun j ↦ polyR m a n c j z) * diagonalD L θ (n : ℤ) m p z) := by
  refine isFundamentalFuchsianSolution_of_local_cycles hm hN ha (Int.ofNat_ne_zero.mpr hn.ne')
    θ U L hU_ne hL_deriv _ _
    (fun i k l hlk ↦ polySchlesingerMatrix_apply_of_lt m p θ n c a i hlk)
    (fun i k ↦ polySchlesingerMatrix_apply_diag m p θ n c a i rfl) ?_
  intro z₀ _ d _
  let α : Fin (Nat.gcd m N) := ⟨0, Nat.gcd_pos_of_pos_left N hm⟩
  let M : ℝ := max (‖z₀‖ + 1) (∑ i : Fin N, ‖a i‖)
  obtain ⟨γ₀, htr, hgt, hint⟩ := exists_smallCircle_inftyPt hm hN ha α M
  let Γ : ComplexCycle (SuperellipticSurface hm hN ha) :=
    Finsupp.single γ₀ (c d / (2 * Real.pi * Complex.I * inftyResidueFactor m N (d * n) α))
  refine ⟨Γ, 1, one_pos,
    (isAffineCycle_iff Γ).mpr ((ComplexCycle.trace_single_subset γ₀ _).trans htr),
    fun w hw ↦ ?_, fun i k l hkl hsub ↦ ?_⟩
  · have hw_le : ‖w‖ ≤ M := by
      have hdist : ‖w - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - z₀) z₀
      exact le_trans (by linarith) (le_max_left _ _)
    refine ⟨?_, (polyR_eq_contourIntegral hm hN ha hcop c d w α γ₀ (hint _ hw_le)).symm⟩
    rintro ⟨P, hP, hPw⟩
    have := hgt P (ComplexCycle.trace_single_subset γ₀ _ hP); rw [hPw] at this; linarith
  · have hmat := polySchlesingerMatrix_eq_schlesingerMatrix_of_smallCircle hm hN ha p θ hcop c α γ₀
      (fun k' i' ↦ hint k' ((Finset.single_le_sum (fun j _ ↦ norm_nonneg (a j))
        (Finset.mem_univ i')).trans (le_max_right _ _)))
    rw [congrFun (congrFun (congrFun hmat i) k) l,
      schlesingerMatrix_apply_of_gt hm hN ha p θ (n : ℤ) _ i hkl, hsub]

/-! #### Example 11 (L995–1021) -/

/-- Explicit `B^{(0)}` in Example 11 (`p = 2, n = 1, m = 2, N = 2, θ = 1/4`). -/
theorem example11_polySchlesingerMatrix_zero (a : Fin 2 → ℂ) (c : ℕ → ℂ) :
    polySchlesingerMatrix 2 2 (fun _ : Fin 2 ↦ (1 / 4 : ℂ)) 1 c a 0 =
      !![(1 / 4 : ℂ), c 1 / 2 * (a 1 - a 0); 0, -(1 / 4 : ℂ)] := by
  have hgcd : Nat.gcd 2 2 = 2 := by decide
  ext k l; fin_cases k <;> fin_cases l
  · simp [exponent_def]
  · simp only [polySchlesingerMatrix_apply, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
      Nat.zero_lt_one, ↓reduceIte, Nat.sub_zero, mul_one, hgcd, Nat.div_self (by decide : 0 < 2),
      one_dvd, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [inftyResiduePoly_two_one]; push_cast; ring
  · simp
  · simp [exponent_def]; norm_num

/-- Explicit `B^{(1)}` in Example 11 (`p = 2, n = 1, m = 2, N = 2, θ = 1/4`). -/
theorem example11_polySchlesingerMatrix_one (a : Fin 2 → ℂ) (c : ℕ → ℂ) :
    polySchlesingerMatrix 2 2 (fun _ : Fin 2 ↦ (1 / 4 : ℂ)) 1 c a 1 =
      !![(1 / 4 : ℂ), c 1 / 2 * (a 0 - a 1); 0, -(1 / 4 : ℂ)] := by
  have hgcd : Nat.gcd 2 2 = 2 := by decide
  ext k l; fin_cases k <;> fin_cases l
  · simp [exponent_def]
  · simp only [polySchlesingerMatrix_apply, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
      Nat.zero_lt_one, ↓reduceIte, Nat.sub_zero, mul_one, hgcd, Nat.div_self (by decide : 0 < 2),
      one_dvd, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [inftyResiduePoly_two_one]; push_cast; ring
  · simp
  · simp [exponent_def]; norm_num

/-- Explicit `R_1(z) = c_1 (2 z - a_0 - a_1)` in Example 11. -/
theorem example11_polyR_one (a : Fin 2 → ℂ) (c : ℕ → ℂ) (z : ℂ) :
    polyR 2 a 1 c 1 z = c 1 * (2 * z - a 0 - a 1) := by
  rw [polyR_def]
  have hgcd : Nat.gcd 2 2 = 2 := by decide
  simp only [hgcd, Nat.div_self (by decide : 0 < 2), one_dvd, ↓reduceIte, mul_one]
  rw [inftyResiduePoly_two_one]; push_cast; ring

/-- Explicit `2 × 2` fundamental solution `Φ(z) = M(z) D(z)` in Example 11 (L1015–1018). -/
theorem example11_fundamentalSolution (a : Fin 2 → ℂ) (L : Fin 2 → ℂ → ℂ) (c : ℕ → ℂ) (z : ℂ) :
    let E := Complex.exp ((1 / 4 : ℂ) * L 0 z) * Complex.exp ((1 / 4 : ℂ) * L 1 z)
    upperTriangularM 2 (fun j ↦ polyR 2 a 1 c j z) *
        diagonalD L (fun _ : Fin 2 ↦ (1 / 4 : ℂ)) 1 2 2 z =
      !![E, c 1 * (2 * z - a 0 - a 1) / E; 0, 1 / E] := by
  intro E
  have hD0 : diagonalD L (fun _ : Fin 2 ↦ (1 / 4 : ℂ)) 1 2 2 z 0 0 = E := by
    simp [E, exponent_def, Fin.prod_univ_two]
  have hD1 : diagonalD L (fun _ : Fin 2 ↦ (1 / 4 : ℂ)) 1 2 2 z 1 1 = 1 / E := by
    simp only [diagonalD_apply_eq, exponent_def, Fin.prod_univ_two, Fin.val_one, Nat.cast_one,
      Int.cast_one, Nat.cast_ofNat, one_mul, E, one_div, mul_inv, ← Complex.exp_neg]
    congr 1 <;> (congr 1; ring)
  have hM01 : upperTriangularM 2 (fun j ↦ polyR 2 a 1 c j z) 0 1 =
      c 1 * (2 * z - a 0 - a 1) := by
    rw [upperTriangularM_apply_of_gt 2 _ (by decide : (0 : Fin 2) < 1)]
    simpa [partitionWeight_one] using example11_polyR_one a c z
  ext k l; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases k <;> fin_cases l
  · simpa [upperTriangularM_apply] using hD0
  · change upperTriangularM 2 (fun j ↦ polyR 2 a 1 c j z) 0 0 *
        diagonalD L (fun _ : Fin 2 ↦ (1 / 4 : ℂ)) 1 2 2 z 0 1 +
      upperTriangularM 2 (fun j ↦ polyR 2 a 1 c j z) 0 1 *
        diagonalD L (fun _ : Fin 2 ↦ (1 / 4 : ℂ)) 1 2 2 z 1 1 =
      c 1 * (2 * z - a 0 - a 1) / E
    rw [diagonalD_apply_ne _ _ _ _ _ _ (by decide : (0 : Fin 2) ≠ 1), hM01, hD1]; ring
  · simp
  · simpa [upperTriangularM_apply] using hD1

end PositiveN

end Papers.arxiv_2507_10692
