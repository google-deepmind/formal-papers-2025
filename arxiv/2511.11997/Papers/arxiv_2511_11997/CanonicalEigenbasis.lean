module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Foganholo Biazetto,
Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade, "Imitation Learning with
Safety and L2 Stability Certificates for Boundary Control of Reaction-Diffusion PDEs",
arXiv:2511.11997 (v1), https://arxiv.org/abs/2511.11997. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2511_11997.SturmLiouvilleLifting

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.SineSeries

/-!
# Canonical Sturm–Liouville Eigenbasis, Spectral Expansion, and Modal Summability

This module formalizes the analytical constant-diffusivity ($p \equiv 1$) Sturm–Liouville
eigenbasis of $L^2(0, 1)$, its spectral expansion and Parseval identity, boundary actuation
gains, tail $\ell^2$ summability properties, and numerical stability margins from Sections 2 and 5
of Paulo Henrique F. Biazetto, Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade,
*Imitation Learning with Safety and $L^2$ Stability Certificates for Boundary Control of
Reaction–Diffusion PDEs* (`arXiv:2511.11997v1`), proved in Lean under standard Lean axioms.

## Main declarations

- **Canonical eigenvalues, eigenfunctions, and modal actuation gains ($p \equiv 1$)**:
  - `Papers.«arxiv-2511.11997».canonicalEigenval`,
    `Papers.«arxiv-2511.11997».canonicalEigenval_strictMono`,
    `Papers.«arxiv-2511.11997».canonicalEigenval_pos`: $0$-indexed eigenvalues
    $\lambda_n = (n + \tfrac{1}{2})^2 \pi^2$, strict monotonicity, and positivity.
  - `Papers.«arxiv-2511.11997».canonicalEigenfun`, `Papers.«arxiv-2511.11997».canonicalLiftB`,
    `Papers.«arxiv-2511.11997».canonicalBeta`, `Papers.«arxiv-2511.11997».canonicalBeta_ne_zero`,
    `Papers.«arxiv-2511.11997».canonicalBeta_sq`: eigenfunctions
    $\Phi_n(x) = \sqrt{2}\cos((n + \tfrac{1}{2})\pi x)$, quadratic lifting profile
    $b(x) = -x^2$, nonzero modal gains $\beta_n = (-1)^n \sqrt{2}(n + \tfrac{1}{2})\pi$, and
    exact identity $\beta_n^2 = 2\lambda_n$.
  - `Papers.«arxiv-2511.11997».canonicalEigenfunH2`,
    `Papers.«arxiv-2511.11997».inSystemDomain_canonicalEigenfun`,
    `Papers.«arxiv-2511.11997».sturmLiouvilleOpH2_one_canonicalEigenfun`,
    `Papers.«arxiv-2511.11997».integral_canonicalEigenfun_mul`: $H^2(0, 1)$ domain membership,
    eigenvalue equation $-(1 \cdot \Phi_n')' = \lambda_n \Phi_n$, and $L^2(0, 1)$ orthonormality.
- **Complete Hilbert basis, spectral expansion, and Parseval identity**:
  - `Papers.«arxiv-2511.11997».canonicalEigenfunLp`,
    `Papers.«arxiv-2511.11997».canonicalHilbertBasis`,
    `Papers.«arxiv-2511.11997».coeFn_canonicalHilbertBasis`: complete orthonormal `HilbertBasis`
    of `L2UnitInterval`.
  - `Papers.«arxiv-2511.11997».hasSum_canonicalHilbertBasis`,
    `Papers.«arxiv-2511.11997».eq_inner_of_hasSum_canonicalHilbertBasis`,
    `Papers.«arxiv-2511.11997».hasSum_sq_inner_canonicalHilbertBasis`: spectral expansion
    $f = \sum_{n=0}^\infty \langle \Phi_n, f\rangle \Phi_n$, coefficient uniqueness, and Parseval
    norm identity $\|f\|_{L^2(0,1)}^2 = \sum_{n=0}^\infty \langle f, \Phi_n\rangle^2$.
  - `Papers.«arxiv-2511.11997».sturmLiouvilleOpOneLp`,
    `Papers.«arxiv-2511.11997».hasSum_sturmLiouvilleOp_one_eigenbasis`,
    `Papers.«arxiv-2511.11997».hasSum_sq_sturmLiouvilleOp_one_eigenbasis`: spectral operator
    action $\mathcal{A}u = \sum_{n=0}^\infty \lambda_n \langle \Phi_n, u\rangle \Phi_n$ and
    operator Parseval identity for $u \in D_{H^2}(\mathcal{A})$ ($p \equiv 1$).
- **Boundary effectiveness, resolvent summability, and benchmark mode margins**:
  - `Papers.«arxiv-2511.11997».modalControlCoeff_canonical_eq`: explicit identity matching
    `modalControlCoeff` with `canonicalBeta`.
  - `Papers.«arxiv-2511.11997».not_summable_canonicalBeta_sq`,
    `Papers.«arxiv-2511.11997».summable_canonicalBeta_div_eigenval_sq`: $\ell^2$ divergence of
    $(\beta_{k + n_0})_{k \ge 0}$ and $\ell^2$ convergence of
    $(\beta_{k + n_0} / (\lambda_{k + n_0} - q_c - \delta))_{k \ge 0}$.
  - `Papers.«arxiv-2511.11997».section5_unstable_modes`,
    `Papers.«arxiv-2511.11997».section5_stable_modes`,
    `Papers.«arxiv-2511.11997».section5_three_mode_stable`: certified open-loop instability of
    modes $n \in \{0, 1\}$ and stability margins $\delta = 5$ and $\delta = 0.1$ for $n \ge 2$ at
    $q_c = 24$.

## Source correspondence

- Section 2 (lines 227–233): `canonicalHilbertBasis`, `hasSum_canonicalHilbertBasis`,
  `eq_inner_of_hasSum_canonicalHilbertBasis`, `hasSum_sq_inner_canonicalHilbertBasis`,
  `sturmLiouvilleOpOneLp`, `hasSum_sturmLiouvilleOp_one_eigenbasis`,
  `hasSum_sq_sturmLiouvilleOp_one_eigenbasis`.
- Section 5 (`main.tex` lines 1350–1505): `canonicalEigenval`, `canonicalEigenval_strictMono`,
  `canonicalEigenval_pos`, `canonicalEigenfun`, `canonicalLiftB`, `canonicalBeta`,
  `canonicalBeta_ne_zero`, `canonicalBeta_sq`, `canonicalEigenfunH2`,
  `inSystemDomain_canonicalEigenfun`, `sturmLiouvilleOpH2_one_canonicalEigenfun`,
  `sturmLiouvilleOp_one_canonicalEigenfun`, `integral_canonicalEigenfun_mul`,
  `canonicalEigenfunLp`, `orthonormal_canonicalEigenfunLp`,
  `orthogonal_span_canonicalEigenfunLp_eq_bot`, `coeFn_canonicalHilbertBasis`,
  `modalControlCoeff_canonical_eq`, `not_summable_canonicalBeta_sq`,
  `summable_canonicalBeta_div_eigenval_sq`, `section5_unstable_modes`, `section5_stable_modes`,
  `section5_three_mode_stable`.
-/

public section

namespace Papers.arxiv_2511_11997

open MeasureTheory Set intervalIntegral
open scoped Real Interval

/-! ### Canonical Sturm–Liouville eigenvalues, eigenfunctions, and actuation gains -/

/-- Canonical $0$-indexed Sturm–Liouville eigenvalue
$\lambda_n = (n + \tfrac{1}{2})^2 \pi^2$ for constant unit diffusivity $p \equiv 1$. -/
noncomputable def canonicalEigenval (n : ℕ) : ℝ := ((n : ℝ) + 1 / 2) ^ 2 * Real.pi ^ 2

theorem canonicalEigenval_def (n : ℕ) :
    canonicalEigenval n = ((n : ℝ) + 1 / 2) ^ 2 * Real.pi ^ 2 := by rfl

/-- The canonical Sturm–Liouville eigenvalues $\lambda_n = (n + \tfrac{1}{2})^2 \pi^2$ are
strictly increasing in the mode index $n$. -/
theorem canonicalEigenval_strictMono : StrictMono canonicalEigenval := by
  intro n m hnm
  rw [canonicalEigenval_def, canonicalEigenval_def]
  have hcast : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hnm
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hsq : ((n : ℝ) + 1 / 2) ^ 2 < ((m : ℝ) + 1 / 2) ^ 2 :=
    sq_lt_sq' (by linarith) (by linarith)
  exact mul_lt_mul_of_pos_right hsq (sq_pos_of_pos Real.pi_pos)

/-- Every canonical Sturm–Liouville eigenvalue $\lambda_n$ is strictly positive. -/
theorem canonicalEigenval_pos (n : ℕ) : 0 < canonicalEigenval n := by
  rw [canonicalEigenval_def]
  positivity

/-- Canonical $0$-indexed normalized Sturm–Liouville eigenfunction
$\Phi_n(x) = \sqrt{2}\cos((n + \tfrac{1}{2})\pi x)$ for $p \equiv 1$. -/
noncomputable def canonicalEigenfun (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.cos (((n : ℝ) + 1 / 2) * Real.pi * x)

theorem canonicalEigenfun_def (n : ℕ) :
    canonicalEigenfun n =
      fun x ↦ Real.sqrt 2 * Real.cos (((n : ℝ) + 1 / 2) * Real.pi * x) := by rfl

@[simp, grind =]
theorem canonicalEigenfun_apply (n : ℕ) (x : ℝ) :
    canonicalEigenfun n x = Real.sqrt 2 * Real.cos (((n : ℝ) + 1 / 2) * Real.pi * x) := by rfl

/-- Canonical quadratic boundary-lifting profile $b(x) = -x^2$. -/
def canonicalLiftB (x : ℝ) : ℝ := -x ^ 2

theorem canonicalLiftB_def : canonicalLiftB = fun x ↦ -x ^ 2 := by rfl

@[simp, grind =]
theorem canonicalLiftB_apply (x : ℝ) : canonicalLiftB x = -x ^ 2 := by rfl

/-- Canonical modal boundary-control gain
$\beta_n = (-1)^n \sqrt{2}(n + \tfrac{1}{2})\pi$ for $p \equiv 1$. -/
noncomputable def canonicalBeta (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * Real.sqrt 2 * ((n : ℝ) + 1 / 2) * Real.pi

theorem canonicalBeta_def (n : ℕ) :
    canonicalBeta n = (-1 : ℝ) ^ n * Real.sqrt 2 * ((n : ℝ) + 1 / 2) * Real.pi := by rfl

/-- Exact quadratic relation $\beta_n^2 = 2\lambda_n$ between the canonical modal control gain
and the $n$-th eigenvalue. -/
theorem canonicalBeta_sq (n : ℕ) : (canonicalBeta n) ^ 2 = 2 * canonicalEigenval n := by
  rw [canonicalBeta_def, canonicalEigenval_def]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsign : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  calc
    ((-1 : ℝ) ^ n * Real.sqrt 2 * ((n : ℝ) + 1 / 2) * Real.pi) ^ 2 =
        ((-1 : ℝ) ^ n) ^ 2 * Real.sqrt 2 ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 * Real.pi ^ 2 := by ring
    _ = 2 * (((n : ℝ) + 1 / 2) ^ 2 * Real.pi ^ 2) := by rw [hsign, hsq2]; ring

/-- Every canonical modal boundary-control gain $\beta_n$ is nonzero, ensuring modal
controllability of each mode $n \in \mathbb{N}$. -/
theorem canonicalBeta_ne_zero (n : ℕ) : canonicalBeta n ≠ 0 := by
  intro hzero
  have hsq : (canonicalBeta n) ^ 2 = 0 := by rw [hzero, sq, mul_zero]
  linarith [canonicalBeta_sq n, canonicalEigenval_pos n]

private lemma hasDerivAt_canonicalEigenfun (n : ℕ) (x : ℝ) :
    HasDerivAt (canonicalEigenfun n)
      (-Real.sqrt 2 * (((n : ℝ) + 1 / 2) * Real.pi) *
        Real.sin (((n : ℝ) + 1 / 2) * Real.pi * x)) x := by
  set ω : ℝ := ((n : ℝ) + 1 / 2) * Real.pi
  have hlin : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by simpa using (hasDerivAt_id x).const_mul ω
  exact (((Real.hasDerivAt_cos (ω * x)).comp x hlin).const_mul (Real.sqrt 2)).congr_deriv (by ring)

private lemma deriv_canonicalEigenfun (n : ℕ) (x : ℝ) :
    deriv (canonicalEigenfun n) x =
      -Real.sqrt 2 * (((n : ℝ) + 1 / 2) * Real.pi) *
        Real.sin (((n : ℝ) + 1 / 2) * Real.pi * x) :=
  (hasDerivAt_canonicalEigenfun n x).deriv

/-- Regularity of each canonical eigenfunction $\Phi_n \in C^2(\mathbb{R})$. -/
theorem contDiff_canonicalEigenfun (n : ℕ) : ContDiff ℝ 2 (canonicalEigenfun n) := by
  rw [canonicalEigenfun_def]
  exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- Each canonical eigenfunction $\Phi_n(x) = \sqrt{2}\cos((n + \tfrac{1}{2})\pi x)$ satisfies
$\Phi_n'(0) = 0$ and $\Phi_n(1) = 0$. -/
theorem deriv_canonicalEigenfun_zero (n : ℕ) : deriv (canonicalEigenfun n) 0 = 0 := by
  rw [deriv_canonicalEigenfun]; simp

theorem canonicalEigenfun_one (n : ℕ) : canonicalEigenfun n 1 = 0 := by
  rw [canonicalEigenfun_apply,
    show ((n : ℝ) + 1 / 2) * Real.pi * 1 = (n : ℝ) * Real.pi + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
  simp

/-- Sobolev $H^2(0, 1)$ representative of the $n$-th canonical eigenfunction $\Phi_n$. -/
noncomputable def canonicalEigenfunH2 (n : ℕ) : IntervalH2 :=
  h2OfContDiffOn (contDiff_canonicalEigenfun n).contDiffOn

theorem h2ValRep_canonicalEigenfunH2 (n : ℕ) (x : Icc (0 : ℝ) 1) :
    h2ValRep (canonicalEigenfunH2 n) x = canonicalEigenfun n x.1 :=
  h2ValRep_h2OfContDiffOn (contDiff_canonicalEigenfun n).contDiffOn x

theorem h2Deriv1_canonicalEigenfunH2 (n : ℕ) :
    h2Deriv1 (canonicalEigenfunH2 n) = deriv (canonicalEigenfun n) 1 := by
  rw [canonicalEigenfunH2, h2Deriv1_h2OfContDiffOn]
  exact (hasDerivAt_canonicalEigenfun n 1).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.2 zero_le_one)) |>.trans
    (hasDerivAt_canonicalEigenfun n 1).deriv.symm

/-- Each canonical eigenfunction $\Phi_n$ belongs to the Sobolev $H^2(0, 1)$ Neumann–Dirichlet
system domain $D_{H^2}(\mathcal{A})$. -/
theorem inSystemDomain_canonicalEigenfun (n : ℕ) :
    InSystemDomain (canonicalEigenfunH2 n) := by
  refine inSystemDomain_h2OfContDiffOn (contDiff_canonicalEigenfun n).contDiffOn ?_
    (canonicalEigenfun_one n)
  exact ((hasDerivAt_canonicalEigenfun n 0).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))).trans
    (by simp)

/-- Each canonical eigenfunction satisfies the Sturm–Liouville eigenvalue equation
$-(1 \cdot \Phi_n')'(x) = \lambda_n \Phi_n(x)$ for all $x \in \mathbb{R}$. -/
theorem sturmLiouvilleOp_one_canonicalEigenfun (n : ℕ) (x : ℝ) :
    sturmLiouvilleOp (fun _ ↦ 1) (canonicalEigenfun n) x =
      canonicalEigenval n * canonicalEigenfun n x := by
  set ω : ℝ := ((n : ℝ) + 1 / 2) * Real.pi
  have hfun : (fun y ↦ (1 : ℝ) * deriv (canonicalEigenfun n) y) =
      fun y ↦ (-Real.sqrt 2 * ω) * Real.sin (ω * y) := by
    ext y; rw [one_mul, deriv_canonicalEigenfun]
  have hlin : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by simpa using (hasDerivAt_id x).const_mul ω
  have hsin : HasDerivAt (fun y : ℝ ↦ (-Real.sqrt 2 * ω) * Real.sin (ω * y))
      ((-Real.sqrt 2 * ω) * (Real.cos (ω * x) * ω)) x :=
    ((Real.hasDerivAt_sin (ω * x)).comp x hlin).const_mul (-Real.sqrt 2 * ω)
  rw [sturmLiouvilleOp_apply, hfun, hsin.deriv, canonicalEigenval_def, canonicalEigenfun_apply]
  simp only [ω]; ring

/-- Sobolev $H^2(0, 1)$ eigenvalue equation $\mathcal{A}\Phi_n = \lambda_n \Phi_n$ for $p \equiv 1$.
-/
theorem sturmLiouvilleOpH2_one_canonicalEigenfun (n : ℕ) :
    sturmLiouvilleOpH2 (p := fun _ ↦ (1 : ℝ)) contDiff_const (canonicalEigenfunH2 n) =
      canonicalEigenval n • h2ValLp (canonicalEigenfunH2 n) := by
  rw [canonicalEigenfunH2, sturmLiouvilleOpH2_h2OfContDiff contDiff_const
    (contDiff_canonicalEigenfun n), h2ValLp_h2OfContDiffOn]
  apply MeasureTheory.Lp.ext
  have h1 := (memLp_sturmLiouvilleOp_contDiff (p := fun _ ↦ (1 : ℝ)) contDiff_const
    (contDiff_canonicalEigenfun n)).coeFn_toLp
  have h2 := (memLp_unitIntervalMeasure_of_continuousOn
    (contDiff_canonicalEigenfun n).continuous.continuousOn).coeFn_toLp
  have hsm := Lp.coeFn_smul (canonicalEigenval n)
    ((memLp_unitIntervalMeasure_of_continuousOn
      (contDiff_canonicalEigenfun n).continuous.continuousOn).toLp (canonicalEigenfun n))
  refine h1.trans (Filter.EventuallyEq.trans ?_ (hsm.symm))
  refine Filter.EventuallyEq.trans ?_ (h2.const_smul (canonicalEigenval n)).symm
  filter_upwards with x
  exact sturmLiouvilleOp_one_canonicalEigenfun n x

/-- Orthonormality of the canonical eigenfunctions on $[0, 1]$:
$\int_0^1 \Phi_n(x) \Phi_m(x)\,dx = \delta_{nm}$. -/
theorem integral_canonicalEigenfun_mul (n m : ℕ) :
    ∫ x in (0 : ℝ)..1, canonicalEigenfun n x * canonicalEigenfun m x =
      if n = m then 1 else 0 := by
  split_ifs with hnm
  · subst hnm
    set ω : ℝ := ((n : ℝ) + 1 / 2) * Real.pi
    have hω_ne : 2 * ω ≠ 0 := by positivity
    let F : ℝ → ℝ := fun x ↦ x + Real.sin (2 * ω * x) / (2 * ω)
    have hF : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (canonicalEigenfun n x * canonicalEigenfun n x) x := by
      intro x _
      have hlin : HasDerivAt (fun y : ℝ ↦ 2 * ω * y) (2 * ω) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * ω)
      have hsin := ((Real.hasDerivAt_sin (2 * ω * x)).comp x hlin).div_const (2 * ω)
      refine ((hasDerivAt_id x).add hsin).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hω_ne, show 2 * ω * x = 2 * (ω * x) by ring,
        Real.cos_two_mul, canonicalEigenfun_apply]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination -Real.cos (ω * x) ^ 2 * hsq
    have hcont : Continuous (canonicalEigenfun n) :=
      (contDiff_canonicalEigenfun n).continuous
    have hint : IntervalIntegrable
        (fun x ↦ canonicalEigenfun n x * canonicalEigenfun n x) volume 0 1 :=
      (hcont.mul hcont).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    have hsin1 : Real.sin (2 * ω) = 0 := by
      have h2ω : 2 * ω = ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by
        simp only [ω, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
      rw [h2ω, Real.sin_nat_mul_pi]
    simp [F, hsin1]
  · have horth := sturmLiouvilleOpH2_eigenfun_orthogonal (p := fun _ ↦ (1 : ℝ)) contDiff_const
      (inSystemDomain_iff_inSturmLiouvilleDomain.mp (inSystemDomain_canonicalEigenfun n))
      (inSystemDomain_iff_inSturmLiouvilleDomain.mp (inSystemDomain_canonicalEigenfun m))
      (sturmLiouvilleOpH2_one_canonicalEigenfun n)
      (sturmLiouvilleOpH2_one_canonicalEigenfun m)
      (canonicalEigenval_strictMono.injective.ne hnm)
    have hvn : h2ValLp (canonicalEigenfunH2 n) =
        (memLp_unitIntervalMeasure_of_continuousOn
          (contDiff_canonicalEigenfun n).continuous.continuousOn).toLp (canonicalEigenfun n) :=
      h2ValLp_h2OfContDiffOn (contDiff_canonicalEigenfun n).contDiffOn
    have hvm : h2ValLp (canonicalEigenfunH2 m) =
        (memLp_unitIntervalMeasure_of_continuousOn
          (contDiff_canonicalEigenfun m).continuous.continuousOn).toLp (canonicalEigenfun m) :=
      h2ValLp_h2OfContDiffOn (contDiff_canonicalEigenfun m).contDiffOn
    rw [hvn, hvm, inner_toLp_unitIntervalMeasure] at horth
    exact horth

/-! ### Complete Hilbert basis, spectral expansion, and Parseval identity -/

private lemma integrableOn_evenReflect {g : ℝ → ℝ} (hg : MemLp g 2 unitIntervalMeasure) :
    IntegrableOn (fun x ↦ g |x|) (Ioc (-1) 1) volume := by
  rw [unitIntervalMeasure_def] at hg
  have hgi : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (hg.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).integrable
      one_le_two
  have hgi_neg : IntervalIntegrable (fun x : ℝ ↦ g (0 - x)) volume (-1) 0 := by
    simpa using (hgi.comp_sub_left 0).symm
  have hintL : IntervalIntegrable (fun x ↦ g |x|) volume (-1) 0 := by
    refine hgi_neg.congr fun x hx ↦ ?_
    rw [uIoc_of_le (by norm_num)] at hx
    rw [abs_of_nonpos hx.2, zero_sub]
  have hintR : IntervalIntegrable (fun x ↦ g |x|) volume 0 1 := by
    refine hgi.congr fun x hx ↦ ?_
    rw [uIoc_of_le zero_le_one] at hx
    rw [abs_of_pos hx.1]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (hintL.trans hintR)

private lemma integral_evenReflect_mul_continuous {g S : ℝ → ℝ}
    (hg : MemLp g 2 unitIntervalMeasure) (hS : Continuous S) :
    ∫ x in (-1 : ℝ)..1, g |x| * S x = ∫ y in (0 : ℝ)..1, g y * (S (-y) + S y) := by
  rw [unitIntervalMeasure_def] at hg
  have hgi : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (hg.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).integrable
      one_le_two
  have hgi_neg : IntervalIntegrable (fun x : ℝ ↦ g (0 - x)) volume (-1) 0 := by
    simpa using (hgi.comp_sub_left 0).symm
  have hintL : IntervalIntegrable (fun x ↦ g |x| * S x) volume (-1) 0 := by
    refine (hgi_neg.mul_continuousOn hS.continuousOn).congr fun x hx ↦ ?_
    rw [uIoc_of_le (by norm_num)] at hx
    change g (0 - x) * S x = g |x| * S x
    rw [abs_of_nonpos hx.2, zero_sub]
  have hintR : IntervalIntegrable (fun x ↦ g |x| * S x) volume 0 1 := by
    refine (hgi.mul_continuousOn hS.continuousOn).congr fun x hx ↦ ?_
    rw [uIoc_of_le zero_le_one] at hx
    change g x * S x = g |x| * S x
    rw [abs_of_pos hx.1]
  have hleft : (∫ x in (-1 : ℝ)..0, g |x| * S x) = ∫ y in (0 : ℝ)..1, g y * S (-y) := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun x ↦ g |x| * S x)
      (a := (0 : ℝ)) (b := 1) 0
    simp only [zero_sub, neg_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy; rw [abs_neg, abs_of_nonneg hy.1]
  have hright : (∫ x in (0 : ℝ)..1, g |x| * S x) = ∫ y in (0 : ℝ)..1, g y * S y := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy; rw [abs_of_nonneg hy.1]
  have hint1 : IntervalIntegrable (fun y ↦ g y * S (-y)) volume 0 1 :=
    hgi.mul_continuousOn (hS.comp continuous_neg).continuousOn
  have hint2 : IntervalIntegrable (fun y ↦ g y * S y) volume 0 1 :=
    hgi.mul_continuousOn hS.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hleft, hright,
    ← intervalIntegral.integral_add hint1 hint2]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

private lemma ae_eq_zero_of_forall_integral_canonicalEigenfun_eq_zero {g : ℝ → ℝ}
    (hg : MemLp g 2 unitIntervalMeasure)
    (horth : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, g x * canonicalEigenfun n x = 0) :
    g =ᵐ[unitIntervalMeasure] 0 := by
  have hcos : ∀ n : ℕ,
      ∫ x in (0 : ℝ)..1, g x * Real.cos (((n : ℝ) + 1 / 2) * Real.pi * x) = 0 := by
    intro n
    have hn := horth n
    have hrew : (∫ x in (0 : ℝ)..1, g x * canonicalEigenfun n x) =
        Real.sqrt 2 * ∫ x in (0 : ℝ)..1, g x * Real.cos (((n : ℝ) + 1 / 2) * Real.pi * x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [canonicalEigenfun_apply]; ring
    rw [hrew] at hn
    exact (mul_eq_zero.mp hn).resolve_left (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have hsin : ∀ k : ℕ, 0 < k → ∫ x in (-1 : ℝ)..1,
      g |x| * Real.sin ((k : ℝ) * Real.pi * (x - (-1)) / (1 - (-1))) = 0 := by
    intro k _
    let S : ℝ → ℝ := fun x ↦ Real.sin ((k : ℝ) * Real.pi * (x - (-1)) / (1 - (-1)))
    have hSc : Continuous S := Real.continuous_sin.comp
      ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _)
    rw [integral_evenReflect_mul_continuous hg hSc]
    have htrig : ∀ y : ℝ, S (-y) + S y =
        2 * Real.sin ((k : ℝ) * Real.pi / 2) * Real.cos ((k : ℝ) * Real.pi * y / 2) := fun y ↦ by
      have hhm : (k : ℝ) * Real.pi * (-y - (-1)) / (1 - (-1)) =
          (k : ℝ) * Real.pi / 2 - (k : ℝ) * Real.pi * y / 2 := by ring
      have hhp : (k : ℝ) * Real.pi * (y - (-1)) / (1 - (-1)) =
          (k : ℝ) * Real.pi / 2 + (k : ℝ) * Real.pi * y / 2 := by ring
      simp only [S, hhm, hhp, Real.sin_sub, Real.sin_add]; ring
    simp_rw [htrig]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hzero : Real.sin (2 * (m : ℝ) * Real.pi / 2) = 0 := by
        rw [show 2 * (m : ℝ) * Real.pi / 2 = (m : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi]
      simp [Nat.cast_mul, hzero]
    · have hfreq : ∀ y : ℝ, Real.cos (((2 * m + 1 : ℕ) : ℝ) * Real.pi * y / 2) =
          Real.cos (((m : ℝ) + 1 / 2) * Real.pi * y) := fun y ↦ by congr 1; push_cast; ring
      have hpull :
          (∫ y in (0 : ℝ)..1, g y * (2 * Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2) *
            Real.cos (((2 * m + 1 : ℕ) : ℝ) * Real.pi * y / 2))) =
          (2 * Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2)) *
            ∫ y in (0 : ℝ)..1, g y * Real.cos (((m : ℝ) + 1 / 2) * Real.pi * y) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ ↦ by rw [hfreq y]; ring
      rw [hpull, hcos m, mul_zero]
  have hae_Ioc := ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_left (by norm_num : (-1 : ℝ) ≤ 0))
    (TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (integrableOn_evenReflect hg) hsin)
  have hae_g_Ioc : g =ᵐ[volume.restrict (Ioc 0 1)] 0 := by
    filter_upwards [hae_Ioc, ae_restrict_mem measurableSet_Ioc] with x hx hxm
    rwa [abs_of_pos hxm.1] at hx
  rwa [unitIntervalMeasure_def, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- The $n$-th canonical eigenfunction viewed as an element of $L^2(0, 1)$. -/
noncomputable def canonicalEigenfunLp (n : ℕ) : L2UnitInterval :=
  (memLp_unitIntervalMeasure_of_continuousOn
    (contDiff_canonicalEigenfun n).continuous.continuousOn).toLp (canonicalEigenfun n)

theorem canonicalEigenfunLp_def (n : ℕ) :
    canonicalEigenfunLp n =
      (memLp_unitIntervalMeasure_of_continuousOn
        (contDiff_canonicalEigenfun n).continuous.continuousOn).toLp
        (canonicalEigenfun n) := by rfl

theorem h2ValLp_canonicalEigenfunH2 (n : ℕ) :
    h2ValLp (canonicalEigenfunH2 n) = canonicalEigenfunLp n := by
  rw [canonicalEigenfunLp_def]
  exact h2ValLp_h2OfContDiffOn (contDiff_canonicalEigenfun n).contDiffOn

/-- The canonical eigenfunctions form an orthonormal family in $L^2(0, 1)$. -/
theorem orthonormal_canonicalEigenfunLp : Orthonormal ℝ canonicalEigenfunLp := by
  rw [orthonormal_iff_ite]; intro n m
  rw [canonicalEigenfunLp_def, canonicalEigenfunLp_def, inner_toLp_unitIntervalMeasure,
    integral_canonicalEigenfun_mul]

/-- The linear span of the canonical eigenfunctions has trivial orthogonal complement in
$L^2(0, 1)$. -/
theorem orthogonal_span_canonicalEigenfunLp_eq_bot :
    (Submodule.span ℝ (Set.range canonicalEigenfunLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro G hG
  have horth : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, G x * canonicalEigenfun n x = 0 := fun n ↦ by
    have hin : @inner ℝ L2UnitInterval _ G (canonicalEigenfunLp n) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hG _ (Submodule.subset_span ⟨n, rfl⟩)
    have hG_lp : (Lp.memLp G).toLp G = G := Lp.toLp_coeFn G (Lp.memLp G)
    rwa [← hG_lp, canonicalEigenfunLp_def, inner_toLp_unitIntervalMeasure] at hin
  rw [Lp.ext_iff]
  exact (ae_eq_zero_of_forall_integral_canonicalEigenfun_eq_zero (Lp.memLp G) horth).trans
    (Lp.coeFn_zero ℝ 2 unitIntervalMeasure).symm

/-- Complete orthonormal Hilbert basis of $L^2(0, 1)$ formed by the canonical Sturm–Liouville
eigenfunctions $\Phi_n(x) = \sqrt{2}\cos((n + \tfrac{1}{2})\pi x)$ ($n \in \mathbb{N}$). -/
noncomputable def canonicalHilbertBasis : HilbertBasis ℕ ℝ L2UnitInterval :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_canonicalEigenfunLp
    orthogonal_span_canonicalEigenfunLp_eq_bot

theorem canonicalHilbertBasis_def :
    canonicalHilbertBasis =
      HilbertBasis.mkOfOrthogonalEqBot orthonormal_canonicalEigenfunLp
        orthogonal_span_canonicalEigenfunLp_eq_bot := by rfl

@[simp, grind =]
theorem canonicalHilbertBasis_apply (n : ℕ) :
    canonicalHilbertBasis n = canonicalEigenfunLp n := by
  rw [canonicalHilbertBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Almost-everywhere identification of the $n$-th `canonicalHilbertBasis` element with
`canonicalEigenfun n` on $[0, 1]$. -/
theorem coeFn_canonicalHilbertBasis (n : ℕ) :
    (canonicalHilbertBasis n : ℝ → ℝ) =ᵐ[unitIntervalMeasure] canonicalEigenfun n := by
  rw [canonicalHilbertBasis_apply, canonicalEigenfunLp_def]
  exact (memLp_unitIntervalMeasure_of_continuousOn
    (contDiff_canonicalEigenfun n).continuous.continuousOn).coeFn_toLp

/-- Spectral expansion in $L^2(0, 1)$ with respect to the canonical Sturm–Liouville basis: every
$f \in L^2(0, 1)$ equals the norm-convergent series
$\sum_{n=0}^\infty \langle \Phi_n, f\rangle_{L^2(0,1)} \Phi_n$. -/
theorem hasSum_canonicalHilbertBasis (f : L2UnitInterval) :
    HasSum
      (fun n : ℕ ↦ @inner ℝ L2UnitInterval _ (canonicalHilbertBasis n) f • canonicalHilbertBasis n)
      f := by
  have h := canonicalHilbertBasis.hasSum_repr f
  have hfun :
      (fun n : ℕ ↦
        @inner ℝ L2UnitInterval _ (canonicalHilbertBasis n) f • canonicalHilbertBasis n) =
      fun n : ℕ ↦ canonicalHilbertBasis.repr f n • canonicalHilbertBasis n := by
    ext n
    rw [canonicalHilbertBasis.repr_apply_apply]
  rwa [hfun]

/-- Uniqueness of spectral expansion coefficients in `canonicalHilbertBasis`: if
$f = \sum_{n=0}^\infty c_n \Phi_n$ in $L^2(0, 1)$, then $c_n = \langle \Phi_n, f\rangle_{L^2(0,1)}$
for every $n \in \mathbb{N}$. -/
theorem eq_inner_of_hasSum_canonicalHilbertBasis {f : L2UnitInterval} {c : ℕ → ℝ}
    (hc : HasSum (fun n : ℕ ↦ c n • canonicalHilbertBasis n) f) (n : ℕ) :
    c n = @inner ℝ L2UnitInterval _ (canonicalHilbertBasis n) f := by
  have h1 := (innerSL ℝ (canonicalHilbertBasis n)).hasSum hc
  have horth := orthonormal_iff_ite.mp canonicalHilbertBasis.orthonormal
  have hfun :
      (fun k : ℕ ↦ innerSL ℝ (canonicalHilbertBasis n) (c k • canonicalHilbertBasis k)) =
      fun k : ℕ ↦ if k = n then c n else 0 := by
    ext k
    simp only [innerSL_apply_apply, inner_smul_right, horth]
    by_cases hkn : k = n
    · subst hkn
      simp
    · have hnk : n ≠ k := Ne.symm hkn
      simp [hkn, hnk]
  rw [hfun, innerSL_apply_apply] at h1
  exact (hasSum_ite_eq n (c n)).unique h1

/-- Parseval identity on $L^2(0, 1)$ for the canonical Sturm–Liouville basis:
$\|f\|_{L^2(0,1)}^2 = \sum_{n=0}^\infty \langle f, \Phi_n\rangle_{L^2(0,1)}^2$. -/
theorem hasSum_sq_inner_canonicalHilbertBasis (f : L2UnitInterval) :
    HasSum (fun n : ℕ ↦ (@inner ℝ L2UnitInterval _ f (canonicalHilbertBasis n)) ^ 2)
      (‖f‖ ^ 2) := by
  have h := canonicalHilbertBasis.hasSum_inner_mul_inner f f
  have hterm :
      (fun n : ℕ ↦ (@inner ℝ L2UnitInterval _ f (canonicalHilbertBasis n)) ^ 2) =
      fun n : ℕ ↦ @inner ℝ L2UnitInterval _ f (canonicalHilbertBasis n) *
        @inner ℝ L2UnitInterval _ (canonicalHilbertBasis n) f := by
    ext n
    rw [real_inner_comm (canonicalHilbertBasis n) f, sq]
  rw [hterm, ← real_inner_self_eq_norm_sq]
  exact h

/-- Square-integrability of $\mathcal{A}u = -u''$ ($p \equiv 1$) on $[0, 1]$ for
$u \in D_{H^2}(\mathcal{A})$. -/
theorem memLp_sturmLiouvilleOp_one {u : IntervalH2} (_hu : InSystemDomain u) :
    MemLp (sturmLiouvilleOpH2Fun (fun _ ↦ 1) u) 2 unitIntervalMeasure :=
  memLp_sturmLiouvilleOpH2Fun contDiff_const u

/-- $L^2(0, 1)$ representative of $\mathcal{A}u = -u''$ for $u \in H^2(0, 1)$ ($p \equiv 1$). -/
noncomputable def sturmLiouvilleOpOneLp (u : IntervalH2) : L2UnitInterval :=
  sturmLiouvilleOpH2 (p := fun _ ↦ (1 : ℝ)) contDiff_const u

theorem sturmLiouvilleOpOneLp_def (u : IntervalH2) :
    sturmLiouvilleOpOneLp u = sturmLiouvilleOpH2 (p := fun _ ↦ (1 : ℝ)) contDiff_const u := by rfl

private lemma inner_sturmLiouvilleOpOneLp {u : IntervalH2} (hu : InSystemDomain u) (n : ℕ) :
    @inner ℝ L2UnitInterval _ (canonicalHilbertBasis n) (sturmLiouvilleOpOneLp u) =
      canonicalEigenval n *
        @inner ℝ L2UnitInterval _ (canonicalHilbertBasis n) (h2ValLp u) := by
  rw [canonicalHilbertBasis_apply, ← h2ValLp_canonicalEigenfunH2 n, sturmLiouvilleOpOneLp_def]
  have hsym := sturmLiouvilleOpH2_inner_symm (p := fun _ ↦ (1 : ℝ)) contDiff_const
    (inSystemDomain_iff_inSturmLiouvilleDomain.mp (inSystemDomain_canonicalEigenfun n))
    (inSystemDomain_iff_inSturmLiouvilleDomain.mp hu)
  rw [← hsym, sturmLiouvilleOpH2_one_canonicalEigenfun n, inner_smul_left]
  simp

/-- Spectral action identity for $p \equiv 1$: for every $u \in D_{H^2}(\mathcal{A})$,
$\mathcal{A}u = \sum_{n=0}^\infty \lambda_n \langle \Phi_n, u\rangle_{L^2(0,1)} \Phi_n$ in
$L^2(0, 1)$. -/
theorem hasSum_sturmLiouvilleOp_one_eigenbasis {u : IntervalH2} (hu : InSystemDomain u) :
    HasSum
      (fun n : ℕ ↦
        (canonicalEigenval n *
          @inner ℝ L2UnitInterval _ (canonicalHilbertBasis n) (h2ValLp u)) •
          canonicalHilbertBasis n)
      (sturmLiouvilleOpOneLp u) := by
  have hsum := hasSum_canonicalHilbertBasis (sturmLiouvilleOpOneLp u)
  simpa only [inner_sturmLiouvilleOpOneLp hu] using hsum

/-- Parseval identity for the operator norm $\|\mathcal{A}u\|_{L^2(0,1)}^2 =
\sum_{n=0}^\infty (\lambda_n \langle u, \Phi_n\rangle)^2$ when $u \in D_{H^2}(\mathcal{A})$ and
$p \equiv 1$. -/
theorem hasSum_sq_sturmLiouvilleOp_one_eigenbasis {u : IntervalH2} (hu : InSystemDomain u) :
    HasSum
      (fun n : ℕ ↦
        (canonicalEigenval n *
          @inner ℝ L2UnitInterval _ (h2ValLp u) (canonicalHilbertBasis n)) ^ 2)
      (‖sturmLiouvilleOpOneLp u‖ ^ 2) := by
  have hcoord : ∀ n : ℕ,
      @inner ℝ L2UnitInterval _ (sturmLiouvilleOpOneLp u) (canonicalHilbertBasis n) =
        canonicalEigenval n *
          @inner ℝ L2UnitInterval _ (h2ValLp u) (canonicalHilbertBasis n) := by
    intro n
    rw [real_inner_comm (canonicalHilbertBasis n) (sturmLiouvilleOpOneLp u),
      real_inner_comm (canonicalHilbertBasis n) (h2ValLp u),
      inner_sturmLiouvilleOpOneLp hu]
  simpa only [hcoord] using hasSum_sq_inner_canonicalHilbertBasis (sturmLiouvilleOpOneLp u)

/-! ### Boundary effectiveness, tail summability, and benchmark stability margins -/

/-- For $p \equiv 1$ and $b(x) = -x^2$, the modal control effectiveness coefficient of mode $n$
equals $\beta_n = (-1)^n \sqrt{2}(n + \tfrac{1}{2})\pi$ for every reaction coefficient $q_c$. -/
theorem modalControlCoeff_canonical_eq (qc : ℝ) (n : ℕ) :
    modalControlCoeff (canonicalEigenval n) qc
      (∫ x in (0 : ℝ)..1, canonicalLiftB x * canonicalEigenfun n x)
      (∫ x in (0 : ℝ)..1,
        liftingForcing (fun _ ↦ 1) qc canonicalLiftB x * canonicalEigenfun n x) =
      canonicalBeta n := by
  have hb_cd : ContDiff ℝ 2 canonicalLiftB := by
    rw [canonicalLiftB_def]; exact (contDiff_id.pow 2).neg
  have hb0 : derivWithin canonicalLiftB (Icc 0 1) 0 = 0 := by
    have hd : HasDerivAt canonicalLiftB 0 0 := by
      rw [canonicalLiftB_def]
      exact ((hasDerivAt_pow 2 (0 : ℝ)).neg).congr_deriv (by norm_num)
    exact hd.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))
  have heq := modalControlCoeff_eq_boundary (qc := qc) contDiff_const hb_cd.contDiffOn hb0 (by simp)
    (inSystemDomain_canonicalEigenfun n) (sturmLiouvilleOpH2_one_canonicalEigenfun n)
  have hcongr1 :
      (∫ x in (0 : ℝ)..1, canonicalLiftB x *
        h2ValRep (canonicalEigenfunH2 n) (projIcc 0 1 zero_le_one x)) =
      ∫ x in (0 : ℝ)..1, canonicalLiftB x * canonicalEigenfun n x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [h2ValRep_canonicalEigenfunH2 n, congrArg Subtype.val (projIcc_of_mem zero_le_one hx)]
  have hcongr2 :
      (∫ x in (0 : ℝ)..1, liftingForcing (fun _ ↦ 1) qc canonicalLiftB x *
        h2ValRep (canonicalEigenfunH2 n) (projIcc 0 1 zero_le_one x)) =
      ∫ x in (0 : ℝ)..1,
        liftingForcing (fun _ ↦ 1) qc canonicalLiftB x * canonicalEigenfun n x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [h2ValRep_canonicalEigenfunH2 n, congrArg Subtype.val (projIcc_of_mem zero_le_one hx)]
  rw [hcongr1, hcongr2, h2Deriv1_canonicalEigenfunH2, deriv_canonicalEigenfun] at heq
  rw [heq, canonicalBeta_def]
  have harg : ((n : ℝ) + 1 / 2) * Real.pi * 1 = (n : ℝ) * Real.pi + Real.pi / 2 := by ring
  rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  ring

/-- Unboundedness / non-square-summability of the boundary control coefficients: no tail
$(\beta_{k + n_0})_{k \ge 0}$ belongs to $\ell^2$. -/
theorem not_summable_canonicalBeta_sq (n₀ : ℕ) :
    ¬ Summable (fun k : ℕ ↦ (canonicalBeta (k + n₀)) ^ 2) := by
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  have hge_one : ∀ k : ℕ, (1 : ℝ) ≤ (canonicalBeta (k + n₀)) ^ 2 := by
    intro k
    rw [canonicalBeta_sq, canonicalEigenval_def]
    have hnn : (0 : ℝ) ≤ ((k + n₀ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk2 : (1 / 4 : ℝ) ≤ (((k + n₀ : ℕ) : ℝ) + 1 / 2) ^ 2 := by nlinarith
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith
  rcases (htend.eventually (gt_mem_nhds zero_lt_one)).exists with ⟨k, hk⟩
  linarith [hge_one k]

/-- Square-summability of the resolvent-weighted tail boundary coefficients
$(\beta_{k + n_0} / (\lambda_{k + n_0} - q_c - \delta))_{k \ge 0}$ whenever all modes $k \ge n_0$
satisfy the stability margin $-\lambda_k + q_c < -\delta$. -/
theorem summable_canonicalBeta_div_eigenval_sq {qc δ : ℝ} {n₀ : ℕ}
    (hstab : ∀ k ≥ n₀, -canonicalEigenval k + qc < -δ) :
    Summable (fun k : ℕ ↦
      (canonicalBeta (k + n₀) / (canonicalEigenval (k + n₀) - qc - δ)) ^ 2) := by
  set c : ℝ := qc + δ
  have hη : 0 < canonicalEigenval n₀ - c := by linarith [hstab n₀ le_rfl]
  set M : ℝ := max 1 (canonicalEigenval n₀ / (canonicalEigenval n₀ - c))
  have hlam_mono : ∀ k : ℕ, canonicalEigenval n₀ ≤ canonicalEigenval (k + n₀) := fun k ↦
    canonicalEigenval_strictMono.monotone (Nat.le_add_left n₀ k)
  have hlam_ge_sq : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 ≤ canonicalEigenval (k + n₀) := by
    intro k
    rw [canonicalEigenval_def]
    have hbase : (k + 1 : ℝ) ≤ (((k + n₀ : ℕ) : ℝ) + 1 / 2) * Real.pi := by
      have hk : (k + 1 : ℝ) / 2 ≤ ((k + n₀ : ℕ) : ℝ) + 1 / 2 := by push_cast; linarith
      have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      calc
        (k + 1 : ℝ) = ((k + 1 : ℝ) / 2) * 2 := by ring
        _ ≤ (((k + n₀ : ℕ) : ℝ) + 1 / 2) * Real.pi := by gcongr
    have hnn : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
    calc
      ((k + 1 : ℕ) : ℝ) ^ 2 = (k + 1 : ℝ) ^ 2 := by push_cast; ring
      _ ≤ ((((k + n₀ : ℕ) : ℝ) + 1 / 2) * Real.pi) ^ 2 := sq_le_sq' (by linarith) hbase
      _ = ((k + n₀ : ℕ) + 1 / 2 : ℝ) ^ 2 * Real.pi ^ 2 := by ring
  have hdom : Summable (fun k : ℕ ↦ (2 * M ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    Summable.mul_left (2 * M ^ 2)
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hdom
  set lamk : ℝ := canonicalEigenval (k + n₀)
  have hden_pos : 0 < lamk - c := by linarith [hstab (k + n₀) (Nat.le_add_left n₀ k)]
  have hlamk_pos : 0 < lamk := canonicalEigenval_pos (k + n₀)
  have hratio : lamk ≤ M * (lamk - c) := by
    rcases le_or_gt c 0 with hc | hc
    · calc
        lamk ≤ 1 * (lamk - c) := by linarith
        _ ≤ M * (lamk - c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hden_pos.le
    · have h0_le_k : canonicalEigenval n₀ ≤ lamk := hlam_mono k
      have hlin : lamk * (canonicalEigenval n₀ - c) ≤ canonicalEigenval n₀ * (lamk - c) := by
        nlinarith
      have hdiv : lamk ≤ (canonicalEigenval n₀ / (canonicalEigenval n₀ - c)) * (lamk - c) := by
        rwa [div_mul_eq_mul_div, le_div_iff₀ hη]
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hden_pos.le)
  have hstep1 : (canonicalBeta (k + n₀) / (lamk - qc - δ)) ^ 2 ≤ (2 * M ^ 2) / lamk := by
    have hsub : lamk - qc - δ = lamk - c := by simp [c]; ring
    rw [hsub, div_pow, canonicalBeta_sq, div_le_div_iff₀ (pow_pos hden_pos 2) hlamk_pos]
    have hsq_le : lamk ^ 2 ≤ (M * (lamk - c)) ^ 2 := pow_le_pow_left₀ hlamk_pos.le hratio 2
    nlinarith
  have hstep2 : (2 * M ^ 2) / lamk ≤ (2 * M ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity) (hlam_ge_sq k)) (by positivity)
  exact hstep1.trans hstep2

/-- For reaction parameter $q_c = 24$, the first two canonical modes ($n = 0$ and $n = 1$) have
strictly positive open-loop growth rates $-\lambda_n + 24 > 0$. -/
theorem section5_unstable_modes :
    -canonicalEigenval 0 + 24 > 0 ∧ -canonicalEigenval 1 + 24 > 0 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq : Real.pi ^ 2 < 3.15 ^ 2 := sq_lt_sq' (by linarith) hpi_lt
  rw [canonicalEigenval_def, canonicalEigenval_def]
  constructor <;> norm_num <;> linarith

/-- For reaction parameter $q_c = 24$ and stability margin $\delta = 5$, every canonical mode
$n \ge 2$ satisfies $-\lambda_n + 24 < -5$. -/
theorem section5_stable_modes : ∀ n ≥ 2, -canonicalEigenval n + 24 < -5 := by
  intro n hn
  rw [canonicalEigenval_def]
  have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_sq : (5 / 2 : ℝ) ^ 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hpi_sq : (3 : ℝ) ^ 2 < Real.pi ^ 2 :=
    sq_lt_sq' (by linarith [Real.pi_gt_three]) Real.pi_gt_three
  nlinarith

/-- For reaction parameter $q_c = 24$ and relaxed stability margin $\delta = 0.1$, every
canonical mode $n \ge 2$ (and hence every residual mode $n \ge 3$ in the three-mode augmented
design) satisfies $-\lambda_n + 24 < -1 / 10$. -/
theorem section5_three_mode_stable : ∀ n ≥ 2, -canonicalEigenval n + 24 < -(1 / 10 : ℝ) := by
  intro n hn
  linarith [section5_stable_modes n hn]

end Papers.arxiv_2511_11997
