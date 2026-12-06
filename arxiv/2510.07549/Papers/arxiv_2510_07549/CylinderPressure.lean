module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Qifan Chen, Zhongshu Xu, Jinjin Zhang, Dongbin Xiu, "Targeted Digital Twin via Flow
Map Learning and Its Application to Fluid Dynamics", arXiv:2510.07549 (v1),
https://arxiv.org/abs/2510.07549v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2510_07549.CylinderNavierStokes

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Flow Past a Circular Cylinder: Surface Pressure Fourier QoIs (`arXiv:2510.07549v1`)

Formalization of Section 4.2.2 of Qifan Chen, Zhongshu Xu, Jinjin Zhang, and Dongbin Xiu,
*Targeted Digital Twin via Flow Map Learning and Its Application to Fluid Dynamics*
(`arXiv:2510.07549v1`, `main.tex` lines 652–663, strictly before
`\end{document}`).

## Main declarations

* `Papers.arxiv_2510_07549.SurfacePressureExpansion`,
  `Papers.arxiv_2510_07549.SurfacePressureExpansion.eval`,
  `Papers.arxiv_2510_07549.SurfacePressureExpansion.continuous`: truncated Fourier series
  $P_S(\theta) = a_0 + \sum_{n=1}^N (a_n \cos(n\theta) + b_n \sin(n\theta))$ equipped with real
  vector-space structure and continuity on $\mathbb{R}$.
* `Papers.arxiv_2510_07549.surfacePressureLinearEquiv`,
  `Papers.arxiv_2510_07549.finrank_surfacePressureExpansion`,
  `Papers.arxiv_2510_07549.cylinderPressureModes`,
  `Papers.arxiv_2510_07549.cylinderPressureQoIDim_eq`,
  `Papers.arxiv_2510_07549.finrank_cylinderSurfacePressure`: linear isomorphism between
  truncated surface pressure expansions and $\mathbb{R}^{2N+1}$, giving dimension
  $2N + 1 = 61$ at $N = 30$.
* `Papers.arxiv_2510_07549.integral_cos_int_mul_neg_pi_pi`,
  `Papers.arxiv_2510_07549.integral_sin_int_mul_neg_pi_pi`,
  `Papers.arxiv_2510_07549.integral_cos_int_mul_sin_int_mul_neg_pi_pi`,
  `Papers.arxiv_2510_07549.integral_cos_succ_mul_cos_succ_neg_pi_pi`,
  `Papers.arxiv_2510_07549.integral_sin_succ_mul_sin_succ_neg_pi_pi`,
  `Papers.arxiv_2510_07549.integral_surfacePressure_eq_two_pi_mul_a0`,
  `Papers.arxiv_2510_07549.integral_surfacePressure_mul_cos_eq`,
  `Papers.arxiv_2510_07549.integral_surfacePressure_mul_sin_eq`: full-period trigonometric
  orthogonality relations on $[-\pi, \pi]$ and exact Fourier coefficient recovery identities.
* `Papers.arxiv_2510_07549.pressureDragCoeff_eq_pi_mul_a1`,
  `Papers.arxiv_2510_07549.pressureLiftCoeff_eq_pi_mul_b1`,
  `Papers.arxiv_2510_07549.case1QoIVector_surfacePressure_eq`: exact Fourier integrals
  $\int_{-\pi}^{\pi} P_S(\theta) \cos\theta\,d\theta = \pi a_1$ and
  $\int_{-\pi}^{\pi} P_S(\theta) \sin\theta\,d\theta = \pi b_1$, and compatibility with the
  Case 1 QoI vector $V = (-\pi a_1, -\pi b_1)^T$ (`main.tex` lines 631, 855).
* `Papers.arxiv_2510_07549.benchmarkSurfacePressure`,
  `Papers.arxiv_2510_07549.benchmarkSurfacePressure_qoi_witness`: non-degenerate $N = 30$
  ($\dim = 61$) surface pressure benchmark witness.

## Source correspondence

* Section 4.2.2 (`main.tex` lines 652–663):
  `Papers.arxiv_2510_07549.SurfacePressureExpansion`,
  `Papers.arxiv_2510_07549.surfacePressureLinearEquiv`,
  `Papers.arxiv_2510_07549.cylinderPressureModes`,
  `Papers.arxiv_2510_07549.cylinderPressureQoIDim_eq`,
  `Papers.arxiv_2510_07549.pressureDragCoeff_eq_pi_mul_a1`,
  `Papers.arxiv_2510_07549.pressureLiftCoeff_eq_pi_mul_b1`,
  `Papers.arxiv_2510_07549.case1QoIVector_surfacePressure_eq`,
  `Papers.arxiv_2510_07549.benchmarkSurfacePressure_qoi_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07549

open scoped Matrix

/-! ### 1. Truncated Surface Pressure Fourier Expansion -/

/-- Truncated Fourier series representation
$P_S(\theta) = a_0 + \sum_{n=1}^N \big(a_n \cos(n \theta) + b_n \sin(n \theta)\big)$
of the surface pressure distribution on the circular cylinder (`Eq. (29)`, `main.tex` line
656). Here `cosCoeff k` and `sinCoeff k` store $a_{k+1}$ and $b_{k+1}$ for $0 \le k < N$. -/
@[ext]
structure SurfacePressureExpansion (N : ℕ) where
  /-- Mean surface pressure coefficient $a_0$. -/
  a0 : ℝ
  /-- Cosine Fourier mode amplitudes $(a_1, \dots, a_N)$ indexed by `k : Fin N`
  (frequency $k + 1$). -/
  cosCoeff : Fin N → ℝ
  /-- Sine Fourier mode amplitudes $(b_1, \dots, b_N)$ indexed by `k : Fin N`
  (frequency $k + 1$). -/
  sinCoeff : Fin N → ℝ

/-- Evaluation $P_S(\theta) = a_0 + \sum_{k=0}^{N-1} (a_{k+1} \cos((k+1)\theta) +
b_{k+1} \sin((k+1)\theta))$ of a truncated surface pressure expansion. -/
@[expose] def SurfacePressureExpansion.eval {N : ℕ} (P : SurfacePressureExpansion N) (θ : ℝ) : ℝ :=
  P.a0 + ∑ k : Fin N,
    (P.cosCoeff k * Real.cos (((k : ℝ) + 1) * θ) +
     P.sinCoeff k * Real.sin (((k : ℝ) + 1) * θ))

@[nolint defsWithUnderscore]
instance (N : ℕ) : CoeFun (SurfacePressureExpansion N) (fun _ ↦ ℝ → ℝ) where
  coe := SurfacePressureExpansion.eval

theorem SurfacePressureExpansion.eval_def {N : ℕ} (P : SurfacePressureExpansion N) (θ : ℝ) :
    P.eval θ = P.a0 + ∑ k : Fin N,
      (P.cosCoeff k * Real.cos (((k : ℝ) + 1) * θ) +
       P.sinCoeff k * Real.sin (((k : ℝ) + 1) * θ)) := rfl

@[simp, grind =]
theorem SurfacePressureExpansion.eval_apply {N : ℕ} (P : SurfacePressureExpansion N) (θ : ℝ) :
    P θ = P.a0 + ∑ k : Fin N,
      (P.cosCoeff k * Real.cos (((k : ℝ) + 1) * θ) +
       P.sinCoeff k * Real.sin (((k : ℝ) + 1) * θ)) := rfl

/-- Continuity of the trigonometric polynomial $P_S(\theta)$ on $\mathbb{R}$. -/
theorem SurfacePressureExpansion.continuous {N : ℕ} (P : SurfacePressureExpansion N) :
    Continuous (fun θ ↦ P θ) := by
  simp only [SurfacePressureExpansion.eval_apply P]
  fun_prop

@[nolint defsWithUnderscore]
instance (N : ℕ) : Zero (SurfacePressureExpansion N) where
  zero := ⟨0, 0, 0⟩

@[nolint defsWithUnderscore]
instance (N : ℕ) : Add (SurfacePressureExpansion N) where
  add P Q := ⟨P.a0 + Q.a0, P.cosCoeff + Q.cosCoeff, P.sinCoeff + Q.sinCoeff⟩

@[nolint defsWithUnderscore]
instance (N : ℕ) : Neg (SurfacePressureExpansion N) where
  neg P := ⟨-P.a0, -P.cosCoeff, -P.sinCoeff⟩

@[nolint defsWithUnderscore]
instance (N : ℕ) : Sub (SurfacePressureExpansion N) where
  sub P Q := ⟨P.a0 - Q.a0, P.cosCoeff - Q.cosCoeff, P.sinCoeff - Q.sinCoeff⟩

@[nolint defsWithUnderscore]
instance (N : ℕ) : SMul ℝ (SurfacePressureExpansion N) where
  smul c P := ⟨c * P.a0, c • P.cosCoeff, c • P.sinCoeff⟩

@[simp] theorem SurfacePressureExpansion.zero_a0 (N : ℕ) :
    (0 : SurfacePressureExpansion N).a0 = 0 := rfl

@[simp] theorem SurfacePressureExpansion.zero_cosCoeff (N : ℕ) :
    (0 : SurfacePressureExpansion N).cosCoeff = 0 := rfl

@[simp] theorem SurfacePressureExpansion.zero_sinCoeff (N : ℕ) :
    (0 : SurfacePressureExpansion N).sinCoeff = 0 := rfl

@[simp] theorem SurfacePressureExpansion.add_a0 {N : ℕ} (P Q : SurfacePressureExpansion N) :
    (P + Q).a0 = P.a0 + Q.a0 := rfl

@[simp] theorem SurfacePressureExpansion.add_cosCoeff {N : ℕ} (P Q : SurfacePressureExpansion N) :
    (P + Q).cosCoeff = P.cosCoeff + Q.cosCoeff := rfl

@[simp] theorem SurfacePressureExpansion.add_sinCoeff {N : ℕ} (P Q : SurfacePressureExpansion N) :
    (P + Q).sinCoeff = P.sinCoeff + Q.sinCoeff := rfl

@[simp] theorem SurfacePressureExpansion.neg_a0 {N : ℕ} (P : SurfacePressureExpansion N) :
    (-P).a0 = -P.a0 := rfl

@[simp] theorem SurfacePressureExpansion.neg_cosCoeff {N : ℕ} (P : SurfacePressureExpansion N) :
    (-P).cosCoeff = -P.cosCoeff := rfl

@[simp] theorem SurfacePressureExpansion.neg_sinCoeff {N : ℕ} (P : SurfacePressureExpansion N) :
    (-P).sinCoeff = -P.sinCoeff := rfl

@[simp] theorem SurfacePressureExpansion.sub_a0 {N : ℕ} (P Q : SurfacePressureExpansion N) :
    (P - Q).a0 = P.a0 - Q.a0 := rfl

@[simp] theorem SurfacePressureExpansion.sub_cosCoeff {N : ℕ} (P Q : SurfacePressureExpansion N) :
    (P - Q).cosCoeff = P.cosCoeff - Q.cosCoeff := rfl

@[simp] theorem SurfacePressureExpansion.sub_sinCoeff {N : ℕ} (P Q : SurfacePressureExpansion N) :
    (P - Q).sinCoeff = P.sinCoeff - Q.sinCoeff := rfl

@[simp] theorem SurfacePressureExpansion.smul_a0 {N : ℕ} (c : ℝ) (P : SurfacePressureExpansion N) :
    (c • P).a0 = c * P.a0 := rfl

@[simp] theorem SurfacePressureExpansion.smul_cosCoeff {N : ℕ} (c : ℝ)
    (P : SurfacePressureExpansion N) : (c • P).cosCoeff = c • P.cosCoeff := rfl

@[simp] theorem SurfacePressureExpansion.smul_sinCoeff {N : ℕ} (c : ℝ)
    (P : SurfacePressureExpansion N) : (c • P).sinCoeff = c • P.sinCoeff := rfl

@[nolint defsWithUnderscore]
instance (N : ℕ) : AddCommGroup (SurfacePressureExpansion N) where
  add_assoc P Q R := by ext <;> simp [add_assoc]
  zero_add P := by ext <;> simp
  add_zero P := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel P := by ext <;> simp
  add_comm P Q := by ext <;> simp [add_comm]
  sub_eq_add_neg P Q := by ext <;> simp [sub_eq_add_neg]

@[nolint defsWithUnderscore]
instance (N : ℕ) : Module ℝ (SurfacePressureExpansion N) where
  one_smul P := by ext <;> simp
  mul_smul a b P := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a P Q := by ext <;> simp [mul_add]
  add_smul a b P := by ext <;> simp [add_mul]
  zero_smul P := by ext <;> simp

/-! ### 2. Linear Isomorphism with $\mathbb{R}^{2N+1}$ and Mode Dimension -/

/-- Linear equivalence between truncated surface-pressure Fourier expansions of degree $N$ and the
Case 2 QoI vector $V = (a_0, a_1, \dots, a_N, b_1, \dots, b_N) \in \mathbb{R}^{2N+1}$
(`main.tex` line 661). -/
@[expose] def surfacePressureLinearEquiv (N : ℕ) :
    SurfacePressureExpansion N ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * N + 1)) where
  toFun P := WithLp.toLp 2 fun i : Fin (2 * N + 1) ↦
    if h0 : (i : ℕ) = 0 then P.a0
    else if h1 : (i : ℕ) ≤ N then P.cosCoeff ⟨(i : ℕ) - 1, by omega⟩
    else P.sinCoeff ⟨(i : ℕ) - (N + 1), by omega⟩
  invFun v :=
    { a0 := v ⟨0, Nat.zero_lt_succ (2 * N)⟩
      cosCoeff := fun k ↦ v ⟨1 + (k : ℕ), by omega⟩
      sinCoeff := fun k ↦ v ⟨N + 1 + (k : ℕ), by omega⟩ }
  left_inv P := by
    ext
    · simp
    · rename_i k
      have hk1 : 1 + (k : ℕ) ≤ N := by omega
      simp [hk1]
    · rename_i k
      have hk1 : ¬(N + 1 + (k : ℕ) ≤ N) := by omega
      have hksub : N + 1 + (k : ℕ) - (N + 1) = (k : ℕ) := by omega
      simp [hk1, hksub]
  right_inv v := by
    ext i
    change (if h0 : (i : ℕ) = 0 then v ⟨0, Nat.zero_lt_succ (2 * N)⟩
      else if h1 : (i : ℕ) ≤ N then v ⟨1 + ((i : ℕ) - 1), by omega⟩
      else v ⟨N + 1 + ((i : ℕ) - (N + 1)), by omega⟩) = v i
    by_cases h0 : (i : ℕ) = 0
    · rw [dite_eq_left h0]
      exact congrArg v (Fin.ext (by dsimp only; omega))
    · by_cases h1 : (i : ℕ) ≤ N
      · rw [dite_eq_right h0, dite_eq_left h1]
        exact congrArg v (Fin.ext (by dsimp only; omega))
      · rw [dite_eq_right h0, dite_eq_right h1]
        exact congrArg v (Fin.ext (by dsimp only; omega))
  map_add' P Q := by
    ext i
    change (if h0 : (i : ℕ) = 0 then P.a0 + Q.a0
      else if h1 : (i : ℕ) ≤ N then P.cosCoeff ⟨(i : ℕ) - 1, _⟩ + Q.cosCoeff _
      else P.sinCoeff _ + Q.sinCoeff _) =
      (if h0 : (i : ℕ) = 0 then P.a0 else if h1 : (i : ℕ) ≤ N then P.cosCoeff _ else P.sinCoeff _) +
      (if h0 : (i : ℕ) = 0 then Q.a0 else if h1 : (i : ℕ) ≤ N then Q.cosCoeff _ else Q.sinCoeff _)
    split_ifs <;> rfl
  map_smul' c P := by
    ext i
    change (if h0 : (i : ℕ) = 0 then c * P.a0
      else if h1 : (i : ℕ) ≤ N then c * P.cosCoeff ⟨(i : ℕ) - 1, _⟩
      else c * P.sinCoeff _) =
      c * (if h0 : (i : ℕ) = 0 then P.a0
        else if h1 : (i : ℕ) ≤ N then P.cosCoeff _ else P.sinCoeff _)
    split_ifs <;> rfl

@[simp, grind =]
theorem surfacePressureLinearEquiv_apply_zero (N : ℕ) (P : SurfacePressureExpansion N) :
    (surfacePressureLinearEquiv N P) (0 : Fin (2 * N + 1)) = P.a0 := by
  refine Eq.trans ?_ (rfl : P.a0 = P.a0)
  simp [surfacePressureLinearEquiv]

@[simp, grind =]
theorem surfacePressureLinearEquiv_apply_cos (N : ℕ) (P : SurfacePressureExpansion N)
    (k : Fin N) :
    (surfacePressureLinearEquiv N P) ⟨1 + (k : ℕ), by omega⟩ = P.cosCoeff k := by
  have hk1 : 1 + (k : ℕ) ≤ N := by omega
  refine Eq.trans ?_ (rfl : P.cosCoeff k = P.cosCoeff k)
  simp [surfacePressureLinearEquiv, hk1]

@[simp, grind =]
theorem surfacePressureLinearEquiv_apply_sin (N : ℕ) (P : SurfacePressureExpansion N)
    (k : Fin N) :
    (surfacePressureLinearEquiv N P) ⟨N + 1 + (k : ℕ), by omega⟩ = P.sinCoeff k := by
  have hk1 : ¬(N + 1 + (k : ℕ) ≤ N) := by omega
  have hksub : N + 1 + (k : ℕ) - (N + 1) = (k : ℕ) := by omega
  refine Eq.trans ?_ (rfl : P.sinCoeff k = P.sinCoeff k)
  simp [surfacePressureLinearEquiv, hk1, hksub]

/-- Dimension $\dim_{\mathbb{R}} \mathrm{SurfacePressureExpansion}(N) = 2N + 1$. -/
theorem finrank_surfacePressureExpansion (N : ℕ) :
    Module.finrank ℝ (SurfacePressureExpansion N) = 2 * N + 1 := by
  rw [(surfacePressureLinearEquiv N).finrank_eq, finrank_euclideanSpace_fin]

/-- Number of Fourier modes $N = 30$ selected to resolve the cylinder surface pressure in Case 2
(`main.tex` line 658). -/
@[expose] def cylinderPressureModes : ℕ := 30

theorem cylinderPressureModes_def : cylinderPressureModes = 30 := rfl

@[simp, grind =]
theorem cylinderPressureModes_eq : cylinderPressureModes = 30 := rfl

/-- Total dimension $2 N + 1 = 61$ of the Case 2 surface-pressure QoI vector at $N = 30$
(`main.tex` lines 658–662). -/
theorem cylinderPressureQoIDim_eq : 2 * cylinderPressureModes + 1 = 61 := rfl

/-- Real dimension of `SurfacePressureExpansion cylinderPressureModes` is $61$. -/
theorem finrank_cylinderSurfacePressure :
    Module.finrank ℝ (SurfacePressureExpansion cylinderPressureModes) = 61 := by
  rw [finrank_surfacePressureExpansion, cylinderPressureQoIDim_eq]

/-! ### 3. Trigonometric Orthogonality and Fourier Mode Projections on $[-\pi, \pi]$ -/

private lemma intervalIntegral_neg_pi_pi_even {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_even : ∀ θ, f (-θ) = f θ) :
    ∫ θ in (-Real.pi)..Real.pi, f θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, f θ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (-Real.pi) 0)
    (hf_cont.intervalIntegrable 0 Real.pi)]
  have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := 0) f
  simp only [neg_zero, neg_neg] at hcomp
  have hleft : ∫ θ in (-Real.pi)..0, f θ = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun θ _ ↦ (hf_even θ).symm
  rw [hleft, two_mul]

private lemma intervalIntegral_neg_pi_pi_odd {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_odd : ∀ θ, f (-θ) = -f θ) :
    ∫ θ in (-Real.pi)..Real.pi, f θ = 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (-Real.pi) 0)
    (hf_cont.intervalIntegrable 0 Real.pi)]
  have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := 0) f
  simp only [neg_zero, neg_neg] at hcomp
  have hleft : ∫ θ in (-Real.pi)..0, f θ = - ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    rw [← hcomp, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ by linarith [hf_odd θ]
  rw [hleft, neg_add_cancel]

section
open TauCeti

/-- Full-period cosine integral $\int_{-\pi}^{\pi} \cos(k \theta)\,d\theta = 2\pi \delta_{k,0}$
for any integer frequency $k \in \mathbb{Z}$, deduced from `TauCeti.integral_cos_int_mul`. -/
theorem integral_cos_int_mul_neg_pi_pi (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * θ) =
      if k = 0 then 2 * Real.pi else 0 := by
  rw [intervalIntegral_neg_pi_pi_even (by fun_prop) (fun θ ↦ by
    rw [mul_neg, Real.cos_neg])]
  rw [integral_cos_int_mul k]
  split_ifs <;> ring

end

/-- Full-period sine integral $\int_{-\pi}^{\pi} \sin(k \theta)\,d\theta = 0$ for any integer
frequency $k \in \mathbb{Z}$. -/
theorem integral_sin_int_mul_neg_pi_pi (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * θ) = 0 :=
  intervalIntegral_neg_pi_pi_odd (by fun_prop) (fun θ ↦ by
    rw [mul_neg, Real.sin_neg])

/-- Full-period cosine–sine orthogonality
$\int_{-\pi}^{\pi} \cos(m \theta) \sin(n \theta)\,d\theta = 0$ for all $m, n \in \mathbb{Z}$. -/
theorem integral_cos_int_mul_sin_int_mul_neg_pi_pi (m n : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) = 0 :=
  intervalIntegral_neg_pi_pi_odd (by fun_prop) (fun θ ↦ by
    rw [mul_neg, mul_neg, Real.cos_neg, Real.sin_neg, mul_neg])

/-- Full-period cosine–cosine orthogonality
$\int_{-\pi}^{\pi} \cos((m+1)\theta) \cos((n+1)\theta)\,d\theta = \pi \delta_{m,n}$ for
$m, n \in \mathbb{N}$, deduced from `TauCeti.integral_cos_int_mul`. -/
theorem integral_cos_succ_mul_cos_succ_neg_pi_pi (m n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi,
        Real.cos (((m : ℝ) + 1) * θ) * Real.cos (((n : ℝ) + 1) * θ) =
      if m = n then Real.pi else 0 := by
  have hprod (θ : ℝ) :
      Real.cos (((m : ℝ) + 1) * θ) * Real.cos (((n : ℝ) + 1) * θ) =
        Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) / 2 +
        Real.cos ((((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * θ) / 2 := by
    have h2 :
        2 * Real.cos (((m : ℝ) + 1) * θ) * Real.cos (((n : ℝ) + 1) * θ) =
          Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) +
          Real.cos ((((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * θ) := by
      rw [Real.two_mul_cos_mul_cos]
      push_cast
      ring_nf
    linarith
  simp_rw [hprod]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_int_mul_neg_pi_pi, integral_cos_int_mul_neg_pi_pi]
  have hplus : ((m : ℤ) + (n : ℤ) + 2) ≠ 0 := by omega
  have hminus : ((m : ℤ) - (n : ℤ) = 0) ↔ m = n := by omega
  rw [ite_eq_right hplus, zero_div, add_zero, if_congr hminus rfl rfl]
  split_ifs <;> ring

/-- Full-period sine–sine orthogonality
$\int_{-\pi}^{\pi} \sin((m+1)\theta) \sin((n+1)\theta)\,d\theta = \pi \delta_{m,n}$ for
$m, n \in \mathbb{N}$, deduced from `TauCeti.integral_sin_int_mul_mul_sin_int_mul`. -/
theorem integral_sin_succ_mul_sin_succ_neg_pi_pi (m n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi,
        Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) =
      if m = n then Real.pi else 0 := by
  have heven : ∀ θ,
      Real.sin (((m : ℝ) + 1) * (-θ)) * Real.sin (((n : ℝ) + 1) * (-θ)) =
      Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) := fun θ ↦ by
    rw [mul_neg, mul_neg, Real.sin_neg, Real.sin_neg, neg_mul_neg]
  rw [intervalIntegral_neg_pi_pi_even (by fun_prop) heven]
  have hpos : ∀ θ,
      Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) =
      Real.sin ((((m + 1 : ℕ) : ℤ) : ℝ) * θ) *
        Real.sin ((((n + 1 : ℕ) : ℤ) : ℝ) * θ) := fun θ ↦ by
    push_cast
    rfl
  simp_rw [hpos]
  rw [TauCeti.integral_sin_int_mul_mul_sin_int_mul]
  have h1 : (((m + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ)) ↔ m = n := by omega
  have h2 : (((m + 1 : ℕ) : ℤ) ≠ -((n + 1 : ℕ) : ℤ)) := by omega
  rw [if_congr h1 rfl rfl, ite_eq_right h2, sub_zero]
  split_ifs <;> ring

/-- Mean surface pressure recovery identity
$\int_{-\pi}^{\pi} P_S(\theta)\,d\theta = 2\pi a_0$. -/
theorem integral_surfacePressure_eq_two_pi_mul_a0 {N : ℕ} (P : SurfacePressureExpansion N) :
    ∫ θ in (-Real.pi)..Real.pi, P θ = 2 * Real.pi * P.a0 := by
  simp_rw [SurfacePressureExpansion.eval_apply]
  have hint_sum : IntervalIntegrable
      (fun θ ↦ ∑ k : Fin N,
        (P.cosCoeff k * Real.cos (((k : ℝ) + 1) * θ) +
         P.sinCoeff k * Real.sin (((k : ℝ) + 1) * θ)))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable (-Real.pi) Real.pi)
      hint_sum,
    intervalIntegral.integral_const, sub_neg_eq_add, two_mul, smul_eq_mul,
    mul_comm (Real.pi + Real.pi) P.a0, ← two_mul, ← mul_assoc]
  have hsum_zero :
      ∫ θ in (-Real.pi)..Real.pi,
        (∑ k : Fin N,
          (P.cosCoeff k * Real.cos (((k : ℝ) + 1) * θ) +
           P.sinCoeff k * Real.sin (((k : ℝ) + 1) * θ))) = 0 := by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hcos : ∫ θ in (-Real.pi)..Real.pi, Real.cos (((k : ℝ) + 1) * θ) = 0 := by
      have hk : ∀ θ, Real.cos (((k : ℝ) + 1) * θ) =
          Real.cos ((((k + 1 : ℕ) : ℤ) : ℝ) * θ) := fun θ ↦ by push_cast; rfl
      simp_rw [hk]
      rw [integral_cos_int_mul_neg_pi_pi, ite_eq_right (by omega)]
    have hsin : ∫ θ in (-Real.pi)..Real.pi, Real.sin (((k : ℝ) + 1) * θ) = 0 := by
      have hk : ∀ θ, Real.sin (((k : ℝ) + 1) * θ) =
          Real.sin ((((k + 1 : ℕ) : ℤ) : ℝ) * θ) := fun θ ↦ by push_cast; rfl
      simp_rw [hk]
      exact integral_sin_int_mul_neg_pi_pi _
    rw [hcos, hsin, mul_zero, mul_zero, add_zero]
  rw [hsum_zero, add_zero]

private lemma integral_cos_succ_mul_sin_succ_neg_pi_pi (m n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi,
        Real.cos (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) = 0 := by
  have hmn : ∀ θ,
      Real.cos (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) =
      Real.cos ((((m + 1 : ℕ) : ℤ) : ℝ) * θ) *
        Real.sin ((((n + 1 : ℕ) : ℤ) : ℝ) * θ) := fun θ ↦ by
    push_cast
    rfl
  simp_rw [hmn]
  exact integral_cos_int_mul_sin_int_mul_neg_pi_pi _ _

/-- Exact cosine mode projection
$\int_{-\pi}^{\pi} P_S(\theta) \cos((m+1)\theta)\,d\theta = \pi a_{m+1}$ for any mode
$m \in \mathrm{Fin}\,N$. -/
theorem integral_surfacePressure_mul_cos_eq {N : ℕ} (P : SurfacePressureExpansion N)
    (m : Fin N) :
    ∫ θ in (-Real.pi)..Real.pi, P θ * Real.cos (((m : ℝ) + 1) * θ) =
      Real.pi * P.cosCoeff m := by
  have hexpand (θ : ℝ) :
      P θ * Real.cos (((m : ℝ) + 1) * θ) =
        P.a0 * Real.cos (((m : ℝ) + 1) * θ) +
        ∑ k : Fin N,
          (P.cosCoeff k * (Real.cos (((k : ℝ) + 1) * θ) * Real.cos (((m : ℝ) + 1) * θ)) +
           P.sinCoeff k * (Real.cos (((m : ℝ) + 1) * θ) * Real.sin (((k : ℝ) + 1) * θ))) := by
    rw [SurfacePressureExpansion.eval_apply, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have ha0 : ∫ θ in (-Real.pi)..Real.pi, Real.cos (((m : ℝ) + 1) * θ) = 0 := by
    have hm : ∀ θ, Real.cos (((m : ℝ) + 1) * θ) =
        Real.cos ((((m + 1 : ℕ) : ℤ) : ℝ) * θ) := fun θ ↦ by push_cast; rfl
    simp_rw [hm]
    rw [integral_cos_int_mul_neg_pi_pi, ite_eq_right (by omega)]
  rw [ha0, mul_zero, zero_add,
    intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _]
  have hterm : ∀ k : Fin N,
      ∫ θ in (-Real.pi)..Real.pi,
        (P.cosCoeff k * (Real.cos (((k : ℝ) + 1) * θ) * Real.cos (((m : ℝ) + 1) * θ)) +
         P.sinCoeff k * (Real.cos (((m : ℝ) + 1) * θ) * Real.sin (((k : ℝ) + 1) * θ))) =
      if k = m then Real.pi * P.cosCoeff m else 0 := by
    intro k
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_succ_mul_cos_succ_neg_pi_pi, integral_cos_succ_mul_sin_succ_neg_pi_pi,
      mul_zero, add_zero]
    by_cases hkm : k = m
    · subst hkm
      simp [mul_comm]
    · have hkm_val : (k : ℕ) ≠ (m : ℕ) := Fin.val_ne_of_ne hkm
      simp [hkm, hkm_val]
  simp_rw [hterm]
  simp

/-- Exact sine mode projection
$\int_{-\pi}^{\pi} P_S(\theta) \sin((m+1)\theta)\,d\theta = \pi b_{m+1}$ for any mode
$m \in \mathrm{Fin}\,N$. -/
theorem integral_surfacePressure_mul_sin_eq {N : ℕ} (P : SurfacePressureExpansion N)
    (m : Fin N) :
    ∫ θ in (-Real.pi)..Real.pi, P θ * Real.sin (((m : ℝ) + 1) * θ) =
      Real.pi * P.sinCoeff m := by
  have hexpand (θ : ℝ) :
      P θ * Real.sin (((m : ℝ) + 1) * θ) =
        P.a0 * Real.sin (((m : ℝ) + 1) * θ) +
        ∑ k : Fin N,
          (P.cosCoeff k * (Real.cos (((k : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ)) +
           P.sinCoeff k * (Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ))) := by
    rw [SurfacePressureExpansion.eval_apply, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have ha0 : ∫ θ in (-Real.pi)..Real.pi, Real.sin (((m : ℝ) + 1) * θ) = 0 := by
    have hm : ∀ θ, Real.sin (((m : ℝ) + 1) * θ) =
        Real.sin ((((m + 1 : ℕ) : ℤ) : ℝ) * θ) := fun θ ↦ by push_cast; rfl
    simp_rw [hm]
    exact integral_sin_int_mul_neg_pi_pi _
  rw [ha0, mul_zero, zero_add,
    intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _]
  have hterm : ∀ k : Fin N,
      ∫ θ in (-Real.pi)..Real.pi,
        (P.cosCoeff k * (Real.cos (((k : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ)) +
         P.sinCoeff k * (Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ))) =
      if k = m then Real.pi * P.sinCoeff m else 0 := by
    intro k
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_succ_mul_sin_succ_neg_pi_pi, integral_cos_succ_mul_sin_succ_neg_pi_pi,
      mul_zero, zero_add]
    by_cases hkm : k = m
    · subst hkm
      simp [mul_comm]
    · have hkm_val : (k : ℕ) ≠ (m : ℕ) := Fin.val_ne_of_ne hkm
      simp [hkm, hkm_val]
  simp_rw [hterm]
  simp

/-! ### 4. Pressure-Force Identities, Case 1 Compatibility, and Benchmark Witness -/

/-- Exact pressure-drag Fourier identity
$\int_{-\pi}^{\pi} P_S(\theta) \cos\theta\,d\theta = \pi a_1$ for any truncated surface-pressure
expansion with $N \ge 1$ modes. -/
theorem pressureDragCoeff_eq_pi_mul_a1 {N : ℕ} (hN : 0 < N)
    (P : SurfacePressureExpansion N) :
    ∫ θ in (-Real.pi)..Real.pi, P θ * Real.cos θ = Real.pi * P.cosCoeff ⟨0, hN⟩ := by
  simpa using integral_surfacePressure_mul_cos_eq P ⟨0, hN⟩

/-- Exact pressure-lift Fourier identity
$\int_{-\pi}^{\pi} P_S(\theta) \sin\theta\,d\theta = \pi b_1$ for any truncated surface-pressure
expansion with $N \ge 1$ modes. -/
theorem pressureLiftCoeff_eq_pi_mul_b1 {N : ℕ} (hN : 0 < N)
    (P : SurfacePressureExpansion N) :
    ∫ θ in (-Real.pi)..Real.pi, P θ * Real.sin θ = Real.pi * P.sinCoeff ⟨0, hN⟩ := by
  simpa using integral_surfacePressure_mul_sin_eq P ⟨0, hN⟩

private lemma complex_arg_cylinderCirclePoint {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg ((cylinderCirclePoint θ 0 : ℂ) + (cylinderCirclePoint θ 1 : ℂ) * Complex.I) =
      θ := by
  have hcast :
      (cylinderCirclePoint θ 0 : ℂ) + (cylinderCirclePoint θ 1 : ℂ) * Complex.I =
        ((1 / 2 : ℝ) : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    simp only [cylinderCirclePoint_apply_zero, cylinderCirclePoint_apply_one]
    push_cast
    ring
  rw [hcast]
  exact Complex.arg_mul_cos_add_sin_mul_I (by norm_num) hθ

private lemma intervalIntegrable_surfacePressure_traction {N : ℕ}
    (P : SurfacePressureExpansion N) :
    IntervalIntegrable
      (fun θ : ℝ ↦ cylinderRadius •
        WithLp.toLp 2
          (cauchyStressMatrix 0 (P (Complex.arg (cylinderCirclePoint θ 0 +
            cylinderCirclePoint θ 1 * Complex.I))) 0 *ᵥ
            (fluidOutwardNormal θ).ofLp))
      MeasureTheory.volume (-Real.pi) Real.pi := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
  have hpi_cont : Continuous (fun θ : ℝ ↦
      (cauchyStressMatrix 0 (P θ) 0 *ᵥ (fluidOutwardNormal θ).ofLp : Fin 2 → ℝ)) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · have hc : Continuous (fun θ ↦ P θ * Real.cos θ) :=
        P.continuous.mul Real.continuous_cos
      refine hc.congr fun θ ↦ ?_
      simp [Matrix.mulVec, dotProduct, cauchyStressMatrix_apply]
      ring
    · have hs : Continuous (fun θ ↦ P θ * Real.sin θ) :=
        P.continuous.mul Real.continuous_sin
      refine hs.congr fun θ ↦ ?_
      simp [Matrix.mulVec, dotProduct, cauchyStressMatrix_apply]
      ring
  have hcont : Continuous (fun θ : ℝ ↦ cylinderRadius •
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (cauchyStressMatrix 0 (P θ) 0 *ᵥ (fluidOutwardNormal θ).ofLp)) :=
    (continuous_const (y := cylinderRadius)).smul
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi_cont)
  refine (hcont.integrableOn_Ioc).congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioc
  rw [complex_arg_cylinderCirclePoint hθ]
  rfl

private lemma integral_surfacePressure_traction_component {N : ℕ}
    (P : SurfacePressureExpansion N) (i : Fin 2) :
    ∫ θ in (-Real.pi)..Real.pi,
      (1 / 2) * (cauchyStressMatrix 0 (P (Complex.arg (cylinderCirclePoint θ 0 +
        cylinderCirclePoint θ 1 * Complex.I))) 0 i 0 * Real.cos θ +
        cauchyStressMatrix 0 (P (Complex.arg (cylinderCirclePoint θ 0 +
        cylinderCirclePoint θ 1 * Complex.I))) 0 i 1 * Real.sin θ) =
    (-(1 / 2)) * ∫ θ in (-Real.pi)..Real.pi,
      P θ * (if i = 0 then Real.cos θ else Real.sin θ) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
  rw [complex_arg_cylinderCirclePoint hθ]
  fin_cases i <;> simp [cauchyStressMatrix_apply] <;> ring

/-- Compatibility between Case 1 and Case 2 QoIs: for the pure-pressure Cauchy stress tensor
$\boldsymbol{\sigma}(x) = -P_S(\theta(x)) \mathbf{I}$ on the unit-diameter cylinder ($L = 1$,
$U_\infty = 1$) with fluid-domain outward normal $\hat{\mathbf{n}}(\theta) = -(\cos\theta,
\sin\theta)^T$, the Case 1 normalized force vector equals $(-\pi a_1, -\pi b_1)^T$
(Section 4.2.1, `main.tex` lines 631, 855). -/
theorem case1QoIVector_surfacePressure_eq {N : ℕ} (hN : 0 < N)
    (P : SurfacePressureExpansion N) (ν : ℝ) (hν : 0 < ν) :
    case1QoIVector (nonDimCylinderFlow ν hν)
        (hydrodynamicForce fun x ↦
          cauchyStressMatrix 0 (P (Complex.arg (x 0 + x 1 * Complex.I))) 0) =
      !₂[-(Real.pi * P.cosCoeff ⟨0, hN⟩), -(Real.pi * P.sinCoeff ⟨0, hN⟩)] := by
  let σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x ↦ cauchyStressMatrix 0 (P (Complex.arg (x 0 + x 1 * Complex.I))) 0
  have hint := intervalIntegrable_surfacePressure_traction P
  rw [case1QoIVector_eq]
  ext i
  fin_cases i
  · change 2 * hydrodynamicForce σ 0 = -(Real.pi * P.cosCoeff ⟨0, hN⟩)
    rw [hydrodynamicForce_apply_zero σ hint, integral_surfacePressure_traction_component P 0]
    simp only [↓reduceIte, pressureDragCoeff_eq_pi_mul_a1 hN P]
    ring
  · change 2 * hydrodynamicForce σ 1 = -(Real.pi * P.sinCoeff ⟨0, hN⟩)
    rw [hydrodynamicForce_apply_one σ hint, integral_surfacePressure_traction_component P 1]
    simp only [Fin.reduceEq, ↓reduceIte, pressureLiftCoeff_eq_pi_mul_b1 hN P]
    ring

/-- Concrete non-degenerate Case 2 surface pressure expansion at $N = 30$ modes (`dim = 61`)
with $a_0 = 1/2$, $a_1 = -3/5$ (higher stagnation pressure at $\theta = \pm\pi$ than wake pressure
at $\theta = 0$), $b_1 = -2/5$, and $a_{30} = 1/10$. -/
@[expose] def benchmarkSurfacePressure : SurfacePressureExpansion cylinderPressureModes where
  a0 := 1 / 2
  cosCoeff k := if (k : ℕ) = 0 then -(3 / 5) else if (k : ℕ) = 29 then 1 / 10 else 0
  sinCoeff k := if (k : ℕ) = 0 then -(2 / 5) else 0

theorem benchmarkSurfacePressure_def :
    benchmarkSurfacePressure =
      ⟨1 / 2,
       fun k ↦ if (k : ℕ) = 0 then -(3 / 5) else if (k : ℕ) = 29 then 1 / 10 else 0,
       fun k ↦ if (k : ℕ) = 0 then -(2 / 5) else 0⟩ := rfl

@[simp]
theorem benchmarkSurfacePressure_a0 :
    benchmarkSurfacePressure.a0 = 1 / 2 := rfl

@[simp]
theorem benchmarkSurfacePressure_cosCoeff (k : Fin cylinderPressureModes) :
    benchmarkSurfacePressure.cosCoeff k =
      if (k : ℕ) = 0 then -(3 / 5) else if (k : ℕ) = 29 then 1 / 10 else 0 := rfl

@[simp]
theorem benchmarkSurfacePressure_sinCoeff (k : Fin cylinderPressureModes) :
    benchmarkSurfacePressure.sinCoeff k =
      if (k : ℕ) = 0 then -(2 / 5) else 0 := rfl

/-- Evaluation of the Case 1 QoI vector and $61$-dimensional Case 2 QoI vector on
`benchmarkSurfacePressure` ($N = 30$), verifying positive pressure drag $3\pi/5$ and non-vacuity
across all fluid-dynamics QoI definitions. -/
theorem benchmarkSurfacePressure_qoi_witness :
    case1QoIVector benchmarkCylinderFlow100
        (hydrodynamicForce fun x ↦
          cauchyStressMatrix 0
            (benchmarkSurfacePressure (Complex.arg (x 0 + x 1 * Complex.I))) 0) =
      !₂[3 * Real.pi / 5, 2 * Real.pi / 5] ∧
    (surfacePressureLinearEquiv cylinderPressureModes benchmarkSurfacePressure)
      ⟨0, by rw [cylinderPressureModes_eq]; decide⟩ = 1 / 2 ∧
    (surfacePressureLinearEquiv cylinderPressureModes benchmarkSurfacePressure)
      ⟨30, by rw [cylinderPressureModes_eq]; decide⟩ = 1 / 10 ∧
    (surfacePressureLinearEquiv cylinderPressureModes benchmarkSurfacePressure)
      ⟨31, by rw [cylinderPressureModes_eq]; decide⟩ = -(2 / 5) := by
  have h1 : case1QoIVector benchmarkCylinderFlow100
      (hydrodynamicForce fun x ↦
        cauchyStressMatrix 0
          (benchmarkSurfacePressure (Complex.arg (x 0 + x 1 * Complex.I))) 0) =
      !₂[3 * Real.pi / 5, 2 * Real.pi / 5] := by
    rw [benchmarkCylinderFlow100_def,
      case1QoIVector_surfacePressure_eq (by rw [cylinderPressureModes_eq]; decide :
        0 < cylinderPressureModes) benchmarkSurfacePressure]
    ext i
    fin_cases i
    · change -(Real.pi * benchmarkSurfacePressure.cosCoeff ⟨0, _⟩) = 3 * Real.pi / 5
      rw [benchmarkSurfacePressure_cosCoeff]
      norm_num
      ring
    · change -(Real.pi * benchmarkSurfacePressure.sinCoeff ⟨0, _⟩) = 2 * Real.pi / 5
      rw [benchmarkSurfacePressure_sinCoeff]
      norm_num
      ring
  have h0 :
      (surfacePressureLinearEquiv cylinderPressureModes benchmarkSurfacePressure)
        ⟨0, by rw [cylinderPressureModes_eq]; decide⟩ = 1 / 2 := by
    change (surfacePressureLinearEquiv cylinderPressureModes benchmarkSurfacePressure) 0 = 1 / 2
    rw [surfacePressureLinearEquiv_apply_zero, benchmarkSurfacePressure_a0]
  have h30 :
      (surfacePressureLinearEquiv cylinderPressureModes benchmarkSurfacePressure)
        ⟨30, by rw [cylinderPressureModes_eq]; decide⟩ = 1 / 10 := by
    have hk :
        (⟨1 + (⟨29, by decide⟩ : Fin cylinderPressureModes).val,
          by simp [cylinderPressureModes_eq]⟩ :
          Fin (2 * cylinderPressureModes + 1)) =
        ⟨30, by decide⟩ :=
      Fin.ext rfl
    rw [← hk, surfacePressureLinearEquiv_apply_cos, benchmarkSurfacePressure_cosCoeff]
    norm_num
  have h31 :
      (surfacePressureLinearEquiv cylinderPressureModes benchmarkSurfacePressure)
        ⟨31, by decide⟩ = -(2 / 5) := by
    have hk :
        (⟨cylinderPressureModes + 1 +
            (⟨0, by decide⟩ : Fin cylinderPressureModes).val,
          by simp [cylinderPressureModes_eq]⟩ :
          Fin (2 * cylinderPressureModes + 1)) =
        ⟨31, by decide⟩ := by
      apply Fin.ext
      dsimp only
      rw [cylinderPressureModes_eq]
    rw [← hk, surfacePressureLinearEquiv_apply_sin, benchmarkSurfacePressure_sinCoeff]
    norm_num
  exact ⟨h1, h0, h30, h31⟩

attribute [nolint defsWithUnderscore]
  SurfacePressureExpansion.a0 SurfacePressureExpansion.cosCoeff
  SurfacePressureExpansion.sinCoeff SurfacePressureExpansion.eval
  surfacePressureLinearEquiv cylinderPressureModes benchmarkSurfacePressure

end Papers.arxiv_2510_07549

end
