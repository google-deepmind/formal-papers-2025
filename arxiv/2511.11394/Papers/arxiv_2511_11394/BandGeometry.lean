module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Relaxation
   toward an Ideal Chern Band through Coupling to a Markovian Bath", arXiv:2511.11394 (v2),
   https://arxiv.org/abs/2511.11394, DOI: https://doi.org/10.1103/d766-sns5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Papers.arxiv_2511_11394.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Brillouin-Zone Calculus, Small-`q` Expansion, and Ideal Chern Band Geometry

Calculus-linked momentum-space band geometry from Bruno Mera and Tomoki Ozawa, *Relaxation toward
an Ideal Chern Band through Coupling to a Markovian Bath* (`arXiv:2511.11394v2`), using standard
Lean axioms (`arxiv_v2.tex:160-209`, `eq:HS`, `eq:hsapprox`):
1. `bzIntegral` calculus and `IsProjectorDeriv` / `matrixPartialDeriv` / `matrixPartialDeriv2`.
2. Small-$\mathbf{q}$ form-factor expansion (`formFactor`) and isotropic/anisotropic polar
   integral reductions.
3. Positive-definite $2 \times 2$ metric helpers, pointwise trace bound $|F_{12}| \le
   \mathrm{tr}_h(g)$, and exact saturation.
4. Global bound $\pi |\mathcal{C}(P)| \le E_{\mathrm{D}}(P)$, ideal Chern band characterization
   and optimality, and $C^2$ ideal $\Rightarrow$ harmonic.
-/

public section

namespace Papers.arxiv_2511_11394

open Matrix Complex MeasureTheory Filter

/-! ### 1. Brillouin-Zone Integral and Matrix Partial Derivative Calculus -/

section BZIntegral
variable {f g : (Fin 2 → ℝ) → ℝ}

private lemma bzSet_eq_pi :
    bzSet = Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  ext k; simp only [mem_bzSet_iff, Set.mem_univ_pi, Fin.forall_fin_two]
private lemma mk_mem_bzSet {k₀ k₁ : ℝ} (h₀ : k₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (h₁ : k₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) : ![k₀, k₁] ∈ bzSet := (mem_bzSet_iff _).mpr ⟨h₀, h₁⟩
private lemma continuousOn_bzSlice (hf : ContinuousOn f bzSet)
    {k₀ : ℝ} (hk₀ : k₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    ContinuousOn (fun k₁ ↦ f ![k₀, k₁]) (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
  hf.comp (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]
    ).continuousOn fun _ hk₁ ↦ mk_mem_bzSet hk₀ hk₁
private lemma continuousOn_bzInnerIntegral (hf : ContinuousOn f bzSet) :
    ContinuousOn (fun k₀ ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), f ![k₀, k₁])
      (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  have hComp : IsCompact bzSet := bzSet_eq_pi ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  rw [Metric.continuousOn_iff]; intro x₀ hx₀ ε hε
  have hDen : (0 : ℝ) < 2 * Real.pi + 1 := by linarith [Real.two_pi_pos]
  obtain ⟨δ, hδPos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hComp.uniformContinuousOn_of_continuous hf) (ε / (2 * Real.pi + 1)) (div_pos hε hDen)
  refine ⟨δ, hδPos, fun y₀ hy₀ hDist ↦ ?_⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    (Set.uIcc_of_le Real.two_pi_pos.le ▸ continuousOn_bzSlice hf hy₀).intervalIntegrable
    (Set.uIcc_of_le Real.two_pi_pos.le ▸ continuousOn_bzSlice hf hx₀).intervalIntegrable]
  have hLe := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 2 * Real.pi) (C := ε / (2 * Real.pi + 1))
    (f := fun k₁ ↦ f ![y₀, k₁] - f ![x₀, k₁]) fun k₁ hk₁ ↦ by
      rw [Set.uIoc_of_le Real.two_pi_pos.le] at hk₁
      simpa [Real.dist_eq, Real.norm_eq_abs] using (hδ ![y₀, k₁]
        (mk_mem_bzSet hy₀ (Set.Ioc_subset_Icc_self hk₁))
        ![x₀, k₁] (mk_mem_bzSet hx₀ (Set.Ioc_subset_Icc_self hk₁))
        ((dist_pi_lt_iff hδPos).mpr fun i ↦ by
          fin_cases i
          · simpa using hDist
          · simpa using hδPos)).le
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg Real.two_pi_pos.le] at hLe
  exact hLe.trans_lt (by rw [div_mul_eq_mul_div, div_lt_iff₀ hDen]; nlinarith)

/-- The Brillouin-zone integral of a constant $c$ equals $(2\pi)^2 c$. -/
theorem bzIntegral_const (c : ℝ) : bzIntegral (fun _ ↦ c) = (2 * Real.pi) ^ 2 * c := by
  rw [bzIntegral_def]; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
/-- Scalar multiplication pulls out of `bzIntegral`. -/
theorem bzIntegral_const_mul (c : ℝ) (f : (Fin 2 → ℝ) → ℝ) :
    bzIntegral (fun k ↦ c * f k) = c * bzIntegral f := by
  rw [bzIntegral_def, bzIntegral_def]; simp_rw [intervalIntegral.integral_const_mul]
private lemma bzIntegral_neg (f : (Fin 2 → ℝ) → ℝ) : bzIntegral (fun k ↦ -f k) = -bzIntegral f := by
  simpa [neg_one_mul] using bzIntegral_const_mul (-1 : ℝ) f
/-- Nonnegativity of `bzIntegral` for functions nonnegative on `bzSet`. -/
theorem bzIntegral_nonneg (hf : ∀ k ∈ bzSet, 0 ≤ f k) : 0 ≤ bzIntegral f := by
  rw [bzIntegral_def]
  exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun k₀ hk₀ ↦
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun k₁ hk₁ ↦ hf _ (mk_mem_bzSet hk₀ hk₁)
/-- Additivity of `bzIntegral` for functions continuous on `bzSet`. -/
theorem bzIntegral_add (hf : ContinuousOn f bzSet) (hg : ContinuousOn g bzSet) :
    bzIntegral (fun k ↦ f k + g k) = bzIntegral f + bzIntegral g := by
  have hI := Set.uIcc_of_le Real.two_pi_pos.le
  rw [bzIntegral_def, bzIntegral_def, bzIntegral_def, intervalIntegral.integral_congr
    (g := fun k₀ ↦ (∫ k₁ in (0 : ℝ)..(2 * Real.pi), f ![k₀, k₁]) +
      ∫ k₁ in (0 : ℝ)..(2 * Real.pi), g ![k₀, k₁])
    (fun k₀ hk₀ ↦ intervalIntegral.integral_add
      (hI ▸ continuousOn_bzSlice hf (hI ▸ hk₀)).intervalIntegrable
      (hI ▸ continuousOn_bzSlice hg (hI ▸ hk₀)).intervalIntegrable),
    intervalIntegral.integral_add (hI ▸ continuousOn_bzInnerIntegral hf).intervalIntegrable
      (hI ▸ continuousOn_bzInnerIntegral hg).intervalIntegrable]
/-- Subtraction linearity of `bzIntegral` for functions continuous on `bzSet`. -/
theorem bzIntegral_sub (hf : ContinuousOn f bzSet) (hg : ContinuousOn g bzSet) :
    bzIntegral (fun k ↦ f k - g k) = bzIntegral f - bzIntegral g := by
  simpa [sub_eq_add_neg, bzIntegral_neg] using bzIntegral_add hf hg.fun_neg
/-- Monotonicity of `bzIntegral` for functions continuous on `bzSet`. -/
theorem bzIntegral_mono (hf : ContinuousOn f bzSet) (hg : ContinuousOn g bzSet)
    (hfg : ∀ k ∈ bzSet, f k ≤ g k) : bzIntegral f ≤ bzIntegral g := by
  have hSub := bzIntegral_nonneg (f := fun k ↦ g k - f k) fun k hk ↦ sub_nonneg.mpr (hfg k hk)
  rw [bzIntegral_sub hg hf] at hSub; linarith
/-- Triangle inequality $|\int_{\mathrm{BZ}^2} f| \le \int_{\mathrm{BZ}^2} |f|$ on `bzSet`. -/
theorem abs_bzIntegral_le_bzIntegral_abs (hf : ContinuousOn f bzSet) :
    |bzIntegral f| ≤ bzIntegral (fun k ↦ |f k|) := by
  rw [abs_le]; refine ⟨?_, bzIntegral_mono hf hf.abs fun k _ ↦ le_abs_self (f k)⟩
  have hNeg := bzIntegral_mono hf.fun_neg hf.abs fun k _ ↦ neg_le_abs (f k)
  rw [bzIntegral_neg] at hNeg; linarith
private lemma intervalIntegral_eq_zero_iff_of_continuousOn_nonneg {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f x) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), f x) = 0 ↔ ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f x = 0 := by
  refine ⟨fun hInt x hx ↦ by_contra fun hNe ↦ ?_, fun hZero ↦ ?_⟩
  · linarith [intervalIntegral.integral_pos Real.two_pi_pos hf
      (fun t ht ↦ hnn t (Set.Ioc_subset_Icc_self ht))
      ⟨x, hx, lt_of_le_of_ne (hnn x hx) (Ne.symm hNe)⟩]
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      (fun x hx ↦ hZero x (Set.uIcc_of_le Real.two_pi_pos.le ▸ hx)), intervalIntegral.integral_zero]
/-- A continuous nonnegative function on `bzSet` has vanishing integral iff it vanishes. -/
theorem bzIntegral_eq_zero_iff_of_continuousOn_nonneg (hf : ContinuousOn f bzSet)
    (hnn : ∀ k ∈ bzSet, 0 ≤ f k) : bzIntegral f = 0 ↔ ∀ k ∈ bzSet, f k = 0 := by
  rw [bzIntegral_def, intervalIntegral_eq_zero_iff_of_continuousOn_nonneg
    (continuousOn_bzInnerIntegral hf) (fun k₀ hk₀ ↦ intervalIntegral.integral_nonneg
      Real.two_pi_pos.le fun k₁ hk₁ ↦ hnn _ (mk_mem_bzSet hk₀ hk₁))]
  refine ⟨fun h k hk ↦ ?_, fun h k₀ hk₀ ↦
    (intervalIntegral_eq_zero_iff_of_continuousOn_nonneg (continuousOn_bzSlice hf hk₀)
      (fun y hy ↦ hnn _ (mk_mem_bzSet hk₀ hy))).mpr fun k₁ hk₁ ↦ h _ (mk_mem_bzSet hk₀ hk₁)⟩
  rcases (mem_bzSet_iff k).mp hk with ⟨hk₀, hk₁⟩
  simpa [show ![k 0, k 1] = k by ext i; fin_cases i <;> rfl] using
    (intervalIntegral_eq_zero_iff_of_continuousOn_nonneg (continuousOn_bzSlice hf hk₀)
      (fun y hy ↦ hnn _ (mk_mem_bzSet hk₀ hy))).mp (h (k 0) hk₀) (k 1) hk₁
/-- Saturation of the Brillouin-zone triangle inequality: $|\int_{\mathrm{BZ}^2} f| =
\int_{\mathrm{BZ}^2} |f|$ iff $f$ has constant sign on `bzSet`. -/
theorem abs_bzIntegral_eq_bzIntegral_abs_iff_of_continuousOn (hf : ContinuousOn f bzSet) :
    |bzIntegral f| = bzIntegral (fun k ↦ |f k|) ↔
      (∀ k ∈ bzSet, 0 ≤ f k) ∨ (∀ k ∈ bzSet, f k ≤ 0) := by
  have hSub := bzIntegral_eq_zero_iff_of_continuousOn_nonneg (hf.abs.fun_sub hf)
    fun k _ ↦ sub_nonneg.mpr (le_abs_self (f k))
  have hAdd := bzIntegral_eq_zero_iff_of_continuousOn_nonneg (hf.abs.fun_add hf)
    fun k _ ↦ by linarith [neg_le_abs (f k)]
  rw [bzIntegral_sub hf.abs hf] at hSub; rw [bzIntegral_add hf.abs hf] at hAdd
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · rcases le_total 0 (bzIntegral f) with hPos | hNeg
    · rw [abs_of_nonneg hPos] at hEq
      exact Or.inl fun k hk ↦ abs_eq_self.mp (sub_eq_zero.mp (hSub.mp (by linarith) k hk))
    · rw [abs_of_nonpos hNeg] at hEq
      exact Or.inr fun k hk ↦
        abs_eq_neg_self.mp (eq_neg_of_add_eq_zero_left (hAdd.mp (by linarith) k hk))
  · rintro (hPos | hNeg)
    · rw [abs_of_nonneg (bzIntegral_nonneg hPos)]
      linarith [hSub.mpr fun k hk ↦ by rw [abs_of_nonneg (hPos k hk), sub_self]]
    · have hNN := bzIntegral_nonneg (f := fun k ↦ -f k) fun k hk ↦ neg_nonneg.mpr (hNeg k hk)
      rw [bzIntegral_neg] at hNN; rw [abs_of_nonpos (by linarith)]
      linarith [hAdd.mpr fun k hk ↦ by rw [abs_of_nonpos (hNeg k hk), neg_add_cancel]]

private lemma isBZPeriodic_snd (hf : IsBZPeriodic f) (k₀ : ℝ) :
    Function.Periodic (fun k₁ : ℝ ↦ f ![k₀, k₁]) (2 * Real.pi) :=
  fun k₁ ↦ by simpa using ((isBZPeriodic_iff f).mp hf).2 ![k₀, k₁]
private lemma isBZPeriodic_fst_lift (hf : IsBZPeriodic f) :
    Function.Periodic (fun k₀ : ℝ ↦ (isBZPeriodic_snd hf k₀).lift) (2 * Real.pi) :=
  fun k₀ ↦ funext fun y ↦ QuotientAddGroup.induction_on y fun k₁ ↦ by
    simpa [Function.Periodic.lift_coe] using ((isBZPeriodic_iff f).mp hf).1 ![k₀, k₁]
/-- Canonical lift of a $2\pi$-periodic Brillouin-zone function to the 2-torus
$(\mathbb{R}/2\pi\mathbb{Z})^2$ (`arxiv_v2.tex:164, 178, 412-414`). -/
noncomputable def bzTorusLift (f : (Fin 2 → ℝ) → ℝ) (hf : IsBZPeriodic f) :
    AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → ℝ := (isBZPeriodic_fst_lift hf).lift
@[simp] theorem bzTorusLift_coe (f : (Fin 2 → ℝ) → ℝ) (hf : IsBZPeriodic f) (k₀ k₁ : ℝ) :
    bzTorusLift f hf (k₀ : AddCircle (2 * Real.pi)) (k₁ : AddCircle (2 * Real.pi)) =
      f ![k₀, k₁] := by
  change (isBZPeriodic_fst_lift hf).lift (k₀ : AddCircle (2 * Real.pi))
      (k₁ : AddCircle (2 * Real.pi)) = f ![k₀, k₁]
  rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe]
local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
/-- Normalized Brillouin-zone integral equivalence with the iterated normalized Haar integral on
the 2-torus $\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$ (`arxiv_v2.tex:164, 178, 412-414`). -/
theorem bzIntegral_eq_addCircle_haarIntegral (f : (Fin 2 → ℝ) → ℝ) (hf : IsBZPeriodic f) :
    ((2 * Real.pi) ^ 2)⁻¹ * bzIntegral f =
      ∫ x : AddCircle (2 * Real.pi),
        (∫ y : AddCircle (2 * Real.pi), bzTorusLift f hf x y ∂AddCircle.haarAddCircle)
          ∂AddCircle.haarAddCircle := by
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul]
  simp_rw [AddCircle.integral_haarAddCircle, smul_eq_mul, integral_const_mul,
    ← AddCircle.intervalIntegral_preimage (T := 2 * Real.pi) (0 : ℝ), zero_add,
    bzTorusLift_coe, bzIntegral_def]
  rw [← inv_pow]; ring
end BZIntegral

section ProjectorDerivCalculus
variable {n : Type*}

section RingAlg
variable [Fintype n] {R : Type*} [Ring R] {P dP : Matrix n n R}
/-- First-order projector derivative relation $(\partial P) P + P (\partial P) = \partial P$. -/
def IsProjectorDeriv (P dP : Matrix n n R) : Prop := dP * P + P * dP = dP
@[simp] theorem isProjectorDeriv_iff (P dP : Matrix n n R) :
    IsProjectorDeriv P dP ↔ dP * P + P * dP = dP := by rfl
theorem IsProjectorDeriv.eq (h : IsProjectorDeriv P dP) : dP * P + P * dP = dP := h
/-- For an idempotent $P$ and projector derivative $dP$, $P (dP) P = 0$. -/
theorem mul_deriv_mul_eq_zero (hP : IsIdempotentElem P) (hdP : IsProjectorDeriv P dP) :
    P * dP * P = 0 := by
  have h1 : P * (dP * P + P * dP) = P * dP := by rw [hdP.eq]
  rw [mul_add, ← mul_assoc, ← mul_assoc, hP.eq] at h1
  exact add_right_cancel (by rw [h1, zero_add] : P * dP * P + P * dP = 0 + P * dP)
/-- For a projector derivative `dP` at `P`, $(1 - P) \, dP = dP \, P$. -/
theorem complProjector_mul_deriv [DecidableEq n] (hdP : IsProjectorDeriv P dP) :
    complProjector P * dP = dP * P := by
  rw [complProjector_def, sub_mul, one_mul, sub_eq_iff_eq_add]; exact hdP.eq.symm
/-- For a projector derivative `dP` at `P`, $dP \, (1 - P) = P \, dP$. -/
theorem deriv_mul_complProjector [DecidableEq n] (hdP : IsProjectorDeriv P dP) :
    dP * complProjector P = P * dP := by
  rw [complProjector_def, mul_sub, mul_one, sub_eq_iff_eq_add, add_comm]; exact hdP.eq.symm
end RingAlg

section CommRingAlg
variable [Fintype n] {R : Type*} [CommRing R] {P dP dPi dPj d2P : Matrix n n R}
/-- Vanishing of $\mathrm{tr}(P \, \partial P) = 0$ for any projector derivative. -/
theorem trace_mul_deriv_eq_zero (hP : IsIdempotentElem P) (hdP : IsProjectorDeriv P dP) :
    (P * dP).trace = 0 := by
  calc (P * dP).trace = (P * (P * dP)).trace := by rw [← mul_assoc, hP.eq]
    _ = (P * dP * P).trace := Matrix.trace_mul_comm P (P * dP)
    _ = 0 := by rw [mul_deriv_mul_eq_zero hP hdP, Matrix.trace_zero]
/-- Vanishing of $\mathrm{tr}(\partial P) = 0$ for any projector derivative. -/
theorem trace_deriv_eq_zero (hP : IsIdempotentElem P) (hdP : IsProjectorDeriv P dP) :
    dP.trace = 0 := by
  rw [← hdP.eq, Matrix.trace_add, Matrix.trace_mul_comm dP P,
    trace_mul_deriv_eq_zero hP hdP, add_zero]
/-- Second-order projector derivative trace identity:
$\mathrm{tr}(P \, \partial_i \partial_j P) = -\mathrm{tr}(\partial_i P \, \partial_j P)$. -/
theorem trace_mul_second_deriv_eq_neg_trace_mul_deriv (hP : IsIdempotentElem P)
    (hdPi : IsProjectorDeriv P dPi) (hd2P : d2P * P + dPi * dPj + dPj * dPi + P * d2P = d2P) :
    (P * d2P).trace = -(dPi * dPj).trace := by
  have hMul : P * d2P * P + P * dPi * dPj + P * dPj * dPi = 0 := by
    have h := congr_arg (P * ·) hd2P
    simp only [mul_add, ← mul_assoc, hP.eq] at h
    exact add_right_cancel (b := P * d2P) (h.trans (zero_add (P * d2P)).symm)
  have hTr0 : (P * d2P * P + P * dPi * dPj + P * dPj * dPi).trace = 0 := by
    rw [hMul, Matrix.trace_zero]
  rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm (P * d2P) P, ← mul_assoc, hP.eq,
    add_assoc, Matrix.trace_mul_comm (P * dPj) dPi, ← Matrix.trace_add, ← mul_assoc dPi P dPj,
    ← add_mul, add_comm (P * dPi) (dPi * P), hdPi.eq] at hTr0
  exact eq_neg_of_add_eq_zero_left hTr0
end CommRingAlg

variable {P : (Fin 2 → ℝ) → Matrix n n ℂ} {i j : Fin 2} {k : Fin 2 → ℝ}
private lemma hasDerivAt_matrix_mul_entry [Fintype n] {A B : ℝ → Matrix n n ℂ}
    {dA dB : Matrix n n ℂ} {t : ℝ} {a b : n}
    (hA : ∀ c, HasDerivAt (fun s ↦ A s a c) (dA a c) t)
    (hB : ∀ c, HasDerivAt (fun s ↦ B s c b) (dB c b) t) :
    HasDerivAt (fun s ↦ (A s * B s) a b) ((dA * B t + A t * dB) a b) t := by
  simpa only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun c _ ↦ (hA c).fun_mul (hB c)
private lemma hasDerivAt_matrixPartialDeriv_entry {a b : n}
    (h : DifferentiableAt ℝ (fun s ↦ P (Function.update k i s) a b) (k i)) :
    HasDerivAt (fun s ↦ P (Function.update k i s) a b) (matrixPartialDeriv i P k a b) (k i) := by
  rw [matrixPartialDeriv_apply, partialDeriv_def]; exact h.hasDerivAt
private lemma hasDerivAt_matrixPartialDeriv2_entry {a b : n}
    (h : DifferentiableAt ℝ (fun s ↦ matrixPartialDeriv j P (Function.update k i s) a b) (k i)) :
    HasDerivAt (fun s ↦ matrixPartialDeriv j P (Function.update k i s) a b)
      (matrixPartialDeriv2 i j P k a b) (k i) := by
  rw [matrixPartialDeriv2_apply, partialDeriv2_def, partialDeriv_def]
  simpa only [matrixPartialDeriv_apply] using h.hasDerivAt
/-- Coordinate partial derivatives of an everywhere Hermitian matrix-valued band are Hermitian. -/
theorem isHermitian_matrixPartialDeriv (hHerm : ∀ x, (P x).IsHermitian)
    (hDiff : ∀ a b, DifferentiableAt ℝ (fun s ↦ P (Function.update k i s) a b) (k i)) :
    (matrixPartialDeriv i P k).IsHermitian := by
  rw [Matrix.IsHermitian]; ext a b
  rw [Matrix.conjTranspose_apply, matrixPartialDeriv_apply, matrixPartialDeriv_apply,
    partialDeriv_def, partialDeriv_def]
  have hConj : HasDerivAt (fun s ↦ star (P (Function.update k i s) b a))
      (star (deriv (fun s ↦ P (Function.update k i s) b a) (k i))) (k i) :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (k i) (hDiff b a).hasDerivAt
  rw [show (fun s ↦ star (P (Function.update k i s) b a)) =
      fun s ↦ P (Function.update k i s) a b from
    funext fun s ↦ congr_fun (congr_fun (hHerm (Function.update k i s)).eq a) b] at hConj
  exact hConj.unique (hDiff a b).hasDerivAt
/-- Coordinate partial derivatives of an everywhere idempotent band satisfy `IsProjectorDeriv`. -/
theorem isProjectorDeriv_matrixPartialDeriv [Fintype n] (hIdem : ∀ x, IsIdempotentElem (P x))
    (hDiff : ∀ a b, DifferentiableAt ℝ (fun s ↦ P (Function.update k i s) a b) (k i)) :
    IsProjectorDeriv (P k) (matrixPartialDeriv i P k) := by
  rw [isProjectorDeriv_iff]; ext a b
  have hProd := hasDerivAt_matrix_mul_entry
    (fun c ↦ hasDerivAt_matrixPartialDeriv_entry (hDiff a c))
    (fun c ↦ hasDerivAt_matrixPartialDeriv_entry (hDiff c b))
  rw [Function.update_eq_self, show (fun s ↦ (P (Function.update k i s) *
      P (Function.update k i s)) a b) = fun s ↦ P (Function.update k i s) a b from
    funext fun s ↦ congr_fun (congr_fun (hIdem (Function.update k i s)).eq a) b] at hProd
  exact hProd.unique (hasDerivAt_matrixPartialDeriv_entry (hDiff a b))
/-- Second-order idempotent relation for coordinate partial derivatives of a projector band. -/
theorem matrixPartialDeriv2_idempotent_rel [Fintype n] (hIdem : ∀ x, IsIdempotentElem (P x))
    (hDiffJ : ∀ᶠ s in nhds (k i), ∀ a b,
      DifferentiableAt ℝ (fun t ↦ P (Function.update (Function.update k i s) j t) a b)
        (Function.update k i s j))
    (hDiffI : ∀ a b, DifferentiableAt ℝ (fun s ↦ P (Function.update k i s) a b) (k i))
    (hDiffIJ : ∀ a b,
      DifferentiableAt ℝ (fun s ↦ matrixPartialDeriv j P (Function.update k i s) a b) (k i)) :
    matrixPartialDeriv2 i j P k * P k + matrixPartialDeriv i P k * matrixPartialDeriv j P k +
        matrixPartialDeriv j P k * matrixPartialDeriv i P k + P k * matrixPartialDeriv2 i j P k =
      matrixPartialDeriv2 i j P k := by
  ext a b; let U s := Function.update k i s
  have h1 := hasDerivAt_matrix_mul_entry
    (fun c ↦ hasDerivAt_matrixPartialDeriv2_entry (hDiffIJ a c))
    (fun c ↦ hasDerivAt_matrixPartialDeriv_entry (hDiffI c b))
  have h2 := hasDerivAt_matrix_mul_entry
    (fun c ↦ hasDerivAt_matrixPartialDeriv_entry (hDiffI a c))
    (fun c ↦ hasDerivAt_matrixPartialDeriv2_entry (hDiffIJ c b))
  rw [Function.update_eq_self] at h1 h2
  have hEvEq : (fun s ↦ (matrixPartialDeriv j P (U s) * P (U s)) a b +
      (P (U s) * matrixPartialDeriv j P (U s)) a b) =ᶠ[nhds (k i)]
      fun s ↦ matrixPartialDeriv j P (U s) a b := by
    filter_upwards [hDiffJ] with s hs
    exact congr_fun (congr_fun (isProjectorDeriv_matrixPartialDeriv hIdem hs).eq a) b
  simpa [Matrix.add_apply, add_assoc, add_left_comm, add_comm] using
    ((h1.fun_add h2).congr_of_eventuallyEq hEvEq.symm).unique
      (hasDerivAt_matrixPartialDeriv2_entry (hDiffIJ a b))
/-- Second-order partial derivative trace identity:
$\mathrm{tr}(P(\mathbf{k}) \, \partial_i\partial_j P(\mathbf{k})) =
-\mathrm{tr}(\partial_i P(\mathbf{k}) \, \partial_j P(\mathbf{k}))$. -/
theorem trace_mul_matrixPartialDeriv2_eq_neg_trace_mul_matrixPartialDeriv [Fintype n]
    (hIdem : ∀ x, IsIdempotentElem (P x))
    (hDiffJ : ∀ᶠ s in nhds (k i), ∀ a b,
      DifferentiableAt ℝ (fun t ↦ P (Function.update (Function.update k i s) j t) a b)
        (Function.update k i s j))
    (hDiffI : ∀ a b, DifferentiableAt ℝ (fun s ↦ P (Function.update k i s) a b) (k i))
    (hDiffIJ : ∀ a b,
      DifferentiableAt ℝ (fun s ↦ matrixPartialDeriv j P (Function.update k i s) a b) (k i)) :
    (P k * matrixPartialDeriv2 i j P k).trace =
      -(matrixPartialDeriv i P k * matrixPartialDeriv j P k).trace :=
  trace_mul_second_deriv_eq_neg_trace_mul_deriv (hIdem k)
    (isProjectorDeriv_matrixPartialDeriv hIdem hDiffI)
    (matrixPartialDeriv2_idempotent_rel hIdem hDiffJ hDiffI hDiffIJ)
/-- Second coordinate partial derivatives of an everywhere Hermitian band are Hermitian. -/
theorem isHermitian_matrixPartialDeriv2 (hHerm : ∀ x, (P x).IsHermitian)
    (hDiffJ : ∀ x a b, DifferentiableAt ℝ (fun t ↦ P (Function.update x j t) a b) (x j))
    (hDiffIJ : ∀ a b,
      DifferentiableAt ℝ (fun s ↦ matrixPartialDeriv j P (Function.update k i s) a b) (k i)) :
    (matrixPartialDeriv2 i j P k).IsHermitian := by
  rw [show matrixPartialDeriv2 i j P k = matrixPartialDeriv i (matrixPartialDeriv j P) k by
    ext a b; simp [matrixPartialDeriv2_apply, matrixPartialDeriv_apply, partialDeriv2_def]]
  exact isHermitian_matrixPartialDeriv
    (fun x ↦ isHermitian_matrixPartialDeriv hHerm (hDiffJ x)) hDiffIJ
end ProjectorDerivCalculus

/-! ### 2. Small-$\mathbf{q}$ Expansion of the Form Factor and Polar Integral Reduction -/

section SmallQExpansion
variable {n : Type*} [Fintype n]

/-- At $\mathbf{q} = 0$, the overlap form factor equals $\mathrm{tr}[P(\mathbf{k})]$. -/
theorem formFactor_zero_eq_trace {K : Type*} [AddGroup K] (P : K → Matrix n n ℂ) (k : K)
    (hP : IsIdempotentElem (P k)) : formFactor P k 0 = (P k).trace := by
  rw [formFactor_apply, sub_zero, hP.eq]
/-- For a rank-$r$ Slater projector band, the $\mathbf{q} = 0$ form factor equals $r$. -/
theorem formFactor_zero_eq_rank {K : Type*} [AddGroup K] (r : ℕ) (P : K → Matrix n n ℂ) (k : K)
    (hP : IsRankSlaterProjector r (P k)) : formFactor P k 0 = (r : ℂ) := by
  rcases (isRankSlaterProjector_iff r (P k)).mp hP with ⟨hS, hTr⟩
  rw [formFactor_zero_eq_trace P k hS.isIdempotentElem, hTr]

private lemma hasDerivAt_update (k : Fin 2 → ℝ) (i : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ Function.update k i s) (Pi.single i (1 : ℝ)) (k i) := by
  rw [show (fun s : ℝ ↦ Function.update k i s) = fun s ↦ k + (s - k i) • Pi.single i (1 : ℝ) from
    funext fun s ↦ funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]]
  simpa using (hasDerivAt_const (k i) k).fun_add
    (((hasDerivAt_id' (k i)).fun_sub (hasDerivAt_const (k i) (k i))).smul_const (Pi.single i 1))
private lemma hasDerivAt_comp_update {f : (Fin 2 → ℝ) → ℂ} {k : Fin 2 → ℝ} (i : Fin 2)
    (hf : DifferentiableAt ℝ f k) :
    HasDerivAt (fun s : ℝ ↦ f (Function.update k i s)) (fderiv ℝ f k (Pi.single i 1)) (k i) := by
  have h1 := hf.hasFDerivAt; rw [← Function.update_eq_self i k] at h1
  have h2 := h1.comp_hasDerivAt (k i) (hasDerivAt_update k i)
  rw [Function.update_eq_self] at h2; exact h2
private lemma partialDeriv_eq_fderiv_single {f : (Fin 2 → ℝ) → ℂ} {k : Fin 2 → ℝ} (i : Fin 2)
    (hf : DifferentiableAt ℝ f k) : partialDeriv i f k = fderiv ℝ f k (Pi.single i 1) := by
  rw [partialDeriv_def]; exact (hasDerivAt_comp_update i hf).deriv
private lemma hasDerivAt_comp_sub_smul {f : (Fin 2 → ℝ) → ℂ} {k q : Fin 2 → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f (k - s • q)) :
    HasDerivAt (fun t : ℝ ↦ f (k - t • q))
      (-∑ i : Fin 2, (q i : ℂ) * partialDeriv i f (k - s • q)) s := by
  have hComp := hf.hasFDerivAt.comp_hasDerivAt s
    (by simpa using (hasDerivAt_const s k).fun_sub ((hasDerivAt_id' s).smul_const q))
  have hEval : fderiv ℝ f (k - s • q) (-q) =
      -∑ i : Fin 2, (q i : ℂ) * partialDeriv i f (k - s • q) := by
    rw [show (-q : Fin 2 → ℝ) = -∑ i : Fin 2, q i • Pi.single i (1 : ℝ) by
        ext j; fin_cases j <;> simp [Fin.sum_univ_two], map_neg, map_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, partialDeriv_eq_fderiv_single i hf, Complex.real_smul]
  rw [hEval] at hComp; exact hComp
private lemma hasDerivAt_trace_mul_sub_smul (A : Matrix n n ℂ)
    (B : (Fin 2 → ℝ) → Matrix n n ℂ) (k q : Fin 2 → ℝ) (s : ℝ)
    (hDiff : ∀ a b, DifferentiableAt ℝ (fun x ↦ B x a b) (k - s • q)) :
    HasDerivAt (fun t : ℝ ↦ (A * B (k - t • q)).trace)
      (-∑ i : Fin 2, (q i : ℂ) * (A * matrixPartialDeriv i B (k - s • q)).trace) s := by
  have hSum : HasDerivAt (fun t : ℝ ↦ ∑ a : n, ∑ b : n, A a b * B (k - t • q) b a)
      (∑ a : n, ∑ b : n, A a b *
        (-∑ i : Fin 2, (q i : ℂ) * matrixPartialDeriv i B (k - s • q) b a)) s :=
    HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ by
      simpa [matrixPartialDeriv_apply] using
        (hasDerivAt_comp_sub_smul (q := q) (s := s) (hDiff b a)).const_mul (A a b)
  convert hSum using 1
  · funext t; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  · simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Vanishing of the order-$\mathbf{q}^1$ derivative of the form factor at $s = 0$. -/
theorem hasDerivAt_formFactor_line_zero {P : (Fin 2 → ℝ) → Matrix n n ℂ} {k q : Fin 2 → ℝ}
    (hIdem : ∀ x, IsIdempotentElem (P x))
    (hDiff : ∀ a b, DifferentiableAt ℝ (fun x ↦ P x a b) k) :
    HasDerivAt (fun s : ℝ ↦ formFactor P k (s • q)) 0 0 := by
  have hTr0 : ∀ i : Fin 2, (P k * matrixPartialDeriv i P k).trace = 0 := fun i ↦
    trace_mul_deriv_eq_zero (hIdem k) (isProjectorDeriv_matrixPartialDeriv hIdem
      (fun a b ↦ (hasDerivAt_comp_update i (hDiff a b)).differentiableAt))
  simpa [formFactor_apply, hTr0] using
    hasDerivAt_trace_mul_sub_smul (P k) P k q 0 (by simpa using hDiff)

/-- Second derivative of $s \mapsto \mathrm{tr}[P(\mathbf{k}) P(\mathbf{k} - s\mathbf{q})]$ at
$s = 0$ equals $-\sum_{i,j} q_i q_j \, \mathrm{tr}(\partial_i P(\mathbf{k}) \,
\partial_j P(\mathbf{k}))$. -/
theorem hasDerivAt_deriv_formFactor_line_zero {P : (Fin 2 → ℝ) → Matrix n n ℂ} {k q : Fin 2 → ℝ}
    (hIdem : ∀ x, IsIdempotentElem (P x))
    (hDiff1 : ∀ᶠ x in nhds k, ∀ a b, DifferentiableAt ℝ (fun y ↦ P y a b) x)
    (hDiff2 : ∀ j a b, DifferentiableAt ℝ (fun x ↦ matrixPartialDeriv j P x a b) k) :
    HasDerivAt (deriv (fun s : ℝ ↦ formFactor P k (s • q)))
      (-∑ i : Fin 2, ∑ j : Fin 2, ((q i * q j : ℝ) : ℂ) *
        (matrixPartialDeriv i P k * matrixPartialDeriv j P k).trace) 0 := by
  have hEvDiff : ∀ᶠ s in nhds (0 : ℝ), ∀ a b, DifferentiableAt ℝ (fun y ↦ P y a b) (k - s • q) :=
    (((hasDerivAt_const (0 : ℝ) k).fun_sub ((hasDerivAt_id' (0 : ℝ)).smul_const q)).continuousAt
      ).tendsto.eventually (by rw [show k - (0 : ℝ) • q = k by simp]; exact hDiff1)
  rw [show (fun s : ℝ ↦ formFactor P k (s • q)) = fun t ↦ (P k * P (k - t • q)).trace from
    funext fun _ ↦ formFactor_apply _ _ _]
  let g (s : ℝ) := -∑ j : Fin 2, (q j : ℂ) * (P k * matrixPartialDeriv j P (k - s • q)).trace
  have hEvDeriv : deriv (fun s : ℝ ↦ (P k * P (k - s • q)).trace) =ᶠ[nhds (0 : ℝ)] g := by
    filter_upwards [hEvDiff] with s hs
    exact (hasDerivAt_trace_mul_sub_smul (P k) P k q s hs).deriv
  have hSecond : HasDerivAt g (-∑ j : Fin 2, (q j : ℂ) *
      (-∑ i : Fin 2, (q i : ℂ) * (P k * matrixPartialDeriv2 i j P k).trace)) (0 : ℝ) := by
    refine HasDerivAt.fun_neg (HasDerivAt.fun_sum fun j _ ↦ ?_)
    have hM : ∀ i : Fin 2, matrixPartialDeriv i (matrixPartialDeriv j P) k =
        matrixPartialDeriv2 i j P k := fun i ↦ by
      ext a b; simp [matrixPartialDeriv2_apply, matrixPartialDeriv_apply, partialDeriv2_def]
    simpa [hM] using (hasDerivAt_trace_mul_sub_smul (P k) (matrixPartialDeriv j P) k q 0
      (by simpa using hDiff2 j)).const_mul (q j : ℂ)
  have hTrEq : ∀ i j : Fin 2, (P k * matrixPartialDeriv2 i j P k).trace =
      -(matrixPartialDeriv i P k * matrixPartialDeriv j P k).trace := fun i j ↦ by
    have hEvU : ∀ᶠ s in nhds (k i), ∀ a b,
        DifferentiableAt ℝ (fun t ↦ P (Function.update (Function.update k i s) j t) a b)
          (Function.update k i s j) := by
      filter_upwards [(hasDerivAt_update k i).continuousAt.tendsto.eventually
        (by rw [Function.update_eq_self]; exact hDiff1)] with s hs a b
      exact (hasDerivAt_comp_update j (hs a b)).differentiableAt
    exact trace_mul_matrixPartialDeriv2_eq_neg_trace_mul_matrixPartialDeriv hIdem hEvU
      (fun a b ↦ (hasDerivAt_comp_update i (hDiff1.self_of_nhds a b)).differentiableAt)
      (fun a b ↦ (hasDerivAt_comp_update i (hDiff2 j a b)).differentiableAt)
  rw [show (-∑ j : Fin 2, (q j : ℂ) *
        (-∑ i : Fin 2, (q i : ℂ) * (P k * matrixPartialDeriv2 i j P k).trace)) =
      -∑ i : Fin 2, ∑ j : Fin 2, ((q i * q j : ℝ) : ℂ) *
        (matrixPartialDeriv i P k * matrixPartialDeriv j P k).trace by
    simp only [hTrEq, Fin.sum_univ_two, Complex.ofReal_mul]; ring] at hSecond
  exact hSecond.congr_of_eventuallyEq hEvDeriv

/-- Real part of the second directional derivative of the form factor at $s = 0$. -/
theorem re_deriv_deriv_formFactor_line_zero {P : (Fin 2 → ℝ) → Matrix n n ℂ} {k q : Fin 2 → ℝ}
    (hIdem : ∀ x, IsIdempotentElem (P x))
    (hDiff1 : ∀ᶠ x in nhds k, ∀ a b, DifferentiableAt ℝ (fun y ↦ P y a b) x)
    (hDiff2 : ∀ j a b, DifferentiableAt ℝ (fun x ↦ matrixPartialDeriv j P x a b) k) :
    (deriv (deriv (fun s : ℝ ↦ formFactor P k (s • q))) 0).re =
      -∑ i : Fin 2, ∑ j : Fin 2, q i * q j * bzQuantumMetric P k i j := by
  rw [(hasDerivAt_deriv_formFactor_line_zero hIdem hDiff1 hDiff2).deriv]; simp

/-- Quadratic small-$\mathbf{q}$ Taylor approximation to $\mathrm{Re}\,\mathrm{tr}[P(\mathbf{k})
P(\mathbf{k} - \mathbf{q})]$. -/
noncomputable def formFactorQuadApprox (P : (Fin 2 → ℝ) → Matrix n n ℂ) (k q : Fin 2 → ℝ) : ℝ :=
  ((P k).trace).re - (2 : ℝ)⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2, q i * q j * bzQuantumMetric P k i j
theorem formFactorQuadApprox_def (P : (Fin 2 → ℝ) → Matrix n n ℂ) (k q : Fin 2 → ℝ) :
    formFactorQuadApprox P k q =
      ((P k).trace).re -
        (2 : ℝ)⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2, q i * q j * bzQuantumMetric P k i j := by rfl

private lemma integral_cos_sq_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2) = Real.pi := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ t / 2 + Real.sin (2 * t) / 4)
    (fun θ _ ↦ by
      convert ((hasDerivAt_id' θ).div_const 2).fun_add
        (((by simpa using (hasDerivAt_id' θ).const_mul (2 : ℝ) :
          HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ).sin).div_const 4) using 1
      rw [Real.cos_two_mul]; ring)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos t ^ 2).intervalIntegrable 0 _)]
  have hS : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
  simp [hS]
private lemma integral_sin_sq_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2) = Real.pi := by
  rw [show (fun θ ↦ Real.sin θ ^ 2) = fun θ ↦ 1 - Real.cos θ ^ 2 from
      funext fun θ ↦ by linarith [Real.sin_sq_add_cos_sq θ],
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos t ^ 2).intervalIntegrable 0 _),
    intervalIntegral.integral_const, integral_cos_sq_two_pi]; simp; ring
private lemma integral_cos_mul_sin_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Real.sin t * Real.sin t / 2)
    (fun θ _ ↦ by
      convert ((Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_sin θ)).div_const 2 using 1; ring)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos t * Real.sin t).intervalIntegrable 0 _)]
  simp [Real.sin_two_pi]

/-- Exact isotropic radial-angular polar integral reducing the quadratic small-$\mathbf{q}$
interaction term to the isotropic Dirichlet energy density. -/
theorem polar_integral_quad_isotropic (v : ℝ → ℝ) (Q : ℝ) (g : Matrix (Fin 2) (Fin 2) ℝ) :
    ((2 * Real.pi) ^ 4)⁻¹ *
        ∫ r in (0 : ℝ)..Q, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          r * v r * ((2 : ℝ)⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2,
            (![r * Real.cos θ, r * Real.sin θ] i) *
              (![r * Real.cos θ, r * Real.sin θ] j) * g i j) =
      2 * dirichletCoupling v Q / (2 * Real.pi) ^ 2 * ((4 : ℝ)⁻¹ * (g 0 0 + g 1 1)) := by
  have hI : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 (2 * Real.pi) :=
    fun f hf ↦ hf.intervalIntegrable 0 (2 * Real.pi)
  have hAng : ∀ r : ℝ, (∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * v r * ((2 : ℝ)⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2,
          (![r * Real.cos θ, r * Real.sin θ] i) *
            (![r * Real.cos θ, r * Real.sin θ] j) * g i j)) =
      (Real.pi / 2 * (g 0 0 + g 1 1)) * (v r * r ^ 3) := fun r ↦ by
    rw [show (fun θ : ℝ ↦ r * v r * ((2 : ℝ)⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2,
          (![r * Real.cos θ, r * Real.sin θ] i) *
            (![r * Real.cos θ, r * Real.sin θ] j) * g i j)) =
        fun θ ↦ ((2 : ℝ)⁻¹ * (v r * r ^ 3)) *
          ((g 0 0 * Real.cos θ ^ 2 + (g 0 1 + g 1 0) * (Real.cos θ * Real.sin θ)) +
            g 1 1 * Real.sin θ ^ 2) from funext fun θ ↦ by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hI _ (by fun_prop)) (hI _ (by fun_prop)),
      intervalIntegral.integral_add (hI _ (by fun_prop)) (hI _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_sq_two_pi, integral_cos_mul_sin_two_pi,
      integral_sin_sq_two_pi]; ring
  simp_rw [hAng, intervalIntegral.integral_const_mul, dirichletCoupling_def]
  field_simp [Real.pi_ne_zero]; ring
end SmallQExpansion

/-! ### 3. Positive-Definite Metric Helpers, Trace Inequality, and Exact Saturation -/

section QuantumGeometry
variable {n : Type*} [Fintype n] {h : Matrix (Fin 2) (Fin 2) ℝ}

private lemma inv_eq_inv_det_smul_adjugate (h : Matrix (Fin 2) (Fin 2) ℝ) :
    h⁻¹ = (h.det)⁻¹ • Matrix.adjugate h := by rw [Matrix.inv_def, Ring.inverse_eq_inv']
/-- The inverse of a symmetric positive-definite $2 \times 2$ metric tensor is symmetric. -/
theorem hInv_symm (hh : IsPosDefMetric2 h) : h⁻¹.IsSymm := by
  rcases (isPosDefMetric2_iff h).mp hh with ⟨hSymm, _, _⟩
  rw [inv_eq_inv_det_smul_adjugate, Matrix.IsSymm, Matrix.transpose_smul,
    Matrix.adjugate_transpose, hSymm.eq]
/-- The $(0, 0)$ entry of the inverse of a positive-definite $2 \times 2$ metric is positive. -/
theorem hInv_00_pos (hh : IsPosDefMetric2 h) : 0 < h⁻¹ 0 0 := by
  rcases (isPosDefMetric2_iff h).mp hh with ⟨hSymm, h00, hDet⟩
  have h10 : h 1 0 = h 0 1 := congr_fun (congr_fun hSymm.eq 0) 1
  have hDetEq : h.det = h 0 0 * h 1 1 - h 0 1 ^ 2 := by rw [Matrix.det_fin_two, h10, sq]
  have h11 : 0 < h 1 1 :=
    pos_of_mul_pos_right (by nlinarith [hDetEq, hDet, sq_nonneg (h 0 1)]) h00.le
  rw [inv_eq_inv_det_smul_adjugate, Matrix.smul_apply, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_zero, smul_eq_mul]
  exact mul_pos (inv_pos.mpr hDet) h11
/-- Determinant identity $\det h \cdot \det(h^{-1}) = 1$ for a positive-definite metric. -/
theorem hDet_mul_hInv_det_eq_one (hh : IsPosDefMetric2 h) : h.det * (h⁻¹).det = 1 := by
  rcases (isPosDefMetric2_iff h).mp hh with ⟨_, _, hDet⟩
  rw [← Matrix.det_mul, Matrix.mul_nonsing_inv h (isUnit_iff_ne_zero.mpr hDet.ne'), Matrix.det_one]
private lemma hInv_det_pos (hh : IsPosDefMetric2 h) : 0 < (h⁻¹).det := by
  rcases (isPosDefMetric2_iff h).mp hh with ⟨_, _, hDet⟩
  exact pos_of_mul_pos_right (by linarith [hDet_mul_hInv_det_eq_one hh]) hDet.le
/-- For the identity metric $h = I_2$, the anisotropic metric trace equals $g_{00} + g_{11}$. -/
theorem anisotropicMetricTrace_one (dP : Fin 2 → Matrix n n ℂ) :
    anisotropicMetricTrace (1 : Matrix (Fin 2) (Fin 2) ℝ) dP =
      quantumMetricEntry dP 0 0 + quantumMetricEntry dP 1 1 := by
  rw [anisotropicMetricTrace_def, Matrix.det_one, Real.sqrt_one, one_mul,
    inv_eq_inv_det_smul_adjugate, Matrix.det_one, inv_one, Matrix.adjugate_one, one_smul]
  simp [Fin.sum_univ_two]
/-- Lower-triangular Cholesky square root $L$ of $h^{-1}$ with $L L^{\mathsf{T}} = h^{-1}$. -/
noncomputable def invMetricCholesky (h : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt (h⁻¹ 0 0), 0; h⁻¹ 0 1 / Real.sqrt (h⁻¹ 0 0), (Real.sqrt (h⁻¹ 0 0))⁻¹]
/-- The Cholesky factor $L$ of a positive-definite metric has unit determinant $\det L = 1$. -/
theorem invMetricCholesky_det (hh : IsPosDefMetric2 h) : (invMetricCholesky h).det = 1 := by
  rw [invMetricCholesky, Matrix.det_fin_two]; simp [(Real.sqrt_pos.mpr (hInv_00_pos hh)).ne']
/-- For a unimodular positive-definite $2 \times 2$ metric $h$, $L L^{\mathsf{T}} = h^{-1}$. -/
theorem invMetricCholesky_mul_transpose (hh : IsPosDefMetric2 h) (hUnim : h.det = 1) :
    invMetricCholesky h * (invMetricCholesky h)ᵀ = h⁻¹ := by
  have haPos := hInv_00_pos hh; have hsNe := (Real.sqrt_pos.mpr haPos).ne'
  have hSymm : h⁻¹ 1 0 = h⁻¹ 0 1 := congr_fun (congr_fun (hInv_symm hh).eq 0) 1
  have hDet1 : h⁻¹ 0 0 * h⁻¹ 1 1 - h⁻¹ 0 1 ^ 2 = 1 := by
    have h1 := hDet_mul_hInv_det_eq_one hh
    rw [hUnim, one_mul, Matrix.det_fin_two, hSymm] at h1; linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [invMetricCholesky, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
  · rw [Real.mul_self_sqrt haPos.le, mul_zero, add_zero]
  · field_simp [hsNe]; ring
  · rw [hSymm]; field_simp [hsNe]; ring
  · field_simp [hsNe]; nlinarith [Real.sq_sqrt haPos.le, hDet1]

/-- Exact anisotropic radial-angular polar integral for a unimodular positive-definite metric
$h$ via $\mathbf{q} = L \mathbf{p}$ with $L L^{\mathsf{T}} = h^{-1}$. -/
theorem polar_integral_quad_anisotropic (v : ℝ → ℝ) (Q : ℝ) (h g : Matrix (Fin 2) (Fin 2) ℝ)
    (hh : IsPosDefMetric2 h) (hUnim : h.det = 1) :
    ((2 * Real.pi) ^ 4)⁻¹ *
        ∫ r in (0 : ℝ)..Q, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          r * v r * ((2 : ℝ)⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2,
            ((invMetricCholesky h).mulVec ![r * Real.cos θ, r * Real.sin θ] i) *
              ((invMetricCholesky h).mulVec ![r * Real.cos θ, r * Real.sin θ] j) * g i j) =
      2 * dirichletCoupling v Q / (2 * Real.pi) ^ 2 *
        ((4 : ℝ)⁻¹ * Real.sqrt h.det * ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j * g i j) := by
  set L := invMetricCholesky h; let g' : Matrix (Fin 2) (Fin 2) ℝ := Lᵀ * g * L
  have hQuad : ∀ r θ : ℝ,
      (∑ i : Fin 2, ∑ j : Fin 2, (L.mulVec ![r * Real.cos θ, r * Real.sin θ] i) *
        (L.mulVec ![r * Real.cos θ, r * Real.sin θ] j) * g i j) =
      ∑ k : Fin 2, ∑ l : Fin 2, (![r * Real.cos θ, r * Real.sin θ] k) *
        (![r * Real.cos θ, r * Real.sin θ] l) * g' k l := fun r θ ↦ by
    simp only [g', Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  simp_rw [hQuad]; rw [polar_integral_quad_isotropic v Q g']
  have hT2 : g'.trace = (h⁻¹ * g).trace := by
    calc g'.trace = (Lᵀ * (g * L)).trace := by simp [g', mul_assoc]
      _ = (g * (L * Lᵀ)).trace := by rw [Matrix.trace_mul_comm, mul_assoc]
      _ = (h⁻¹ * g).trace := by rw [invMetricCholesky_mul_transpose hh hUnim, Matrix.trace_mul_comm]
  have hSymm : ∀ i j : Fin 2, h⁻¹ j i = h⁻¹ i j := fun i j ↦
    congr_fun (congr_fun (hInv_symm hh).eq i) j
  have hTr : g' 0 0 + g' 1 1 = ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j * g i j := by
    rw [show g' 0 0 + g' 1 1 = g'.trace by simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two],
      hT2, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hSymm i j]
  rw [hTr, hUnim, Real.sqrt_one, mul_one]

private lemma trace_conjTranspose_mul_self_re (A : Matrix n n ℂ) :
    ((Aᴴ * A).trace).re = ∑ i : n, ∑ j : n, Complex.normSq (A i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
private lemma trace_conjTranspose_mul_self_re_nonneg (A : Matrix n n ℂ) :
    0 ≤ ((Aᴴ * A).trace).re :=
  trace_conjTranspose_mul_self_re A ▸
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (A i j)
private lemma trace_conjTranspose_mul_self_re_eq_zero_iff (A : Matrix n n ℂ) :
    ((Aᴴ * A).trace).re = 0 ↔ A = 0 := by
  rw [trace_conjTranspose_mul_self_re]; refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (A i j)).mp h
  ext i j; exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    Complex.normSq_nonneg (A i k)).mp (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j))

/-- The off-diagonal component $A_i = Q (\partial_i P) P = (1 - P) (\partial_i P) P$. -/
def offDiagProjectorDeriv [DecidableEq n] (P X : Matrix n n ℂ) : Matrix n n ℂ :=
  complProjector P * X * P
theorem offDiagProjectorDeriv_def [DecidableEq n] (P X : Matrix n n ℂ) :
    offDiagProjectorDeriv P X = complProjector P * X * P := by rfl

variable {P : Matrix n n ℂ} {dP : Fin 2 → Matrix n n ℂ}
private lemma offDiagProjectorDeriv_eq_mul [DecidableEq n] {X : Matrix n n ℂ}
    (hP : IsIdempotentElem P) (hX : IsProjectorDeriv P X) :
    offDiagProjectorDeriv P X = X * P := by
  rw [offDiagProjectorDeriv_def, complProjector_mul_deriv hX, mul_assoc, hP.eq]
private lemma trace_conjTranspose_offDiagProjectorDeriv_mul [DecidableEq n] {X Y : Matrix n n ℂ}
    (hP : IsSlaterProjector P) (hXH : X.IsHermitian) (hXD : IsProjectorDeriv P X)
    (hYD : IsProjectorDeriv P Y) :
    ((offDiagProjectorDeriv P X)ᴴ * offDiagProjectorDeriv P Y).trace = (P * X * Y).trace := by
  rw [offDiagProjectorDeriv_eq_mul hP.isIdempotentElem hXD,
    offDiagProjectorDeriv_eq_mul hP.isIdempotentElem hYD, Matrix.conjTranspose_mul,
    hP.isHermitian.eq, hXH.eq, ← mul_assoc, Matrix.trace_mul_comm (P * X * Y) P,
    ← mul_assoc, ← mul_assoc, hP.isIdempotentElem.eq]
private lemma trace_conjTranspose_offDiagProjectorDeriv_swap [DecidableEq n]
    (P X Y : Matrix n n ℂ) :
    ((offDiagProjectorDeriv P Y)ᴴ * offDiagProjectorDeriv P X).trace =
      star (((offDiagProjectorDeriv P X)ᴴ * offDiagProjectorDeriv P Y).trace) := by
  rw [← Matrix.trace_conjTranspose]; simp [Matrix.conjTranspose_mul]
/-- Off-diagonal trace formula $g_{ij} = 2\,\mathrm{Re}\,\mathrm{tr}(A_i^\dagger A_j)$. -/
theorem quantumMetricEntry_eq_two_re_trace [DecidableEq n] (hP : IsSlaterProjector P)
    (hdPH : ∀ i, (dP i).IsHermitian) (hdPD : ∀ i, IsProjectorDeriv P (dP i)) (i j : Fin 2) :
    quantumMetricEntry dP i j =
      2 * (((offDiagProjectorDeriv P (dP i))ᴴ * offDiagProjectorDeriv P (dP j)).trace).re := by
  rw [quantumMetricEntry_apply,
    show dP i * dP j = dP i * P * dP j + P * dP i * dP j by rw [← add_mul, (hdPD i).eq],
    Matrix.trace_add, show (dP i * P * dP j).trace = (P * dP j * dP i).trace by
      rw [mul_assoc (dP i) P (dP j), Matrix.trace_mul_comm (dP i) (P * dP j), mul_assoc],
    ← trace_conjTranspose_offDiagProjectorDeriv_mul hP (hdPH i) (hdPD i) (hdPD j),
    ← trace_conjTranspose_offDiagProjectorDeriv_mul hP (hdPH j) (hdPD j) (hdPD i),
    trace_conjTranspose_offDiagProjectorDeriv_swap P (dP i) (dP j),
    Complex.add_re, Complex.star_def, Complex.conj_re]; ring
/-- Off-diagonal trace formula $F_{12} = -4\,\mathrm{Im}\,\mathrm{tr}(A_0^\dagger A_1)$. -/
theorem berryCurvatureDensity_eq_neg_four_im_trace [DecidableEq n] (hP : IsSlaterProjector P)
    (hdPH : ∀ i, (dP i).IsHermitian) (hdPD : ∀ i, IsProjectorDeriv P (dP i)) :
    berryCurvatureDensity P dP =
      -4 * (((offDiagProjectorDeriv P (dP 0))ᴴ * offDiagProjectorDeriv P (dP 1)).trace).im := by
  rw [berryCurvatureDensity_apply,
    show P * matrixComm (dP 0) (dP 1) = P * dP 0 * dP 1 - P * dP 1 * dP 0 by
      simp only [matrixComm_def, mul_sub, mul_assoc], Matrix.trace_sub,
    ← trace_conjTranspose_offDiagProjectorDeriv_mul hP (hdPH 0) (hdPD 0) (hdPD 1),
    ← trace_conjTranspose_offDiagProjectorDeriv_mul hP (hdPH 1) (hdPD 1) (hdPD 0),
    trace_conjTranspose_offDiagProjectorDeriv_swap P (dP 0) (dP 1),
    Complex.sub_im, Complex.star_def, Complex.conj_im]; ring

private lemma two_mul_re_trace_offDiag_lincomb [DecidableEq n] (hP : IsSlaterProjector P)
    (hdPH : ∀ i, (dP i).IsHermitian) (hdPD : ∀ i, IsProjectorDeriv P (dP i)) (a b c : ℝ) :
    2 * ((((a : ℂ) • offDiagProjectorDeriv P (dP 0) +
        ((b : ℂ) - I * (c : ℂ)) • offDiagProjectorDeriv P (dP 1))ᴴ *
      ((a : ℂ) • offDiagProjectorDeriv P (dP 0) +
        ((b : ℂ) - I * (c : ℂ)) • offDiagProjectorDeriv P (dP 1))).trace).re =
      a ^ 2 * quantumMetricEntry dP 0 0 + 2 * a * b * quantumMetricEntry dP 0 1 +
        (b ^ 2 + c ^ 2) * quantumMetricEntry dP 1 1 - a * c * berryCurvatureDensity P dP := by
  set A0 := offDiagProjectorDeriv P (dP 0); set A1 := offDiagProjectorDeriv P (dP 1)
  set w : ℂ := (b : ℂ) - I * (c : ℂ)
  rw [show ((a : ℂ) • A0 + w • A1)ᴴ * ((a : ℂ) • A0 + w • A1) =
      ((a : ℂ) * star (a : ℂ)) • (A0ᴴ * A0) + (((a : ℂ) * star w) • (A1ᴴ * A0) +
        ((w * star (a : ℂ)) • (A0ᴴ * A1) + (w * star w) • (A1ᴴ * A1))) by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, add_assoc]]
  simp only [Matrix.trace_add, Matrix.trace_smul,
    trace_conjTranspose_offDiagProjectorDeriv_swap P (dP 0) (dP 1),
    quantumMetricEntry_eq_two_re_trace hP hdPH hdPD 0 0,
    quantumMetricEntry_eq_two_re_trace hP hdPH hdPD 0 1,
    quantumMetricEntry_eq_two_re_trace hP hdPH hdPD 1 1,
    berryCurvatureDensity_eq_neg_four_im_trace hP hdPH hdPD, A0, A1, w, smul_eq_mul,
    Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, map_sub, map_mul, Complex.conj_ofReal,
    Complex.conj_I]; ring
/-- Parametric Cauchy-Schwarz inequality:
$a c F_{12} \le a^2 g_{00} + 2 a b g_{01} + (b^2 + c^2) g_{11}$. -/
theorem mul_berryCurvatureDensity_le_quadratic_quantumMetric (hP : IsSlaterProjector P)
    (hdPH : ∀ i, (dP i).IsHermitian) (hdPD : ∀ i, IsProjectorDeriv P (dP i)) (a b c : ℝ) :
    a * c * berryCurvatureDensity P dP ≤
      a ^ 2 * quantumMetricEntry dP 0 0 + 2 * a * b * quantumMetricEntry dP 0 1 +
        (b ^ 2 + c ^ 2) * quantumMetricEntry dP 1 1 := by
  classical
  have hPos := mul_nonneg zero_le_two (trace_conjTranspose_mul_self_re_nonneg
    ((a : ℂ) • offDiagProjectorDeriv P (dP 0) +
      ((b : ℂ) - I * (c : ℂ)) • offDiagProjectorDeriv P (dP 1)))
  rw [two_mul_re_trace_offDiag_lincomb hP hdPH hdPD a b c] at hPos; linarith

private lemma metric_trace_gap_eq [DecidableEq n] (hP : IsSlaterProjector P)
    (hdPH : ∀ i, (dP i).IsHermitian) (hdPD : ∀ i, IsProjectorDeriv P (dP i))
    (hh : IsPosDefMetric2 h) (s : ℝ) (hs : s ^ 2 = 1) :
    2 * ((((h⁻¹ 0 0 : ℂ) • offDiagProjectorDeriv P (dP 0) +
        ((h⁻¹ 0 1 : ℂ) - I * ((s * Real.sqrt (h⁻¹).det : ℝ) : ℂ)) •
          offDiagProjectorDeriv P (dP 1))ᴴ *
      ((h⁻¹ 0 0 : ℂ) • offDiagProjectorDeriv P (dP 0) +
        ((h⁻¹ 0 1 : ℂ) - I * ((s * Real.sqrt (h⁻¹).det : ℝ) : ℂ)) •
          offDiagProjectorDeriv P (dP 1))).trace).re =
      h⁻¹ 0 0 * Real.sqrt (h⁻¹).det *
        (anisotropicMetricTrace h dP - s * berryCurvatureDensity P dP) := by
  rcases (isPosDefMetric2_iff h).mp hh with ⟨_, _, hDetPos⟩
  have hSymm : h⁻¹ 1 0 = h⁻¹ 0 1 := congr_fun (congr_fun (hInv_symm hh).eq 0) 1
  have hc2 : Real.sqrt (h⁻¹).det ^ 2 = h⁻¹ 0 0 * h⁻¹ 1 1 - h⁻¹ 0 1 ^ 2 := by
    rw [Real.sq_sqrt (hInv_det_pos hh).le, Matrix.det_fin_two, hSymm]; ring
  have hSqrtMul : Real.sqrt h.det * Real.sqrt (h⁻¹).det = 1 := by
    rw [← Real.sqrt_mul hDetPos.le, hDet_mul_hInv_det_eq_one hh, Real.sqrt_one]
  set S := h⁻¹ 0 0 * quantumMetricEntry dP 0 0 + 2 * h⁻¹ 0 1 * quantumMetricEntry dP 0 1 +
    h⁻¹ 1 1 * quantumMetricEntry dP 1 1
  have hSum : ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j * quantumMetricEntry dP i j = S := by
    have hg : quantumMetricEntry dP 1 0 = quantumMetricEntry dP 0 1 := by
      rw [quantumMetricEntry_apply, quantumMetricEntry_apply, Matrix.trace_mul_comm]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hSymm, hg]; simp only [S]; ring
  rw [two_mul_re_trace_offDiag_lincomb hP hdPH hdPD (h⁻¹ 0 0) (h⁻¹ 0 1) (s * Real.sqrt (h⁻¹).det),
    anisotropicMetricTrace_def, hSum,
    show (s * Real.sqrt (h⁻¹).det) ^ 2 = Real.sqrt (h⁻¹).det ^ 2 by rw [mul_pow, hs, one_mul], hc2]
  have hMul : h⁻¹ 0 0 * S = h⁻¹ 0 0 * Real.sqrt (h⁻¹).det * (Real.sqrt h.det * S) := by
    calc h⁻¹ 0 0 * S = h⁻¹ 0 0 * ((Real.sqrt h.det * Real.sqrt (h⁻¹).det) * S) := by
          rw [hSqrtMul, one_mul]
      _ = _ := by ring
  simp only [S] at hMul; linarith
/-- Pointwise anisotropic quantum-geometric trace inequality $|F_{12}| \le \mathrm{tr}_h(g)$. -/
theorem abs_berryCurvatureDensity_le_anisotropicMetricTrace (hP : IsSlaterProjector P)
    (hdPH : ∀ i, (dP i).IsHermitian) (hdPD : ∀ i, IsProjectorDeriv P (dP i))
    (hh : IsPosDefMetric2 h) : |berryCurvatureDensity P dP| ≤ anisotropicMetricTrace h dP := by
  classical
  have hacPos := mul_pos (hInv_00_pos hh) (Real.sqrt_pos.mpr (hInv_det_pos hh))
  have hB : ∀ s : ℝ, s ^ 2 = 1 →
      0 ≤ anisotropicMetricTrace h dP - s * berryCurvatureDensity P dP := fun s hs ↦
    nonneg_of_mul_nonneg_right (by
      rw [← metric_trace_gap_eq hP hdPH hdPD hh s hs]
      exact mul_nonneg zero_le_two (trace_conjTranspose_mul_self_re_nonneg _)) hacPos
  rw [abs_le]; constructor <;> linarith [hB 1 (by norm_num), hB (-1) (by norm_num)]
private lemma metric_trace_eq_signed_iff [DecidableEq n] (hP : IsSlaterProjector P)
    (hdPH : ∀ i, (dP i).IsHermitian) (hdPD : ∀ i, IsProjectorDeriv P (dP i))
    (hh : IsPosDefMetric2 h) (s : ℝ) (hs : s ^ 2 = 1) :
    anisotropicMetricTrace h dP = s * berryCurvatureDensity P dP ↔
      ((h⁻¹ 0 0 : ℂ) • offDiagProjectorDeriv P (dP 0) +
        ((h⁻¹ 0 1 : ℂ) - I * ((s * Real.sqrt (h⁻¹).det : ℝ) : ℂ)) •
          offDiagProjectorDeriv P (dP 1)) = 0 := by
  have hacNe := (mul_pos (hInv_00_pos hh) (Real.sqrt_pos.mpr (hInv_det_pos hh))).ne'
  have hGap := metric_trace_gap_eq hP hdPH hdPD hh s hs
  rw [← trace_conjTranspose_mul_self_re_eq_zero_iff]
  refine ⟨fun hEq ↦ by rw [hEq, sub_self, mul_zero] at hGap; linarith, fun h0 ↦ ?_⟩
  rw [h0, mul_zero] at hGap
  exact sub_eq_zero.mp ((mul_eq_zero.mp hGap.symm).resolve_left hacNe)
/-- Exact pointwise saturation of $\mathrm{tr}_h(g) = F_{12}$. -/
theorem anisotropicMetricTrace_eq_berryCurvature_iff [DecidableEq n] (hP : IsSlaterProjector P)
    (hdPH : ∀ i, (dP i).IsHermitian) (hdPD : ∀ i, IsProjectorDeriv P (dP i))
    (hh : IsPosDefMetric2 h) :
    anisotropicMetricTrace h dP = berryCurvatureDensity P dP ↔
      ((h⁻¹ 0 0 : ℂ) • offDiagProjectorDeriv P (dP 0) +
        ((h⁻¹ 0 1 : ℂ) - I * (Real.sqrt (h⁻¹.det) : ℂ)) •
          offDiagProjectorDeriv P (dP 1)) = 0 := by
  simpa using metric_trace_eq_signed_iff hP hdPH hdPD hh 1 (by norm_num)
/-- Exact pointwise saturation of $\mathrm{tr}_h(g) = -F_{12}$. -/
theorem anisotropicMetricTrace_eq_neg_berryCurvature_iff [DecidableEq n] (hP : IsSlaterProjector P)
    (hdPH : ∀ i, (dP i).IsHermitian) (hdPD : ∀ i, IsProjectorDeriv P (dP i))
    (hh : IsPosDefMetric2 h) :
    anisotropicMetricTrace h dP = -berryCurvatureDensity P dP ↔
      ((h⁻¹ 0 0 : ℂ) • offDiagProjectorDeriv P (dP 0) +
        ((h⁻¹ 0 1 : ℂ) + I * (Real.sqrt (h⁻¹.det) : ℂ)) •
          offDiagProjectorDeriv P (dP 1)) = 0 := by
  simpa [sub_neg_eq_add] using metric_trace_eq_signed_iff hP hdPH hdPD hh (-1) (by norm_num)
end QuantumGeometry

/-! ### 4. Global Topological Bound, Ideal Band Optimality, and Ideal $\Rightarrow$ Harmonic -/

section SmoothHelpers
variable {n : Type*} {P : (Fin 2 → ℝ) → Matrix n n ℂ}
private lemma continuous_partialDeriv_of_contDiff1 {f : (Fin 2 → ℝ) → ℂ} (i : Fin 2)
    (hf : ContDiff ℝ 1 f) : Continuous (fun k ↦ partialDeriv i f k) := by
  rw [show (fun k ↦ partialDeriv i f k) = fun k ↦ fderiv ℝ f k (Pi.single i 1) from
    funext fun k ↦ partialDeriv_eq_fderiv_single i (hf.differentiable one_ne_zero k)]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
private lemma diffUpdate_of_C1 (hC1 : ∀ a b, ContDiff ℝ 1 (fun k ↦ P k a b)) (k : Fin 2 → ℝ)
    (i : Fin 2) (a b : n) : DifferentiableAt ℝ (fun s ↦ P (Function.update k i s) a b) (k i) :=
  (hasDerivAt_comp_update i ((hC1 a b).differentiable one_ne_zero k)).differentiableAt
private lemma contDiff1_partialDeriv_of_contDiff2 {f : (Fin 2 → ℝ) → ℂ} (j : Fin 2)
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (fun k ↦ partialDeriv j f k) := by
  rw [show (fun k ↦ partialDeriv j f k) = fun k ↦ fderiv ℝ f k (Pi.single j 1) from
    funext fun k ↦ partialDeriv_eq_fderiv_single j (hf.differentiable (by norm_num) k)]
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
private lemma partialDeriv2_eq_sndFDeriv {f : (Fin 2 → ℝ) → ℂ} (hf : ContDiff ℝ 2 f)
    (i j : Fin 2) (k : Fin 2 → ℝ) :
    partialDeriv2 i j f k = fderiv ℝ (fderiv ℝ f) k (Pi.single i 1) (Pi.single j 1) := by
  rw [partialDeriv2_def, show partialDeriv j f = fun x ↦ fderiv ℝ f x (Pi.single j 1) from
    funext fun x ↦ partialDeriv_eq_fderiv_single j (hf.differentiable (by norm_num) x)]
  have hDf : HasFDerivAt (fun x ↦ fderiv ℝ f x (Pi.single j 1))
      ((fderiv ℝ (fderiv ℝ f) k).flip (Pi.single j 1)) k := by
    simpa using ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero k
      ).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) k)
  rw [partialDeriv_eq_fderiv_single i hDf.differentiableAt, hDf.fderiv]; rfl
private lemma matrixPartialDeriv2_comm_of_contDiff2
    (hC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ P k a b)) (k : Fin 2 → ℝ) :
    matrixPartialDeriv2 1 0 P k = matrixPartialDeriv2 0 1 P k := by
  ext a b
  rw [matrixPartialDeriv2_apply, matrixPartialDeriv2_apply,
    partialDeriv2_eq_sndFDeriv (hC2 a b), partialDeriv2_eq_sndFDeriv (hC2 a b)]
  exact ((hC2 a b).contDiffAt.isSymmSndFDerivAt (by simp)).eq (Pi.single 1 1) (Pi.single 0 1)
end SmoothHelpers

section GlobalIdealBands
variable {n : Type*} [Fintype n] {h : Matrix (Fin 2) (Fin 2) ℝ}
  {P P' : (Fin 2 → ℝ) → Matrix n n ℂ}

private lemma continuous_bzBerryCurvature_of_contDiff1
    (hC1 : ∀ a b, ContDiff ℝ 1 (fun k ↦ P k a b)) : Continuous (bzBerryCurvature P) := by
  have hPCont : ∀ a b, Continuous (fun k ↦ P k a b) := fun a b ↦ (hC1 a b).continuous
  have hDCont : ∀ i a b, Continuous (fun k ↦ matrixPartialDeriv i P k a b) := fun i a b ↦ by
    simpa [matrixPartialDeriv_apply] using continuous_partialDeriv_of_contDiff1 i (hC1 a b)
  rw [show bzBerryCurvature P = fun k ↦ -2 * (∑ a : n, ∑ b : n, P k a b *
      ((∑ c : n, matrixPartialDeriv 0 P k b c * matrixPartialDeriv 1 P k c a) -
        ∑ c : n, matrixPartialDeriv 1 P k b c * matrixPartialDeriv 0 P k c a)).im from
    funext fun k ↦ by simp [bzBerryCurvature_def, berryCurvatureDensity_apply, matrixComm_def,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]]; fun_prop
private lemma continuous_anisotropicMetricTrace_of_contDiff1 (h : Matrix (Fin 2) (Fin 2) ℝ)
    (hC1 : ∀ a b, ContDiff ℝ 1 (fun k ↦ P k a b)) :
    Continuous (fun k ↦ anisotropicMetricTrace h (fun i ↦ matrixPartialDeriv i P k)) := by
  have hDCont : ∀ i a b, Continuous (fun k ↦ matrixPartialDeriv i P k a b) := fun i a b ↦ by
    simpa [matrixPartialDeriv_apply] using continuous_partialDeriv_of_contDiff1 i (hC1 a b)
  rw [show (fun k ↦ anisotropicMetricTrace h (fun i ↦ matrixPartialDeriv i P k)) = fun k ↦
      Real.sqrt h.det * ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
        (∑ a : n, ∑ b : n, matrixPartialDeriv i P k a b * matrixPartialDeriv j P k b a).re from
    funext fun k ↦ by simp [anisotropicMetricTrace_def, quantumMetricEntry_apply, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply]]; fun_prop
private lemma pointwise_trace_le_of_contDiff1 (hh : IsPosDefMetric2 h)
    (hP : ∀ k, IsSlaterProjector (P k)) (hC1 : ∀ a b, ContDiff ℝ 1 (fun k ↦ P k a b))
    (k : Fin 2 → ℝ) :
    |bzBerryCurvature P k| ≤ anisotropicMetricTrace h (fun i ↦ matrixPartialDeriv i P k) := by
  rw [bzBerryCurvature_def]
  exact abs_berryCurvatureDensity_le_anisotropicMetricTrace (hP k)
    (fun i ↦ isHermitian_matrixPartialDeriv (fun x ↦ (hP x).isHermitian) (diffUpdate_of_C1 hC1 k i))
    (fun i ↦ isProjectorDeriv_matrixPartialDeriv (fun x ↦ (hP x).isIdempotentElem)
      (diffUpdate_of_C1 hC1 k i)) hh
private lemma pi_mul_abs_bzChernNumber_eq (P : (Fin 2 → ℝ) → Matrix n n ℂ) :
    Real.pi * |bzChernNumber P| = (4 : ℝ)⁻¹ * |bzIntegral (bzBerryCurvature P)| := by
  rw [bzChernNumber_def, abs_mul, abs_inv, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos Real.pi_pos]; field_simp [Real.pi_ne_zero]

/-- The Dirichlet energy equals one quarter of the Brillouin-zone integral of the anisotropic
quantum metric trace. -/
theorem bzDirichletEnergy_eq_quarter_bzIntegral_anisotropicMetricTrace
    (h : Matrix (Fin 2) (Fin 2) ℝ) (P : (Fin 2 → ℝ) → Matrix n n ℂ) :
    bzDirichletEnergy h P =
      (4 : ℝ)⁻¹ *
        bzIntegral (fun k ↦ anisotropicMetricTrace h (fun i ↦ matrixPartialDeriv i P k)) := by
  rw [bzDirichletEnergy_def]; simp only [dirichletEnergyDensity_def]; exact bzIntegral_const_mul _ _
/-- Global topological lower bound $\pi |\mathcal{C}(P)| \le E_{\mathrm{D}}(P)$ for any $C^1$
Slater projector band $P$ and positive-definite metric $h$. -/
theorem pi_mul_abs_bzChernNumber_le_bzDirichletEnergy (hh : IsPosDefMetric2 h)
    (hP : ∀ k, IsSlaterProjector (P k)) (hC1 : ∀ a b, ContDiff ℝ 1 (fun k ↦ P k a b)) :
    Real.pi * |bzChernNumber P| ≤ bzDirichletEnergy h P := by
  have hCF := (continuous_bzBerryCurvature_of_contDiff1 hC1).continuousOn (s := bzSet)
  have hCG := (continuous_anisotropicMetricTrace_of_contDiff1 h hC1).continuousOn (s := bzSet)
  rw [pi_mul_abs_bzChernNumber_eq, bzDirichletEnergy_eq_quarter_bzIntegral_anisotropicMetricTrace]
  exact mul_le_mul_of_nonneg_left ((abs_bzIntegral_le_bzIntegral_abs hCF).trans
    (bzIntegral_mono hCF.abs hCG fun k _ ↦ pointwise_trace_le_of_contDiff1 hh hP hC1 k))
    (by positivity)
/-- Pointwise characterization of $C^1$ ideal Chern bands. -/
theorem isBZIdealChernBand_iff_pointwise (hh : IsPosDefMetric2 h)
    (hP : ∀ k, IsSlaterProjector (P k)) (hC1 : ∀ a b, ContDiff ℝ 1 (fun k ↦ P k a b)) :
    IsBZIdealChernBand h P ↔
      (∀ k ∈ bzSet,
        anisotropicMetricTrace h (fun i ↦ matrixPartialDeriv i P k) = |bzBerryCurvature P k|) ∧
      ((∀ k ∈ bzSet, 0 ≤ bzBerryCurvature P k) ∨ (∀ k ∈ bzSet, bzBerryCurvature P k ≤ 0)) := by
  have hCF := (continuous_bzBerryCurvature_of_contDiff1 hC1).continuousOn (s := bzSet)
  have hCG := (continuous_anisotropicMetricTrace_of_contDiff1 h hC1).continuousOn (s := bzSet)
  have hPt : ∀ k ∈ bzSet, |bzBerryCurvature P k| ≤
      anisotropicMetricTrace h (fun i ↦ matrixPartialDeriv i P k) :=
    fun k _ ↦ pointwise_trace_le_of_contDiff1 hh hP hC1 k
  have hGap := bzIntegral_eq_zero_iff_of_continuousOn_nonneg (hCG.fun_sub hCF.abs)
    fun k hk ↦ sub_nonneg.mpr (hPt k hk)
  rw [bzIntegral_sub hCG hCF.abs] at hGap
  rw [isBZIdealChernBand_iff, pi_mul_abs_bzChernNumber_eq,
    bzDirichletEnergy_eq_quarter_bzIntegral_anisotropicMetricTrace]
  refine ⟨fun hEq ↦ ⟨fun k hk ↦ sub_eq_zero.mp (hGap.mp (by
        linarith [abs_bzIntegral_le_bzIntegral_abs hCF, bzIntegral_mono hCF.abs hCG hPt]) k hk),
      (abs_bzIntegral_eq_bzIntegral_abs_iff_of_continuousOn hCF).mp (by
        linarith [abs_bzIntegral_le_bzIntegral_abs hCF, bzIntegral_mono hCF.abs hCG hPt])⟩,
    fun ⟨hSat, hSign⟩ ↦ ?_⟩
  have h1 := (abs_bzIntegral_eq_bzIntegral_abs_iff_of_continuousOn hCF).mpr hSign
  have h2 := hGap.mpr fun k hk ↦ sub_eq_zero.mpr (hSat k hk)
  linarith
/-- Ideal Chern bands globally minimize $E_{\mathrm{D}}$ among all $C^1$ Slater projector bands
sharing the same Chern number. -/
theorem isBZIdealChernBand_le_bzDirichletEnergy (hh : IsPosDefMetric2 h)
    (hIdeal : IsBZIdealChernBand h P) (hP' : ∀ k, IsSlaterProjector (P' k))
    (hC1' : ∀ a b, ContDiff ℝ 1 (fun k ↦ P' k a b)) (hChern : bzChernNumber P' = bzChernNumber P) :
    bzDirichletEnergy h P ≤ bzDirichletEnergy h P' := by
  rw [(isBZIdealChernBand_iff h P).mp hIdeal, ← hChern]
  exact pi_mul_abs_bzChernNumber_le_bzDirichletEnergy hh hP' hC1'

private lemma bzHarmonic_of_holomorphic_eq [DecidableEq n] (hh : IsPosDefMetric2 h)
    (hP : ∀ k, IsSlaterProjector (P k)) (hC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ P k a b))
    (w : ℂ) (hwSum : w + star w = 2 * (h⁻¹ 0 1 : ℂ))
    (hwProd : w * star w = ((h⁻¹ 0 0 * h⁻¹ 1 1 : ℝ) : ℂ))
    (hHol : ∀ k ∈ bzSet, (h⁻¹ 0 0 : ℂ) • offDiagProjectorDeriv (P k) (matrixPartialDeriv 0 P k) +
      w • offDiagProjectorDeriv (P k) (matrixPartialDeriv 1 P k) = 0) : IsBZHarmonicBand h P := by
  let a : ℝ := h⁻¹ 0 0; let b : ℝ := h⁻¹ 0 1
  have hC1 : ∀ r c, ContDiff ℝ 1 (fun k ↦ P k r c) := fun r c ↦ (hC2 r c).of_le (by norm_num)
  have hD1 := diffUpdate_of_C1 hC1
  have hD2 : ∀ x i j r c,
      DifferentiableAt ℝ (fun s ↦ matrixPartialDeriv j P (Function.update x i s) r c) (x i) :=
    fun x i j r c ↦ by
      simpa [matrixPartialDeriv_apply] using (hasDerivAt_comp_update i
        ((contDiff1_partialDeriv_of_contDiff2 j (hC2 r c)).differentiable one_ne_zero x)
        ).differentiableAt
  let bzOpen : Set (Fin 2 → ℝ) :=
    {k | k 0 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∧ k 1 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)}
  have hOnOpen : ∀ k ∈ bzOpen, complProjector (P k) * bzAnisotropicLaplacian h P k * P k = 0 := by
    intro k hk; set Q := complProjector (P k); set d2 := fun i j ↦ matrixPartialDeriv2 i j P k
    have hDiffEq : ∀ i : Fin 2,
        (a : ℂ) • (d2 i 0 * P k + matrixPartialDeriv 0 P k * matrixPartialDeriv i P k) +
          w • (d2 i 1 * P k + matrixPartialDeriv 1 P k * matrixPartialDeriv i P k) = 0 := fun i ↦ by
      let U s := Function.update k i s
      have hEvZero : ∀ᶠ s in nhds (k i), (a : ℂ) • (matrixPartialDeriv 0 P (U s) * P (U s)) +
          w • (matrixPartialDeriv 1 P (U s) * P (U s)) = 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds (by fin_cases i <;> [exact hk.1; exact hk.2])] with s hs
        have hxBZ : U s ∈ bzSet := (mem_bzSet_iff _).mpr <| by
          fin_cases i
          · exact ⟨Set.Ioo_subset_Icc_self (by simpa [U] using hs),
              Set.Ioo_subset_Icc_self (by simpa [U] using hk.2)⟩
          · exact ⟨Set.Ioo_subset_Icc_self (by simpa [U] using hk.1),
              Set.Ioo_subset_Icc_self (by simpa [U] using hs)⟩
        have hH := hHol (U s) hxBZ
        rwa [offDiagProjectorDeriv_eq_mul (hP _).isIdempotentElem
            (isProjectorDeriv_matrixPartialDeriv (fun y ↦ (hP y).isIdempotentElem) (hD1 _ 0)),
          offDiagProjectorDeriv_eq_mul (hP _).isIdempotentElem
            (isProjectorDeriv_matrixPartialDeriv (fun y ↦ (hP y).isIdempotentElem) (hD1 _ 1))] at hH
      ext r c
      have hProd : ∀ j : Fin 2,
          HasDerivAt (fun s ↦ (matrixPartialDeriv j P (U s) * P (U s)) r c)
            ((d2 i j * P k + matrixPartialDeriv j P k * matrixPartialDeriv i P k) r c) (k i) :=
        fun j ↦ by
        have hM := hasDerivAt_matrix_mul_entry
          (fun m ↦ hasDerivAt_matrixPartialDeriv2_entry (hD2 k i j r m))
          (fun m ↦ hasDerivAt_matrixPartialDeriv_entry (hD1 k i m c))
        rw [Function.update_eq_self] at hM; exact hM
      have hEvE : (fun s ↦ (a : ℂ) * (matrixPartialDeriv 0 P (U s) * P (U s)) r c +
          w * (matrixPartialDeriv 1 P (U s) * P (U s)) r c) =ᶠ[nhds (k i)] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hEvZero] with s hs
        simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using congr_fun (congr_fun hs r) c
      simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] using
        ((((hProd 0).const_mul (a : ℂ)).fun_add ((hProd 1).const_mul w)).congr_of_eventuallyEq
          hEvE.symm).unique (hasDerivAt_const (k i) 0)
    have hKill : ∀ j i : Fin 2,
        Q * (matrixPartialDeriv j P k * matrixPartialDeriv i P k) * P k = 0 := fun j i ↦ by
      have hPDj := isProjectorDeriv_matrixPartialDeriv (fun y ↦ (hP y).isIdempotentElem) (hD1 k j)
      have hPDi := isProjectorDeriv_matrixPartialDeriv (fun y ↦ (hP y).isIdempotentElem) (hD1 k i)
      calc Q * (matrixPartialDeriv j P k * matrixPartialDeriv i P k) * P k
          = matrixPartialDeriv j P k * (P k * matrixPartialDeriv i P k * P k) := by
            rw [← mul_assoc Q, complProjector_mul_deriv hPDj]; simp only [mul_assoc]
        _ = 0 := by rw [mul_deriv_mul_eq_zero (hP k).isIdempotentElem hPDi, mul_zero]
    have hProj : ∀ i : Fin 2,
        (a : ℂ) • (Q * d2 i 0 * P k) + w • (Q * d2 i 1 * P k) = 0 := fun i ↦ by
      have hM : Q * ((a : ℂ) • (d2 i 0 * P k +
            matrixPartialDeriv 0 P k * matrixPartialDeriv i P k) +
          w • (d2 i 1 * P k + matrixPartialDeriv 1 P k * matrixPartialDeriv i P k)) * P k = 0 := by
        rw [hDiffEq i, mul_zero, zero_mul]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hKill, add_zero, mul_assoc,
        (hP k).isIdempotentElem.eq] at hM; simpa only [mul_assoc] using hM
    have hComb : (a : ℂ) • ((a : ℂ) • (Q * d2 0 0 * P k) + w • (Q * d2 0 1 * P k)) +
        star w • ((a : ℂ) • (Q * d2 1 0 * P k) + w • (Q * d2 1 1 * P k)) = 0 := by
      rw [hProj 0, hProj 1, smul_zero, smul_zero, add_zero]
    have hComm : d2 1 0 = d2 0 1 := matrixPartialDeriv2_comm_of_contDiff2 hC2 k
    have hLap : bzAnisotropicLaplacian h P k =
        (a : ℂ) • d2 0 0 + (2 * (b : ℂ)) • d2 0 1 + (h⁻¹ 1 1 : ℂ) • d2 1 1 := by
      have hSymm : h⁻¹ 1 0 = b := congr_fun (congr_fun (hInv_symm hh).eq 0) 1
      rw [bzAnisotropicLaplacian_def, anisotropicLaplacian_def, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two, hSymm, show matrixPartialDeriv2 1 0 P k = d2 0 1 from hComm]
      ext r c; simp [a, b, d2]; ring
    have hScaled : (a : ℂ) • (Q * bzAnisotropicLaplacian h P k * P k) = 0 := by
      rw [← hComb, hLap, hComm]
      have h1 : (a : ℂ) * w + star w * (a : ℂ) = (a : ℂ) * (2 * (b : ℂ)) := by rw [← hwSum]; ring
      have h2 : star w * w = (a : ℂ) * (h⁻¹ 1 1 : ℂ) := by rw [mul_comm, hwProd, Complex.ofReal_mul]
      simp only [mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, h2]
      rw [← h1, add_smul]; abel
    exact (smul_eq_zero.mp hScaled).resolve_left (Complex.ofReal_ne_zero.mpr (hInv_00_pos hh).ne')
  have hContEntry : ∀ r c,
      Continuous (fun k ↦ (complProjector (P k) * bzAnisotropicLaplacian h P k * P k) r c) := by
    intro r c
    have hPCont : ∀ r' c', Continuous (fun k ↦ P k r' c') := fun r' c' ↦ (hC1 r' c').continuous
    have hD2Cont : ∀ i j r' c', Continuous (fun k ↦ matrixPartialDeriv2 i j P k r' c') :=
      fun i j r' c' ↦ by
        simpa [matrixPartialDeriv2_apply, partialDeriv2_def] using
          continuous_partialDeriv_of_contDiff1 i (contDiff1_partialDeriv_of_contDiff2 j (hC2 r' c'))
    rw [show (fun k ↦ (complProjector (P k) * bzAnisotropicLaplacian h P k * P k) r c) =
        fun k ↦ ∑ y : n, (∑ x : n, ((1 : Matrix n n ℂ) r x - P k r x) *
          (∑ i : Fin 2, ∑ j : Fin 2, (h⁻¹ i j : ℂ) * matrixPartialDeriv2 i j P k x y)) *
          P k y c from funext fun k ↦ by
      simp [bzAnisotropicLaplacian_def, anisotropicLaplacian_def, Matrix.mul_apply,
        complProjector_apply]]; fun_prop
  have hSubClosure : bzSet ⊆ closure bzOpen := by
    have hOpenPi : bzOpen = Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
      ext k; simp only [bzOpen, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two]
    rw [bzSet_eq_pi, hOpenPi, closure_pi_set]
    exact fun k hk i hi ↦ (closure_Ioo Real.two_pi_pos.ne).symm ▸ hk i hi
  rw [isBZHarmonicBand_iff]; intro k hk; rw [isHarmonicProjectorQPP_iff]; ext r c
  exact closure_minimal (fun x hx ↦ by simp [hOnOpen x hx])
    (isClosed_eq (hContEntry r c) continuous_const) (hSubClosure hk)

/-- Every $C^2$ ideal Chern band satisfies the generalized Landau level (harmonic band) equation
$Q(\mathbf{k}) (\Delta_h P(\mathbf{k})) P(\mathbf{k}) = 0$ on $\mathrm{BZ}^2$. -/
theorem isBZIdealChernBand_imp_isBZHarmonicBand [DecidableEq n] (hh : IsPosDefMetric2 h)
    (hP : ∀ k, IsSlaterProjector (P k)) (hC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ P k a b))
    (hIdeal : IsBZIdealChernBand h P) : IsBZHarmonicBand h P := by
  have hC1 : ∀ a b, ContDiff ℝ 1 (fun k ↦ P k a b) := fun a b ↦ (hC2 a b).of_le (by norm_num)
  obtain ⟨hEq, hSign⟩ := (isBZIdealChernBand_iff_pointwise hh hP hC1).mp hIdeal
  have hInv10 : h⁻¹ 1 0 = h⁻¹ 0 1 := congr_fun (congr_fun (hInv_symm hh).eq 0) 1
  have hc2 : Real.sqrt (h⁻¹).det ^ 2 = h⁻¹ 0 0 * h⁻¹ 1 1 - h⁻¹ 0 1 ^ 2 := by
    rw [Real.sq_sqrt (hInv_det_pos hh).le, Matrix.det_fin_two, hInv10]; ring
  have hBranch : ∀ s : ℝ, s ^ 2 = 1 →
      (∀ k ∈ bzSet, anisotropicMetricTrace h (fun i ↦ matrixPartialDeriv i P k) =
        s * bzBerryCurvature P k) → IsBZHarmonicBand h P := fun s hs hSat ↦ by
    refine bzHarmonic_of_holomorphic_eq hh hP hC2
      ((h⁻¹ 0 1 : ℂ) - I * ((s * Real.sqrt (h⁻¹.det) : ℝ) : ℂ)) (by simp; ring) ?_ fun k hk ↦ ?_
    · simp only [Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      have hAlg : ((h⁻¹ 0 1 : ℂ) - I * ((s * Real.sqrt (h⁻¹.det) : ℝ) : ℂ)) *
          ((h⁻¹ 0 1 : ℂ) - -I * ((s * Real.sqrt (h⁻¹.det) : ℝ) : ℂ)) =
          (((h⁻¹ 0 1 ^ 2 + s ^ 2 * Real.sqrt (h⁻¹.det) ^ 2 : ℝ) : ℂ)) := by
        push_cast; linear_combination -(s : ℂ) ^ 2 * (Real.sqrt (h⁻¹.det) : ℂ) ^ 2 * Complex.I_sq
      rw [hAlg, hs, one_mul, hc2]; congr 1; ring
    · exact (metric_trace_eq_signed_iff (hP k)
        (fun i ↦ isHermitian_matrixPartialDeriv (fun x ↦ (hP x).isHermitian)
          (diffUpdate_of_C1 hC1 k i))
        (fun i ↦ isProjectorDeriv_matrixPartialDeriv (fun x ↦ (hP x).isIdempotentElem)
          (diffUpdate_of_C1 hC1 k i)) hh s hs).mp (by rw [hSat k hk, bzBerryCurvature_def])
  rcases hSign with hPos | hNeg
  · exact hBranch 1 (by norm_num) fun k hk ↦ by rw [hEq k hk, abs_of_nonneg (hPos k hk), one_mul]
  · exact hBranch (-1) (by norm_num) fun k hk ↦ by rw [hEq k hk, abs_of_nonpos (hNeg k hk)]; ring

/-! ### 5. Brillouin-Zone-Integrated Quantum Metric (`eq:hij`) -/

/-- The Brillouin-zone-integrated quantum metric tensor
$\bar{g}_{ij} = \int_{\mathrm{BZ}^2} \frac{d^2\mathbf{k}}{(2\pi)^2}\, g_{ij}(\mathbf{k})$
(`arxiv_v2.tex:191-194`, `eq:hij`). -/
noncomputable def bzIntegratedQuantumMetric (P : (Fin 2 → ℝ) → Matrix n n ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ((2 * Real.pi) ^ 2)⁻¹ * bzIntegral (fun k ↦ bzQuantumMetric P k i j)

@[simp]
theorem bzIntegratedQuantumMetric_apply (P : (Fin 2 → ℝ) → Matrix n n ℂ) (i j : Fin 2) :
    bzIntegratedQuantumMetric P i j =
      ((2 * Real.pi) ^ 2)⁻¹ * bzIntegral (fun k ↦ bzQuantumMetric P k i j) := by
  rfl

/-- Symmetry $\bar{g}^{\mathsf{T}} = \bar{g}$ of the Brillouin-zone-integrated quantum metric
(`arxiv_v2.tex:191-194`). -/
theorem isSymm_bzIntegratedQuantumMetric (P : (Fin 2 → ℝ) → Matrix n n ℂ) :
    (bzIntegratedQuantumMetric P).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, bzIntegratedQuantumMetric_apply, bzIntegratedQuantumMetric_apply,
    show (fun k ↦ bzQuantumMetric P k j i) = fun k ↦ bzQuantumMetric P k i j from
      funext fun k ↦ by
        rw [bzQuantumMetric_apply, bzQuantumMetric_apply, Matrix.trace_mul_comm]]

private lemma continuous_bzQuantumMetric_entry_of_contDiff1
    (hC1 : ∀ a b, ContDiff ℝ 1 (fun k ↦ P k a b)) (i j : Fin 2) :
    Continuous (fun k ↦ bzQuantumMetric P k i j) := by
  have hDCont : ∀ m a b, Continuous (fun k ↦ matrixPartialDeriv m P k a b) := fun m a b ↦ by
    simpa [matrixPartialDeriv_apply] using continuous_partialDeriv_of_contDiff1 m (hC1 a b)
  rw [show (fun k ↦ bzQuantumMetric P k i j) = fun k ↦
      (∑ a : n, ∑ b : n, matrixPartialDeriv i P k a b * matrixPartialDeriv j P k b a).re from
    funext fun k ↦ by
      simp [bzQuantumMetric_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]]
  fun_prop

/-- Positive semidefiniteness of the Brillouin-zone-integrated quantum metric quadratic form
$\sum_{i,j} w_i \bar{g}_{ij} w_j \ge 0$ for any $C^1$ Slater projector band $P$
(`arxiv_v2.tex:191-194`). -/
theorem quadraticForm_bzIntegratedQuantumMetric_nonneg
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) (hP : ∀ k, IsSlaterProjector (P k))
    (hC1 : ∀ a b, ContDiff ℝ 1 (fun k ↦ P k a b)) (w : Fin 2 → ℝ) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, w i * bzIntegratedQuantumMetric P i j * w j := by
  have hPtNonneg : ∀ k : Fin 2 → ℝ,
      0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, w i * bzQuantumMetric P k i j * w j := by
    intro k
    let dP : Fin 2 → Matrix n n ℂ := fun i ↦ matrixPartialDeriv i P k
    have hHerm : ∀ i : Fin 2, (dP i)ᴴ = dP i := fun i ↦
      (isHermitian_matrixPartialDeriv (fun x ↦ (hP x).isHermitian)
        (diffUpdate_of_C1 hC1 k i)).eq
    let X : Matrix n n ℂ := (w 0 : ℂ) • dP 0 + (w 1 : ℂ) • dP 1
    have hX := trace_conjTranspose_mul_self_re_nonneg X
    have hExpand : Xᴴ * X =
        ((w 0 : ℂ) * star (w 0 : ℂ)) • ((dP 0)ᴴ * dP 0) +
          (((w 0 : ℂ) * star (w 1 : ℂ)) • ((dP 1)ᴴ * dP 0) +
            (((w 1 : ℂ) * star (w 0 : ℂ)) • ((dP 0)ᴴ * dP 1) +
              ((w 1 : ℂ) * star (w 1 : ℂ)) • ((dP 1)ᴴ * dP 1))) := by
      simp only [X, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, add_assoc]
    rw [hExpand, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      hHerm 0, hHerm 1] at hX
    simp only [Fin.sum_univ_two, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_ofReal,
      bzQuantumMetric_apply] at hX ⊢
    dsimp only [dP] at hX
    linarith
  have hCont : ∀ i j : Fin 2, ContinuousOn (fun k ↦ w i * bzQuantumMetric P k i j * w j) bzSet :=
    fun i j ↦ ((continuous_const.mul
      (continuous_bzQuantumMetric_entry_of_contDiff1 hC1 i j)).mul continuous_const).continuousOn
  have hPull : ∀ i j : Fin 2,
      w i * bzIntegratedQuantumMetric P i j * w j =
        ((2 * Real.pi) ^ 2)⁻¹ * bzIntegral (fun k ↦ w i * bzQuantumMetric P k i j * w j) :=
    fun i j ↦ by
      rw [bzIntegratedQuantumMetric_apply,
        show (fun k ↦ w i * bzQuantumMetric P k i j * w j) =
          fun k ↦ (w i * w j) * bzQuantumMetric P k i j from funext fun k ↦ by ring,
        bzIntegral_const_mul]; ring
  have hSumEq : (∑ i : Fin 2, ∑ j : Fin 2, w i * bzIntegratedQuantumMetric P i j * w j) =
      ((2 * Real.pi) ^ 2)⁻¹ *
        bzIntegral (fun k ↦ ∑ i : Fin 2, ∑ j : Fin 2, w i * bzQuantumMetric P k i j * w j) := by
    simp only [Fin.sum_univ_two, hPull]
    rw [← mul_add, ← mul_add, ← mul_add,
      ← bzIntegral_add (hCont 0 0) (hCont 0 1),
      ← bzIntegral_add (hCont 1 0) (hCont 1 1),
      ← bzIntegral_add ((hCont 0 0).fun_add (hCont 0 1)) ((hCont 1 0).fun_add (hCont 1 1))]
  rw [hSumEq]
  exact mul_nonneg (by positivity) (bzIntegral_nonneg fun k _ ↦ hPtNonneg k)

/-- Positive definiteness of the Brillouin-zone-integrated quantum metric tensor whenever its
$(0, 0)$ entry and determinant are strictly positive (`arxiv_v2.tex:191-194`, `eq:hij`). -/
theorem isPosDefMetric2_bzIntegratedQuantumMetric
    (P : (Fin 2 → ℝ) → Matrix n n ℂ)
    (h00 : 0 < bzIntegratedQuantumMetric P 0 0)
    (hDet : 0 < (bzIntegratedQuantumMetric P).det) :
    IsPosDefMetric2 (bzIntegratedQuantumMetric P) :=
  (isPosDefMetric2_iff _).mpr ⟨isSymm_bzIntegratedQuantumMetric P, h00, hDet⟩

/-- Unimodular normalization $h_0 = (\det h)^{-1/2} h$ of a $2 \times 2$ metric tensor
(`eq:hij`, `arxiv_v2.tex:190-194`). -/
noncomputable def unimodularMetric (h : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt h.det)⁻¹ • h
theorem unimodularMetric_def (h : Matrix (Fin 2) (Fin 2) ℝ) :
    unimodularMetric h = (Real.sqrt h.det)⁻¹ • h := by rfl

/-- The unimodular normalization of a $2 \times 2$ metric with positive determinant has unit
determinant (`eq:hij`, `arxiv_v2.tex:190-194`). -/
theorem det_unimodularMetric {h : Matrix (Fin 2) (Fin 2) ℝ} (hDet : 0 < h.det) :
    (unimodularMetric h).det = 1 := by
  rw [unimodularMetric_def, Matrix.det_smul, Fintype.card_fin, inv_pow,
    Real.sq_sqrt hDet.le, inv_mul_cancel₀ hDet.ne']

/-- The unimodular normalization of a symmetric positive-definite $2 \times 2$ metric is
symmetric positive definite (`eq:hij`, `arxiv_v2.tex:190-194`). -/
theorem isPosDefMetric2_unimodularMetric {h : Matrix (Fin 2) (Fin 2) ℝ} (hh : IsPosDefMetric2 h) :
    IsPosDefMetric2 (unimodularMetric h) := by
  rcases (isPosDefMetric2_iff h).mp hh with ⟨hSymm, h00, hDet⟩
  refine (isPosDefMetric2_iff _).mpr ⟨?_, ?_, by rw [det_unimodularMetric hDet]; norm_num⟩
  · rw [unimodularMetric_def, Matrix.IsSymm, Matrix.transpose_smul, hSymm.eq]
  · rw [unimodularMetric_def, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hDet)) h00

private lemma smul_inv_fin_two {a : ℝ} (ha : a ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (a • M)⁻¹ = a⁻¹ • M⁻¹ := by
  rw [inv_eq_inv_det_smul_adjugate, inv_eq_inv_det_smul_adjugate, Matrix.det_smul,
    Fintype.card_fin, smul_smul,
    show Matrix.adjugate (a • M) = a • Matrix.adjugate M by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two], smul_smul]
  congr 1; field_simp [ha]

private lemma anisotropicMetricTrace_smul {m : Type*} [Fintype m] {a : ℝ} (ha : 0 < a)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (dP : Fin 2 → Matrix m m ℂ) :
    anisotropicMetricTrace (a • M) dP = anisotropicMetricTrace M dP := by
  rw [anisotropicMetricTrace_def, anisotropicMetricTrace_def, Matrix.det_smul, Fintype.card_fin,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, smul_inv_fin_two ha.ne']
  have hS : (∑ i : Fin 2, ∑ j : Fin 2, (a⁻¹ • M⁻¹) i j * quantumMetricEntry dP i j) =
      a⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2, M⁻¹ i j * quantumMetricEntry dP i j := by
    simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
  rw [hS]; field_simp [ha.ne']

/-- Anisotropy normalization for `eq:hij` (`arxiv_v2.tex:190-194`): when $h = c \bar{g}$ ($c > 0$)
for a positive-definite integrated quantum metric $\bar{g}$, its unimodular normalization
$h_0 = (\det \bar{g})^{-1/2} \bar{g}$ is symmetric positive definite with $\det h_0 = 1$ and
defines the exact same Brillouin-zone Dirichlet energy functional $E_{\mathrm{D}}$. -/
theorem bzDirichletEnergy_eq_unimodular_integratedQuantumMetric {m : Type*} [Fintype m]
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) (P' : (Fin 2 → ℝ) → Matrix m m ℂ)
    {h : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : 0 < c)
    (hh : h = c • bzIntegratedQuantumMetric P)
    (hPos : IsPosDefMetric2 (bzIntegratedQuantumMetric P)) :
    let h₀ := unimodularMetric (bzIntegratedQuantumMetric P)
    IsPosDefMetric2 h₀ ∧ h₀.det = 1 ∧ bzDirichletEnergy h₀ P' = bzDirichletEnergy h P' := by
  have hDet : 0 < (bzIntegratedQuantumMetric P).det := ((isPosDefMetric2_iff _).mp hPos).2.2
  refine ⟨isPosDefMetric2_unimodularMetric hPos, det_unimodularMetric hDet, ?_⟩
  rw [hh, bzDirichletEnergy_def, bzDirichletEnergy_def]; congr 1; funext k
  rw [dirichletEnergyDensity_def, dirichletEnergyDensity_def, unimodularMetric_def,
    anisotropicMetricTrace_smul (inv_pos.mpr (Real.sqrt_pos.mpr hDet)),
    anisotropicMetricTrace_smul hc]
end GlobalIdealBands

section SmallQExpansion

/-- Replacing $\mathrm{tr}[P(\mathbf{k})P(\mathbf{k}-\mathbf{q})]$ in `eq:HS` by its
small-$\mathbf{q}$ quadratic approximation `formFactorQuadApprox` and integrating over
$\mathbf{k} \in \mathrm{BZ}^2$ and polar $\mathbf{q} = (\mathrm{invMetricCholesky}\,h)\,\mathbf{p}$
($r \in [0, Q]$, $\theta \in [0, 2\pi]$) yields `bzApproxHartreeFockEnergy` (`eq:hsapprox`) minus
the constant $\mathbf{q}^0$ self-energy offset (`arxiv_v2.tex:163-188`). -/
theorem bzApproxHartreeFockEnergy_eq_polar_quad_expansion {n : Type*} [Fintype n]
    (lamT : ℝ) (v : ℝ → ℝ) (Q : ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ)
    (T P : (Fin 2 → ℝ) → Matrix n n ℂ) (r_rank : ℕ)
    (hv : Continuous v) (hh : IsPosDefMetric2 h) (hUnim : h.det = 1)
    (hP : ∀ k, IsRankSlaterProjector r_rank (P k))
    (hC1 : ∀ a b, ContDiff ℝ 1 (fun k ↦ P k a b)) :
    (lamT * bzKineticEnergy T P -
        ((2 * Real.pi) ^ 4)⁻¹ * bzIntegral fun k ↦
          ∫ r in (0 : ℝ)..Q, ∫ θ in (0 : ℝ)..(2 * Real.pi),
            r * v r * formFactorQuadApprox P k
              ((invMetricCholesky h).mulVec ![r * Real.cos θ, r * Real.sin θ])) =
      bzApproxHartreeFockEnergy lamT (dirichletCoupling v Q) h T P -
        (r_rank : ℝ) * (2 * Real.pi)⁻¹ * ∫ r in (0 : ℝ)..Q, r * v r := by
  let L := invMetricCholesky h
  let q (r θ : ℝ) : Fin 2 → ℝ := L.mulVec ![r * Real.cos θ, r * Real.sin θ]
  let quadTerm (k : Fin 2 → ℝ) (r θ : ℝ) : ℝ :=
    r * v r * ((2 : ℝ)⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2, q r θ i * q r θ j * bzQuantumMetric P k i j)
  have hTraceRe : ∀ k : Fin 2 → ℝ, ((P k).trace).re = (r_rank : ℝ) := fun k ↦ by
    have hTr := ((isRankSlaterProjector_iff r_rank (P k)).mp (hP k)).2
    simpa using congr_arg Complex.re hTr
  have hPointwise : ∀ k r θ,
      r * v r * formFactorQuadApprox P k (q r θ) =
        (r_rank : ℝ) * (r * v r) - quadTerm k r θ := fun k r θ ↦ by
    rw [formFactorQuadApprox_def, hTraceRe k]; dsimp only [quadTerm]; ring
  have hThetaInt : ∀ k r,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), r * v r * formFactorQuadApprox P k (q r θ)) =
        (2 * Real.pi) * ((r_rank : ℝ) * (r * v r)) -
          ∫ θ in (0 : ℝ)..(2 * Real.pi), quadTerm k r θ := fun k r ↦ by
    simp_rw [hPointwise k r]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun θ ↦ quadTerm k r θ).intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hQuadThetaEval : ∀ k r,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), quadTerm k r θ) =
        (Real.pi / 2 * ((Lᵀ * bzQuantumMetric P k * L) 0 0 +
          (Lᵀ * bzQuantumMetric P k * L) 1 1)) * (v r * r ^ 3) := by
    intro k r
    let g' := Lᵀ * bzQuantumMetric P k * L
    have hAlg : ∀ θ : ℝ, quadTerm k r θ =
        ((2 : ℝ)⁻¹ * (v r * r ^ 3)) *
          ((g' 0 0 * Real.cos θ ^ 2 + (g' 0 1 + g' 1 0) * (Real.cos θ * Real.sin θ)) +
            g' 1 1 * Real.sin θ ^ 2) := fun θ ↦ by
      simp only [quadTerm, q, g', L, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hI : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 (2 * Real.pi) :=
      fun f hf ↦ hf.intervalIntegrable 0 (2 * Real.pi)
    simp_rw [hAlg]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hI _ (by fun_prop)) (hI _ (by fun_prop)),
      intervalIntegral.integral_add (hI _ (by fun_prop)) (hI _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_sq_two_pi, integral_cos_mul_sin_two_pi,
      integral_sin_sq_two_pi]
    dsimp only [g']; ring
  have hRadInt : ∀ k : Fin 2 → ℝ,
      (∫ r in (0 : ℝ)..Q, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * v r * formFactorQuadApprox P k (q r θ)) =
      (2 * Real.pi) * (r_rank : ℝ) * (∫ r in (0 : ℝ)..Q, r * v r) -
        (2 * Real.pi) ^ 4 * (2 * dirichletCoupling v Q / (2 * Real.pi) ^ 2 *
          dirichletEnergyDensity h (fun i ↦ matrixPartialDeriv i P k)) := by
    intro k
    simp_rw [hThetaInt k]
    have hInt1 : IntervalIntegrable (fun r ↦ (2 * Real.pi) * ((r_rank : ℝ) * (r * v r)))
        volume 0 Q :=
      (by fun_prop : Continuous fun r ↦ (2 * Real.pi) * ((r_rank : ℝ) * (r * v r))
        ).intervalIntegrable 0 Q
    have hInt2 : IntervalIntegrable (fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), quadTerm k r θ)
        volume 0 Q := by
      simp_rw [hQuadThetaEval k]
      exact (by fun_prop : Continuous fun r ↦
        (Real.pi / 2 * ((Lᵀ * bzQuantumMetric P k * L) 0 0 +
          (Lᵀ * bzQuantumMetric P k * L) 1 1)) * (v r * r ^ 3)).intervalIntegrable 0 Q
    rw [intervalIntegral.integral_sub hInt1 hInt2]
    have hFirst : (∫ r in (0 : ℝ)..Q, (2 * Real.pi) * ((r_rank : ℝ) * (r * v r))) =
        (2 * Real.pi) * (r_rank : ℝ) * ∫ r in (0 : ℝ)..Q, r * v r := by
      rw [show (fun r ↦ (2 * Real.pi) * ((r_rank : ℝ) * (r * v r))) =
          fun r ↦ ((2 * Real.pi) * (r_rank : ℝ)) * (r * v r) from funext fun r ↦ by ring,
        intervalIntegral.integral_const_mul]
    have hPolar := polar_integral_quad_anisotropic v Q h (bzQuantumMetric P k) hh hUnim
    have hSecond : (∫ r in (0 : ℝ)..Q, ∫ θ in (0 : ℝ)..(2 * Real.pi), quadTerm k r θ) =
        (2 * Real.pi) ^ 4 * (2 * dirichletCoupling v Q / (2 * Real.pi) ^ 2 *
          dirichletEnergyDensity h (fun i ↦ matrixPartialDeriv i P k)) := by
      have hPi4 : ((2 * Real.pi) ^ 4 : ℝ) ≠ 0 := pow_ne_zero 4 Real.two_pi_pos.ne'
      have hPolar' :
          ((2 * Real.pi) ^ 4)⁻¹ *
              (∫ r in (0 : ℝ)..Q, ∫ θ in (0 : ℝ)..(2 * Real.pi), quadTerm k r θ) =
            2 * dirichletCoupling v Q / (2 * Real.pi) ^ 2 *
              dirichletEnergyDensity h (fun i ↦ matrixPartialDeriv i P k) := by
        rw [dirichletEnergyDensity_def, anisotropicMetricTrace_def]
        simpa [quadTerm, q, L, quantumMetricEntry_apply, bzQuantumMetric_apply, mul_assoc]
          using hPolar
      rw [← hPolar', ← mul_assoc, mul_inv_cancel₀ hPi4, one_mul]
    rw [hFirst, hSecond]
  have hContDir : ContinuousOn
      (fun k ↦ (2 * Real.pi) ^ 4 * (2 * dirichletCoupling v Q / (2 * Real.pi) ^ 2 *
        dirichletEnergyDensity h (fun i ↦ matrixPartialDeriv i P k))) bzSet := by
    simp only [dirichletEnergyDensity_def]
    exact (continuous_const.mul (continuous_const.mul
      (continuous_const.mul (continuous_anisotropicMetricTrace_of_contDiff1 h hC1)))).continuousOn
  have hBZ : bzIntegral (fun k ↦ ∫ r in (0 : ℝ)..Q, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * v r * formFactorQuadApprox P k (q r θ)) =
      (2 * Real.pi) ^ 2 * ((2 * Real.pi) * (r_rank : ℝ) * ∫ r in (0 : ℝ)..Q, r * v r) -
        (2 * Real.pi) ^ 4 * (2 * dirichletCoupling v Q / (2 * Real.pi) ^ 2 *
          bzDirichletEnergy h P) := by
    simp_rw [hRadInt]
    rw [bzIntegral_sub continuousOn_const hContDir, bzIntegral_const,
      bzIntegral_const_mul, bzIntegral_const_mul, ← bzDirichletEnergy_def]
  dsimp only [q, L] at hBZ
  rw [hBZ, bzApproxHartreeFockEnergy_def]
  field_simp [Real.pi_ne_zero]
  ring

/-- Second-order Taylor remainder bound for the real part of the projector overlap form factor
$\mathrm{Re}\,\mathrm{tr}[P(\mathbf{k})P(\mathbf{k}-s\mathbf{q})] = \mathrm{Re}\,\mathrm{tr}
[P(\mathbf{k})] - \frac{s^2}{2}\sum_{i,j} q_i q_j g_{ij}(\mathbf{k}) + o(s^2)$
(`arxiv_v2.tex:173-176`). -/
theorem exists_pos_abs_re_formFactor_sub_quadApprox_le
    {n : Type*} [Fintype n] {P : (Fin 2 → ℝ) → Matrix n n ℂ}
    (hIdem : ∀ x, IsIdempotentElem (P x)) (hC2 : ∀ a b, ContDiff ℝ 2 (fun x ↦ P x a b))
    (k q : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : ℝ, |s| < δ →
      |(formFactor P k (s • q)).re - formFactorQuadApprox P k (s • q)| ≤ ε * s ^ 2 := by
  let F : ℝ → ℂ := fun s ↦ formFactor P k (s • q)
  let f : ℝ → ℝ := fun s ↦ (F s).re
  have hFC2 : ContDiff ℝ 2 F := by
    rw [show F = fun s ↦ ∑ a : n, ∑ b : n, P k a b * P (k - s • q) b a from funext fun s ↦ by
      simp [F, formFactor_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]]
    exact ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ contDiff_const.mul
      ((hC2 b a).comp (contDiff_const.sub (contDiff_id.smul contDiff_const)))
  have hfC2 : ContDiff ℝ 2 f := Complex.reCLM.contDiff.comp hFC2
  have hDerivEq : deriv f = fun s ↦ (deriv F s).re := funext fun s ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((hFC2.differentiable (by norm_num)) s).hasDerivAt).deriv
  have hf0 : f 0 = ((P k).trace).re := by
    rw [show f 0 = (formFactor P k 0).re by simp [f, F], formFactor_zero_eq_trace P k (hIdem k)]
  have hf1 : deriv f 0 = 0 := by
    have h1 := hasDerivAt_formFactor_line_zero (k := k) (q := q) hIdem
      (fun a b ↦ ((hC2 a b).differentiable (by norm_num)).differentiableAt)
    rw [congr_fun hDerivEq 0, show deriv F 0 = 0 from h1.deriv]; simp
  have hf2 : deriv (deriv f) 0 =
      -∑ i : Fin 2, ∑ j : Fin 2, q i * q j * bzQuantumMetric P k i j := by
    have hF2 := hasDerivAt_deriv_formFactor_line_zero (k := k) (q := q) hIdem
      (Filter.Eventually.of_forall fun x a b ↦
        ((hC2 a b).differentiable (by norm_num)).differentiableAt)
      (fun j a b ↦ by
        simpa [matrixPartialDeriv_apply] using
          ((contDiff1_partialDeriv_of_contDiff2 j (hC2 a b)).differentiable one_ne_zero k))
    have hRe : HasDerivAt (fun s ↦ (deriv F s).re)
        ((-∑ i : Fin 2, ∑ j : Fin 2, ((q i * q j : ℝ) : ℂ) *
          (matrixPartialDeriv i P k * matrixPartialDeriv j P k).trace).re) 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hF2
    rw [hDerivEq]; simpa [bzQuantumMetric_apply] using hRe.deriv
  obtain ⟨δ₀, hδ₀, hT⟩ := TauCeti.exists_pos_forall_abs_sub_taylorWithinEval_two_le
    (a := (-1 : ℝ)) (b := 1) (fun z _ ↦ hfC2.contDiffAt) hε
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun s hs ↦ ?_⟩
  have hEst := hT 0 (by norm_num) s (abs_le.mp (lt_of_lt_of_le hs (min_le_right _ _)).le)
    (by simpa using lt_of_lt_of_le hs (min_le_left _ _))
  rw [TauCeti.taylorWithinEval_univ_two, hf0, hf1, hf2] at hEst
  have hQuad : formFactorQuadApprox P k (s • q) = ((P k).trace).re + 0 * (s - 0) +
      1 / 2 * (-∑ i : Fin 2, ∑ j : Fin 2, q i * q j * bzQuantumMetric P k i j) * (s - 0) ^ 2 := by
    rw [formFactorQuadApprox_def]; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
  simpa [f, F, hQuad] using hEst
end SmallQExpansion

end Papers.arxiv_2511_11394
