module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Erokhovets, Elena Erokhovets, "On
   uniqueness of the equivariant smooth structure on a real moment-angle manifold",
   arXiv:2503.00446, https://arxiv.org/abs/2503.00446. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00446.EquivariantPolar

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Topology.Circle.Degree

/-!
# Non-Simply-Connected Counterexample for Real Phase Functions (`arXiv:2503.00446`, Lemma 4.5(1))

Exhibits an explicit `(Fin 2 → Circle)`-equivariant `C^∞` self-diffeomorphism on the
non-simply-connected open `(Fin 2 → Circle)`-invariant neighborhood
`puncturedTorusDomain = {z : Fin 2 → ℂ | ‖z 0‖ ≠ 2 ∨ ‖z 1‖ ≠ 2}` of `0 ∈ ℂ^2` for which no global
continuous real-valued phase angle `ψ₀ : nonnegSlice A → ℝ` exists (the winding number around
`(2, 2)` is `1 ≠ 0`), showing why `Circle`-valued `phaseUnit` (or star-convexity / simple
connectedness of `nonnegSlice A`) is necessary in Lemma 4.5(1) (`\label{RPl2}`).

## Formalization notes

Documents and proves the non-simply-connected phase-lift counterexample for Lemma 4.5(1)
(`\label{RPl2}`, `main.tex:608–612`); see `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open scoped ContDiff

section RealPhaseCounterexample

/-- Explicit non-simply-connected open `(Fin 2 → Circle)`-invariant neighborhood of `0` in `ℂ^2`:
the complement of the torus `{‖z 0‖ = 2, ‖z 1‖ = 2}` (radial slice `ℝ^2_≥ \ {(2, 2)}`). -/
def puncturedTorusDomain : Set (Fin 2 → ℂ) :=
  {z | ‖z 0‖ ≠ 2 ∨ ‖z 1‖ ≠ 2}

/-- Smooth phase twist `((|z₀|² - 4) + i(|z₁|² - 4)) / |...|` around the radial puncture `(2, 2)`,
which is `C^∞` everywhere on `puncturedTorusDomain` including at `z₀ = 0` and `z₁ = 0`. -/
def smoothPuncturedTwist (z : Fin 2 → ℂ) : ℂ :=
  (((‖z 0‖ ^ 2 - 4 : ℝ) : ℂ) + ((‖z 1‖ ^ 2 - 4 : ℝ) : ℂ) * Complex.I) /
    (‖((‖z 0‖ ^ 2 - 4 : ℝ) : ℂ) + ((‖z 1‖ ^ 2 - 4 : ℝ) : ℂ) * Complex.I‖ : ℂ)

/-- The `C^∞` `(Fin 2 → Circle)`-equivariant self-diffeomorphism
`(z₁, z₂) ↦ (smoothPuncturedTwist z * z₁, z₂)` on `puncturedTorusDomain`. -/
def puncturedTwistMap (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![smoothPuncturedTwist z * z 0, z 1]

/-- Inverse of `puncturedTwistMap`: `(z₁, z₂) ↦ (conj (smoothPuncturedTwist z) * z₁, z₂)`. -/
def puncturedTwistInv (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![starRingEnd ℂ (smoothPuncturedTwist z) * z 0, z 1]

private theorem smoothPuncturedTwist_denom_ne_zero {z : Fin 2 → ℂ}
    (hz : z ∈ puncturedTorusDomain) :
    ((‖z 0‖ ^ 2 - 4 : ℝ) : ℂ) + ((‖z 1‖ ^ 2 - 4 : ℝ) : ℂ) * Complex.I ≠ 0 := by
  intro h0
  have hre : ‖z 0‖ ^ 2 - 4 = 0 := by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at this
    exact this
  have him : ‖z 1‖ ^ 2 - 4 = 0 := by
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im] at this
    exact this
  have h0_eq : ‖z 0‖ = 2 := by nlinarith [norm_nonneg (z 0)]
  have h1_eq : ‖z 1‖ = 2 := by nlinarith [norm_nonneg (z 1)]
  rcases hz with h | h
  · exact h h0_eq
  · exact h h1_eq

private theorem norm_smoothPuncturedTwist {z : Fin 2 → ℂ} (hz : z ∈ puncturedTorusDomain) :
    ‖smoothPuncturedTwist z‖ = 1 := by
  have hne := smoothPuncturedTwist_denom_ne_zero hz
  rw [smoothPuncturedTwist, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hne)]

private theorem smoothPuncturedTwist_torusSmul (t : Fin 2 → Circle) (z : Fin 2 → ℂ) :
    smoothPuncturedTwist (torusSmul t z) = smoothPuncturedTwist z := by
  simp [smoothPuncturedTwist, torusSmul_apply]

private theorem contDiffOn_smoothPuncturedTwist :
    ContDiffOn ℝ 1 smoothPuncturedTwist puncturedTorusDomain := by
  have hcoord0 : ContDiff ℝ 1 (fun z : Fin 2 → ℂ ↦ z 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) (0 : Fin 2)).contDiff
  have hcoord1 : ContDiff ℝ 1 (fun z : Fin 2 → ℂ ↦ z 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) (1 : Fin 2)).contDiff
  have hnum : ContDiff ℝ 1 (fun z : Fin 2 → ℂ ↦
      ((‖z 0‖ ^ 2 - 4 : ℝ) : ℂ) + ((‖z 1‖ ^ 2 - 4 : ℝ) : ℂ) * Complex.I) := by
    have h0 : ContDiff ℝ 1 (fun z : Fin 2 → ℂ ↦ ‖z 0‖ ^ 2 - 4) :=
      ((contDiff_norm_sq ℝ).comp hcoord0).sub contDiff_const
    have h1 : ContDiff ℝ 1 (fun z : Fin 2 → ℂ ↦ ‖z 1‖ ^ 2 - 4) :=
      ((contDiff_norm_sq ℝ).comp hcoord1).sub contDiff_const
    exact (Complex.ofRealCLM.contDiff.comp h0).add
      ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)
  intro z hz
  have hne := smoothPuncturedTwist_denom_ne_zero hz
  have hnorm_r : ContDiffAt ℝ 1 (fun w : Fin 2 → ℂ ↦
      ‖((‖w 0‖ ^ 2 - 4 : ℝ) : ℂ) + ((‖w 1‖ ^ 2 - 4 : ℝ) : ℂ) * Complex.I‖) z :=
    (contDiffAt_norm ℝ hne).comp z hnum.contDiffAt
  have hinv_r : ContDiffAt ℝ 1 (fun w : Fin 2 → ℂ ↦
      (‖((‖w 0‖ ^ 2 - 4 : ℝ) : ℂ) + ((‖w 1‖ ^ 2 - 4 : ℝ) : ℂ) * Complex.I‖)⁻¹) z :=
    hnorm_r.inv (norm_ne_zero_iff.mpr hne)
  have hinv_c : ContDiffAt ℝ 1 (fun w : Fin 2 → ℂ ↦
      ((‖((‖w 0‖ ^ 2 - 4 : ℝ) : ℂ) + ((‖w 1‖ ^ 2 - 4 : ℝ) : ℂ) * Complex.I‖ : ℝ) : ℂ)⁻¹) z := by
    have h := Complex.ofRealCLM.contDiff.contDiffAt.comp z hinv_r
    have heq : (⇑Complex.ofRealCLM ∘ fun w : Fin 2 → ℂ ↦
        (‖((‖w 0‖ ^ 2 - 4 : ℝ) : ℂ) + ((‖w 1‖ ^ 2 - 4 : ℝ) : ℂ) * Complex.I‖)⁻¹) =
        fun w : Fin 2 → ℂ ↦
          ((‖((‖w 0‖ ^ 2 - 4 : ℝ) : ℂ) + ((‖w 1‖ ^ 2 - 4 : ℝ) : ℂ) * Complex.I‖ : ℝ) : ℂ)⁻¹ := by
      ext w; simp [Complex.ofReal_inv]
    rwa [heq] at h
  exact (hnum.contDiffAt.mul hinv_c).contDiffWithinAt

/-- Concrete `TorusEquivC1Diffeo 2` on the non-simply-connected open `T^2`-invariant neighborhood
`puncturedTorusDomain` of `0 ∈ ℂ^2`. -/
def puncturedTwistDiffeo : TorusEquivC1Diffeo 2 where
  A := puncturedTorusDomain
  B := puncturedTorusDomain
  f := puncturedTwistMap
  fInv := puncturedTwistInv
  isOpen_A :=
    (isOpen_ne.preimage (continuous_norm.comp (continuous_apply 0))).union
      (isOpen_ne.preimage (continuous_norm.comp (continuous_apply 1)))
  isOpen_B :=
    (isOpen_ne.preimage (continuous_norm.comp (continuous_apply 0))).union
      (isOpen_ne.preimage (continuous_norm.comp (continuous_apply 1)))
  zero_mem_A := Or.inl (by norm_num)
  zero_mem_B := Or.inl (by norm_num)
  A_inv := fun t z hz ↦ by
    rcases hz with h | h
    · exact Or.inl (by simpa [torusSmul_apply] using h)
    · exact Or.inr (by simpa [torusSmul_apply] using h)
  B_inv := fun t z hz ↦ by
    rcases hz with h | h
    · exact Or.inl (by simpa [torusSmul_apply] using h)
    · exact Or.inr (by simpa [torusSmul_apply] using h)
  mapsTo := fun z hz ↦ by
    rcases hz with h | h
    · refine Or.inl ?_
      simp [puncturedTwistMap, norm_smoothPuncturedTwist (Or.inl h), h]
    · exact Or.inr (by simpa [puncturedTwistMap] using h)
  inv_mapsTo := fun z hz ↦ by
    rcases hz with h | h
    · refine Or.inl ?_
      simp [puncturedTwistInv, norm_smoothPuncturedTwist (Or.inl h), h]
    · exact Or.inr (by simpa [puncturedTwistInv] using h)
  leftInvOn := fun z hz ↦ by
    have hnorm := norm_smoothPuncturedTwist hz
    have h0 : ‖puncturedTwistMap z 0‖ = ‖z 0‖ := by simp [puncturedTwistMap, hnorm]
    have h1 : ‖puncturedTwistMap z 1‖ = ‖z 1‖ := by simp [puncturedTwistMap]
    have htw : smoothPuncturedTwist (puncturedTwistMap z) = smoothPuncturedTwist z := by
      simp only [smoothPuncturedTwist, h0, h1]
    ext i
    fin_cases i
    · change starRingEnd ℂ (smoothPuncturedTwist (puncturedTwistMap z)) *
          (smoothPuncturedTwist z * z 0) = z 0
      rw [htw, ← mul_assoc]
      have hconj : starRingEnd ℂ (smoothPuncturedTwist z) * smoothPuncturedTwist z = 1 := by
        rw [Complex.conj_mul', hnorm]; norm_num
      rw [hconj, one_mul]
    · simp [puncturedTwistInv, puncturedTwistMap]
  rightInvOn := fun z hz ↦ by
    have hnorm := norm_smoothPuncturedTwist hz
    have h0 : ‖puncturedTwistInv z 0‖ = ‖z 0‖ := by simp [puncturedTwistInv, hnorm]
    have h1 : ‖puncturedTwistInv z 1‖ = ‖z 1‖ := by simp [puncturedTwistInv]
    have htw : smoothPuncturedTwist (puncturedTwistInv z) = smoothPuncturedTwist z := by
      simp only [smoothPuncturedTwist, h0, h1]
    ext i
    fin_cases i
    · change smoothPuncturedTwist (puncturedTwistInv z) *
          (starRingEnd ℂ (smoothPuncturedTwist z) * z 0) = z 0
      rw [htw, ← mul_assoc]
      have hconj : smoothPuncturedTwist z * starRingEnd ℂ (smoothPuncturedTwist z) = 1 := by
        rw [Complex.mul_conj', hnorm]; norm_num
      rw [hconj, one_mul]
    · simp [puncturedTwistMap, puncturedTwistInv]
  contDiffOn_f := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact contDiffOn_smoothPuncturedTwist.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) (0 : Fin 2)).contDiff.contDiffOn
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ)
        (1 : Fin 2)).contDiff.contDiffOn
  contDiffOn_fInv := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact (Complex.conjCLE.contDiff.comp_contDiffOn contDiffOn_smoothPuncturedTwist).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) (0 : Fin 2)).contDiff.contDiffOn
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ)
        (1 : Fin 2)).contDiff.contDiffOn
  equivariant := fun t z _ ↦ by
    ext i
    fin_cases i
    · simp [puncturedTwistMap, torusSmul_apply, smoothPuncturedTwist_torusSmul]; ring
    · simp [puncturedTwistMap, torusSmul_apply]

/-- Without simple connectedness of `A ∩ ℝ^n_≥`, a global continuous real-valued phase function
`ψ_0 : nonnegSlice A → ℝ` need NOT exist on `puncturedTwistDiffeo`, whereas the `Circle`-valued
phase `phaseUnit` ALWAYS exists and is continuous. -/
theorem not_exists_continuous_realPhase_puncturedTwist :
    ¬ ∃ ψ₀ : nonnegSlice puncturedTwistDiffeo.A → ℝ,
      Continuous ψ₀ ∧
      ∀ (R : nonnegSlice puncturedTwistDiffeo.A),
        puncturedTwistDiffeo.f (complexOfReal R.1) 0 =
          (radiusMap puncturedTwistDiffeo.f R.1 0 : ℂ) * Complex.exp ((ψ₀ R : ℂ) * Complex.I) := by
  rintro ⟨ψ₀, hψ₀_cont, hψ₀_eq⟩
  let γR : unitInterval → Fin 2 → ℝ := fun t ↦
    ![Real.sqrt (4 + Real.cos (2 * Real.pi * t)), Real.sqrt (4 + Real.sin (2 * Real.pi * t))]
  have hγ_pos : ∀ t : unitInterval,
      0 < 4 + Real.cos (2 * Real.pi * t) ∧ 0 < 4 + Real.sin (2 * Real.pi * t) := fun t ↦
    ⟨by linarith [Real.neg_one_le_cos (2 * Real.pi * t)],
     by linarith [Real.neg_one_le_sin (2 * Real.pi * t)]⟩
  have hγ_mem : ∀ t : unitInterval, γR t ∈ nonnegSlice puncturedTwistDiffeo.A := by
    intro t
    rw [mem_nonnegSlice_iff]
    refine ⟨fun i ↦ by fin_cases i <;> exact Real.sqrt_nonneg _, ?_⟩
    simp only [puncturedTwistDiffeo, puncturedTorusDomain, Set.mem_ofPred_eq, complexOfReal_apply]
    by_contra h
    push Not at h
    have h0 : 4 + Real.cos (2 * Real.pi * t) = 4 := by
      have h' : Real.sqrt (4 + Real.cos (2 * Real.pi * t)) = 2 := by
        simpa [γR, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using h.1
      have hsq := congrArg (· ^ 2) h'
      rw [Real.sq_sqrt (hγ_pos t).1.le] at hsq; linarith
    have h1 : 4 + Real.sin (2 * Real.pi * t) = 4 := by
      have h' : Real.sqrt (4 + Real.sin (2 * Real.pi * t)) = 2 := by
        simpa [γR, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using h.2
      have hsq := congrArg (· ^ 2) h'
      rw [Real.sq_sqrt (hγ_pos t).2.le] at hsq; linarith
    have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    have hc : Real.cos (2 * Real.pi * t) = 0 := by linarith
    have hs : Real.sin (2 * Real.pi * t) = 0 := by linarith
    rw [hc, hs] at hcs; norm_num at hcs
  have hγ_cont : Continuous (fun t : unitInterval ↦
      (⟨γR t, hγ_mem t⟩ : nonnegSlice puncturedTwistDiffeo.A)) := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · exact Real.continuous_sqrt.comp (continuous_const.add
        (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)))
    · exact Real.continuous_sqrt.comp (continuous_const.add
        (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)))
  have hθ_eq : ∀ t : unitInterval, Circle.exp (ψ₀ ⟨γR t, hγ_mem t⟩) = Circle.expLoop t := by
    intro t
    have h1 := hψ₀_eq ⟨γR t, hγ_mem t⟩
    have hR0_pos : 0 < γR t 0 := Real.sqrt_pos.mpr (hγ_pos t).1
    have hrad : radiusMap puncturedTwistDiffeo.f (γR t) 0 = γR t 0 := by
      have hmem : complexOfReal (γR t) ∈ puncturedTorusDomain :=
        ((mem_nonnegSlice_iff _ _).mp (hγ_mem t)).2
      simp [radiusMap_apply, puncturedTwistDiffeo, puncturedTwistMap,
        norm_smoothPuncturedTwist hmem, Real.norm_eq_abs, abs_of_pos hR0_pos]
    have htw : smoothPuncturedTwist (complexOfReal (γR t)) =
        Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
      have hn0 : ‖(γR t 0 : ℂ)‖ ^ 2 - 4 = Real.cos (2 * Real.pi * t) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0_pos]
        change (Real.sqrt (4 + Real.cos (2 * Real.pi * t))) ^ 2 - 4 = _
        rw [Real.sq_sqrt (hγ_pos t).1.le]; ring
      have hn1 : ‖(γR t 1 : ℂ)‖ ^ 2 - 4 = Real.sin (2 * Real.pi * t) := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        change |Real.sqrt (4 + Real.sin (2 * Real.pi * t))| ^ 2 - 4 = _
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hγ_pos t).2.le]; ring
      have hcis : ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
          ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I =
          Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      simp only [smoothPuncturedTwist, complexOfReal_apply, hn0, hn1, hcis]
      rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one]
    rw [hrad] at h1
    dsimp only [puncturedTwistDiffeo, puncturedTwistMap, Matrix.cons_val_zero] at h1
    rw [complexOfReal_apply] at h1
    rw [htw] at h1
    have hR0C : (γR t 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0_pos.ne'
    have hcancel : Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((ψ₀ ⟨γR t, hγ_mem t⟩ : ℂ) * Complex.I) := by
      have h1' : Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) * (γR t 0 : ℂ) =
          Complex.exp ((ψ₀ ⟨γR t, hγ_mem t⟩ : ℂ) * Complex.I) * (γR t 0 : ℂ) := by
        rw [mul_comm (γR t 0 : ℂ)] at h1; exact h1
      exact mul_right_cancel₀ hR0C h1'
    apply Circle.ext
    rw [Circle.coe_exp, Circle.expLoop_apply, Circle.coe_exp, ← hcancel]
  have hγ_end :
      (⟨γR 1, hγ_mem 1⟩ : nonnegSlice puncturedTwistDiffeo.A) = ⟨γR 0, hγ_mem 0⟩ := by
    ext i
    fin_cases i
    · simp [γR, Real.cos_two_pi]
    · simp [γR, Real.sin_two_pi]
  have hdeg := Circle.sub_eq_degree_mul Circle.expLoop
    (θ := fun t ↦ ψ₀ ⟨γR t, hγ_mem t⟩) (hψ₀_cont.comp hγ_cont) hθ_eq
  rw [hγ_end, sub_self, Circle.degree_expLoop, Int.cast_one, one_mul] at hdeg
  exact Real.two_pi_pos.ne hdeg

end RealPhaseCounterexample

end Papers.arxiv_2503_00446
