module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashvi Srivastava, Justin Eilertsen,
   Victoria Booth, Santiago Schnell, "Accuracy versus Predominance: Reassessing the validity of
   the quasi-steady-state approximation", arXiv:2501.06406 (v2),
   https://arxiv.org/abs/2501.06406. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06406.Defs
public import PaperLib.Dynamics.Flow.SlowManifold
public import PaperLib.Dynamics.Flow.Fenichel.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Perturbation Reductions, Eigenvalue Ratio, and Large-$k_{-1}$ Singular Perturbation

Geometric singular perturbation reductions, normal hyperbolicity checks, origin eigenvalue ratio
expansions, nullcline-eigenvector misalignment, TFPV ambiguity, and Appendix E / Figure 1 analysis
for Kashvi Srivastava, Justin Eilertsen, Victoria Booth, and Santiago Schnell, *"Accuracy versus
Predominance: Reassessing the validity of the quasi-steady-state approximation"*
(`arXiv:2501.06406v2`):

1. **Small-`e₀` and small-`k₂` TFPV reductions (`\eqref{MMperturb}`, `\eqref{sQSSA2}`,
   `\eqref{massAC}`, `\eqref{slowp}`)**: layer splittings, normal hyperbolicity of critical
   manifolds, amplitude splittings, fast spectral gaps, and exact Fenichel projections recovering
   `sQSSARate` and `(spQSSARate, spQSSATrueDc)` vs `(mmDs, mmDc)` on `gammaSP`.
2. **Origin eigenvalue ratio `\eqref{eig}`, misalignment, and TFPV ambiguity**: quantitative
   $O(e_0^2)$ Taylor approximation, misalignment at $e_0 = K_M$ with $k_2 \ll k_{-1}$, and
   concrete Section 2.3 parameter witnesses.
3. **Appendix E large-$k_{-1}$ trivial QSSA and Figure 1 regime**: singular perturbation
   splitting, normal hyperbolicity of the $s$-axis, projection matrix `largeKm1ProjMatrix`, trivial
   leading-order Fenichel reduction, and Figure 1 parameter regime comparisons.

## Main declarations

- `smallE0LayerField`, `smallE0PerturbField`, `smallE0CriticalManifold`, `smallE0SlowIncl`,
  `smallE0SlowProj`, `isNormallyHyperbolicEquilSet_smallE0CriticalManifold`,
  `hasFastSpectralGap_smallE0`, `smallE0_fenichel_reduction`.
- `smallK2LayerField`, `smallK2PerturbField`, `smallK2CriticalManifold`, `smallK2SlowIncl`,
  `smallK2SlowProj`, `isNormallyHyperbolicEquilSet_smallK2CriticalManifold`,
  `hasFastSpectralGap_smallK2`, `smallK2_fenichel_reduction`, `mmField_gammaSP_eq_spQSSA`,
  `spQSSATrueDc_sub_spQSSADc`, `spQSSATrueDc_sub_spQSSADc_bound`.
- `originEigenRatio_eq`, `originEigenRatio_taylor`, `misalignment_at_e₀_eq_kmConst`,
  `misalignment_concrete_witness`, `ambiguity_L476_witness`.
- `largeKm1LayerField`, `largeKm1PerturbField`, `largeKm1CriticalManifold`, `largeKm1SlowIncl`,
  `largeKm1SlowProj`, `largeKm1ProjMatrix`, `isNormallyHyperbolicEquilSet_largeKm1CriticalManifold`,
  `isAmplitudeSplitting_largeKm1`, `hasFastSpectralGap_largeKm1`, `largeKm1_trivial_qssa`,
  `fig1_largeKm1_parameters`.

## Source correspondence

- `sm145_6-preprint.tex`, `\label{SEC2}` (`L375-479`): small-`e₀` and small-`k₂` TFPV/Fenichel
  reductions (`\eqref{MMperturb}`, `\eqref{sQSSA2}`, `\eqref{slowp}`), `\eqref{eig}`,
  misalignment at $e_0 = K_M$, Figure 1 (`L457-460`), and ambiguity example (`L476`).
- `\label{sec:largekminus1}` (`L1407-1430`): Appendix E large-$k_{-1}$ trivial QSSA.

## Formalization Notes

- `sm145_6-preprint.tex` (`arXiv:2501.06406v2`, `L413`/`L1475`, `\eqref{slowp}`/`\eqref{slowp2}`):
  the second component `spQSSADc` corresponds to evaluating `mmDc(s, γ_SP(s))` on `gammaSP`
  (`mmField_gammaSP_eq_spQSSA`) rather than the tangent Fenichel projection `spQSSATrueDc`
  (`smallK2_fenichel_reduction`), differing by an $O(k_2^2)$ term (`spQSSATrueDc_sub_spQSSADc`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_06406

noncomputable section

open Real Set

/-! ## Private Spectral, Splitting, and Differentiation Helpers -/

private lemma isInvariantSpectralSubspace_span_singleton {V : Type*} [AddCommGroup V]
    [Module ℝ V] (L : V →ₗ[ℝ] V) {w₀ : V} {μ : ℝ} (hμ : μ ≠ 0)
    (hLw : L w₀ = μ • w₀) :
    Dynamics.IsInvariantSpectralSubspace L (Submodule.span ℝ {w₀}) {z : ℂ | z.re ≠ 0} := by
  let W : Submodule ℝ V := Submodule.span ℝ {w₀}
  have hW : ∀ w ∈ W, L w ∈ W := by
    intro w hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, hLw, smul_comm]
    exact W.smul_mem μ (W.smul_mem r (Submodule.subset_span (mem_singleton w₀)))
  refine ⟨hW, fun z hz ↦ ?_⟩
  have hrest : L.restrict hW = μ • (LinearMap.id : ↥W →ₗ[ℝ] ↥W) := by
    ext ⟨w, hw⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change L (r • w₀) = μ • (r • w₀)
    rw [map_smul, hLw, smul_comm]
  have hbc : (L.restrict hW).baseChange ℂ =
      algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ ↥W)) (μ : ℂ) := by
    rw [hrest]
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      rw [LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_apply]
      have hsmul : c ⊗ₜ[ℝ] (μ • x) = (μ : ℂ) • (c ⊗ₜ[ℝ] x) := by
        rw [← TensorProduct.smul_tmul, Complex.real_smul, ← smul_eq_mul,
          TensorProduct.smul_tmul']
      rw [hsmul]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [Dynamics.mem_complexifiedSpectrum_iff, spectrum.mem_iff, hbc, ← map_sub] at hz
  have hzeq : z = (μ : ℂ) := by
    by_contra hne
    exact hz ((Ne.isUnit (sub_ne_zero.mpr hne)).map _)
  rw [hzeq]
  change (μ : ℂ).re ≠ 0
  rw [Complex.ofReal_re]
  exact hμ

private lemma isCompl_span_pair_of_det_ne_zero {v₁ v₂ : ℝ × ℝ}
    (hdet : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0) :
    IsCompl (Submodule.span ℝ {v₁}) (Submodule.span ℝ {v₂}) := by
  let S₁ : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {v₁}
  let S₂ : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {v₂}
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro x ⟨hx₁, hx₂⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx₂
    have h1 : b * v₂.1 = a * v₁.1 := congrArg Prod.fst hb
    have h2 : b * v₂.2 = a * v₁.2 := congrArg Prod.snd hb
    have ha0 : a * (v₁.1 * v₂.2 - v₁.2 * v₂.1) = 0 := by linear_combination v₂.1 * h2 - v₂.2 * h1
    have ha : a = 0 := (mul_eq_zero.mp ha0).resolve_right hdet
    simp [ha]
  · rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    let d := v₁.1 * v₂.2 - v₁.2 * v₂.1
    let a := (x * v₂.2 - y * v₂.1) / d
    let b := (v₁.1 * y - v₁.2 * x) / d
    have hxy : (x, y) = a • v₁ + b • v₂ := by
      ext <;> dsimp [a, b] <;> field_simp [d] <;> ring
    rw [hxy]
    exact Submodule.add_mem_sup
      (S₁.smul_mem a (Submodule.subset_span (mem_singleton v₁)))
      (S₂.smul_mem b (Submodule.subset_span (mem_singleton v₂)))

private lemma hasFastSpectralGap_of_eigenvector {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (piProj : V →L[ℝ] U) (ι : U →L[ℝ] V) (L : V →L[ℝ] V) (ν : ℝ) (hν : 0 < ν)
    (hι : ∀ u : U, L (ι u) = 0)
    (heig : ∀ w ∈ LinearMap.ker piProj.toLinearMap, L w = (-ν) • w) :
    Dynamics.HasFastSpectralGap piProj ι L ν := by
  refine ⟨hι, fun w hw ↦ ?_, hν, fun lam w hlam hw ↦ ?_⟩
  · rw [heig w hw]
    exact (LinearMap.ker piProj.toLinearMap).smul_mem (-ν) hw
  · rw [heig w hw, neg_smul, sub_neg_eq_add, ← add_smul, norm_smul,
      Real.norm_of_nonneg (by linarith)]

private lemma hasFDerivAt_mmField (k₁ km₁ k₂ e₀ s c : ℝ) :
    HasFDerivAt (mmField k₁ km₁ k₂ e₀)
      (((-k₁ * (e₀ - c)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (k₁ * s + km₁) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((k₁ * (e₀ - c)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(k₁ * s + km₁ + k₂)) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (s, c) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, c) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, c) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hsub : HasFDerivAt (fun p : ℝ × ℝ ↦ -k₁ * (e₀ - p.2))
      (k₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, c) := by
    have h0 := ((hasFDerivAt_const e₀ (s, c)).sub hsnd).const_mul (-k₁)
    refine h0.congr_fderiv ?_
    ext <;> simp
  have hprod : HasFDerivAt (fun p : ℝ × ℝ ↦ (-k₁ * (e₀ - p.2)) * p.1)
      ((-k₁ * (e₀ - c)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (k₁ * s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, c) := by
    refine (hsub.mul hfst).congr_fderiv ?_
    ext
    · simp
    · simp; ring
  have h1 : HasFDerivAt (mmDs k₁ km₁ e₀)
      ((-k₁ * (e₀ - c)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (k₁ * s + km₁) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, c) := by
    have ha := hprod.add (hsnd.const_mul km₁)
    refine (ha.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
    · simp [mmDs_apply]
    · ext <;> simp
  have h2 : HasFDerivAt (mmDc k₁ km₁ k₂ e₀)
      ((k₁ * (e₀ - c)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(k₁ * s + km₁ + k₂)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, c) := by
    have hprod2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (k₁ * (e₀ - p.2)) * p.1)
        ((k₁ * (e₀ - c)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-k₁ * s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, c) := by
      have hn := hprod.neg
      refine (hn.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by simp only [Pi.neg_apply]; ring)).congr_fderiv ?_
      ext <;> simp
    have hs2 := hprod2.sub (hsnd.const_mul (km₁ + k₂))
    refine (hs2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
    · simp [mmDc_apply]
    · ext
      · simp
      · simp; ring
  exact (h1.prodMk h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
    rw [mmField_apply])

private lemma finrank_range_inl_eq_one :
    Module.finrank ℝ (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) = 1 := by
  rw [LinearMap.finrank_range_of_inj (fun _ _ h ↦ congrArg Prod.fst h), Module.finrank_self]

private lemma finrank_range_inr_eq_one :
    Module.finrank ℝ (LinearMap.range (LinearMap.inr ℝ ℝ ℝ)) = 1 := by
  rw [LinearMap.finrank_range_of_inj (fun _ _ h ↦ congrArg Prod.snd h), Module.finrank_self]

/-! ## Section 1: Small-`e₀` TFPV and Standard QSSA Reduction
(`\eqref{MMperturb}`, `\eqref{sQSSA2}`) -/

/-- Layer vector field $f_0(s, c) = ((k_1 s + k_{-1})c, -(k_1 s + k_{-1} + k_2)c)$ for small
$e_0$ in `\eqref{MMperturb}`. -/
def smallE0LayerField (k₁ km₁ k₂ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((k₁ * p.1 + km₁) * p.2, -(k₁ * p.1 + km₁ + k₂) * p.2)

/-- Defining equality for `smallE0LayerField`. -/
theorem smallE0LayerField_def (k₁ km₁ k₂ : ℝ) :
    smallE0LayerField k₁ km₁ k₂ = fun p ↦
      ((k₁ * p.1 + km₁) * p.2, -(k₁ * p.1 + km₁ + k₂) * p.2) := by rfl

/-- Pointwise evaluation of `smallE0LayerField`. -/
@[simp, grind =]
theorem smallE0LayerField_apply (k₁ km₁ k₂ : ℝ) (p : ℝ × ℝ) :
    smallE0LayerField k₁ km₁ k₂ p =
      ((k₁ * p.1 + km₁) * p.2, -(k₁ * p.1 + km₁ + k₂) * p.2) := by rfl

/-- First-order perturbation vector field $f_1(s, c) = (-\widehat{e}_0 k_1 s, \widehat{e}_0 k_1 s)$
for small $e_0$ in `\eqref{MMperturb}`. -/
def smallE0PerturbField (k₁ e₀Hat : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-e₀Hat * k₁ * p.1, e₀Hat * k₁ * p.1)

/-- Defining equality for `smallE0PerturbField`. -/
theorem smallE0PerturbField_def (k₁ e₀Hat : ℝ) :
    smallE0PerturbField k₁ e₀Hat = fun p ↦ (-e₀Hat * k₁ * p.1, e₀Hat * k₁ * p.1) := by rfl

/-- Pointwise evaluation of `smallE0PerturbField`. -/
@[simp, grind =]
theorem smallE0PerturbField_apply (k₁ e₀Hat : ℝ) (p : ℝ × ℝ) :
    smallE0PerturbField k₁ e₀Hat p = (-e₀Hat * k₁ * p.1, e₀Hat * k₁ * p.1) := by rfl

/-- Exact TFPV layer splitting of `mmField` at $e_0 = \varepsilon \widehat{e}_0$ from
`\eqref{MMperturb}`. -/
theorem mmField_eq_smallE0_splitting (k₁ km₁ k₂ ε e₀Hat : ℝ) (p : ℝ × ℝ) :
    mmField k₁ km₁ k₂ (ε * e₀Hat) p =
      smallE0LayerField k₁ km₁ k₂ p + ε • smallE0PerturbField k₁ e₀Hat p := by
  ext <;> simp [mmField_apply] <;> ring

/-- Critical manifold $S_0 = \{(s, 0) : s > -K_M\}$ for the small-$e_0$ TFPV. -/
def smallE0CriticalManifold (k₁ km₁ k₂ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | -kmConst k₁ km₁ k₂ < p.1 ∧ p.2 = 0}

/-- Defining equality for `smallE0CriticalManifold`. -/
theorem smallE0CriticalManifold_def (k₁ km₁ k₂ : ℝ) :
    smallE0CriticalManifold k₁ km₁ k₂ =
      {p : ℝ × ℝ | -kmConst k₁ km₁ k₂ < p.1 ∧ p.2 = 0} := by rfl

/-- Membership characterization for `smallE0CriticalManifold`. -/
@[simp, grind =]
theorem mem_smallE0CriticalManifold_iff {k₁ km₁ k₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ smallE0CriticalManifold k₁ km₁ k₂ ↔ -kmConst k₁ km₁ k₂ < p.1 ∧ p.2 = 0 := by rfl

/-- The nonnegative $s$-axis $\{(s, 0) : s \ge 0\}$ lies in `smallE0CriticalManifold` for
positive rate constants. -/
theorem nonnegAxis_subset_smallE0CriticalManifold {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) :
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0} ⊆ smallE0CriticalManifold k₁ km₁ k₂ := by
  intro p ⟨hp1, hp2⟩
  exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr (kmConst_pos hk₁ hkm₁ hk₂)) hp1, hp2⟩

private lemma hasFDerivAt_smallE0LayerField_on_axis (k₁ km₁ k₂ s : ℝ) :
    HasFDerivAt (smallE0LayerField k₁ km₁ k₂)
      (((k₁ * s + km₁) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-(k₁ * s + km₁ + k₂)) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (s, 0) := by
  have h := hasFDerivAt_mmField k₁ km₁ k₂ 0 s 0
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · ext <;> simp [mmField_apply] <;> ring
  · ext <;> simp

/-- Normal hyperbolicity (`Dynamics.IsNormallyHyperbolicEquilSet`) of `smallE0CriticalManifold`
for the small-$e_0$ layer field `smallE0LayerField`. -/
theorem isNormallyHyperbolicEquilSet_smallE0CriticalManifold {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) :
    Dynamics.IsNormallyHyperbolicEquilSet (smallE0LayerField k₁ km₁ k₂)
      (smallE0CriticalManifold k₁ km₁ k₂) 1 := by
  let S : Submodule ℝ (ℝ × ℝ) := LinearMap.range (LinearMap.inl ℝ ℝ ℝ)
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | -kmConst k₁ km₁ k₂ < p.1}
  have hU : IsOpen U := continuous_fst.isOpen_preimage _ isOpen_Ioi
  have hset : ((fun y : ℝ × ℝ ↦ (0, 0) + y) '' (S : Set (ℝ × ℝ))) ∩ U =
      smallE0CriticalManifold k₁ km₁ k₂ := by
    ext ⟨s, c⟩
    simp [S, U, mem_smallE0CriticalManifold_iff, and_comm, eq_comm]
  rw [← hset, ← finrank_range_inl_eq_one]
  refine Dynamics.isNormallyHyperbolicEquilSet_of_affineSubspace (v₀ := (0, 0)) hU ?_ ?_
  · rintro ⟨s, c⟩ ⟨⟨_, ⟨t, rfl⟩, hst⟩, hsU⟩
    have hc0 : c = 0 := by simpa using congrArg Prod.snd hst.symm
    subst hc0
    exact ⟨by simp, (hasFDerivAt_smallE0LayerField_on_axis k₁ km₁ k₂ s).differentiableAt⟩
  · rintro ⟨s, c⟩ ⟨⟨_, ⟨t, rfl⟩, hst⟩, hsU⟩
    have hc0 : c = 0 := by simpa using congrArg Prod.snd hst.symm
    subst hc0
    have hfd := hasFDerivAt_smallE0LayerField_on_axis k₁ km₁ k₂ s
    let a := k₁ * s + km₁
    let b := k₁ * s + km₁ + k₂
    have hb_pos : 0 < b := by
      have hKM : -kmConst k₁ km₁ k₂ < s := hsU
      rw [kmConst_def, neg_lt_iff_pos_add, add_div' _ _ _ hk₁.ne', div_pos_iff_of_pos_right hk₁]
        at hKM
      dsimp [b]
      linarith
    let v : ℝ × ℝ := (a, -b)
    have hcomp : IsCompl S (Submodule.span ℝ {v}) := by
      have hS : S = Submodule.span ℝ {(1, 0)} := by
        ext ⟨x, y⟩
        simp [S, Submodule.mem_span_singleton, Prod.ext_iff, eq_comm]
      rw [hS]
      exact isCompl_span_pair_of_det_ne_zero (by dsimp [v]; linarith)
    refine ⟨Submodule.span ℝ {v}, hcomp, isInvariantSpectralSubspace_span_singleton _
      (neg_ne_zero.mpr hb_pos.ne') ?_⟩
    rw [hfd.fderiv]
    ext
    · simp [v, a, b]; ring
    · simp [v, a, b]

/-- Canonical slow coordinate inclusion $s \mapsto (s, 0)$ into the small-$e_0$ critical
manifold. -/
def smallE0SlowIncl : ℝ →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.inl ℝ ℝ ℝ

/-- Defining equality for `smallE0SlowIncl`. -/
theorem smallE0SlowIncl_def : smallE0SlowIncl = ContinuousLinearMap.inl ℝ ℝ ℝ := by rfl

/-- Pointwise evaluation of `smallE0SlowIncl`. -/
@[simp, grind =]
theorem smallE0SlowIncl_apply (s : ℝ) : smallE0SlowIncl s = (s, 0) := by rfl

/-- Fenichel slow projection $\pi^s(x, y) = x + \frac{k_1 s + k_{-1}}{k_1 s + k_{-1} + k_2} y$
onto $T_{(s, 0)} S_0$ along $\mathrm{im}\, D_1 f_0(s, 0)$ for small $e_0$. -/
def smallE0SlowProj (k₁ km₁ k₂ s : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((k₁ * s + km₁) / (k₁ * s + km₁ + k₂)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Defining equality for `smallE0SlowProj`. -/
theorem smallE0SlowProj_def (k₁ km₁ k₂ s : ℝ) :
    smallE0SlowProj k₁ km₁ k₂ s =
      ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((k₁ * s + km₁) / (k₁ * s + km₁ + k₂)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by rfl

/-- Pointwise evaluation of `smallE0SlowProj`. -/
@[simp, grind =]
theorem smallE0SlowProj_apply (k₁ km₁ k₂ s : ℝ) (v : ℝ × ℝ) :
    smallE0SlowProj k₁ km₁ k₂ s v =
      v.1 + ((k₁ * s + km₁) / (k₁ * s + km₁ + k₂)) * v.2 := by rfl

/-- `(smallE0SlowProj, smallE0SlowIncl)` is an amplitude-equilibrium splitting
(`IsAmplitudeSplitting`). -/
theorem isAmplitudeSplitting_smallE0 (k₁ km₁ k₂ s : ℝ) :
    Dynamics.IsAmplitudeSplitting (smallE0SlowProj k₁ km₁ k₂ s) smallE0SlowIncl := by
  intro u
  simp

/-- At any $(s, 0) \in S_0$ ($s > -K_M$), the small-$e_0$ linearization has a fast spectral gap
of rate $k_1 (K_M + s) = k_1 s + k_{-1} + k_2 > 0$ (`HasFastSpectralGap`). -/
theorem hasFastSpectralGap_smallE0 {k₁ km₁ k₂ s : ℝ} (hk₁ : 0 < k₁) (hs : -kmConst k₁ km₁ k₂ < s) :
    Dynamics.HasFastSpectralGap (smallE0SlowProj k₁ km₁ k₂ s) smallE0SlowIncl
      (fderiv ℝ (smallE0LayerField k₁ km₁ k₂) (s, 0)) (k₁ * (kmConst k₁ km₁ k₂ + s)) := by
  have hfd := hasFDerivAt_smallE0LayerField_on_axis k₁ km₁ k₂ s
  have hrate_pos : 0 < k₁ * (kmConst k₁ km₁ k₂ + s) := mul_pos hk₁ (by linarith)
  have hrate_eq : k₁ * (kmConst k₁ km₁ k₂ + s) = k₁ * s + km₁ + k₂ := by
    rw [kmConst_def]
    field_simp
    ring
  rw [hfd.fderiv]
  refine hasFastSpectralGap_of_eigenvector _ _ _ _ hrate_pos (fun u ↦ by simp) fun w hw ↦ ?_
  have hker : w.1 + ((k₁ * s + km₁) / (k₁ * s + km₁ + k₂)) * w.2 = 0 := hw
  have hw1 : w.1 = -((k₁ * s + km₁) / (k₁ * s + km₁ + k₂)) * w.2 := by linarith
  have hden : k₁ * s + km₁ + k₂ ≠ 0 := by linarith
  ext
  · simp only [ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.smul_fst, neg_mul]
    rw [hw1, hrate_eq]
    field_simp
  · simp [hrate_eq]

/-- Exact Fenichel projection `\eqref{sQSSA2}` for small $e_0 = \varepsilon \widehat{e}_0$:
$\varepsilon \iota(\pi^s f_1(s, 0)) = (\mathrm{sQSSARate}(s), 0)$. -/
theorem smallE0_fenichel_reduction {k₁ km₁ k₂ ε e₀Hat s : ℝ} (hk₁ : 0 < k₁)
    (hs : -kmConst k₁ km₁ k₂ < s) :
    smallE0SlowProj k₁ km₁ k₂ s (smallE0PerturbField k₁ e₀Hat (s, 0)) =
        -(k₂ * e₀Hat * s) / (kmConst k₁ km₁ k₂ + s) ∧
      ε • smallE0SlowIncl (smallE0SlowProj k₁ km₁ k₂ s (smallE0PerturbField k₁ e₀Hat (s, 0))) =
        (sQSSARate k₁ km₁ k₂ (ε * e₀Hat) s, 0) := by
  have hkm : kmConst k₁ km₁ k₂ + s ≠ 0 := by linarith
  have hden : k₁ * s + km₁ + k₂ ≠ 0 := by
    have : k₁ * (kmConst k₁ km₁ k₂ + s) = k₁ * s + km₁ + k₂ := by
      rw [kmConst_def]; field_simp; ring
    rw [← this]
    exact mul_ne_zero hk₁.ne' hkm
  have hproj :
      smallE0SlowProj k₁ km₁ k₂ s (smallE0PerturbField k₁ e₀Hat (s, 0)) =
        -(k₂ * e₀Hat * s) / (kmConst k₁ km₁ k₂ + s) := by
    rw [smallE0SlowProj_apply, smallE0PerturbField_apply, kmConst_def]
    rw [show (km₁ + k₂) / k₁ + s = (k₁ * s + km₁ + k₂) / k₁ by field_simp; ring]
    field_simp [hk₁.ne', hden]
    ring
  refine ⟨hproj, ?_⟩
  rw [hproj, smallE0SlowIncl_apply, Prod.smul_mk, smul_eq_mul, smul_zero, sQSSARate_apply]
  ext
  · simp; ring
  · simp

/-! ## Section 2: Small-`k₂` TFPV and Slow-Product QSSA Reduction
(`\eqref{massAC}`, `\eqref{slowp}`) -/

/-- Layer vector field $f_0(s, c) = (-k_1(e_0 - c)s + k_{-1}c, k_1(e_0 - c)s - k_{-1}c)$ for
small $k_2$ in `\eqref{massAC}`. -/
def smallK2LayerField (k₁ km₁ e₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  mmField k₁ km₁ 0 e₀ p

/-- Defining equality for `smallK2LayerField`. -/
theorem smallK2LayerField_def (k₁ km₁ e₀ : ℝ) :
    smallK2LayerField k₁ km₁ e₀ = mmField k₁ km₁ 0 e₀ := by rfl

/-- Pointwise evaluation of `smallK2LayerField`. -/
@[simp, grind =]
theorem smallK2LayerField_apply (k₁ km₁ e₀ : ℝ) (p : ℝ × ℝ) :
    smallK2LayerField k₁ km₁ e₀ p =
      (-k₁ * (e₀ - p.2) * p.1 + km₁ * p.2, k₁ * (e₀ - p.2) * p.1 - km₁ * p.2) := by
  rw [smallK2LayerField_def, mmField_apply, mmDs_apply, mmDc_apply, add_zero]

/-- First-order perturbation vector field $f_1(s, c) = (0, -\widehat{k}_2 c)$ for small $k_2$ in
`\eqref{massAC}`. -/
def smallK2PerturbField (k₂Hat : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (0, -k₂Hat * p.2)

/-- Defining equality for `smallK2PerturbField`. -/
theorem smallK2PerturbField_def (k₂Hat : ℝ) :
    smallK2PerturbField k₂Hat = fun p ↦ (0, -k₂Hat * p.2) := by rfl

/-- Pointwise evaluation of `smallK2PerturbField`. -/
@[simp, grind =]
theorem smallK2PerturbField_apply (k₂Hat : ℝ) (p : ℝ × ℝ) :
    smallK2PerturbField k₂Hat p = (0, -k₂Hat * p.2) := by rfl

/-- Exact TFPV layer splitting of `mmField` at $k_2 = \varepsilon \widehat{k}_2$ from
`\eqref{massAC}`. -/
theorem mmField_eq_smallK2_splitting (k₁ km₁ ε k₂Hat e₀ : ℝ) (p : ℝ × ℝ) :
    mmField k₁ km₁ (ε * k₂Hat) e₀ p =
      smallK2LayerField k₁ km₁ e₀ p + ε • smallK2PerturbField k₂Hat p := by
  ext
  · simp [mmField_apply]
  · simp [mmField_apply]; ring

/-- Critical curve $S_0 = \{(s, \gamma_s(s)) : s > -K_S\}$ for the small-$k_2$ TFPV. -/
def smallK2CriticalManifold (k₁ km₁ e₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | -ksConst k₁ km₁ < p.1 ∧ p.2 = gammaS k₁ km₁ e₀ p.1}

/-- Defining equality for `smallK2CriticalManifold`. -/
theorem smallK2CriticalManifold_def (k₁ km₁ e₀ : ℝ) :
    smallK2CriticalManifold k₁ km₁ e₀ =
      {p : ℝ × ℝ | -ksConst k₁ km₁ < p.1 ∧ p.2 = gammaS k₁ km₁ e₀ p.1} := by rfl

/-- Membership characterization for `smallK2CriticalManifold`. -/
@[simp, grind =]
theorem mem_smallK2CriticalManifold_iff {k₁ km₁ e₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ smallK2CriticalManifold k₁ km₁ e₀ ↔
      -ksConst k₁ km₁ < p.1 ∧ p.2 = gammaS k₁ km₁ e₀ p.1 := by rfl

private lemma hasDerivAt_gammaS {k₁ km₁ e₀ s : ℝ} (hs : -ksConst k₁ km₁ < s) :
    HasDerivAt (gammaS k₁ km₁ e₀) (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2) s := by
  have hden : ksConst k₁ km₁ + s ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ e₀ * t) e₀ s := by
    simpa using (hasDerivAt_id s).const_mul e₀
  have h2 : HasDerivAt (fun t : ℝ ↦ ksConst k₁ km₁ + t) 1 s :=
    (hasDerivAt_id s).const_add (ksConst k₁ km₁)
  refine ((h1.div h2 hden).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [gammaS_apply]
  · ring

private noncomputable def smallK2Chart (k₁ km₁ e₀ s₀ : ℝ) (hs₀ : -ksConst k₁ km₁ < s₀) :
    Dynamics.SubmanifoldChart 1 Set.univ (smallK2CriticalManifold k₁ km₁ e₀) 1
      (s₀, gammaS k₁ km₁ e₀ s₀) where
  U := {u : Fin 1 → ℝ | -ksConst k₁ km₁ < s₀ + u 0}
  W := {p : ℝ × ℝ | -ksConst k₁ km₁ < p.1}
  φ u := (s₀ + u 0, gammaS k₁ km₁ e₀ (s₀ + u 0))
  ψ p _ := p.1 - s₀
  isOpen_U := (continuous_const.add (continuous_apply 0)).isOpen_preimage _ isOpen_Ioi
  zero_mem_U := by simpa using hs₀
  isOpen_W := continuous_fst.isOpen_preimage _ isOpen_Ioi
  center_mem_W := hs₀
  W_subset := subset_univ _
  contDiffOn_φ := by
    let pr : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
    have hg : ContDiff ℝ 1 (fun u : Fin 1 → ℝ ↦ s₀ + u 0) :=
      contDiff_const.add pr.contDiff
    have hgam : ContDiffOn ℝ 1 (fun u : Fin 1 → ℝ ↦ gammaS k₁ km₁ e₀ (s₀ + u 0))
        {u : Fin 1 → ℝ | -ksConst k₁ km₁ < s₀ + u 0} := by
      have hnum : ContDiff ℝ 1 (fun u : Fin 1 → ℝ ↦ e₀ * (s₀ + u 0)) := contDiff_const.mul hg
      have hden : ContDiff ℝ 1 (fun u : Fin 1 → ℝ ↦ ksConst k₁ km₁ + (s₀ + u 0)) :=
        contDiff_const.add hg
      exact (hnum.contDiffOn.div hden.contDiffOn fun u hu ↦ by
        have : -ksConst k₁ km₁ < s₀ + u 0 := hu
        linarith).congr fun u _ ↦ by simp [gammaS_apply]
    exact hg.contDiffOn.prodMk hgam
  φ_zero := by simp
  contDiffOn_ψ := (contDiff_pi.mpr fun _ ↦ contDiff_fst.sub contDiff_const).contDiffOn
  ψ_center := by ext i; simp
  image_φ := by
    ext ⟨s, c⟩
    simp only [mem_image, mem_ofPred_eq, mem_inter_iff, mem_smallK2CriticalManifold_iff]
    constructor
    · rintro ⟨u, hu, hEq⟩
      rcases (Prod.mk.injEq ..).mp hEq with ⟨rfl, rfl⟩
      exact ⟨⟨hu, rfl⟩, hu⟩
    · rintro ⟨⟨hs, rfl⟩, _⟩
      exact ⟨fun _ ↦ s - s₀, by simpa using hs, by ext <;> simp⟩
  left_inv u _ := by
    ext i
    fin_cases i
    simp
  right_inv y hy := by
    ext
    · simp
    · simp [hy.1.2]

/-- The small-$k_2$ critical curve `smallK2CriticalManifold` is a $1$-dimensional $C^1$
submanifold of $\mathbb{R}^2$. -/
theorem isCkSubmanifold_smallK2CriticalManifold (k₁ km₁ e₀ : ℝ) :
    Dynamics.IsCkSubmanifold 1 Set.univ (smallK2CriticalManifold k₁ km₁ e₀) 1 := by
  refine ⟨le_rfl, subset_univ _, ?_⟩
  rintro ⟨s, c⟩ ⟨hs, hc⟩
  dsimp only at hs hc
  subst hc
  exact ⟨smallK2Chart k₁ km₁ e₀ s hs⟩

/-- Characterization of the geometric tangent subspace to `smallK2CriticalManifold` at
$(s, \gamma_s(s))$ ($s > -K_S$): $w_2 = \gamma_s'(s)\, w_1$. -/
theorem mem_geomTangentSubspace_smallK2_iff {k₁ km₁ e₀ s : ℝ} (hs : -ksConst k₁ km₁ < s)
    {w : ℝ × ℝ} :
    w ∈ Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) (smallK2CriticalManifold k₁ km₁ e₀)
      (s, gammaS k₁ km₁ e₀ s) ↔
      w.2 = (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2) * w.1 := by
  let c := smallK2Chart k₁ km₁ e₀ s hs
  rw [c.geomTangentSubspace_eq_range_fderiv_φ le_rfl, LinearMap.mem_range]
  let pr : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
  have h1 : HasFDerivAt (fun u : Fin 1 → ℝ ↦ s + u 0) pr 0 :=
    (pr.hasFDerivAt.const_add s).congr_fderiv (by ext; simp [pr])
  have hs0 : -ksConst k₁ km₁ < s + (0 : Fin 1 → ℝ) 0 := by simpa using hs
  have h2 : HasFDerivAt (fun u : Fin 1 → ℝ ↦ gammaS k₁ km₁ e₀ (s + u 0))
      ((ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2) • pr) 0 := by
    have hd := (hasDerivAt_gammaS (k₁ := k₁) (km₁ := km₁) (e₀ := e₀) hs0).comp_hasFDerivAt 0 h1
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp)).congr_fderiv ?_
    ext; simp [pr]
  have hφ : HasFDerivAt c.φ
      (pr.prod ((ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2) • pr)) 0 :=
    h1.prodMk h2
  rw [hφ.fderiv]
  constructor
  · rintro ⟨u, rfl⟩
    simp [pr, mul_comm]
  · intro hw
    refine ⟨fun _ ↦ w.1, ?_⟩
    ext
    · simp [pr]
    · simp [pr, hw, mul_comm]

private lemma hasFDerivAt_smallK2LayerField {k₁ km₁ e₀ s : ℝ} (hk₁ : k₁ ≠ 0) :
    HasFDerivAt (smallK2LayerField k₁ km₁ e₀)
      (((-k₁ * (e₀ - gammaS k₁ km₁ e₀ s)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (k₁ * (ksConst k₁ km₁ + s)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((k₁ * (e₀ - gammaS k₁ km₁ e₀ s)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(k₁ * (ksConst k₁ km₁ + s))) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (s, gammaS k₁ km₁ e₀ s) := by
  have hks : k₁ * (ksConst k₁ km₁ + s) = k₁ * s + km₁ := by
    rw [ksConst_def]; field_simp [hk₁]; ring
  have h := hasFDerivAt_mmField k₁ km₁ 0 e₀ s (gammaS k₁ km₁ e₀ s)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · rw [smallK2LayerField_def]
  · rw [hks]
    ext <;> simp

/-- Linearization of `smallK2LayerField` along `smallK2CriticalManifold`: tangent vector
$(1, \gamma_s'(s))$ has eigenvalue $0$, and fast vector $(-1, 1)$ has strictly negative
eigenvalue $-(k_1(e_0 - \gamma_s(s)) + k_1(K_S + s)) < 0$. -/
theorem smallK2_linearization_eigenvectors {k₁ km₁ e₀ s : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁)
    (he₀ : 0 ≤ e₀) (hs : -ksConst k₁ km₁ < s) :
    let L := fderiv ℝ (smallK2LayerField k₁ km₁ e₀) (s, gammaS k₁ km₁ e₀ s)
    let m := ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2
    let ν := k₁ * (e₀ - gammaS k₁ km₁ e₀ s) + k₁ * (ksConst k₁ km₁ + s)
    L (1, m) = (0, 0) ∧ L (-1, 1) = (-ν) • (-1, 1) ∧ 0 < ν := by
  intro L m ν
  have hden : 0 < ksConst k₁ km₁ + s := by linarith
  have hks_nn : 0 ≤ ksConst k₁ km₁ := by
    rw [ksConst_def]
    exact div_nonneg hkm₁ hk₁.le
  have hdiff_nn : 0 ≤ e₀ - gammaS k₁ km₁ e₀ s := by
    rw [gammaS_apply, sub_nonneg, div_le_iff₀ hden]
    nlinarith [mul_nonneg he₀ hks_nn]
  have hν_pos : 0 < ν := by
    dsimp [ν]
    linarith [mul_nonneg hk₁.le hdiff_nn, mul_pos hk₁ hden]
  have hfd := hasFDerivAt_smallK2LayerField (km₁ := km₁) (e₀ := e₀) (s := s) hk₁.ne'
  refine ⟨?_, ?_, hν_pos⟩
  · change (fderiv ℝ (smallK2LayerField k₁ km₁ e₀) (s, gammaS k₁ km₁ e₀ s)) (1, m) = (0, 0)
    rw [hfd.fderiv]
    dsimp [m]
    ext <;> simp <;> field_simp [hden.ne'] <;> ring
  · change (fderiv ℝ (smallK2LayerField k₁ km₁ e₀) (s, gammaS k₁ km₁ e₀ s)) (-1, 1) =
        (-ν) • (-1, 1)
    rw [hfd.fderiv]
    dsimp [ν]
    ext
    · simp
    · simp; ring

/-- Normal hyperbolicity (`Dynamics.IsNormallyHyperbolicEquilSet`) of `smallK2CriticalManifold`
for the small-$k_2$ layer field `smallK2LayerField`. -/
theorem isNormallyHyperbolicEquilSet_smallK2CriticalManifold {k₁ km₁ e₀ : ℝ} (hk₁ : 0 < k₁)
    (hkm₁ : 0 ≤ km₁) (he₀ : 0 ≤ e₀) :
    Dynamics.IsNormallyHyperbolicEquilSet (smallK2LayerField k₁ km₁ e₀)
      (smallK2CriticalManifold k₁ km₁ e₀) 1 := by
  refine ⟨isCkSubmanifold_smallK2CriticalManifold k₁ km₁ e₀, ?_, ?_⟩
  · rintro ⟨s, c⟩ ⟨hs, hc⟩
    dsimp only at hs hc
    subst hc
    have hden : ksConst k₁ km₁ + s ≠ 0 := by linarith
    refine ⟨?_, (hasFDerivAt_smallK2LayerField (km₁ := km₁) (e₀ := e₀) (s := s)
      hk₁.ne').differentiableAt⟩
    ext <;> simp [smallK2LayerField_apply, gammaS_apply, ksConst_def] <;>
      field_simp [hk₁.ne', show km₁ + k₁ * s ≠ 0 by
        have h1 : k₁ * (ksConst k₁ km₁ + s) = km₁ + k₁ * s := by
          rw [ksConst_def]; field_simp [hk₁.ne']
        rw [← h1]; exact mul_ne_zero hk₁.ne' hden] <;> ring
  · rintro ⟨s, c⟩ ⟨hs, hc⟩
    dsimp only at hs hc
    subst hc
    obtain ⟨_, hfast, hν⟩ := smallK2_linearization_eigenvectors hk₁ hkm₁ he₀ hs
    let m := ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2
    have hden : 0 < ksConst k₁ km₁ + s := by linarith
    have hm_nn : 0 ≤ m := by
      have hks_nn : 0 ≤ ksConst k₁ km₁ := by
        rw [ksConst_def]
        exact div_nonneg hkm₁ hk₁.le
      positivity
    have hT_eq : Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) (smallK2CriticalManifold k₁ km₁ e₀)
        (s, gammaS k₁ km₁ e₀ s) = Submodule.span ℝ {((1 : ℝ), m)} := by
      ext ⟨w₁, w₂⟩
      rw [mem_geomTangentSubspace_smallK2_iff hs, Submodule.mem_span_singleton]
      constructor
      · intro hw
        dsimp only at hw
        exact ⟨w₁, by
          ext
          · simp
          · simp only [Prod.smul_snd, smul_eq_mul, m]
            linarith⟩
      · rintro ⟨r, hr⟩
        have hr1 : r = w₁ := by simpa using congrArg Prod.fst hr
        have hr2 : r * m = w₂ := by simpa using congrArg Prod.snd hr
        rw [← hr2, hr1, mul_comm]
    rw [hT_eq]
    have hcomp : IsCompl (Submodule.span ℝ {((1 : ℝ), m)})
        (Submodule.span ℝ {((-1 : ℝ), (1 : ℝ))}) :=
      isCompl_span_pair_of_det_ne_zero (by dsimp [m]; linarith)
    refine ⟨Submodule.span ℝ {((-1 : ℝ), (1 : ℝ))}, hcomp,
      isInvariantSpectralSubspace_span_singleton _ (neg_ne_zero.mpr hν.ne') hfast⟩

/-- Tangent embedding $u \mapsto (u, \gamma_s'(s) u)$ into $T_{(s, \gamma_s(s))} S_0$ for small
$k_2$. -/
def smallK2SlowIncl (k₁ km₁ e₀ s : ℝ) : ℝ →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).prod
    ((ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2) • ContinuousLinearMap.id ℝ ℝ)

/-- Defining equality for `smallK2SlowIncl`. -/
theorem smallK2SlowIncl_def (k₁ km₁ e₀ s : ℝ) :
    smallK2SlowIncl k₁ km₁ e₀ s =
      (ContinuousLinearMap.id ℝ ℝ).prod
        ((ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2) • ContinuousLinearMap.id ℝ ℝ) := by rfl

/-- Pointwise evaluation of `smallK2SlowIncl`. -/
@[simp, grind =]
theorem smallK2SlowIncl_apply (k₁ km₁ e₀ s u : ℝ) :
    smallK2SlowIncl k₁ km₁ e₀ s u =
      (u, (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2) * u) := by rfl

/-- Fenichel slow projection onto $T_{(s, \gamma_s(s))} S_0$ along $\mathrm{span}\{(-1, 1)\}$ for
small $k_2$. -/
def smallK2SlowProj (k₁ km₁ e₀ s : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ((ksConst k₁ km₁ + s) ^ 2 / (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2)) •
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Defining equality for `smallK2SlowProj`. -/
theorem smallK2SlowProj_def (k₁ km₁ e₀ s : ℝ) :
    smallK2SlowProj k₁ km₁ e₀ s =
      ((ksConst k₁ km₁ + s) ^ 2 / (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2)) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) := by rfl

/-- Pointwise evaluation of `smallK2SlowProj`. -/
@[simp, grind =]
theorem smallK2SlowProj_apply (k₁ km₁ e₀ s : ℝ) (v : ℝ × ℝ) :
    smallK2SlowProj k₁ km₁ e₀ s v =
      ((ksConst k₁ km₁ + s) ^ 2 / (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2)) *
        (v.1 + v.2) := by rfl

/-- `(smallK2SlowProj, smallK2SlowIncl)` is an amplitude-equilibrium splitting
(`IsAmplitudeSplitting`) when $K_S e_0 + (K_S + s)^2 \ne 0$ and $K_S + s \ne 0$. -/
theorem isAmplitudeSplitting_smallK2 {k₁ km₁ e₀ s : ℝ} (hden : ksConst k₁ km₁ + s ≠ 0)
    (hden2 : ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2 ≠ 0) :
    Dynamics.IsAmplitudeSplitting (smallK2SlowProj k₁ km₁ e₀ s) (smallK2SlowIncl k₁ km₁ e₀ s) := by
  intro u
  rw [smallK2SlowProj_apply, smallK2SlowIncl_apply]
  field_simp
  ring

/-- Along `smallK2CriticalManifold`, the linearization of `smallK2LayerField` has a fast spectral
gap of rate $k_1(e_0 - \gamma_s(s)) + k_1(K_S + s) > 0$. -/
theorem hasFastSpectralGap_smallK2 {k₁ km₁ e₀ s : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁)
    (he₀ : 0 ≤ e₀) (hs : -ksConst k₁ km₁ < s) :
    Dynamics.HasFastSpectralGap (smallK2SlowProj k₁ km₁ e₀ s) (smallK2SlowIncl k₁ km₁ e₀ s)
      (fderiv ℝ (smallK2LayerField k₁ km₁ e₀) (s, gammaS k₁ km₁ e₀ s))
      (k₁ * (e₀ - gammaS k₁ km₁ e₀ s) + k₁ * (ksConst k₁ km₁ + s)) := by
  obtain ⟨htang, hfast, hν⟩ := smallK2_linearization_eigenvectors hk₁ hkm₁ he₀ hs
  have hden : 0 < ksConst k₁ km₁ + s := by linarith
  have hks_nn : 0 ≤ ksConst k₁ km₁ := by
    rw [ksConst_def]
    exact div_nonneg hkm₁ hk₁.le
  have hden2 : 0 < ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2 := by positivity
  refine hasFastSpectralGap_of_eigenvector _ _ _ _ hν ?_ ?_
  · intro u
    have hu : smallK2SlowIncl k₁ km₁ e₀ s u =
        u • (1, ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2) := by
      ext <;> simp [mul_comm]
    rw [hu, map_smul, htang]
    simp
  · intro w hw
    have hker : ((ksConst k₁ km₁ + s) ^ 2 /
        (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2)) * (w.1 + w.2) = 0 := hw
    have hfac_ne : (ksConst k₁ km₁ + s) ^ 2 /
        (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2) ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 hden.ne') hden2.ne'
    have hsum0 : w.1 + w.2 = 0 := (mul_eq_zero.mp hker).resolve_left hfac_ne
    have hw_eq : w = (-w.1) • ((-1 : ℝ), (1 : ℝ)) := by
      ext
      · simp
      · simp; linarith
    rw [hw_eq, map_smul, hfast, smul_comm]

/-- Exact Fenichel projection $\varepsilon \iota(\pi^s f_1(s, \gamma_s(s))) =
(\mathrm{spQSSARate}, \mathrm{spQSSATrueDc})$ for small $k_2 = \varepsilon \widehat{k}_2$,
tangent to `smallK2CriticalManifold`. -/
theorem smallK2_fenichel_reduction {k₁ km₁ ε k₂Hat e₀ s : ℝ} (hs : -ksConst k₁ km₁ < s)
    (hden2 : ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2 ≠ 0) :
    ε • smallK2SlowIncl k₁ km₁ e₀ s
        (smallK2SlowProj k₁ km₁ e₀ s (smallK2PerturbField k₂Hat (s, gammaS k₁ km₁ e₀ s))) =
      (spQSSARate k₁ km₁ (ε * k₂Hat) e₀ s, spQSSATrueDc k₁ km₁ (ε * k₂Hat) e₀ s) ∧
      (spQSSARate k₁ km₁ (ε * k₂Hat) e₀ s, spQSSATrueDc k₁ km₁ (ε * k₂Hat) e₀ s) ∈
        Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) (smallK2CriticalManifold k₁ km₁ e₀)
          (s, gammaS k₁ km₁ e₀ s) := by
  have hden : ksConst k₁ km₁ + s ≠ 0 := by linarith
  have hred : ε • smallK2SlowIncl k₁ km₁ e₀ s
      (smallK2SlowProj k₁ km₁ e₀ s (smallK2PerturbField k₂Hat (s, gammaS k₁ km₁ e₀ s))) =
      (spQSSARate k₁ km₁ (ε * k₂Hat) e₀ s, spQSSATrueDc k₁ km₁ (ε * k₂Hat) e₀ s) := by
    rw [smallK2PerturbField_apply, smallK2SlowProj_apply, smallK2SlowIncl_apply,
      gammaS_apply, spQSSATrueDc_def]
    dsimp only
    rw [spQSSARate_apply]
    ext
    · simp only [Prod.smul_mk, smul_eq_mul, zero_add]
      field_simp
    · simp only [Prod.smul_mk, smul_eq_mul, zero_add]
      field_simp
  refine ⟨hred, ?_⟩
  rw [mem_geomTangentSubspace_smallK2_iff hs, spQSSATrueDc_def]
  dsimp only
  ring

/-- Evaluating the full mass-action field `mmField` on the slow-product QSS curve `gammaSP`
recovers `(spQSSARate, spQSSADc)`. -/
theorem mmField_gammaSP_eq_spQSSA {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (km₁ k₂ e₀ s : ℝ)
    (hden1 : ksConst k₁ km₁ + s ≠ 0)
    (hden2 : ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2 ≠ 0) :
    mmDs k₁ km₁ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) = spQSSARate k₁ km₁ k₂ e₀ s ∧
      mmDc k₁ km₁ k₂ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) = spQSSADc k₁ km₁ k₂ e₀ s := by
  have hds : mmDs k₁ km₁ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) = spQSSARate k₁ km₁ k₂ e₀ s := by
    rw [mmDs_eq_ks hk₁, gammaSP_apply, spQSSARate_apply, vanSlykeConst_def]
    field_simp
    ring
  refine ⟨hds, ?_⟩
  have hsum := mmDs_add_mmDc k₁ km₁ k₂ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s)
  have hdc : mmDc k₁ km₁ k₂ e₀ (s, gammaSP k₁ km₁ k₂ e₀ s) =
      -spQSSARate k₁ km₁ k₂ e₀ s - k₂ * gammaSP k₁ km₁ k₂ e₀ s := by
    dsimp only at hsum
    linarith
  rw [hdc, gammaSP_apply, spQSSADc_def]
  dsimp only
  rw [spQSSARate_apply, vanSlykeConst_def]
  set D := ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2
  have hD : D ≠ 0 := hden2
  field_simp [hk₁, hden1, hD]
  dsimp [D]
  ring

/-- Exact discrepancy between the tangent Fenichel projection `spQSSATrueDc` and the paper's
`\eqref{slowp}` expression `spQSSADc`, showing it is $O(k_2^2)$ and strictly negative for
$k_1, k_2, e_0, s > 0$. -/
theorem spQSSATrueDc_sub_spQSSADc (k₁ km₁ k₂ e₀ s : ℝ) (hden : ksConst k₁ km₁ + s ≠ 0) :
    spQSSATrueDc k₁ km₁ k₂ e₀ s - spQSSADc k₁ km₁ k₂ e₀ s =
      -(vanSlykeConst k₁ k₂ * k₂ * e₀ * s) / (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2) := by
  rw [spQSSATrueDc_def, spQSSADc_def]
  dsimp only
  rw [spQSSARate_apply]
  field_simp
  ring

/-- Quadratic $O(k_2^2)$ bound $| \mathrm{spQSSATrueDc} - \mathrm{spQSSADc} | \le C k_2^2$ on
$s \ge 0$ for fixed positive $k_1, k_{-1}$ and $e_0 \ge 0$. -/
theorem spQSSATrueDc_sub_spQSSADc_bound {k₁ km₁ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (he₀ : 0 ≤ e₀) :
    ∃ C > 0, ∀ k₂ : ℝ, ∀ s ≥ 0,
      |spQSSATrueDc k₁ km₁ k₂ e₀ s - spQSSADc k₁ km₁ k₂ e₀ s| ≤ C * k₂ ^ 2 := by
  have hks := ksConst_pos hk₁ hkm₁
  let C : ℝ := (e₀ + 1) / (k₁ * ksConst k₁ km₁)
  refine ⟨C, by positivity, fun k₂ s hs ↦ ?_⟩
  have hden1 : 0 < ksConst k₁ km₁ + s := by linarith
  have hden2 : 0 < ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2 := by positivity
  rw [spQSSATrueDc_sub_spQSSADc k₁ km₁ k₂ e₀ s hden1.ne', vanSlykeConst_def, abs_div,
    abs_of_pos hden2]
  have hnum : |-(k₂ / k₁ * k₂ * e₀ * s)| = (k₂ ^ 2 * e₀ * s) / k₁ := by
    rw [abs_neg, show k₂ / k₁ * k₂ * e₀ * s = (k₂ ^ 2 * e₀ * s) / k₁ by ring, abs_div,
      abs_of_pos hk₁, abs_of_nonneg (by positivity)]
  rw [hnum, div_le_iff₀ hden2]
  have hs_le : ksConst k₁ km₁ * s ≤ ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2 := by
    nlinarith [mul_nonneg hks.le he₀, sq_nonneg s]
  have hle : e₀ * s ≤ (e₀ + 1) * s := by nlinarith
  calc (k₂ ^ 2 * e₀ * s) / k₁
      = k₂ ^ 2 * (e₀ * s) / k₁ := by ring
    _ ≤ k₂ ^ 2 * ((e₀ + 1) * s) / k₁ := by gcongr
    _ = ((e₀ + 1) / (k₁ * ksConst k₁ km₁)) * k₂ ^ 2 * (ksConst k₁ km₁ * s) := by
          field_simp [hk₁.ne', hks.ne']
    _ ≤ C * k₂ ^ 2 * (ksConst k₁ km₁ * e₀ + (ksConst k₁ km₁ + s) ^ 2) := by
          gcongr

/-! ## Section 3: Origin Eigenvalue Ratio `\eqref{eig}`, Misalignment, and TFPV Ambiguity -/

private lemma hasDerivAt_gammaC_zero {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) :
    HasDerivAt (gammaC k₁ km₁ k₂ e₀) (epsRS k₁ km₁ k₂ e₀) 0 := by
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have h1 : HasDerivAt (fun t : ℝ ↦ e₀ * t) e₀ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul e₀
  have h2 : HasDerivAt (fun t : ℝ ↦ kmConst k₁ km₁ k₂ + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add (kmConst k₁ km₁ k₂)
  refine ((h1.div h2 (by simpa using hkm.ne')).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [gammaC_apply])).congr_deriv ?_
  rw [epsRS_def]; field_simp [hkm.ne']; ring

private lemma originRatio_x_bounds {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    let x := 4 * vanSlykeConst k₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + e₀) ^ 2
    0 < x ∧ 0 < 1 - x ∧ 0 < Real.sqrt (1 - x) ∧ Real.sqrt (1 - x) < 1 := by
  intro x
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hK := vanSlykeConst_pos hk₁ hk₂
  have hdisc := originDisc_pos hk₁ hkm₁ k₂ he₀
  have hscale : 1 - x = originDisc k₁ km₁ k₂ e₀ / (km₁ + k₂ + k₁ * e₀) ^ 2 := by
    dsimp [x]; rw [vanSlykeConst_def, kmConst_def, originDisc_def]; field_simp
  have hx : 0 < x := div_pos (by positivity) (sq_pos_of_pos (add_pos hkm he₀))
  have h1x : 0 < 1 - x := hscale ▸ div_pos hdisc (sq_pos_of_pos (by positivity))
  exact ⟨hx, h1x, Real.sqrt_pos.mpr h1x, (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩

/-- Exact algebraic expressions for the origin eigenvalue ratio $\lambda_+ / \lambda_-$ in terms
of $x = 4 K e_0 / (K_M + e_0)^2$. -/
theorem originEigenRatio_eq {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    let x := 4 * vanSlykeConst k₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + e₀) ^ 2
    originEigenPlus k₁ km₁ k₂ e₀ / originEigenMinus k₁ km₁ k₂ e₀ =
        (1 - Real.sqrt (1 - x)) / (1 + Real.sqrt (1 - x)) ∧
      originEigenPlus k₁ km₁ k₂ e₀ / originEigenMinus k₁ km₁ k₂ e₀ =
        x / (1 + Real.sqrt (1 - x)) ^ 2 := by
  intro x
  obtain ⟨_, h1x_pos, hs_pos, _⟩ := originRatio_x_bounds hk₁ hkm₁ hk₂ he₀
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have ha_ne : (k₁ / 2) * (kmConst k₁ km₁ k₂ + e₀) ≠ 0 := by positivity
  have hfirst : originEigenPlus k₁ km₁ k₂ e₀ / originEigenMinus k₁ km₁ k₂ e₀ =
      (1 - Real.sqrt (1 - x)) / (1 + Real.sqrt (1 - x)) := by
    rw [originEigenPlus_def, originEigenMinus_def]
    change ((k₁ / 2) * (kmConst k₁ km₁ k₂ + e₀) * (-1 + Real.sqrt (1 - x))) /
        ((k₁ / 2) * (kmConst k₁ km₁ k₂ + e₀) * (-1 - Real.sqrt (1 - x))) =
      (1 - Real.sqrt (1 - x)) / (1 + Real.sqrt (1 - x))
    rw [mul_div_mul_left _ _ ha_ne]
    field_simp [show (-1 : ℝ) - Real.sqrt (1 - x) ≠ 0 by linarith,
      show (1 : ℝ) + Real.sqrt (1 - x) ≠ 0 by linarith]
    ring
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  have hsq : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt h1x_pos.le
  field_simp [show (1 : ℝ) + Real.sqrt (1 - x) ≠ 0 by linarith]
  linear_combination -hsq

/-- Taylor expansion `\eqref{eig}` (`L427-429`) for the origin eigenvalue ratio: for fixed
positive $k_1, k_{-1}, k_2$,
$|\lambda_+ / \lambda_- - \varepsilon_{RS} \cdot \frac{k_2}{k_{-1} + k_2}| \le C e_0^2$
for all $e_0 \in (0, r)$. -/
theorem originEigenRatio_taylor {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) :
    ∃ C > 0, ∃ r > 0, ∀ e₀ ∈ Ioo 0 r,
      |originEigenPlus k₁ km₁ k₂ e₀ / originEigenMinus k₁ km₁ k₂ e₀ -
        epsRS k₁ km₁ k₂ e₀ * (k₂ / (km₁ + k₂))| ≤ C * e₀ ^ 2 := by
  let K := vanSlykeConst k₁ k₂
  let KM := kmConst k₁ km₁ k₂
  have hK : 0 < K := vanSlykeConst_pos hk₁ hk₂
  have hKM : 0 < KM := kmConst_pos hk₁ hkm₁ hk₂
  let C : ℝ := K * (12 * KM + 12 * K) / KM ^ 4
  refine ⟨C, by positivity, KM, hKM, fun e₀ ⟨he₀_pos, he₀_lt⟩ ↦ ?_⟩
  set x := 4 * K * e₀ / (KM + e₀) ^ 2
  set s := Real.sqrt (1 - x)
  obtain ⟨_, h1x_pos, hs_pos, hs_lt⟩ := originRatio_x_bounds hk₁ hkm₁ hk₂ he₀_pos
  have hratio := (originEigenRatio_eq hk₁ hkm₁ hk₂ he₀_pos).2
  change originEigenPlus k₁ km₁ k₂ e₀ / originEigenMinus k₁ km₁ k₂ e₀ =
    x / (1 + s) ^ 2 at hratio
  have heps_eq : epsRS k₁ km₁ k₂ e₀ * (k₂ / (km₁ + k₂)) = K * e₀ / KM ^ 2 := by
    rw [epsRS_def]; change (e₀ / KM) * (k₂ / (km₁ + k₂)) = K * e₀ / KM ^ 2
    dsimp [K, KM]; rw [vanSlykeConst_def, kmConst_def]
    field_simp [hk₁.ne', show km₁ + k₂ ≠ 0 by linarith]
  have hs_sq : s ^ 2 = 1 - x := Real.sq_sqrt h1x_pos.le
  have hden_pos : 0 < KM ^ 2 * (KM + e₀) ^ 2 * (1 + s) ^ 2 := by positivity
  have hdiff : originEigenPlus k₁ km₁ k₂ e₀ / originEigenMinus k₁ km₁ k₂ e₀ -
      epsRS k₁ km₁ k₂ e₀ * (k₂ / (km₁ + k₂)) =
      K * e₀ * (4 * KM ^ 2 - (KM + e₀) ^ 2 * (1 + s) ^ 2) /
        (KM ^ 2 * (KM + e₀) ^ 2 * (1 + s) ^ 2) := by
    rw [hratio, heps_eq]; dsimp [x]
    field_simp [show KM + e₀ ≠ 0 by linarith, show 1 + s ≠ 0 by linarith]
  rw [hdiff, abs_div, abs_of_pos hden_pos, abs_mul, abs_of_pos (mul_pos hK he₀_pos)]
  have h1 : |4 * KM ^ 2 - 4 * (KM + e₀) ^ 2| ≤ 12 * KM * e₀ := by
    rw [show 4 * KM ^ 2 - 4 * (KM + e₀) ^ 2 = -(4 * e₀ * (2 * KM + e₀)) by ring, abs_neg,
      abs_of_pos (by nlinarith)]
    nlinarith
  have h2 : |(KM + e₀) ^ 2 * (4 - (1 + s) ^ 2)| ≤ 12 * K * e₀ := by
    have h4_le : 4 - (1 + s) ^ 2 ≤ 3 * x := by nlinarith
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith))]
    calc (KM + e₀) ^ 2 * (4 - (1 + s) ^ 2)
        ≤ (KM + e₀) ^ 2 * (3 * x) := mul_le_mul_of_nonneg_left h4_le (sq_nonneg _)
      _ = 12 * K * e₀ := by dsimp [x]; field_simp [show KM + e₀ ≠ 0 by linarith]; ring
  have hnum_le : |4 * KM ^ 2 - (KM + e₀) ^ 2 * (1 + s) ^ 2| ≤ (12 * KM + 12 * K) * e₀ := by
    rw [show 4 * KM ^ 2 - (KM + e₀) ^ 2 * (1 + s) ^ 2 =
      (4 * KM ^ 2 - 4 * (KM + e₀) ^ 2) + (KM + e₀) ^ 2 * (4 - (1 + s) ^ 2) by ring]
    linarith [abs_add_le (4 * KM ^ 2 - 4 * (KM + e₀) ^ 2) ((KM + e₀) ^ 2 * (4 - (1 + s) ^ 2))]
  have hden_ge : KM ^ 4 ≤ KM ^ 2 * (KM + e₀) ^ 2 * (1 + s) ^ 2 := by
    calc KM ^ 4 = KM ^ 2 * KM ^ 2 * 1 := by ring
      _ ≤ KM ^ 2 * (KM + e₀) ^ 2 * (1 + s) ^ 2 := by gcongr <;> nlinarith
  rw [div_le_iff₀ hden_pos]
  calc K * e₀ * |4 * KM ^ 2 - (KM + e₀) ^ 2 * (1 + s) ^ 2|
      ≤ K * e₀ * ((12 * KM + 12 * K) * e₀) :=
        mul_le_mul_of_nonneg_left hnum_le (mul_pos hK he₀_pos).le
    _ = C * e₀ ^ 2 * KM ^ 4 := by dsimp [C]; field_simp [hKM.ne']
    _ ≤ C * e₀ ^ 2 * (KM ^ 2 * (KM + e₀) ^ 2 * (1 + s) ^ 2) :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-- When $e_0 = K_M$, the origin eigenvalue ratio satisfies
$0 < \lambda_+ / \lambda_- < k_2 / (k_{-1} + k_2) < k_2 / k_{-1}$. -/
theorem eigenRatio_at_kmConst_lt {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) :
    let e₀ := kmConst k₁ km₁ k₂
    0 < originEigenPlus k₁ km₁ k₂ e₀ / originEigenMinus k₁ km₁ k₂ e₀ ∧
      originEigenPlus k₁ km₁ k₂ e₀ / originEigenMinus k₁ km₁ k₂ e₀ < k₂ / (km₁ + k₂) ∧
      k₂ / (km₁ + k₂) < k₂ / km₁ := by
  intro e₀
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hratio := (originEigenRatio_eq hk₁ hkm₁ hk₂ hkm).2
  set x := 4 * vanSlykeConst k₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + e₀) ^ 2
  obtain ⟨hx_pos, _, hs_pos, _⟩ := originRatio_x_bounds hk₁ hkm₁ hk₂ hkm
  have hx_eq : x = k₂ / (km₁ + k₂) := by
    dsimp [x, e₀]; rw [vanSlykeConst_def, kmConst_def]
    field_simp [hk₁.ne', show km₁ + k₂ ≠ 0 by linarith]; ring
  have hs_sq_gt : 1 < (1 + Real.sqrt (1 - x)) ^ 2 := by nlinarith
  exact ⟨by rw [hratio]; exact div_pos hx_pos (by positivity),
    by rw [hratio, ← hx_eq]; exact div_lt_self hx_pos hs_sq_gt,
    by rw [div_lt_div_iff₀ (by linarith) hkm₁]; nlinarith⟩

/-- Misalignment between the $c$-nullcline tangent at $(0, 0)$ and the slow eigenspace when
$e_0 = K_M$ (`L431-434`): $\varepsilon_{RS} = 1$, $\gamma_c'(0) = 1 < m = \sqrt{1 + k_2 / k_{-1}}$,
the nullcline tangent $(1, \gamma_c'(0))$ misses $\mathrm{span}\{(1, m)\}$, yet for
sufficiently small $k_2 > 0$ the eigenvalue ratio $\lambda_+ / \lambda_-$ can be made arbitrarily
small. -/
theorem misalignment_at_e₀_eq_kmConst {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) :
    let e₀ := kmConst k₁ km₁ k₂
    epsRS k₁ km₁ k₂ e₀ = 1 ∧
      deriv (gammaC k₁ km₁ k₂ e₀) 0 = 1 ∧
      slowSlope k₁ km₁ k₂ e₀ = Real.sqrt (1 + k₂ / km₁) ∧
      1 < slowSlope k₁ km₁ k₂ e₀ ∧
      ((1 : ℝ), deriv (gammaC k₁ km₁ k₂ e₀) 0) ∉
        Submodule.span ℝ {((1 : ℝ), slowSlope k₁ km₁ k₂ e₀)} ∧
      ∀ η > 0, ∃ δ > 0, ∀ k₂' ∈ Ioo 0 δ,
        let e₀' := kmConst k₁ km₁ k₂'
        0 < originEigenPlus k₁ km₁ k₂' e₀' / originEigenMinus k₁ km₁ k₂' e₀' ∧
          originEigenPlus k₁ km₁ k₂' e₀' / originEigenMinus k₁ km₁ k₂' e₀' < η := by
  intro e₀
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have heps : epsRS k₁ km₁ k₂ e₀ = 1 := by dsimp [e₀]; rw [epsRS_def, div_self hkm.ne']
  have hderiv : deriv (gammaC k₁ km₁ k₂ e₀) 0 = 1 := by
    rw [(hasDerivAt_gammaC_zero hk₁ hkm₁ hk₂).deriv, heps]
  have hslow : slowSlope k₁ km₁ k₂ e₀ = Real.sqrt (1 + k₂ / km₁) := by
    rw [slowSlope_def, originDisc_def]
    have hke : k₁ * e₀ = km₁ + k₂ := mul_kmConst hk₁.ne' km₁ k₂
    have hdisc : (km₁ + k₂ + k₁ * e₀) ^ 2 - 4 * k₁ * k₂ * e₀ =
        (2 * km₁) ^ 2 * (1 + k₂ / km₁) := by
      rw [show 4 * k₁ * k₂ * e₀ = 4 * k₂ * (k₁ * e₀) by ring, hke]
      field_simp [hkm₁.ne']; ring
    rw [hdisc, hke, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [show -km₁ - k₂ + (km₁ + k₂) = 0 by ring, zero_add]
    field_simp [hkm₁.ne']
  have hm_gt : 1 < slowSlope k₁ km₁ k₂ e₀ := by
    rw [hslow]; exact Real.lt_sqrt_of_sq_lt (by nlinarith [div_pos hk₂ hkm₁])
  have hnot : ((1 : ℝ), deriv (gammaC k₁ km₁ k₂ e₀) 0) ∉
      Submodule.span ℝ {((1 : ℝ), slowSlope k₁ km₁ k₂ e₀)} := by
    rw [hderiv, Submodule.mem_span_singleton]
    rintro ⟨r, hr⟩
    have hr1 : r = 1 := by simpa using congrArg Prod.fst hr
    have hr2 : r * slowSlope k₁ km₁ k₂ e₀ = 1 := by simpa using congrArg Prod.snd hr
    rw [hr1, one_mul] at hr2; linarith
  refine ⟨heps, hderiv, hslow, hm_gt, hnot, fun η hη ↦ ⟨km₁ * η, mul_pos hkm₁ hη, ?_⟩⟩
  rintro k₂' ⟨hk₂'_pos, hk₂'_lt⟩
  obtain ⟨hpos, hlt1, hlt2⟩ := eigenRatio_at_kmConst_lt hk₁ hkm₁ hk₂'_pos
  exact ⟨hpos, lt_trans (lt_trans hlt1 hlt2) ((div_lt_iff₀ hkm₁).mpr (by linarith))⟩

/-- Concrete parameter witness (`k₁ = 1, km₁ = 100, k₂ = 1, e₀ = 101`) demonstrating
`misalignment_at_e₀_eq_kmConst`: $\varepsilon_{RS} = 1$, $\gamma_c'(0) = 1 < m$, non-alignment,
and $\lambda_+ / \lambda_- < 1 / 100$. -/
theorem misalignment_concrete_witness :
    let k₁ : ℝ := 1
    let km₁ : ℝ := 100
    let k₂ : ℝ := 1
    let e₀ : ℝ := 101
    e₀ = kmConst k₁ km₁ k₂ ∧
      epsRS k₁ km₁ k₂ e₀ = 1 ∧
      0 < originEigenPlus k₁ km₁ k₂ e₀ / originEigenMinus k₁ km₁ k₂ e₀ ∧
      originEigenPlus k₁ km₁ k₂ e₀ / originEigenMinus k₁ km₁ k₂ e₀ < 1 / 100 ∧
      1 < slowSlope k₁ km₁ k₂ e₀ ∧
      ((1 : ℝ), deriv (gammaC k₁ km₁ k₂ e₀) 0) ∉
        Submodule.span ℝ {((1 : ℝ), slowSlope k₁ km₁ k₂ e₀)} := by
  intro k₁ km₁ k₂ e₀
  have he₀ : e₀ = kmConst k₁ km₁ k₂ := by rw [kmConst_def]; norm_num [k₁, km₁, k₂, e₀]
  obtain ⟨heps, _, _, hm_gt, hnot, _⟩ :=
    misalignment_at_e₀_eq_kmConst (k₁ := k₁) (km₁ := km₁) (k₂ := k₂)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hpos, hlt1, _⟩ :=
    eigenRatio_at_kmConst_lt (k₁ := k₁) (km₁ := km₁) (k₂ := k₂)
      (by norm_num) (by norm_num) (by norm_num)
  rw [← he₀] at heps hm_gt hnot hpos hlt1
  exact ⟨he₀, heps, hpos, lt_trans hlt1 (by norm_num [km₁, k₂]), hm_gt, hnot⟩

/-- Concrete ambiguity example from `L476` (`e₀ = 1, k₁ = 1/10, km₁ = 10, k₂ = 1/10`): both
$\varepsilon_{RS} = 1/101$ and $k_2 / k_{-1} = 1/100$ are small while $e_0 = K = 1$ sits at the
boundary between the small-$e_0$ and small-$k_2$ TFPVs. -/
theorem ambiguity_L476_witness :
    let e₀ : ℝ := 1
    let k₁ : ℝ := 1 / 10
    let km₁ : ℝ := 10
    let k₂ : ℝ := 1 / 10
    ksConst k₁ km₁ = 100 ∧
      vanSlykeConst k₁ k₂ = 1 ∧
      kmConst k₁ km₁ k₂ = 101 ∧
      epsRS k₁ km₁ k₂ e₀ = 1 / 101 ∧
      e₀ = vanSlykeConst k₁ k₂ ∧
      k₂ / km₁ = 1 / 100 := by
  intro e₀ k₁ km₁ k₂
  rw [ksConst_def, vanSlykeConst_def, kmConst_def, epsRS_def, kmConst_def]
  norm_num [e₀, k₁, km₁, k₂]

/-! ## Section 4: Appendix E Large-$k_{-1}$ Singular Perturbation (`L1407-1430`) and
Figure 1 (`L457-460`) -/

/-- Layer vector field $f_0(s, c) = (\widehat{k}_{-1} c, -\widehat{k}_{-1} c)$ for the
large-$k_{-1}$ singular perturbation in Appendix E (`L1418-1420`). -/
def largeKm1LayerField (km₁Hat : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (km₁Hat * p.2, -km₁Hat * p.2)

/-- Defining equality for `largeKm1LayerField`. -/
theorem largeKm1LayerField_def (km₁Hat : ℝ) :
    largeKm1LayerField km₁Hat = fun p ↦ (km₁Hat * p.2, -km₁Hat * p.2) := by rfl

/-- Pointwise evaluation of `largeKm1LayerField`. -/
@[simp, grind =]
theorem largeKm1LayerField_apply (km₁Hat : ℝ) (p : ℝ × ℝ) :
    largeKm1LayerField km₁Hat p = (km₁Hat * p.2, -km₁Hat * p.2) := by rfl

/-- Non-layer mass-action field $f_1(s, c) = (-k_1(e_0 - c)s,\; k_1(e_0 - c)s - k_2 c)$ for
large $k_{-1}$ in Appendix E (`L1411-1413`). -/
def largeKm1PerturbField (k₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-k₁ * (e₀ - p.2) * p.1, k₁ * (e₀ - p.2) * p.1 - k₂ * p.2)

/-- Defining equality for `largeKm1PerturbField`. -/
theorem largeKm1PerturbField_def (k₁ k₂ e₀ : ℝ) :
    largeKm1PerturbField k₁ k₂ e₀ = fun p ↦
      (-k₁ * (e₀ - p.2) * p.1, k₁ * (e₀ - p.2) * p.1 - k₂ * p.2) := by rfl

/-- Pointwise evaluation of `largeKm1PerturbField`. -/
@[simp, grind =]
theorem largeKm1PerturbField_apply (k₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) :
    largeKm1PerturbField k₁ k₂ e₀ p =
      (-k₁ * (e₀ - p.2) * p.1, k₁ * (e₀ - p.2) * p.1 - k₂ * p.2) := by rfl

/-- Exact splitting of `mmField` at $k_{-1} = \varepsilon^{-1} \widehat{k}_{-1}$ from Appendix E
(`L1411-1413`). -/
theorem mmField_eq_largeKm1_splitting (k₁ ε km₁Hat k₂ e₀ : ℝ) (p : ℝ × ℝ) :
    mmField k₁ (ε⁻¹ * km₁Hat) k₂ e₀ p =
      ε⁻¹ • largeKm1LayerField km₁Hat p + largeKm1PerturbField k₁ k₂ e₀ p := by
  ext
  · simp [mmField_apply]; ring
  · simp [mmField_apply]; ring

/-- Fast-time rescaling $\varepsilon \cdot \mathrm{mmField} = f_0 + \varepsilon f_1$ when
$\varepsilon \ne 0$. -/
theorem smul_mmField_eq_largeKm1_splitting {ε : ℝ} (hε : ε ≠ 0) (k₁ km₁Hat k₂ e₀ : ℝ)
    (p : ℝ × ℝ) :
    ε • mmField k₁ (ε⁻¹ * km₁Hat) k₂ e₀ p =
      largeKm1LayerField km₁Hat p + ε • largeKm1PerturbField k₁ k₂ e₀ p := by
  rw [mmField_eq_largeKm1_splitting, smul_add, smul_smul, mul_inv_cancel₀ hε, one_smul]

/-- Critical manifold $S_0 = \{(s, 0) : s \in \mathbb{R}\}$ ($s$-axis) for large $k_{-1}$ in
Appendix E (`L1422`). -/
def largeKm1CriticalManifold : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = 0}

/-- Defining equality for `largeKm1CriticalManifold`. -/
theorem largeKm1CriticalManifold_def :
    largeKm1CriticalManifold = {p : ℝ × ℝ | p.2 = 0} := by rfl

/-- Membership characterization for `largeKm1CriticalManifold`. -/
@[simp, grind =]
theorem mem_largeKm1CriticalManifold_iff {p : ℝ × ℝ} :
    p ∈ largeKm1CriticalManifold ↔ p.2 = 0 := by rfl

private lemma hasFDerivAt_largeKm1LayerField (km₁Hat : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (largeKm1LayerField km₁Hat)
      ((km₁Hat • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-km₁Hat) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  exact ((hsnd.const_mul km₁Hat).prodMk (hsnd.const_mul (-km₁Hat))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by simp [largeKm1LayerField_apply])

/-- Normal hyperbolicity (`Dynamics.IsNormallyHyperbolicEquilSet`) of `largeKm1CriticalManifold`
for the large-$k_{-1}$ layer field `largeKm1LayerField` (`km₁Hat > 0`), with fast vector $(-1, 1)$
and eigenvalue $-\widehat{k}_{-1} < 0$. -/
theorem isNormallyHyperbolicEquilSet_largeKm1CriticalManifold {km₁Hat : ℝ} (hkm₁ : 0 < km₁Hat) :
    Dynamics.IsNormallyHyperbolicEquilSet (largeKm1LayerField km₁Hat)
      largeKm1CriticalManifold 1 := by
  let S : Submodule ℝ (ℝ × ℝ) := LinearMap.range (LinearMap.inl ℝ ℝ ℝ)
  have hset : ((fun y : ℝ × ℝ ↦ (0, 0) + y) '' (S : Set (ℝ × ℝ))) ∩ Set.univ =
      largeKm1CriticalManifold := by
    ext ⟨s, c⟩; simp [S, mem_largeKm1CriticalManifold_iff, eq_comm]
  rw [← hset, ← finrank_range_inl_eq_one]
  refine Dynamics.isNormallyHyperbolicEquilSet_of_affineSubspace (v₀ := (0, 0)) isOpen_univ
    ?_ ?_
  · rintro ⟨s, c⟩ ⟨⟨_, ⟨t, rfl⟩, hst⟩, _⟩
    have hc0 : c = 0 := by simpa using congrArg Prod.snd hst.symm
    subst hc0; exact ⟨by simp, (hasFDerivAt_largeKm1LayerField km₁Hat (s, 0)).differentiableAt⟩
  · rintro ⟨s, c⟩ ⟨⟨_, ⟨t, rfl⟩, hst⟩, _⟩
    have hc0 : c = 0 := by simpa using congrArg Prod.snd hst.symm
    subst hc0
    have hfd := hasFDerivAt_largeKm1LayerField km₁Hat (s, 0)
    have hcomp : IsCompl S (Submodule.span ℝ {((-1 : ℝ), (1 : ℝ))}) := by
      have hS : S = Submodule.span ℝ {(1, 0)} := by
        ext ⟨x, y⟩; simp [S, Submodule.mem_span_singleton, Prod.ext_iff, eq_comm]
      rw [hS]; exact isCompl_span_pair_of_det_ne_zero (by norm_num)
    refine ⟨Submodule.span ℝ {((-1 : ℝ), (1 : ℝ))}, hcomp,
      isInvariantSpectralSubspace_span_singleton _ (neg_ne_zero.mpr hkm₁.ne') ?_⟩
    rw [hfd.fderiv]; ext <;> simp

/-- Canonical slow coordinate inclusion $s \mapsto (s, 0)$ into the large-$k_{-1}$ critical
manifold. -/
def largeKm1SlowIncl : ℝ →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.inl ℝ ℝ ℝ

/-- Defining equality for `largeKm1SlowIncl`. -/
theorem largeKm1SlowIncl_def : largeKm1SlowIncl = ContinuousLinearMap.inl ℝ ℝ ℝ := by rfl

/-- Pointwise evaluation of `largeKm1SlowIncl`. -/
@[simp, grind =]
theorem largeKm1SlowIncl_apply (s : ℝ) : largeKm1SlowIncl s = (s, 0) := by rfl

/-- Fenichel slow projection $\pi^s(x, y) = x + y$ onto the $s$-axis along
$\mathrm{span}\{(-1, 1)\}$ for large $k_{-1}$ in Appendix E (`L1424`). -/
def largeKm1SlowProj : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Defining equality for `largeKm1SlowProj`. -/
theorem largeKm1SlowProj_def :
    largeKm1SlowProj = ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ := by rfl

/-- Pointwise evaluation of `largeKm1SlowProj`. -/
@[simp, grind =]
theorem largeKm1SlowProj_apply (v : ℝ × ℝ) : largeKm1SlowProj v = v.1 + v.2 := by rfl

/-- Projection matrix $\pi^s = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ from Appendix E
(`L1424`). -/
def largeKm1ProjMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i _ : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0

/-- Defining equality for `largeKm1ProjMatrix`. -/
theorem largeKm1ProjMatrix_def :
    largeKm1ProjMatrix =
      (Matrix.of fun i _ : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by rfl

/-- Action of `largeKm1ProjMatrix` matches `largeKm1SlowIncl ∘ largeKm1SlowProj`. -/
theorem largeKm1ProjMatrix_mulVec (v : ℝ × ℝ) :
    largeKm1ProjMatrix.mulVec ![v.1, v.2] =
      ![(largeKm1SlowIncl (largeKm1SlowProj v)).1,
        (largeKm1SlowIncl (largeKm1SlowProj v)).2] := by
  rw [largeKm1ProjMatrix_def]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- `(largeKm1SlowProj, largeKm1SlowIncl)` is an amplitude-equilibrium splitting
(`IsAmplitudeSplitting`). -/
theorem isAmplitudeSplitting_largeKm1 :
    Dynamics.IsAmplitudeSplitting largeKm1SlowProj largeKm1SlowIncl := fun _ ↦ by simp

/-- At any $(s, 0)$ on the $s$-axis, the large-$k_{-1}$ layer linearization has fast spectral
gap rate $\widehat{k}_{-1} > 0$ (`HasFastSpectralGap`). -/
theorem hasFastSpectralGap_largeKm1 {km₁Hat : ℝ} (hkm₁ : 0 < km₁Hat) (s : ℝ) :
    Dynamics.HasFastSpectralGap largeKm1SlowProj largeKm1SlowIncl
      (fderiv ℝ (largeKm1LayerField km₁Hat) (s, 0)) km₁Hat := by
  rw [(hasFDerivAt_largeKm1LayerField km₁Hat (s, 0)).fderiv]
  refine hasFastSpectralGap_of_eigenvector _ _ _ _ hkm₁ (fun u ↦ by simp) fun w hw ↦ ?_
  have hw2 : w.2 = -w.1 := by have : w.1 + w.2 = 0 := hw; linarith
  ext <;> simp [hw2]

/-- Trivial leading-order QSSA in Appendix E (`L1426-1430`): applying `largeKm1SlowProj` (or
`largeKm1ProjMatrix`) at $c = 0$ annihilates both `largeKm1PerturbField` and the full mass-action
field `mmField`. -/
theorem largeKm1_trivial_qssa (k₁ ε km₁Hat k₂ e₀ s : ℝ) :
    largeKm1SlowProj (largeKm1PerturbField k₁ k₂ e₀ (s, 0)) = 0 ∧
      largeKm1SlowIncl (largeKm1SlowProj (largeKm1PerturbField k₁ k₂ e₀ (s, 0))) = (0, 0) ∧
      largeKm1ProjMatrix.mulVec
          ![(mmField k₁ (ε⁻¹ * km₁Hat) k₂ e₀ (s, 0)).1,
            (mmField k₁ (ε⁻¹ * km₁Hat) k₂ e₀ (s, 0)).2] =
        ![0, 0] := by
  have h0 : largeKm1SlowProj (largeKm1PerturbField k₁ k₂ e₀ (s, 0)) = 0 := by simp
  refine ⟨h0, by rw [h0, largeKm1SlowIncl_apply], ?_⟩
  rw [largeKm1ProjMatrix_mulVec]
  have hsum : (mmField k₁ (ε⁻¹ * km₁Hat) k₂ e₀ (s, 0)).1 +
      (mmField k₁ (ε⁻¹ * km₁Hat) k₂ e₀ (s, 0)).2 = 0 := by simp [mmField_apply]
  ext i; fin_cases i <;> simp [hsum]

private lemma fig1_rate_bound {km₁ : ℝ} (hkm₁ : 100 ≤ km₁) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 10) :
    sQSSARate 1 km₁ 1 10 s ≤ spQSSARate 1 km₁ 1 10 s ∧
      spQSSARate 1 km₁ 1 10 s ≤ 0 ∧
      |sQSSARate 1 km₁ 1 10 s - spQSSARate 1 km₁ 1 10 s| ≤ 900 / km₁ ^ 2 := by
  rcases hs with ⟨hs0, hs10⟩
  rw [sQSSARate_apply, spQSSARate_apply, kmConst_def, ksConst_def]
  have hd1 : 0 < (km₁ + 1) / 1 + s := by linarith
  have hd2 : 0 < km₁ / 1 * 10 + (km₁ / 1 + s) ^ 2 := by positivity
  have hsub : -(1 * 10 * s) / ((km₁ + 1) / 1 + s) -
      -(1 * 10 * s * (km₁ / 1 + s)) / (km₁ / 1 * 10 + (km₁ / 1 + s) ^ 2) =
      -(10 * s * (9 * km₁ - s)) /
        (((km₁ + 1) / 1 + s) * (km₁ / 1 * 10 + (km₁ / 1 + s) ^ 2)) := by
    field_simp; ring
  have hsp : -(1 * 10 * s * (km₁ / 1 + s)) / (km₁ / 1 * 10 + (km₁ / 1 + s) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) hd2.le
  have hdiff_le : -(1 * 10 * s) / ((km₁ + 1) / 1 + s) -
      -(1 * 10 * s * (km₁ / 1 + s)) / (km₁ / 1 * 10 + (km₁ / 1 + s) ^ 2) ≤ 0 := by
    rw [hsub]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (mul_pos hd1 hd2).le
  have habs : |-(1 * 10 * s) / ((km₁ + 1) / 1 + s) -
      -(1 * 10 * s * (km₁ / 1 + s)) / (km₁ / 1 * 10 + (km₁ / 1 + s) ^ 2)| ≤ 900 / km₁ ^ 2 := by
    rw [hsub, abs_div, abs_neg, abs_of_nonneg (by nlinarith), abs_of_pos (mul_pos hd1 hd2),
      div_le_div_iff₀ (mul_pos hd1 hd2) (by positivity)]
    have hnum_le : 10 * s * (9 * km₁ - s) ≤ 900 * km₁ := by nlinarith
    have hden_ge : km₁ ^ 3 ≤ ((km₁ + 1) / 1 + s) * (km₁ / 1 * 10 + (km₁ / 1 + s) ^ 2) := by
      calc km₁ ^ 3 = km₁ * km₁ ^ 2 := by ring
        _ ≤ ((km₁ + 1) / 1 + s) * (km₁ / 1 * 10 + (km₁ / 1 + s) ^ 2) := by
            gcongr <;> nlinarith
    calc 10 * s * (9 * km₁ - s) * km₁ ^ 2
        ≤ (900 * km₁) * km₁ ^ 2 := mul_le_mul_of_nonneg_right hnum_le (sq_nonneg _)
      _ = 900 * km₁ ^ 3 := by ring
      _ ≤ 900 * (((km₁ + 1) / 1 + s) * (km₁ / 1 * 10 + (km₁ / 1 + s) ^ 2)) := by nlinarith
  exact ⟨sub_nonpos.mp hdiff_le, hsp, habs⟩

/-- Figure 1 (`L457-460`) parameter regimes (`s₀ = 10, e₀ = 10, k₁ = 1, k₂ = 1`,
`k_{-1} ∈ {100, 500}`): $\varepsilon_{RS} \ll 1$ and $K < e_0 < 8 K_S$ hold simultaneously, and
for $s \in [0, 10]$ both reduced rates satisfy `sQSSARate ≤ spQSSARate ≤ 0` with uniform gap
`≤ 1/10` (`km₁ = 100`) and `≤ 1/200` (`km₁ = 500`). -/
theorem fig1_largeKm1_parameters :
    let k₁ : ℝ := 1
    let k₂ : ℝ := 1
    let e₀ : ℝ := 10
    epsRS k₁ 100 k₂ e₀ = 10 / 101 ∧
      epsRS k₁ 500 k₂ e₀ = 10 / 501 ∧
      vanSlykeConst k₁ k₂ < e₀ ∧
      e₀ < 8 * ksConst k₁ 100 ∧
      e₀ < 8 * ksConst k₁ 500 ∧
      (∀ s ∈ Icc (0 : ℝ) 10,
        sQSSARate k₁ 100 k₂ e₀ s ≤ spQSSARate k₁ 100 k₂ e₀ s ∧
          spQSSARate k₁ 100 k₂ e₀ s ≤ 0 ∧
          |sQSSARate k₁ 100 k₂ e₀ s - spQSSARate k₁ 100 k₂ e₀ s| ≤ 1 / 10) ∧
      (∀ s ∈ Icc (0 : ℝ) 10,
        sQSSARate k₁ 500 k₂ e₀ s ≤ spQSSARate k₁ 500 k₂ e₀ s ∧
          spQSSARate k₁ 500 k₂ e₀ s ≤ 0 ∧
          |sQSSARate k₁ 500 k₂ e₀ s - spQSSARate k₁ 500 k₂ e₀ s| ≤ 1 / 200) := by
  intro k₁ k₂ e₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [epsRS_def, kmConst_def]; norm_num [k₁, k₂, e₀]
  · rw [epsRS_def, kmConst_def]; norm_num [k₁, k₂, e₀]
  · rw [vanSlykeConst_def]; norm_num [k₁, k₂, e₀]
  · rw [ksConst_def]; norm_num [k₁, e₀]
  · rw [ksConst_def]; norm_num [k₁, e₀]
  · intro s hs; obtain ⟨h1, h2, h3⟩ := fig1_rate_bound (km₁ := 100) (by norm_num) hs
    exact ⟨h1, h2, h3.trans (by norm_num)⟩
  · intro s hs; obtain ⟨h1, h2, h3⟩ := fig1_rate_bound (km₁ := 500) (by norm_num) hs
    exact ⟨h1, h2, h3.trans (by norm_num)⟩

end

end Papers.arxiv_2501_06406

end
