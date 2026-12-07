module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phanindra Tallapragada, "Flow primitives
   and infinitesimal generators of Perron-Frobenius and Koopman operators", arXiv:2511.07832
   (v2), https://arxiv.org/abs/2511.07832. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07832.FlowExamples
public import Papers.arxiv_2511_07832.Operators
public import Papers.arxiv_2511_07832.Perturbations

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Papers.arxiv_2511_07832.Commutators
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Symmetric Flow-Level Operator Splitting and Parameter-Perturbation Splitting

This module formalizes the flow-level symmetric operator-splitting error bounds of Section 3.2
(`\label{sec:approx}`, Eqs. `\eqref{eq:P_cubic}` and `\eqref{eq:K_cubic}`), the time-rescaled
parameter-perturbation symmetric splitting approximations of Section 3.3 (`\label{sec:params}`,
Eqs. `\eqref{eq:PF_param}` and `\eqref{eq:Koopman_param}`), and their benchmark instantiations
in Sections 4.1–4.2 of Phanindra Tallapragada, *"Flow primitives and infinitesimal generators of
Perron-Frobenius and Koopman operators"* (`arXiv:2511.07832v2`), under standard Lean axioms:

1. **Flow-level $O(t^3)$ Koopman symmetric splitting (Eq. `\eqref{eq:K_cubic}`)**:
   Iterated Lie-derivative time expansions of `koopmanDensity` along flows of globally Lipschitz
   $C^3$ vector fields, proving `koopmanGenerator_add_field_sq`,
   `koopmanDensity_symm_splitting_error_le`, and `isBigO_koopmanDensity_symm_splitting`.
2. **Flow-level $O(t^3)$ Perron--Frobenius symmetric splitting (Eq. `\eqref{eq:P_cubic}`)**:
   Joint space-time $C^3$ regularity of `pfDensity` (`contDiff_uncurry_pfDensity`), Schwarz
   mixed-partial commutation along the continuity PDE (`hasDerivAt_pfGenerator_family`), and
   iterated generator time expansions along flows of globally Lipschitz $C^4$ vector fields,
   proving `pfGenerator_add_field_sq`, `pfDensity_symm_splitting_error_le`, and
   `isBigO_pfDensity_symm_splitting`.
3. **Parameter-perturbation symmetric splitting (Eqs. `\eqref{eq:Koopman_param}`,
   `\eqref{eq:PF_param}`)**:
   Combination of Grönwall parameter-linearization estimates (`Perturbations`), operator time
   rescaling $\mathcal{P}_{\epsilon h}^t = \mathcal{P}_h^{\epsilon t}$ and
   $\mathcal{K}_{\epsilon h}^t = \mathcal{K}_h^{\epsilon t}$, and symmetric splitting to establish
   $O(|t|^3 + \epsilon^2 |t| e^{L |t|})$ error bounds (`koopmanDensity_param_symm_splitting_le`,
   `pfDensity_param_symm_splitting_le`, and `pfDensity_affine_param_symm_splitting_le`).
4. **Benchmark instantiations and positive non-vacuity witness**:
   Application of the $O(t^3)$ and parameter-splitting bounds to the regularized two-rotlet flow
   (`twoRotlet_koopmanDensity_symm_splitting_le`, `twoRotlet_pfDensity_symm_splitting_le`), the
   perturbed simple pendulum (`pendulum_koopmanDensity_param_symm_splitting_le`,
   `pendulum_pfDensity_param_symm_splitting_le`), the Duffing saddle/shear decomposition
   (`duffing_symm_pfDensity_eq`), and a non-vacuity witness (`splitting_nonvacuity_witness`) on
   non-commuting divergence-free rotlet flows.

## Main declarations

- **Koopman flow splitting**: `koopmanGenerator_add_field_sq`,
  `koopmanDensity_symm_splitting_error_le`, `isBigO_koopmanDensity_symm_splitting`
- **Perron--Frobenius flow splitting**: `contDiff_uncurry_pfDensity`,
  `hasDerivAt_pfGenerator_family`, `pfGenerator_add_field_sq`,
  `pfDensity_symm_splitting_error_le`, `isBigO_pfDensity_symm_splitting`
- **Parameter-perturbation splitting**: `koopmanDensity_param_symm_splitting_le`,
  `pfDensity_param_symm_splitting_le`, `pfDensity_affine_param_symm_splitting_le`
- **Benchmarks & non-vacuity**: `twoRotlet_koopmanDensity_symm_splitting_le`,
  `twoRotlet_pfDensity_symm_splitting_le`, `pendulum_koopmanDensity_param_symm_splitting_le`,
  `pendulum_pfDensity_param_symm_splitting_le`, `duffing_symm_pfDensity_eq`,
  `splitting_nonvacuity_witness`

## Source correspondence

Corresponds to `PFK_tallapragada_srep.tex` (`arXiv:2511.07832v2`):
- Section 3.2 (`\label{sec:approx}`, lines 398–407): $O(t^3)$ flow-level symmetric splitting
  formulas Eqs. `\eqref{eq:P_cubic}` (line 400) and `\eqref{eq:K_cubic}` (line 405).
- Section 3.3 (`\label{sec:params}`, lines 432–440): parameter-perturbation symmetric splitting
  Eqs. `\eqref{eq:PF_param}` (line 434) and `\eqref{eq:Koopman_param}` (line 438).
- Section 4.1 (`\label{sec:rotlet}`, lines 517–546) and Section 4.2 (`\label{sec:examples2}`,
  lines 562–640): splitting error bounds for the two-rotlet, perturbed pendulum, and Duffing
  systems.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped ContDiff NNReal Nat

noncomputable section

namespace Papers.arxiv_2511_07832

/-! ### 1. One-Dimensional Taylor Remainder Helpers -/

section TaylorHelpers

private lemma mem_Icc_of_mem_uIoo_zero {T t s : ℝ} (hT : 0 ≤ T) (ht : |t| ≤ T)
    (hs : s ∈ uIoo (0 : ℝ) t) : s ∈ Icc (-T) T :=
  (uIcc_subset_Icc ⟨by linarith, hT⟩ (abs_le.mp ht)) (uIoo_subset_uIcc_self hs)

private lemma abs_sub_linear_taylor_le {ψ : ℝ → ℝ} {M T : ℝ} (hT : 0 ≤ T)
    (hψ : ContDiff ℝ 1 ψ) (hM : ∀ s ∈ Icc (-T) T, |deriv ψ s| ≤ M) {t : ℝ} (ht : |t| ≤ T) :
    |ψ t - ψ 0| ≤ M * |t| := by
  have h := TauCeti.abs_sub_taylorWithinEval_le (f := ψ) (n := 0) (M := M) (x₀ := 0) (x := t)
    (fun s _ ↦ (hψ.of_le le_rfl).contDiffAt) (fun s hs ↦ ?_)
  · simp only [taylor_within_zero_eval, zero_add, sub_zero, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one] at h
    exact h
  · rw [iteratedDeriv_one]
    exact hM s (mem_Icc_of_mem_uIoo_zero hT ht hs)

private lemma abs_sub_quad_taylor_le {ψ : ℝ → ℝ} {M T : ℝ} (hT : 0 ≤ T)
    (hψ : ContDiff ℝ 2 ψ) (hM : ∀ s ∈ Icc (-T) T, |deriv (deriv ψ) s| ≤ M)
    {t : ℝ} (ht : |t| ≤ T) :
    |ψ t - (ψ 0 + t * deriv ψ 0)| ≤ (M / 2) * |t| ^ 2 := by
  have h := TauCeti.abs_sub_taylorWithinEval_le (f := ψ) (n := 1) (M := M) (x₀ := 0) (x := t)
    (fun s _ ↦ (hψ.of_le le_rfl).contDiffAt) (fun s hs ↦ ?_)
  · have hpoly : taylorWithinEval ψ 1 univ 0 t = ψ 0 + t * deriv ψ 0 := by
      simp [taylorWithinEval_succ, taylor_within_zero_eval, mul_comm]
    rw [hpoly] at h
    simp only [Nat.reduceAdd, sub_zero, Nat.factorial_two, Nat.cast_ofNat] at h
    linarith [show M * |t| ^ 2 / 2 = (M / 2) * |t| ^ 2 by ring]
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hM s (mem_Icc_of_mem_uIoo_zero hT ht hs)

private lemma abs_sub_cubic_taylor_le {ψ : ℝ → ℝ} {M T : ℝ} (hT : 0 ≤ T)
    (hψ : ContDiff ℝ 3 ψ) (hM : ∀ s ∈ Icc (-T) T, |deriv (deriv (deriv ψ)) s| ≤ M)
    {t : ℝ} (ht : |t| ≤ T) :
    |ψ t - (ψ 0 + t * deriv ψ 0 + (t ^ 2 / 2) * deriv (deriv ψ) 0)| ≤ (M / 6) * |t| ^ 3 := by
  have h := TauCeti.abs_sub_taylorWithinEval_le (f := ψ) (n := 2) (M := M) (x₀ := 0) (x := t)
    (fun s _ ↦ (hψ.of_le le_rfl).contDiffAt) (fun s hs ↦ ?_)
  · rw [TauCeti.taylorWithinEval_univ_two ψ 0 t] at h
    have hpoly : ψ 0 + deriv ψ 0 * (t - 0) + 1 / 2 * deriv (deriv ψ) 0 * (t - 0) ^ 2 =
        ψ 0 + t * deriv ψ 0 + (t ^ 2 / 2) * deriv (deriv ψ) 0 := by ring
    rw [hpoly] at h
    simp only [Nat.reduceAdd, sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_ofNat] at h
    linarith [show M * |t| ^ 3 / ((2 + 1) * 2) = (M / 6) * |t| ^ 3 by ring]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact hM s (mem_Icc_of_mem_uIoo_zero hT ht hs)

private lemma abs_add_four_le (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le (a + b + c) d
  have h2 := abs_add_le (a + b) c
  have h3 := abs_add_le a b
  linarith

private lemma abs_sub_half_add_le (a b c : ℝ) :
    |a - (1 / 2 : ℝ) * (b + c)| ≤ |a| + (1 / 2 : ℝ) * (|b| + |c|) := by
  have h1 := abs_sub a ((1 / 2 : ℝ) * (b + c))
  have h2 : |(1 / 2 : ℝ) * (b + c)| = (1 / 2 : ℝ) * |b + c| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h3 := abs_add_le b c
  linarith

private lemma flowOfLipschitz_congr_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K₁ K₂ : ℝ≥0} {f g : E → E} (hfg : f = g)
    (hf : LipschitzWith K₁ f) (hg : LipschitzWith K₂ g) :
    TauCeti.flowOfLipschitz f hf = TauCeti.flowOfLipschitz g hg := by
  subst hfg
  exact TauCeti.flowOfLipschitz_congr hf hg

end TaylorHelpers

/-! ### 2. Flow-Level $O(t^3)$ Koopman Operator Splitting -/

section KoopmanFlowSplitting

variable {n : ℕ}

private lemma contDiff_flowOfLipschitz_orbit {K : NNReal} {m : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LipschitzWith K v) (hv_s : ContDiff ℝ (m + 1 : ℕ) v)
    (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ (m + 1 : ℕ) (fun s : ℝ ↦ TauCeti.flowOfLipschitz v hv_lip s x) :=
  (TauCeti.contDiff_flowOfLipschitz m v hv_lip (by simpa using hv_s)).comp
    (contDiff_id.prodMk contDiff_const)

private lemma deriv_koopmanDensity_eq {K : NNReal}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LipschitzWith K v) {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : ContDiff ℝ 1 θ) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s : ℝ ↦ koopmanDensity (TauCeti.flowOfLipschitz v hv_lip) s θ x) =
      fun s : ℝ ↦ koopmanDensity (TauCeti.flowOfLipschitz v hv_lip) s
        (koopmanGenerator v θ) x := by
  funext s
  exact (hasDerivAt_koopmanOp_eval hv_lip s (hθ.differentiable one_ne_zero _)).deriv

private lemma deriv_two_koopmanDensity_eq {K : NNReal}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LipschitzWith K v) (hv_s : ContDiff ℝ 2 v)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ 2 θ)
    (x : EuclideanSpace ℝ (Fin n)) :
    deriv (deriv (fun s : ℝ ↦ koopmanDensity (TauCeti.flowOfLipschitz v hv_lip) s θ x)) =
      fun s : ℝ ↦ koopmanDensity (TauCeti.flowOfLipschitz v hv_lip) s
        (koopmanGenerator v (koopmanGenerator v θ)) x := by
  rw [deriv_koopmanDensity_eq hv_lip (hθ.of_le one_le_two) x]
  exact deriv_koopmanDensity_eq hv_lip
    (contDiff_koopmanGenerator (m := 1) (hv_s.of_le one_le_two) hθ) x

private lemma deriv_three_koopmanDensity_eq {K : NNReal}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LipschitzWith K v) (hv_s : ContDiff ℝ 3 v)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ 3 θ)
    (x : EuclideanSpace ℝ (Fin n)) :
    deriv (deriv (deriv
        (fun s : ℝ ↦ koopmanDensity (TauCeti.flowOfLipschitz v hv_lip) s θ x))) =
      fun s : ℝ ↦ koopmanDensity (TauCeti.flowOfLipschitz v hv_lip) s
        (koopmanGenerator v (koopmanGenerator v (koopmanGenerator v θ))) x := by
  rw [deriv_two_koopmanDensity_eq hv_lip (hv_s.of_le (by norm_num)) (hθ.of_le (by norm_num)) x]
  have h1 : ContDiff ℝ 2 (koopmanGenerator v θ) :=
    contDiff_koopmanGenerator (m := 2) (hv_s.of_le (by norm_num)) hθ
  have h2 : ContDiff ℝ 1 (koopmanGenerator v (koopmanGenerator v θ)) :=
    contDiff_koopmanGenerator (m := 1) (hv_s.of_le (by norm_num)) h1
  exact deriv_koopmanDensity_eq hv_lip h2 x

private lemma exists_bound_koopmanDensity_taylor_zero {K : NNReal}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LipschitzWith K v) (hv_s : ContDiff ℝ 1 v)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ 1 θ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M ≥ 0, ∀ y ∈ S, ∀ t : ℝ, |t| ≤ T →
      |koopmanDensity (TauCeti.flowOfLipschitz v hv_lip) t θ y - θ y| ≤ M * |t| := by
  let Φ := TauCeti.flowOfLipschitz v hv_lip
  have hC1 : Continuous (koopmanGenerator v θ) :=
    (contDiff_koopmanGenerator (m := 0) (hv_s.of_le (by norm_num)) hθ).continuous
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      koopmanGenerator v θ (Φ p.1 p.2)) :=
    hC1.comp (Φ.continuous continuous_fst continuous_snd)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun y hy t ht ↦ ?_⟩
  have hψ : ContDiff ℝ 1 (fun s : ℝ ↦ koopmanDensity Φ s θ y) :=
    hθ.comp (contDiff_flowOfLipschitz_orbit hv_lip hv_s y)
  have h0 : koopmanDensity Φ 0 θ y = θ y := by simp [koopmanDensity_apply, Φ]
  rw [← h0]
  refine abs_sub_linear_taylor_le hT hψ (fun s hs ↦ ?_) ht
  rw [deriv_koopmanDensity_eq hv_lip hθ y]
  exact (hB (s, y) ⟨hs, hy⟩).trans (le_max_left B 0)

private lemma exists_bound_koopmanDensity_taylor_one {K : NNReal}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LipschitzWith K v) (hv_s : ContDiff ℝ 2 v)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ 2 θ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M ≥ 0, ∀ y ∈ S, ∀ t : ℝ, |t| ≤ T →
      |koopmanDensity (TauCeti.flowOfLipschitz v hv_lip) t θ y -
        (θ y + t * koopmanGenerator v θ y)| ≤ M * |t| ^ 2 := by
  let Φ := TauCeti.flowOfLipschitz v hv_lip
  have hC2 : Continuous (koopmanGenerator v (koopmanGenerator v θ)) :=
    (contDiff_koopmanGenerator (m := 0) (hv_s.of_le (by norm_num))
      (contDiff_koopmanGenerator (m := 1) (hv_s.of_le one_le_two) hθ)).continuous
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      koopmanGenerator v (koopmanGenerator v θ) (Φ p.1 p.2)) :=
    hC2.comp (Φ.continuous continuous_fst continuous_snd)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0 / 2, by positivity, fun y hy t ht ↦ ?_⟩
  have hψ : ContDiff ℝ 2 (fun s : ℝ ↦ koopmanDensity Φ s θ y) :=
    hθ.comp (contDiff_flowOfLipschitz_orbit hv_lip hv_s y)
  have h0 : koopmanDensity Φ 0 θ y = θ y := by simp [koopmanDensity_apply, Φ]
  have hd0 : deriv (fun s : ℝ ↦ koopmanDensity Φ s θ y) 0 = koopmanGenerator v θ y := by
    rw [deriv_koopmanDensity_eq hv_lip (hθ.of_le one_le_two) y]
    simp [koopmanDensity_apply]
  rw [← h0, ← hd0]
  refine abs_sub_quad_taylor_le hT hψ (fun s hs ↦ ?_) ht
  rw [deriv_two_koopmanDensity_eq hv_lip hv_s hθ y]
  exact (hB (s, y) ⟨hs, hy⟩).trans (le_max_left B 0)

private lemma exists_bound_koopmanDensity_taylor_two {K : NNReal}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LipschitzWith K v) (hv_s : ContDiff ℝ 3 v)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ 3 θ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M ≥ 0, ∀ y ∈ S, ∀ t : ℝ, |t| ≤ T →
      |koopmanDensity (TauCeti.flowOfLipschitz v hv_lip) t θ y -
        (θ y + t * koopmanGenerator v θ y +
          (t ^ 2 / 2) * koopmanGenerator v (koopmanGenerator v θ) y)| ≤ M * |t| ^ 3 := by
  let Φ := TauCeti.flowOfLipschitz v hv_lip
  have hC1 : ContDiff ℝ 2 (koopmanGenerator v θ) :=
    contDiff_koopmanGenerator (m := 2) (hv_s.of_le (by norm_num)) hθ
  have hC2 : ContDiff ℝ 1 (koopmanGenerator v (koopmanGenerator v θ)) :=
    contDiff_koopmanGenerator (m := 1) (hv_s.of_le (by norm_num)) hC1
  have hC3 : Continuous (koopmanGenerator v (koopmanGenerator v (koopmanGenerator v θ))) :=
    (contDiff_koopmanGenerator (m := 0) (hv_s.of_le (by norm_num)) hC2).continuous
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      koopmanGenerator v (koopmanGenerator v (koopmanGenerator v θ)) (Φ p.1 p.2)) :=
    hC3.comp (Φ.continuous continuous_fst continuous_snd)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0 / 6, by positivity, fun y hy t ht ↦ ?_⟩
  have hψ : ContDiff ℝ 3 (fun s : ℝ ↦ koopmanDensity Φ s θ y) :=
    hθ.comp (contDiff_flowOfLipschitz_orbit hv_lip hv_s y)
  have h0 : koopmanDensity Φ 0 θ y = θ y := by simp [koopmanDensity_apply, Φ]
  have hd0 : deriv (fun s : ℝ ↦ koopmanDensity Φ s θ y) 0 = koopmanGenerator v θ y := by
    rw [deriv_koopmanDensity_eq hv_lip (hθ.of_le (by norm_num)) y]
    simp [koopmanDensity_apply]
  have hd20 : deriv (deriv (fun s : ℝ ↦ koopmanDensity Φ s θ y)) 0 =
      koopmanGenerator v (koopmanGenerator v θ) y := by
    rw [deriv_two_koopmanDensity_eq hv_lip (hv_s.of_le (by norm_num)) (hθ.of_le (by norm_num)) y]
    simp [koopmanDensity_apply]
  rw [← h0, ← hd0, ← hd20]
  refine abs_sub_cubic_taylor_le hT hψ (fun s hs ↦ ?_) ht
  rw [deriv_three_koopmanDensity_eq hv_lip hv_s hθ y]
  exact (hB (s, y) ⟨hs, hy⟩).trans (le_max_left B 0)

private lemma koopmanDensity_comp_taylor_two_le {Kg Kh : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith Kg g) (hh_lip : LipschitzWith Kh h)
    (hg_s : ContDiff ℝ 3 g) (hh_s : ContDiff ℝ 3 h)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ 3 θ)
    (x : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M ≥ 0, ∀ t : ℝ, |t| ≤ T →
      |koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) t
          (koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t θ) x -
        (θ x + t * (koopmanGenerator g θ x + koopmanGenerator h θ x) +
          (t ^ 2 / 2) * (koopmanGenerator g (koopmanGenerator g θ) x +
            2 * koopmanGenerator g (koopmanGenerator h θ) x +
            koopmanGenerator h (koopmanGenerator h θ) x))| ≤ M * |t| ^ 3 := by
  let Φg := TauCeti.flowOfLipschitz g hg_lip
  let Φh := TauCeti.flowOfLipschitz h hh_lip
  let S : Set (EuclideanSpace ℝ (Fin n)) := (fun s : ℝ ↦ Φg s x) '' Icc (-T) T
  have hS : IsCompact S :=
    isCompact_Icc.image (Φg.continuous continuous_id continuous_const)
  have hh_θ : ContDiff ℝ 2 (koopmanGenerator h θ) :=
    contDiff_koopmanGenerator (m := 2) (hh_s.of_le (by norm_num)) hθ
  have hh2_θ : ContDiff ℝ 1 (koopmanGenerator h (koopmanGenerator h θ)) :=
    contDiff_koopmanGenerator (m := 1) (hh_s.of_le (by norm_num)) hh_θ
  obtain ⟨Mh, hMh, h_step1⟩ := exists_bound_koopmanDensity_taylor_two hh_lip hh_s hθ hS hT
  obtain ⟨Mg0, hMg0, h_step2_0⟩ :=
    exists_bound_koopmanDensity_taylor_two hg_lip hg_s hθ isCompact_singleton hT
  obtain ⟨Mg1, hMg1, h_step2_1⟩ :=
    exists_bound_koopmanDensity_taylor_one hg_lip (hg_s.of_le (by norm_num)) hh_θ
      isCompact_singleton hT
  obtain ⟨Mg2, hMg2, h_step2_2⟩ :=
    exists_bound_koopmanDensity_taylor_zero hg_lip (hg_s.of_le (by norm_num)) hh2_θ
      isCompact_singleton hT
  refine ⟨Mh + Mg0 + Mg1 + Mg2 / 2, by positivity, fun t ht ↦ ?_⟩
  have hyS : Φg t x ∈ S := ⟨t, abs_le.mp ht, rfl⟩
  have h1 := h_step1 (Φg t x) hyS t ht
  have h2_0 := h_step2_0 x (mem_singleton x) t ht
  have h2_1 := h_step2_1 x (mem_singleton x) t ht
  have h2_2 := h_step2_2 x (mem_singleton x) t ht
  have hdecomp :
      koopmanDensity Φg t (koopmanDensity Φh t θ) x -
        (θ x + t * (koopmanGenerator g θ x + koopmanGenerator h θ x) +
          (t ^ 2 / 2) * (koopmanGenerator g (koopmanGenerator g θ) x +
            2 * koopmanGenerator g (koopmanGenerator h θ) x +
            koopmanGenerator h (koopmanGenerator h θ) x)) =
      (koopmanDensity Φh t θ (Φg t x) -
        (θ (Φg t x) + t * koopmanGenerator h θ (Φg t x) +
          (t ^ 2 / 2) * koopmanGenerator h (koopmanGenerator h θ) (Φg t x))) +
      (koopmanDensity Φg t θ x -
        (θ x + t * koopmanGenerator g θ x +
          (t ^ 2 / 2) * koopmanGenerator g (koopmanGenerator g θ) x)) +
      t * (koopmanDensity Φg t (koopmanGenerator h θ) x -
        (koopmanGenerator h θ x + t * koopmanGenerator g (koopmanGenerator h θ) x)) +
      (t ^ 2 / 2) * (koopmanDensity Φg t (koopmanGenerator h (koopmanGenerator h θ)) x -
        koopmanGenerator h (koopmanGenerator h θ) x) := by
    simp only [koopmanDensity_apply]
    ring
  rw [hdecomp]
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hb1 : |t * (koopmanDensity Φg t (koopmanGenerator h θ) x -
      (koopmanGenerator h θ x + t * koopmanGenerator g (koopmanGenerator h θ) x))| ≤
      Mg1 * |t| ^ 3 := by
    rw [abs_mul]
    calc |t| * |koopmanDensity Φg t (koopmanGenerator h θ) x - _|
        ≤ |t| * (Mg1 * |t| ^ 2) := mul_le_mul_of_nonneg_left h2_1 ht0
      _ = Mg1 * |t| ^ 3 := by ring
  have hb2 : |(t ^ 2 / 2) * (koopmanDensity Φg t (koopmanGenerator h (koopmanGenerator h θ)) x -
      koopmanGenerator h (koopmanGenerator h θ) x)| ≤ (Mg2 / 2) * |t| ^ 3 := by
    rw [abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (|t| ^ 2 / 2) * |koopmanDensity Φg t (koopmanGenerator h (koopmanGenerator h θ)) x - _|
        ≤ (|t| ^ 2 / 2) * (Mg2 * |t|) := mul_le_mul_of_nonneg_left h2_2 (by positivity)
      _ = (Mg2 / 2) * |t| ^ 3 := by ring
  refine (abs_add_four_le _ _ _ _).trans ?_
  linarith [show Mh * |t| ^ 3 + Mg0 * |t| ^ 3 + Mg1 * |t| ^ 3 + (Mg2 / 2) * |t| ^ 3 =
    (Mh + Mg0 + Mg1 + Mg2 / 2) * |t| ^ 3 by ring]

/-- Bilinear expansion of the second iterate $\mathcal{C}_{g + h}^2 \theta$ of the Koopman
generator for a sum of vector fields. -/
theorem koopmanGenerator_add_field_sq
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ 2 θ)
    (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGenerator (g + h) (koopmanGenerator (g + h) θ) x =
      koopmanGenerator g (koopmanGenerator g θ) x +
        koopmanGenerator g (koopmanGenerator h θ) x +
        koopmanGenerator h (koopmanGenerator g θ) x +
        koopmanGenerator h (koopmanGenerator h θ) x := by
  have hgθ_diff : DifferentiableAt ℝ (koopmanGenerator g θ) x :=
    (contDiff_koopmanGenerator (m := 1) hg hθ).differentiable one_ne_zero x
  have hhθ_diff : DifferentiableAt ℝ (koopmanGenerator h θ) x :=
    (contDiff_koopmanGenerator (m := 1) hh hθ).differentiable one_ne_zero x
  have hfun : koopmanGenerator (g + h) θ =
      fun y ↦ koopmanGenerator g θ y + koopmanGenerator h θ y :=
    funext fun y ↦ koopmanGenerator_sum_field g h θ y
  rw [hfun, koopmanGenerator_sum_field, koopmanGenerator_add g hgθ_diff hhθ_diff,
    koopmanGenerator_add h hgθ_diff hhθ_diff]
  ring

/-- **Symmetric $O(t^3)$ Koopman operator splitting error bound** (Eq. `\eqref{eq:K_cubic}`):
for globally Lipschitz $C^3$ vector fields $g, h$ and a $C^3$ observable $\theta$, on any bounded
time interval $|t| \le T$, the symmetric splitting
$\frac{1}{2}(\mathcal{K}_g^t \mathcal{K}_h^t \theta(x) + \mathcal{K}_h^t \mathcal{K}_g^t \theta(x))$
approximates $\mathcal{K}_{g + h}^t \theta(x)$ with error at most $C |t|^3$. -/
theorem koopmanDensity_symm_splitting_error_le {Kg Kh : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith Kg g) (hh_lip : LipschitzWith Kh h)
    (hg_s : ContDiff ℝ 3 g) (hh_s : ContDiff ℝ 3 h)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ 3 θ)
    (x : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ T →
      |koopmanDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t θ x -
        (1 / 2 : ℝ) *
          (koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) t
            (koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t θ) x +
          koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t
            (koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) t θ) x)| ≤ C * |t| ^ 3 := by
  obtain ⟨Msum, hMsum, h_sum⟩ :=
    exists_bound_koopmanDensity_taylor_two (hg_lip.add hh_lip) (hg_s.add hh_s) hθ
      isCompact_singleton hT
  obtain ⟨Mgh, hMgh, h_gh⟩ := koopmanDensity_comp_taylor_two_le hg_lip hh_lip hg_s hh_s hθ x hT
  obtain ⟨Mhg, hMhg, h_hg⟩ := koopmanDensity_comp_taylor_two_le hh_lip hg_lip hh_s hg_s hθ x hT
  refine ⟨Msum + (1 / 2 : ℝ) * (Mgh + Mhg), by positivity, fun t ht ↦ ?_⟩
  have hsum_t :
      |koopmanDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t θ x -
        (θ x + t * koopmanGenerator (g + h) θ x +
          (t ^ 2 / 2) * koopmanGenerator (g + h) (koopmanGenerator (g + h) θ) x)| ≤
        Msum * |t| ^ 3 := h_sum x (mem_singleton x) t ht
  have hgh_t := h_gh t ht
  have hhg_t := h_hg t ht
  have hgen1 : koopmanGenerator (g + h) θ x =
      koopmanGenerator g θ x + koopmanGenerator h θ x :=
    koopmanGenerator_sum_field g h θ x
  have hgen2 : koopmanGenerator (g + h) (koopmanGenerator (g + h) θ) x =
      koopmanGenerator g (koopmanGenerator g θ) x +
        koopmanGenerator g (koopmanGenerator h θ) x +
        koopmanGenerator h (koopmanGenerator g θ) x +
        koopmanGenerator h (koopmanGenerator h θ) x :=
    koopmanGenerator_add_field_sq (hg_s.of_le (by norm_num)) (hh_s.of_le (by norm_num))
      (hθ.of_le (by norm_num)) x
  have hdecomp :
      koopmanDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t θ x -
        (1 / 2 : ℝ) *
          (koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) t
            (koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t θ) x +
          koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t
            (koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) t θ) x) =
      (koopmanDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t θ x -
        (θ x + t * koopmanGenerator (g + h) θ x +
          (t ^ 2 / 2) * koopmanGenerator (g + h) (koopmanGenerator (g + h) θ) x)) -
      (1 / 2 : ℝ) * ((koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) t
          (koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t θ) x -
        (θ x + t * (koopmanGenerator g θ x + koopmanGenerator h θ x) +
          (t ^ 2 / 2) * (koopmanGenerator g (koopmanGenerator g θ) x +
            2 * koopmanGenerator g (koopmanGenerator h θ) x +
            koopmanGenerator h (koopmanGenerator h θ) x))) +
        (koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t
          (koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) t θ) x -
        (θ x + t * (koopmanGenerator h θ x + koopmanGenerator g θ x) +
          (t ^ 2 / 2) * (koopmanGenerator h (koopmanGenerator h θ) x +
            2 * koopmanGenerator h (koopmanGenerator g θ) x +
            koopmanGenerator g (koopmanGenerator g θ) x)))) := by
    rw [hgen1, hgen2]
    ring
  rw [hdecomp]
  refine (abs_sub_half_add_le _ _ _).trans ?_
  linarith [show Msum * |t| ^ 3 + (1 / 2 : ℝ) * (Mgh * |t| ^ 3 + Mhg * |t| ^ 3) =
    (Msum + (1 / 2 : ℝ) * (Mgh + Mhg)) * |t| ^ 3 by ring]

/-- Asymptotic $O(t^3)$ form of the symmetric Koopman operator splitting error (Eq.
`\eqref{eq:K_cubic}`). -/
theorem isBigO_koopmanDensity_symm_splitting {Kg Kh : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith Kg g) (hh_lip : LipschitzWith Kh h)
    (hg_s : ContDiff ℝ 3 g) (hh_s : ContDiff ℝ 3 h)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ 3 θ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (fun t : ℝ ↦
      koopmanDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t θ x -
        (1 / 2 : ℝ) *
          (koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) t
            (koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t θ) x +
          koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t
            (koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) t θ) x)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 := by
  obtain ⟨C, _, hC⟩ := koopmanDensity_symm_splitting_error_le hg_lip hh_lip hg_s hh_s hθ x
    zero_le_one
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [norm_pow, Real.norm_eq_abs]
  exact hC t ht.le

end KoopmanFlowSplitting

/-! ### 3. Flow-Level $O(t^3)$ Perron--Frobenius Operator Splitting -/

section PerronFrobeniusFlowSplitting

variable {n : ℕ}

private lemma pfDensity_zero_fn (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n)))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    pfDensity Φ 0 ρ = ρ :=
  funext fun y ↦ pfDensity_zero Φ ρ y

/-- Joint space-time `ContDiff` regularity of the Perron--Frobenius density evolution
$(s, x) \mapsto \mathcal{P}_v^s \rho(x)$ when `v` is globally Lipschitz `ContDiff ℝ (m + 2)` and
`ρ` is `ContDiff ℝ (m + 1)`. -/
theorem contDiff_uncurry_pfDensity {K : NNReal} {m : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LipschitzWith K v) (hv_s : ContDiff ℝ (m + 2 : ℕ) v)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ (m + 1 : ℕ) ρ) :
    ContDiff ℝ (m + 1 : ℕ)
      (Function.uncurry (fun s (x : EuclideanSpace ℝ (Fin n)) ↦
        pfDensity (TauCeti.flowOfLipschitz v hv_lip) s ρ x)) := by
  let Φ := TauCeti.flowOfLipschitz v hv_lip
  have hv_s' : ContDiff ℝ ((m + 1) + 1 : ℕ) v := by simpa [Nat.add_assoc] using hv_s
  have hΦ : ContDiff ℝ ((m + 1) + 1 : ℕ) (Function.uncurry Φ) :=
    TauCeti.contDiff_flowOfLipschitz (m + 1) v hv_lip hv_s'
  let negMap : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (-p.1, p.2)
  have hnegMap : ContDiff ℝ ⊤ negMap := contDiff_fst.neg.prodMk contDiff_snd
  have hΦ_neg : ContDiff ℝ ((m + 1) + 1 : ℕ)
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Φ (-p.1) p.2) :=
    hΦ.comp (hnegMap.of_le le_top)
  have hρ_comp : ContDiff ℝ (m + 1 : ℕ)
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ρ (Φ (-p.1) p.2)) :=
    hρ.comp (hΦ_neg.of_le (by exact_mod_cast Nat.le_succ (m + 1)))
  have hfd_comp : ContDiff ℝ (m + 1 : ℕ)
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (Φ (-p.1)) p.2) := by
    have hfd_raw : ContDiff ℝ (m + 1 : ℕ)
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (Φ p.1) p.2) :=
      ContDiff.fderiv (f := fun (p : ℝ × EuclideanSpace ℝ (Fin n)) y ↦ Φ p.1 y) (g := Prod.snd)
        (hΦ.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by exact_mod_cast le_rfl)
    exact hfd_raw.comp (hnegMap.of_le le_top)
  have hdet_comp : ContDiff ℝ (m + 1 : ℕ)
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        LinearMap.det (fderiv ℝ (Φ (-p.1)) p.2).toLinearMap) :=
    (ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).comp hfd_comp
  have hv1 : ContDiff ℝ 1 v := hv_s.of_le (by exact_mod_cast Nat.le_add_left 1 (m + 1))
  have heq : Function.uncurry (fun s (x : EuclideanSpace ℝ (Fin n)) ↦ pfDensity Φ s ρ x) =
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ρ (Φ (-p.1) p.2) * LinearMap.det (fderiv ℝ (Φ (-p.1)) p.2).toLinearMap := by
    funext p
    rw [Function.uncurry_apply_pair, pfDensity_def,
      abs_of_pos (det_fderiv_flowOfLipschitz_pos hv_lip hv1 p.2 (-p.1))]
  rw [heq]
  exact hρ_comp.mul hdet_comp

private lemma coordDeriv_uncurry {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {s : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (s, x)) (i : Fin n) :
    coordDeriv i (F s) x =
      fderiv ℝ (Function.uncurry F) (s, x) (0, EuclideanSpace.single i 1) := by
  have hslice : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (s, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  have hcomp : HasFDerivAt (F s)
      ((fderiv ℝ (Function.uncurry F) (s, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) x :=
    hF.hasFDerivAt.comp x hslice
  rw [coordDeriv_def, hcomp.fderiv]
  rfl

private lemma contDiff_uncurry_pfGenerator {m : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : ContDiff ℝ (m + 1 : ℕ) v) {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiff ℝ (m + 1 : ℕ) (Function.uncurry F)) :
    ContDiff ℝ m (Function.uncurry (fun s x ↦ pfGenerator v (F s) x)) := by
  have hm : (m : WithTop ℕ∞) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
  have hdiv : ContDiff ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ vecDiv v p.2) :=
    (contDiff_vecDiv hv).comp contDiff_snd
  have hF_m : ContDiff ℝ m (Function.uncurry F) := hF.of_le hm
  have hD : ContDiff ℝ m (fderiv ℝ (Function.uncurry F)) :=
    hF.fderiv_right (by exact_mod_cast le_rfl)
  have heq : Function.uncurry (fun s x ↦ pfGenerator v (F s) x) =
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        -(vecDiv v p.2 * Function.uncurry F p +
          ∑ i : Fin n, v p.2 i *
            fderiv ℝ (Function.uncurry F) p (0, EuclideanSpace.single i 1)) := by
    funext p
    rw [Function.uncurry_apply_pair, pfGenerator_def]
    simp_rw [coordDeriv_uncurry (hF.differentiable (by positivity) p)]
    rfl
  rw [heq]
  refine ((hdiv.mul hF_m).add (ContDiff.sum fun i _ ↦ ?_)).neg
  have hvi : ContDiff ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ v p.2 i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp (hv.of_le hm)).comp contDiff_snd
  exact hvi.mul (hD.clm_apply contDiff_const)

/-- Mixed-partial commutation along the Perron--Frobenius generator: if `F(r, x)` is jointly
`ContDiff ℝ 2` and satisfies $\partial_r F(r, x) = G(r, x)$, then
$\partial_r (\mathcal{A}_v F(r, \cdot))(x) = \mathcal{A}_v (G(s, \cdot))(x)$ at $r = s$. -/
theorem hasDerivAt_pfGenerator_family
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hFG : ∀ s x, HasDerivAt (fun r ↦ F r x) (G s x) s)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun r ↦ pfGenerator v (F r) x) (pfGenerator v (G s) x) s := by
  let Φ := Function.uncurry F
  let D := fderiv ℝ Φ
  have hD_cd : ContDiff ℝ 1 D := hF.fderiv_right (by norm_num)
  have hD_diff : DifferentiableAt ℝ D (s, x) := hD_cd.differentiable one_ne_zero (s, x)
  have hsymm := hF.contDiffAt (x := (s, x)).isSymmSndFDerivAt (by simp)
  let e₁ : ℝ × EuclideanSpace ℝ (Fin n) := (1, 0)
  have hG_eq : ∀ y : EuclideanSpace ℝ (Fin n), G s y = D (s, y) e₁ := fun y ↦ by
    have hcurve : HasDerivAt (fun r : ℝ ↦ (r, y)) e₁ s := by
      simpa [e₁] using (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have h1 := ((hF.differentiable (by norm_num) (s, y)).hasFDerivAt.comp_hasDerivAt s hcurve)
    exact (hFG s y).unique h1
  have hcoord_deriv : ∀ i : Fin n,
      HasDerivAt (fun r ↦ coordDeriv i (F r) x) (coordDeriv i (G s) x) s := fun i ↦ by
    let e₂ : ℝ × EuclideanSpace ℝ (Fin n) := (0, EuclideanSpace.single i 1)
    have hcd_eq : ∀ r : ℝ, coordDeriv i (F r) x = D (r, x) e₂ := fun r ↦
      coordDeriv_uncurry (hF.differentiable (by norm_num) (r, x)) i
    have hcurve : HasDerivAt (fun r : ℝ ↦ (r, x)) e₁ s := by
      simpa [e₁] using (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    have hDr : HasDerivAt (fun r ↦ D (r, x) e₂) (fderiv ℝ D (s, x) e₁ e₂) s := by
      have h1 := hD_diff.hasFDerivAt.comp_hasDerivAt s hcurve
      simpa using h1.clm_apply (hasDerivAt_const s e₂)
    have hGy : HasFDerivAt (G s)
        ((ContinuousLinearMap.apply ℝ ℝ e₁).comp
          ((fderiv ℝ D (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))))
        x := by
      have hfun : G s = fun y ↦ D (s, y) e₁ := funext hG_eq
      rw [hfun]
      have hslice : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (s, y))
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) x :=
        (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
      have h1 := hD_diff.hasFDerivAt.comp x hslice
      exact (ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp x h1
    have hcd_G : coordDeriv i (G s) x = fderiv ℝ D (s, x) e₂ e₁ := by
      rw [coordDeriv_def, hGy.fderiv]
      rfl
    have heq_fn : (fun r ↦ coordDeriv i (F r) x) = fun r ↦ D (r, x) e₂ := funext hcd_eq
    rw [heq_fn, hcd_G, ← hsymm.eq e₁ e₂]
    exact hDr
  have hsum : HasDerivAt (fun r ↦ ∑ i : Fin n, v x i * coordDeriv i (F r) x)
      (∑ i : Fin n, v x i * coordDeriv i (G s) x) s := by
    convert HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hcoord_deriv i).const_mul (v x i) using 1
    ext r
    simp
  have hdiv : HasDerivAt (fun r ↦ vecDiv v x * F r x) (vecDiv v x * G s x) s :=
    (hFG s x).const_mul (vecDiv v x)
  have hpf_eq : (fun r ↦ pfGenerator v (F r) x) =
      fun r ↦ -(vecDiv v x * F r x + ∑ i : Fin n, v x i * coordDeriv i (F r) x) :=
    funext fun r ↦ pfGenerator_def v (F r) x
  rw [hpf_eq, pfGenerator_def]
  exact (hdiv.add hsum).neg

private lemma deriv_pfDensity_eq {K : NNReal}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LipschitzWith K v) (hv_s : ContDiff ℝ 2 v)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s : ℝ ↦ pfDensity (TauCeti.flowOfLipschitz v hv_lip) s ρ x) =
      fun s : ℝ ↦ pfGenerator v (pfDensity (TauCeti.flowOfLipschitz v hv_lip) s ρ) x := by
  funext s
  exact (hasDerivAt_pfDensity hv_lip hv_s hρ x s).deriv

private lemma deriv_two_pfDensity_eq {K : NNReal}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LipschitzWith K v) (hv_s : ContDiff ℝ 3 v)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    deriv (deriv (fun s : ℝ ↦ pfDensity (TauCeti.flowOfLipschitz v hv_lip) s ρ x)) =
      fun s : ℝ ↦ pfGenerator v
        (pfGenerator v (pfDensity (TauCeti.flowOfLipschitz v hv_lip) s ρ)) x := by
  let Φ := TauCeti.flowOfLipschitz v hv_lip
  have hv2 : ContDiff ℝ 2 v := hv_s.of_le (by norm_num)
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le one_le_two
  rw [deriv_pfDensity_eq hv_lip hv2 hρ1 x]
  funext s
  have hF : ContDiff ℝ 2 (Function.uncurry (fun r y ↦ pfDensity Φ r ρ y)) :=
    contDiff_uncurry_pfDensity (m := 1) hv_lip hv_s hρ
  exact (hasDerivAt_pfGenerator_family hF
    (fun r y ↦ hasDerivAt_pfDensity hv_lip hv2 hρ1 y r) s x).deriv

private lemma deriv_three_pfDensity_eq {K : NNReal}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LipschitzWith K v) (hv_s : ContDiff ℝ 4 v)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 3 ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    deriv (deriv (deriv
        (fun s : ℝ ↦ pfDensity (TauCeti.flowOfLipschitz v hv_lip) s ρ x))) =
      fun s : ℝ ↦ pfGenerator v (pfGenerator v
        (pfGenerator v (pfDensity (TauCeti.flowOfLipschitz v hv_lip) s ρ))) x := by
  let Φ := TauCeti.flowOfLipschitz v hv_lip
  have hv3 : ContDiff ℝ 3 v := hv_s.of_le (by norm_num)
  have hv2 : ContDiff ℝ 2 v := hv_s.of_le (by norm_num)
  have hρ2 : ContDiff ℝ 2 ρ := hρ.of_le (by norm_num)
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  rw [deriv_two_pfDensity_eq hv_lip hv3 hρ2 x]
  funext s
  have hU3 : ContDiff ℝ 3 (Function.uncurry (fun r y ↦ pfDensity Φ r ρ y)) :=
    contDiff_uncurry_pfDensity (m := 2) hv_lip hv_s hρ
  have hU2 : ContDiff ℝ 2 (Function.uncurry (fun r y ↦ pfDensity Φ r ρ y)) :=
    hU3.of_le (by norm_num)
  have hF1 : ContDiff ℝ 2 (Function.uncurry (fun r y ↦ pfGenerator v (pfDensity Φ r ρ) y)) :=
    contDiff_uncurry_pfGenerator (m := 2) hv3 hU3
  exact (hasDerivAt_pfGenerator_family hF1
    (fun r y ↦ hasDerivAt_pfGenerator_family hU2
      (fun u z ↦ hasDerivAt_pfDensity hv_lip hv2 hρ1 z u) r y) s x).deriv

private lemma exists_bound_pfDensity_taylor_zero {K : NNReal}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LipschitzWith K v) (hv_s : ContDiff ℝ 2 v)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 1 ρ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M ≥ 0, ∀ y ∈ S, ∀ t : ℝ, |t| ≤ T →
      |pfDensity (TauCeti.flowOfLipschitz v hv_lip) t ρ y - ρ y| ≤ M * |t| := by
  let Φ := TauCeti.flowOfLipschitz v hv_lip
  have hU1 : ContDiff ℝ 1 (Function.uncurry (fun s y ↦ pfDensity Φ s ρ y)) :=
    contDiff_uncurry_pfDensity (m := 0) hv_lip hv_s hρ
  have hG0 : Continuous (Function.uncurry (fun s y ↦ pfGenerator v (pfDensity Φ s ρ) y)) :=
    (contDiff_uncurry_pfGenerator (m := 0) (hv_s.of_le one_le_two) hU1).continuous
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hG0.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun y hy t ht ↦ ?_⟩
  have hψ : ContDiff ℝ 1 (fun s : ℝ ↦ pfDensity Φ s ρ y) :=
    hU1.comp (contDiff_id.prodMk contDiff_const)
  have h0 : pfDensity Φ 0 ρ y = ρ y := pfDensity_zero Φ ρ y
  rw [← h0]
  refine abs_sub_linear_taylor_le hT hψ (fun s hs ↦ ?_) ht
  rw [deriv_pfDensity_eq hv_lip hv_s hρ y]
  exact (hB (s, y) ⟨hs, hy⟩).trans (le_max_left B 0)

private lemma exists_bound_pfDensity_taylor_one {K : NNReal}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LipschitzWith K v) (hv_s : ContDiff ℝ 3 v)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 2 ρ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M ≥ 0, ∀ y ∈ S, ∀ t : ℝ, |t| ≤ T →
      |pfDensity (TauCeti.flowOfLipschitz v hv_lip) t ρ y -
        (ρ y + t * pfGenerator v ρ y)| ≤ M * |t| ^ 2 := by
  let Φ := TauCeti.flowOfLipschitz v hv_lip
  have hv2 : ContDiff ℝ 2 v := hv_s.of_le (by norm_num)
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le one_le_two
  have hU2 : ContDiff ℝ 2 (Function.uncurry (fun s y ↦ pfDensity Φ s ρ y)) :=
    contDiff_uncurry_pfDensity (m := 1) hv_lip hv_s hρ
  have hF1 : ContDiff ℝ 1 (Function.uncurry (fun s y ↦ pfGenerator v (pfDensity Φ s ρ) y)) :=
    contDiff_uncurry_pfGenerator (m := 1) hv2 hU2
  have hG0 : Continuous
      (Function.uncurry (fun s y ↦ pfGenerator v (pfGenerator v (pfDensity Φ s ρ)) y)) :=
    (contDiff_uncurry_pfGenerator (m := 0) (hv_s.of_le (by norm_num)) hF1).continuous
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hG0.continuousOn
  refine ⟨max B 0 / 2, by positivity, fun y hy t ht ↦ ?_⟩
  have hψ : ContDiff ℝ 2 (fun s : ℝ ↦ pfDensity Φ s ρ y) :=
    hU2.comp (contDiff_id.prodMk contDiff_const)
  have h0 : pfDensity Φ 0 ρ y = ρ y := pfDensity_zero Φ ρ y
  have hd0 : deriv (fun s : ℝ ↦ pfDensity Φ s ρ y) 0 = pfGenerator v ρ y := by
    rw [deriv_pfDensity_eq hv_lip hv2 hρ1 y]
    dsimp only
    rw [pfDensity_zero_fn]
  rw [← h0, ← hd0]
  refine abs_sub_quad_taylor_le hT hψ (fun s hs ↦ ?_) ht
  rw [deriv_two_pfDensity_eq hv_lip hv_s hρ y]
  exact (hB (s, y) ⟨hs, hy⟩).trans (le_max_left B 0)

private lemma exists_bound_pfDensity_taylor_two {K : NNReal}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LipschitzWith K v) (hv_s : ContDiff ℝ 4 v)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 3 ρ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M ≥ 0, ∀ y ∈ S, ∀ t : ℝ, |t| ≤ T →
      |pfDensity (TauCeti.flowOfLipschitz v hv_lip) t ρ y -
        (ρ y + t * pfGenerator v ρ y +
          (t ^ 2 / 2) * pfGenerator v (pfGenerator v ρ) y)| ≤ M * |t| ^ 3 := by
  let Φ := TauCeti.flowOfLipschitz v hv_lip
  have hv3 : ContDiff ℝ 3 v := hv_s.of_le (by norm_num)
  have hv2 : ContDiff ℝ 2 v := hv_s.of_le (by norm_num)
  have hρ2 : ContDiff ℝ 2 ρ := hρ.of_le (by norm_num)
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hU3 : ContDiff ℝ 3 (Function.uncurry (fun s y ↦ pfDensity Φ s ρ y)) :=
    contDiff_uncurry_pfDensity (m := 2) hv_lip hv_s hρ
  have hF1 : ContDiff ℝ 2 (Function.uncurry (fun s y ↦ pfGenerator v (pfDensity Φ s ρ) y)) :=
    contDiff_uncurry_pfGenerator (m := 2) hv3 hU3
  have hF2 : ContDiff ℝ 1
      (Function.uncurry (fun s y ↦ pfGenerator v (pfGenerator v (pfDensity Φ s ρ)) y)) :=
    contDiff_uncurry_pfGenerator (m := 1) hv2 hF1
  have hG0 : Continuous (Function.uncurry (fun s y ↦
      pfGenerator v (pfGenerator v (pfGenerator v (pfDensity Φ s ρ))) y)) :=
    (contDiff_uncurry_pfGenerator (m := 0) (hv_s.of_le (by norm_num)) hF2).continuous
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hG0.continuousOn
  refine ⟨max B 0 / 6, by positivity, fun y hy t ht ↦ ?_⟩
  have hψ : ContDiff ℝ 3 (fun s : ℝ ↦ pfDensity Φ s ρ y) :=
    hU3.comp (contDiff_id.prodMk contDiff_const)
  have h0 : pfDensity Φ 0 ρ y = ρ y := pfDensity_zero Φ ρ y
  have hd0 : deriv (fun s : ℝ ↦ pfDensity Φ s ρ y) 0 = pfGenerator v ρ y := by
    rw [deriv_pfDensity_eq hv_lip hv2 hρ1 y]
    dsimp only
    rw [pfDensity_zero_fn]
  have hd20 : deriv (deriv (fun s : ℝ ↦ pfDensity Φ s ρ y)) 0 =
      pfGenerator v (pfGenerator v ρ) y := by
    rw [deriv_two_pfDensity_eq hv_lip hv3 hρ2 y]
    dsimp only
    rw [pfDensity_zero_fn]
  rw [← h0, ← hd0, ← hd20]
  refine abs_sub_cubic_taylor_le hT hψ (fun s hs ↦ ?_) ht
  rw [deriv_three_pfDensity_eq hv_lip hv_s hρ y]
  exact (hB (s, y) ⟨hs, hy⟩).trans (le_max_left B 0)

private lemma pfDensity_comp_taylor_two_le {Kg Kh : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith Kg g) (hh_lip : LipschitzWith Kh h)
    (hg_s : ContDiff ℝ 4 g) (hh_s : ContDiff ℝ 4 h)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 3 ρ)
    (x : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M ≥ 0, ∀ t : ℝ, |t| ≤ T →
      |pfDensity (TauCeti.flowOfLipschitz g hg_lip) t
          (pfDensity (TauCeti.flowOfLipschitz h hh_lip) t ρ) x -
        (ρ x + t * (pfGenerator g ρ x + pfGenerator h ρ x) +
          (t ^ 2 / 2) * (pfGenerator g (pfGenerator g ρ) x +
            2 * pfGenerator g (pfGenerator h ρ) x +
            pfGenerator h (pfGenerator h ρ) x))| ≤ M * |t| ^ 3 := by
  let Φg := TauCeti.flowOfLipschitz g hg_lip
  let Φh := TauCeti.flowOfLipschitz h hh_lip
  let S : Set (EuclideanSpace ℝ (Fin n)) := (fun s : ℝ ↦ Φg (-s) x) '' Icc (-T) T
  have hS : IsCompact S :=
    isCompact_Icc.image (Φg.continuous continuous_id.neg continuous_const)
  have hh_ρ : ContDiff ℝ 2 (pfGenerator h ρ) :=
    contDiff_pfGenerator (m := 2) (hh_s.of_le (by norm_num)) hρ
  have hh2_ρ : ContDiff ℝ 1 (pfGenerator h (pfGenerator h ρ)) :=
    contDiff_pfGenerator (m := 1) (hh_s.of_le (by norm_num)) hh_ρ
  obtain ⟨Mh, hMh, h_step1⟩ := exists_bound_pfDensity_taylor_two hh_lip hh_s hρ hS hT
  obtain ⟨Mg0, hMg0, h_step2_0⟩ :=
    exists_bound_pfDensity_taylor_two hg_lip hg_s hρ isCompact_singleton hT
  obtain ⟨Mg1, hMg1, h_step2_1⟩ :=
    exists_bound_pfDensity_taylor_one hg_lip (hg_s.of_le (by norm_num)) hh_ρ
      isCompact_singleton hT
  obtain ⟨Mg2, hMg2, h_step2_2⟩ :=
    exists_bound_pfDensity_taylor_zero hg_lip (hg_s.of_le (by norm_num)) hh2_ρ
      isCompact_singleton hT
  have hΦg_cd : ContDiff ℝ 2 (Function.uncurry Φg) :=
    TauCeti.contDiff_flowOfLipschitz 1 g hg_lip (by simpa using hg_s.of_le (by norm_num))
  have hdet_cont : Continuous (fun s : ℝ ↦
      |LinearMap.det (fderiv ℝ (Φg (-s)) x).toLinearMap|) := by
    have hfd : Continuous (fun s : ℝ ↦ fderiv ℝ (Φg (-s)) x) :=
      ((ContDiff.fderiv (f := fun (p : ℝ × EuclideanSpace ℝ (Fin n)) y ↦ Φg p.1 y) (g := Prod.snd)
        (n := 1) (hΦg_cd.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd
        (by norm_num)).comp (contDiff_id.neg.prodMk contDiff_const)).continuous
    exact (((ContinuousLinearMap.contDiff_det (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin n)) (r := 0)).continuous).comp hfd).abs
  obtain ⟨BJ, hBJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hdet_cont.continuousOn
  let J : ℝ := max BJ 0
  have hJ0 : 0 ≤ J := le_max_right BJ 0
  refine ⟨J * Mh + Mg0 + Mg1 + Mg2 / 2, by positivity, fun t ht ↦ ?_⟩
  have hyS : Φg (-t) x ∈ S := ⟨t, abs_le.mp ht, rfl⟩
  have h1 := h_step1 (Φg (-t) x) hyS t ht
  have h2_0 := h_step2_0 x (mem_singleton x) t ht
  have h2_1 := h_step2_1 x (mem_singleton x) t ht
  have h2_2 := h_step2_2 x (mem_singleton x) t ht
  have hBJ_t : |LinearMap.det (fderiv ℝ (Φg (-t)) x).toLinearMap| ≤ BJ := by
    simpa [Real.norm_eq_abs, abs_abs] using hBJ t (abs_le.mp ht)
  have hJt : |LinearMap.det (fderiv ℝ (Φg (-t)) x).toLinearMap| ≤ J :=
    hBJ_t.trans (le_max_left BJ 0)
  have hdecomp :
      pfDensity Φg t (pfDensity Φh t ρ) x -
        (ρ x + t * (pfGenerator g ρ x + pfGenerator h ρ x) +
          (t ^ 2 / 2) * (pfGenerator g (pfGenerator g ρ) x +
            2 * pfGenerator g (pfGenerator h ρ) x +
            pfGenerator h (pfGenerator h ρ) x)) =
      (pfDensity Φh t ρ (Φg (-t) x) -
        (ρ (Φg (-t) x) + t * pfGenerator h ρ (Φg (-t) x) +
          (t ^ 2 / 2) * pfGenerator h (pfGenerator h ρ) (Φg (-t) x))) *
        |LinearMap.det (fderiv ℝ (Φg (-t)) x).toLinearMap| +
      (pfDensity Φg t ρ x -
        (ρ x + t * pfGenerator g ρ x +
          (t ^ 2 / 2) * pfGenerator g (pfGenerator g ρ) x)) +
      t * (pfDensity Φg t (pfGenerator h ρ) x -
        (pfGenerator h ρ x + t * pfGenerator g (pfGenerator h ρ) x)) +
      (t ^ 2 / 2) * (pfDensity Φg t (pfGenerator h (pfGenerator h ρ)) x -
        pfGenerator h (pfGenerator h ρ) x) := by
    simp only [pfDensity_def]
    ring
  rw [hdecomp]
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hb0 : |(pfDensity Φh t ρ (Φg (-t) x) -
      (ρ (Φg (-t) x) + t * pfGenerator h ρ (Φg (-t) x) +
        (t ^ 2 / 2) * pfGenerator h (pfGenerator h ρ) (Φg (-t) x))) *
      (|LinearMap.det (fderiv ℝ (Φg (-t)) x).toLinearMap|)| ≤ (J * Mh) * |t| ^ 3 := by
    rw [abs_mul, abs_abs]
    calc |pfDensity Φh t ρ (Φg (-t) x) - _| * |LinearMap.det (fderiv ℝ (Φg (-t)) x).toLinearMap|
        ≤ (Mh * |t| ^ 3) * J := mul_le_mul h1 hJt (abs_nonneg _) (by positivity)
      _ = (J * Mh) * |t| ^ 3 := by ring
  have hb1 : |t * (pfDensity Φg t (pfGenerator h ρ) x -
      (pfGenerator h ρ x + t * pfGenerator g (pfGenerator h ρ) x))| ≤ Mg1 * |t| ^ 3 := by
    rw [abs_mul]
    calc |t| * |pfDensity Φg t (pfGenerator h ρ) x - _|
        ≤ |t| * (Mg1 * |t| ^ 2) := mul_le_mul_of_nonneg_left h2_1 ht0
      _ = Mg1 * |t| ^ 3 := by ring
  have hb2 : |(t ^ 2 / 2) * (pfDensity Φg t (pfGenerator h (pfGenerator h ρ)) x -
      pfGenerator h (pfGenerator h ρ) x)| ≤ (Mg2 / 2) * |t| ^ 3 := by
    rw [abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (|t| ^ 2 / 2) * |pfDensity Φg t (pfGenerator h (pfGenerator h ρ)) x - _|
        ≤ (|t| ^ 2 / 2) * (Mg2 * |t|) := mul_le_mul_of_nonneg_left h2_2 (by positivity)
      _ = (Mg2 / 2) * |t| ^ 3 := by ring
  refine (abs_add_four_le _ _ _ _).trans ?_
  linarith [show (J * Mh) * |t| ^ 3 + Mg0 * |t| ^ 3 + Mg1 * |t| ^ 3 + (Mg2 / 2) * |t| ^ 3 =
    (J * Mh + Mg0 + Mg1 + Mg2 / 2) * |t| ^ 3 by ring]

/-- Bilinear expansion of the second iterate $\mathcal{A}_{g + h}^2 \rho$ of the Perron--Frobenius
generator for a sum of vector fields. -/
theorem pfGenerator_add_field_sq
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator (g + h) (pfGenerator (g + h) ρ) x =
      pfGenerator g (pfGenerator g ρ) x +
        pfGenerator g (pfGenerator h ρ) x +
        pfGenerator h (pfGenerator g ρ) x +
        pfGenerator h (pfGenerator h ρ) x := by
  have hg_d : DifferentiableAt ℝ g x := hg.differentiable (by norm_num) x
  have hh_d : DifferentiableAt ℝ h x := hh.differentiable (by norm_num) x
  have hgρ_diff : DifferentiableAt ℝ (pfGenerator g ρ) x :=
    (contDiff_pfGenerator (m := 1) hg hρ).differentiable one_ne_zero x
  have hhρ_diff : DifferentiableAt ℝ (pfGenerator h ρ) x :=
    (contDiff_pfGenerator (m := 1) hh hρ).differentiable one_ne_zero x
  have hfun : pfGenerator (g + h) ρ =
      fun y ↦ pfGenerator g ρ y + pfGenerator h ρ y :=
    funext fun y ↦ pfGenerator_sum_field ρ (hg.differentiable (by norm_num) y)
      (hh.differentiable (by norm_num) y)
  rw [hfun, pfGenerator_sum_field _ hg_d hh_d, pfGenerator_add g hgρ_diff hhρ_diff,
    pfGenerator_add h hgρ_diff hhρ_diff]
  ring

/-- **Symmetric $O(t^3)$ Perron--Frobenius operator splitting error bound**
(Eq. `\eqref{eq:P_cubic}`): for globally Lipschitz $C^4$ vector fields $g, h$ and a $C^3$ density
$\rho$, on any bounded time interval $|t| \le T$, the symmetric splitting
$\frac{1}{2}(\mathcal{P}_g^t \mathcal{P}_h^t \rho(x) + \mathcal{P}_h^t \mathcal{P}_g^t \rho(x))$
approximates $\mathcal{P}_{g + h}^t \rho(x)$ with error at most $C |t|^3$. -/
theorem pfDensity_symm_splitting_error_le {Kg Kh : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith Kg g) (hh_lip : LipschitzWith Kh h)
    (hg_s : ContDiff ℝ 4 g) (hh_s : ContDiff ℝ 4 h)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 3 ρ)
    (x : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ T →
      |pfDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t ρ x -
        (1 / 2 : ℝ) *
          (pfDensity (TauCeti.flowOfLipschitz g hg_lip) t
            (pfDensity (TauCeti.flowOfLipschitz h hh_lip) t ρ) x +
          pfDensity (TauCeti.flowOfLipschitz h hh_lip) t
            (pfDensity (TauCeti.flowOfLipschitz g hg_lip) t ρ) x)| ≤ C * |t| ^ 3 := by
  obtain ⟨Msum, hMsum, h_sum⟩ :=
    exists_bound_pfDensity_taylor_two (hg_lip.add hh_lip) (hg_s.add hh_s) hρ
      isCompact_singleton hT
  obtain ⟨Mgh, hMgh, h_gh⟩ := pfDensity_comp_taylor_two_le hg_lip hh_lip hg_s hh_s hρ x hT
  obtain ⟨Mhg, hMhg, h_hg⟩ := pfDensity_comp_taylor_two_le hh_lip hg_lip hh_s hg_s hρ x hT
  refine ⟨Msum + (1 / 2 : ℝ) * (Mgh + Mhg), by positivity, fun t ht ↦ ?_⟩
  have hsum_t :
      |pfDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t ρ x -
        (ρ x + t * pfGenerator (g + h) ρ x +
          (t ^ 2 / 2) * pfGenerator (g + h) (pfGenerator (g + h) ρ) x)| ≤
        Msum * |t| ^ 3 := h_sum x (mem_singleton x) t ht
  have hgh_t := h_gh t ht
  have hhg_t := h_hg t ht
  have hg_d : DifferentiableAt ℝ g x := hg_s.differentiable (by norm_num) x
  have hh_d : DifferentiableAt ℝ h x := hh_s.differentiable (by norm_num) x
  have hgen1 : pfGenerator (g + h) ρ x =
      pfGenerator g ρ x + pfGenerator h ρ x :=
    pfGenerator_sum_field ρ hg_d hh_d
  have hgen2 : pfGenerator (g + h) (pfGenerator (g + h) ρ) x =
      pfGenerator g (pfGenerator g ρ) x +
        pfGenerator g (pfGenerator h ρ) x +
        pfGenerator h (pfGenerator g ρ) x +
        pfGenerator h (pfGenerator h ρ) x :=
    pfGenerator_add_field_sq (hg_s.of_le (by norm_num)) (hh_s.of_le (by norm_num))
      (hρ.of_le (by norm_num)) x
  have hdecomp :
      pfDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t ρ x -
        (1 / 2 : ℝ) *
          (pfDensity (TauCeti.flowOfLipschitz g hg_lip) t
            (pfDensity (TauCeti.flowOfLipschitz h hh_lip) t ρ) x +
          pfDensity (TauCeti.flowOfLipschitz h hh_lip) t
            (pfDensity (TauCeti.flowOfLipschitz g hg_lip) t ρ) x) =
      (pfDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t ρ x -
        (ρ x + t * pfGenerator (g + h) ρ x +
          (t ^ 2 / 2) * pfGenerator (g + h) (pfGenerator (g + h) ρ) x)) -
      (1 / 2 : ℝ) * ((pfDensity (TauCeti.flowOfLipschitz g hg_lip) t
          (pfDensity (TauCeti.flowOfLipschitz h hh_lip) t ρ) x -
        (ρ x + t * (pfGenerator g ρ x + pfGenerator h ρ x) +
          (t ^ 2 / 2) * (pfGenerator g (pfGenerator g ρ) x +
            2 * pfGenerator g (pfGenerator h ρ) x +
            pfGenerator h (pfGenerator h ρ) x))) +
        (pfDensity (TauCeti.flowOfLipschitz h hh_lip) t
          (pfDensity (TauCeti.flowOfLipschitz g hg_lip) t ρ) x -
        (ρ x + t * (pfGenerator h ρ x + pfGenerator g ρ x) +
          (t ^ 2 / 2) * (pfGenerator h (pfGenerator h ρ) x +
            2 * pfGenerator h (pfGenerator g ρ) x +
            pfGenerator g (pfGenerator g ρ) x)))) := by
    rw [hgen1, hgen2]
    ring
  rw [hdecomp]
  refine (abs_sub_half_add_le _ _ _).trans ?_
  linarith [show Msum * |t| ^ 3 + (1 / 2 : ℝ) * (Mgh * |t| ^ 3 + Mhg * |t| ^ 3) =
    (Msum + (1 / 2 : ℝ) * (Mgh + Mhg)) * |t| ^ 3 by ring]

/-- Asymptotic $O(t^3)$ form of the symmetric Perron--Frobenius operator splitting error
(Eq. `\eqref{eq:P_cubic}`). -/
theorem isBigO_pfDensity_symm_splitting {Kg Kh : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith Kg g) (hh_lip : LipschitzWith Kh h)
    (hg_s : ContDiff ℝ 4 g) (hh_s : ContDiff ℝ 4 h)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 3 ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (fun t : ℝ ↦
      pfDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t ρ x -
        (1 / 2 : ℝ) *
          (pfDensity (TauCeti.flowOfLipschitz g hg_lip) t
            (pfDensity (TauCeti.flowOfLipschitz h hh_lip) t ρ) x +
          pfDensity (TauCeti.flowOfLipschitz h hh_lip) t
            (pfDensity (TauCeti.flowOfLipschitz g hg_lip) t ρ) x)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 := by
  obtain ⟨C, _, hC⟩ := pfDensity_symm_splitting_error_le hg_lip hh_lip hg_s hh_s hρ x zero_le_one
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [norm_pow, Real.norm_eq_abs]
  exact hC t ht.le

end PerronFrobeniusFlowSplitting

/-! ### 4. Parameter-Perturbation Symmetric Splitting -/

section ParameterPerturbationSplitting

/-- **Koopman parameter-perturbation symmetric splitting bound** (Eq. `\eqref{eq:Koopman_param}`):
for a smooth parametric vector field $f(x; p)$ with nominal field $g(x) = f(x; p_0)$ and first-order
sensitivity field $h(x) = D_p f(x; p_0) q$, the time-rescaled symmetric splitting
$\frac{1}{2}(\mathcal{K}_g^t \mathcal{K}_h^{\epsilon t} \theta(x) +
\mathcal{K}_h^{\epsilon t} \mathcal{K}_g^t \theta(x))$ approximates
$\mathcal{K}_{f(\cdot; p_0 + \epsilon q)}^t \theta(x)$ with combined splitting and parameter-Taylor
error $C |t|^3 + K_\theta (\frac{M}{2} \|q\|^2) \epsilon^2 |t| e^{L |t|}$ for $|t| \le T$. -/
theorem koopmanDensity_param_symm_splitting_le {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {p₀ q : EuclideanSpace ℝ (Fin m)} {ε M T : ℝ} {L Kg Kh Kθ : ℝ≥0}
    (hT : 0 ≤ T)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hM : ∀ y, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (f y)) (p₀ + (s * ε) • q)‖ ≤ M)
    (hv_pert : LipschitzWith L (fun y ↦ f y (p₀ + ε • q)))
    (hg_lip : LipschitzWith Kg (fun y ↦ f y p₀))
    (hh_lip : LipschitzWith Kh (paramSensitivityField f p₀ q))
    (hg_s : ContDiff ℝ 3 (fun y ↦ f y p₀))
    (hh_s : ContDiff ℝ 3 (paramSensitivityField f p₀ q))
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ_lip : LipschitzWith Kθ θ) (hθ_s : ContDiff ℝ 3 θ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ T →
      |koopmanDensity (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert) t θ x -
        (1 / 2 : ℝ) *
          (koopmanDensity (TauCeti.flowOfLipschitz (fun y ↦ f y p₀) hg_lip) t
            (koopmanDensity (TauCeti.flowOfLipschitz (paramSensitivityField f p₀ q) hh_lip)
              (ε * t) θ) x +
          koopmanDensity (TauCeti.flowOfLipschitz (paramSensitivityField f p₀ q) hh_lip) (ε * t)
            (koopmanDensity (TauCeti.flowOfLipschitz (fun y ↦ f y p₀) hg_lip) t θ) x)| ≤
        C * |t| ^ 3 + Kθ * ((M / 2) * ‖q‖ ^ 2) * ε ^ 2 * |t| * Real.exp (L * |t|) := by
  let g := fun y ↦ f y p₀
  let h := paramSensitivityField f p₀ q
  let hε_lip := lipschitzWith_const_smul_field hh_lip ε
  have hε_s : ContDiff ℝ 3 (ε • h) := (contDiff_const (c := ε)).smul hh_s
  obtain ⟨C, hC, hsplit⟩ :=
    koopmanDensity_symm_splitting_error_le hg_lip hε_lip hg_s hε_s hθ_s x hT
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hscale_fun : koopmanDensity (TauCeti.flowOfLipschitz (ε • h) hε_lip) t θ =
      koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) (ε * t) θ :=
    funext fun y ↦ koopmanDensity_flowOfLipschitz_smul hh_lip ε hε_lip t θ y
  have hscale_pt : koopmanDensity (TauCeti.flowOfLipschitz (ε • h) hε_lip) t
      (koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) t θ) x =
      koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) (ε * t)
        (koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) t θ) x :=
    koopmanDensity_flowOfLipschitz_smul hh_lip ε hε_lip t _ x
  have hcongr : TauCeti.flowOfLipschitz (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y)
      (hg_lip.add hε_lip) = TauCeti.flowOfLipschitz (g + ε • h) (hg_lip.add hε_lip) :=
    rfl
  have hf_cont : ∀ y, ContDiff ℝ 2 (f y) := fun y ↦
    hf.comp (contDiff_const.prodMk contDiff_id)
  have hgron := abs_koopmanDensity_param_sub_linearized_le hf_cont hM hv_pert
    (hg_lip.add hε_lip) hθ_lip t x
  rw [hcongr] at hgron
  have hs := hsplit t ht
  rw [hscale_fun, hscale_pt] at hs
  calc |koopmanDensity (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert) t θ x - _|
      ≤ |koopmanDensity (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert) t θ x -
          koopmanDensity (TauCeti.flowOfLipschitz (g + ε • h) (hg_lip.add hε_lip)) t θ x| +
        |koopmanDensity (TauCeti.flowOfLipschitz (g + ε • h) (hg_lip.add hε_lip)) t θ x - _| :=
        abs_sub_le _ _ _
    _ ≤ Kθ * ((M / 2) * ‖q‖ ^ 2) * ε ^ 2 * |t| * Real.exp (L * |t|) + C * |t| ^ 3 :=
        add_le_add hgron hs
    _ = C * |t| ^ 3 + Kθ * ((M / 2) * ‖q‖ ^ 2) * ε ^ 2 * |t| * Real.exp (L * |t|) := by ring

/-- **Perron--Frobenius parameter-perturbation symmetric splitting bound**
(Eq. `\eqref{eq:PF_param}`): for a divergence-free smooth parametric vector field $f(x; p)$ with
nominal field $g(x) = f(x; p_0)$ and sensitivity field $h(x) = D_p f(x; p_0) q$, the time-rescaled
symmetric splitting
$\frac{1}{2}(\mathcal{P}_g^t \mathcal{P}_h^{\epsilon t} \rho(x) +
\mathcal{P}_h^{\epsilon t} \mathcal{P}_g^t \rho(x))$ approximates
$\mathcal{P}_{f(\cdot; p_0 + \epsilon q)}^t \rho(x)$ with error
$C |t|^3 + K_\rho (\frac{M}{2} \|q\|^2) \epsilon^2 |t| e^{L |t|}$ for $|t| \le T$. -/
theorem pfDensity_param_symm_splitting_le {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {p₀ q : EuclideanSpace ℝ (Fin m)} {ε M T : ℝ} {L Kg Kh Kρ : ℝ≥0}
    (hT : 0 ≤ T)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hM : ∀ y, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (f y)) (p₀ + (s * ε) • q)‖ ≤ M)
    (hdiv : ∀ p, IsDivFree (fun y ↦ f y p))
    (hv_pert : LipschitzWith L (fun y ↦ f y (p₀ + ε • q)))
    (hg_lip : LipschitzWith Kg (fun y ↦ f y p₀))
    (hh_lip : LipschitzWith Kh (paramSensitivityField f p₀ q))
    (hg_s : ContDiff ℝ 4 (fun y ↦ f y p₀))
    (hh_s : ContDiff ℝ 4 (paramSensitivityField f p₀ q))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_lip : LipschitzWith Kρ ρ) (hρ_s : ContDiff ℝ 3 ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ T →
      |pfDensity (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert) t ρ x -
        (1 / 2 : ℝ) *
          (pfDensity (TauCeti.flowOfLipschitz (fun y ↦ f y p₀) hg_lip) t
            (pfDensity (TauCeti.flowOfLipschitz (paramSensitivityField f p₀ q) hh_lip)
              (ε * t) ρ) x +
          pfDensity (TauCeti.flowOfLipschitz (paramSensitivityField f p₀ q) hh_lip) (ε * t)
            (pfDensity (TauCeti.flowOfLipschitz (fun y ↦ f y p₀) hg_lip) t ρ) x)| ≤
        C * |t| ^ 3 + Kρ * ((M / 2) * ‖q‖ ^ 2) * ε ^ 2 * |t| * Real.exp (L * |t|) := by
  let g := fun y ↦ f y p₀
  let h := paramSensitivityField f p₀ q
  let hε_lip := lipschitzWith_const_smul_field hh_lip ε
  have hε_s : ContDiff ℝ 4 (ε • h) := (contDiff_const (c := ε)).smul hh_s
  obtain ⟨C, hC, hsplit⟩ :=
    pfDensity_symm_splitting_error_le hg_lip hε_lip hg_s hε_s hρ_s x hT
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hscale_fun : pfDensity (TauCeti.flowOfLipschitz (ε • h) hε_lip) t ρ =
      pfDensity (TauCeti.flowOfLipschitz h hh_lip) (ε * t) ρ :=
    funext fun y ↦ pfDensity_flowOfLipschitz_smul hh_lip ε hε_lip t ρ y
  have hscale_pt : pfDensity (TauCeti.flowOfLipschitz (ε • h) hε_lip) t
      (pfDensity (TauCeti.flowOfLipschitz g hg_lip) t ρ) x =
      pfDensity (TauCeti.flowOfLipschitz h hh_lip) (ε * t)
        (pfDensity (TauCeti.flowOfLipschitz g hg_lip) t ρ) x :=
    pfDensity_flowOfLipschitz_smul hh_lip ε hε_lip t _ x
  have hcongr : TauCeti.flowOfLipschitz (fun y ↦ f y p₀ + ε • paramSensitivityField f p₀ q y)
      (hg_lip.add hε_lip) = TauCeti.flowOfLipschitz (g + ε • h) (hg_lip.add hε_lip) :=
    rfl
  have hgron := abs_pfDensity_param_sub_linearized_le hf hM hdiv hv_pert (hg_lip.add hε_lip)
    hρ_lip t x
  rw [hcongr] at hgron
  have hs := hsplit t ht
  rw [hscale_fun, hscale_pt] at hs
  calc |pfDensity (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert) t ρ x - _|
      ≤ |pfDensity (TauCeti.flowOfLipschitz (fun y ↦ f y (p₀ + ε • q)) hv_pert) t ρ x -
          pfDensity (TauCeti.flowOfLipschitz (g + ε • h) (hg_lip.add hε_lip)) t ρ x| +
        |pfDensity (TauCeti.flowOfLipschitz (g + ε • h) (hg_lip.add hε_lip)) t ρ x - _| :=
        abs_sub_le _ _ _
    _ ≤ Kρ * ((M / 2) * ‖q‖ ^ 2) * ε ^ 2 * |t| * Real.exp (L * |t|) + C * |t| ^ 3 :=
        add_le_add hgron hs
    _ = C * |t| ^ 3 + Kρ * ((M / 2) * ‖q‖ ^ 2) * ε ^ 2 * |t| * Real.exp (L * |t|) := by ring

/-- Exact affine-parameter Perron--Frobenius symmetric splitting bound without divergence-free
hypotheses when $f_\epsilon = g + \epsilon h$ identically. -/
theorem pfDensity_affine_param_symm_splitting_le {n : ℕ} {Kg Kh : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith Kg g) (hh_lip : LipschitzWith Kh h)
    (hg_s : ContDiff ℝ 4 g) (hh_s : ContDiff ℝ 4 h)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_s : ContDiff ℝ 3 ρ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ T →
      |pfDensity (TauCeti.flowOfLipschitz (g + ε • h)
          (hg_lip.add (lipschitzWith_const_smul_field hh_lip ε))) t ρ x -
        (1 / 2 : ℝ) *
          (pfDensity (TauCeti.flowOfLipschitz g hg_lip) t
            (pfDensity (TauCeti.flowOfLipschitz h hh_lip) (ε * t) ρ) x +
          pfDensity (TauCeti.flowOfLipschitz h hh_lip) (ε * t)
            (pfDensity (TauCeti.flowOfLipschitz g hg_lip) t ρ) x)| ≤ C * |t| ^ 3 := by
  let hε_lip := lipschitzWith_const_smul_field hh_lip ε
  have hε_s : ContDiff ℝ 4 (ε • h) := (contDiff_const (c := ε)).smul hh_s
  obtain ⟨C, hC, hsplit⟩ := pfDensity_symm_splitting_error_le hg_lip hε_lip hg_s hε_s hρ_s x hT
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hscale_fun : pfDensity (TauCeti.flowOfLipschitz (ε • h) hε_lip) t ρ =
      pfDensity (TauCeti.flowOfLipschitz h hh_lip) (ε * t) ρ :=
    funext fun y ↦ pfDensity_flowOfLipschitz_smul hh_lip ε hε_lip t ρ y
  have hscale_pt : pfDensity (TauCeti.flowOfLipschitz (ε • h) hε_lip) t
      (pfDensity (TauCeti.flowOfLipschitz g hg_lip) t ρ) x =
      pfDensity (TauCeti.flowOfLipschitz h hh_lip) (ε * t)
        (pfDensity (TauCeti.flowOfLipschitz g hg_lip) t ρ) x :=
    pfDensity_flowOfLipschitz_smul hh_lip ε hε_lip t _ x
  have hs := hsplit t ht
  rwa [hscale_fun, hscale_pt] at hs

end ParameterPerturbationSplitting

/-! ### 5. Benchmark Instantiations and Positive Non-Vacuity Witness -/

section BenchmarkSplitting

/-- Symmetric $O(t^3)$ Koopman splitting error bound for the regularized two-rotlet flow
`paperTwoRotletField ε` (`ε ≠ 0`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem twoRotlet_koopmanDensity_symm_splitting_le {ε : ℝ} (hε : ε ≠ 0)
    {θ : EuclideanSpace ℝ (Fin 2) → ℝ} (hθ : ContDiff ℝ 3 θ)
    (x : EuclideanSpace ℝ (Fin 2)) {T : ℝ} (hT : 0 ≤ T) :
    let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let hlip₁ := lipschitzWith_rotletField_const c₁ 1 hε
    let hlip₂ := lipschitzWith_rotletField_const c₂ 1 hε
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ T →
      |koopmanDensity (TauCeti.flowOfLipschitz (paperTwoRotletField ε) (hlip₁.add hlip₂)) t θ x -
        (1 / 2 : ℝ) *
          (koopmanDensity (rotletFlow c₁ 1 hε) t (koopmanDensity (rotletFlow c₂ 1 hε) t θ) x +
          koopmanDensity (rotletFlow c₂ 1 hε) t (koopmanDensity (rotletFlow c₁ 1 hε) t θ) x)| ≤
        C * |t| ^ 3 := by
  let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hfield : paperTwoRotletField ε = rotletField c₁ 1 ε + rotletField c₂ 1 ε := rfl
  obtain ⟨C, hC, hbound⟩ := koopmanDensity_symm_splitting_error_le
    (lipschitzWith_rotletField_const c₁ 1 hε) (lipschitzWith_rotletField_const c₂ 1 hε)
    ((contDiff_rotletField c₁ 1 hε).of_le le_top)
    ((contDiff_rotletField c₂ 1 hε).of_le le_top) hθ x hT
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hcongr : TauCeti.flowOfLipschitz (paperTwoRotletField ε)
      ((lipschitzWith_rotletField_const c₁ 1 hε).add (lipschitzWith_rotletField_const c₂ 1 hε)) =
      TauCeti.flowOfLipschitz (rotletField c₁ 1 ε + rotletField c₂ 1 ε)
        ((lipschitzWith_rotletField_const c₁ 1 hε).add
          (lipschitzWith_rotletField_const c₂ 1 hε)) :=
    flowOfLipschitz_congr_field hfield _ _
  rw [hcongr]
  exact hbound t ht

/-- Symmetric $O(t^3)$ Perron--Frobenius splitting error bound for the regularized two-rotlet flow
`paperTwoRotletField ε` (`ε ≠ 0`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem twoRotlet_pfDensity_symm_splitting_le {ε : ℝ} (hε : ε ≠ 0)
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiff ℝ 3 ρ)
    (x : EuclideanSpace ℝ (Fin 2)) {T : ℝ} (hT : 0 ≤ T) :
    let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let hlip₁ := lipschitzWith_rotletField_const c₁ 1 hε
    let hlip₂ := lipschitzWith_rotletField_const c₂ 1 hε
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ T →
      |pfDensity (TauCeti.flowOfLipschitz (paperTwoRotletField ε) (hlip₁.add hlip₂)) t ρ x -
        (1 / 2 : ℝ) *
          (pfDensity (rotletFlow c₁ 1 hε) t (pfDensity (rotletFlow c₂ 1 hε) t ρ) x +
          pfDensity (rotletFlow c₂ 1 hε) t (pfDensity (rotletFlow c₁ 1 hε) t ρ) x)| ≤
        C * |t| ^ 3 := by
  let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hfield : paperTwoRotletField ε = rotletField c₁ 1 ε + rotletField c₂ 1 ε := rfl
  obtain ⟨C, hC, hbound⟩ := pfDensity_symm_splitting_error_le
    (lipschitzWith_rotletField_const c₁ 1 hε) (lipschitzWith_rotletField_const c₂ 1 hε)
    ((contDiff_rotletField c₁ 1 hε).of_le le_top)
    ((contDiff_rotletField c₂ 1 hε).of_le le_top) hρ x hT
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hcongr : TauCeti.flowOfLipschitz (paperTwoRotletField ε)
      ((lipschitzWith_rotletField_const c₁ 1 hε).add (lipschitzWith_rotletField_const c₂ 1 hε)) =
      TauCeti.flowOfLipschitz (rotletField c₁ 1 ε + rotletField c₂ 1 ε)
        ((lipschitzWith_rotletField_const c₁ 1 hε).add
          (lipschitzWith_rotletField_const c₂ 1 hε)) :=
    flowOfLipschitz_congr_field hfield _ _
  rw [hcongr]
  exact hbound t ht

/-- Concrete Koopman parameter-splitting error bound for the perturbed simple pendulum
`pendulumField (p₀ + ε)` using `pendulumFlow p₀` and `pendulumPertFlow p₀ 1` at scaled time `ε * t`.
-/
theorem pendulum_koopmanDensity_param_symm_splitting_le (p₀ ε : ℝ) {Kθ : ℝ≥0}
    {θ : EuclideanSpace ℝ (Fin 2) → ℝ} (hθ_lip : LipschitzWith Kθ θ) (hθ_s : ContDiff ℝ 3 θ)
    (x : EuclideanSpace ℝ (Fin 2)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ T →
      |koopmanDensity (pendulumFlow (p₀ + ε)) t θ x -
        (1 / 2 : ℝ) *
          (koopmanDensity (pendulumFlow p₀) t
            (koopmanDensity (pendulumPertFlow p₀ 1) (ε * t) θ) x +
          koopmanDensity (pendulumPertFlow p₀ 1) (ε * t)
            (koopmanDensity (pendulumFlow p₀) t θ) x)| ≤
        C * |t| ^ 3 + Kθ * ε ^ 2 * |t| * Real.exp (max 1 ((p₀ + ε) ^ 2) * |t|) := by
  let hε_lip := lipschitzWith_const_smul_field (lipschitzWith_pendulumPertField p₀ 1) ε
  have hε_s : ContDiff ℝ 3 (ε • pendulumPertField p₀ 1) :=
    (contDiff_const (c := ε)).smul ((contDiff_pendulumPertField p₀ 1).of_le le_top)
  obtain ⟨C, hC, hsplit⟩ := koopmanDensity_symm_splitting_error_le
    (lipschitzWith_pendulumField p₀) hε_lip ((contDiff_pendulumField p₀).of_le le_top) hε_s
    hθ_s x hT
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hscale_fun :
      koopmanDensity (TauCeti.flowOfLipschitz (ε • pendulumPertField p₀ 1) hε_lip) t θ =
      koopmanDensity (pendulumPertFlow p₀ 1) (ε * t) θ :=
    funext fun y ↦ koopmanDensity_flowOfLipschitz_smul (lipschitzWith_pendulumPertField p₀ 1) ε
      hε_lip t θ y
  have hscale_pt : koopmanDensity (TauCeti.flowOfLipschitz (ε • pendulumPertField p₀ 1) hε_lip) t
      (koopmanDensity (pendulumFlow p₀) t θ) x =
      koopmanDensity (pendulumPertFlow p₀ 1) (ε * t) (koopmanDensity (pendulumFlow p₀) t θ) x :=
    koopmanDensity_flowOfLipschitz_smul (lipschitzWith_pendulumPertField p₀ 1) ε hε_lip t _ x
  have hvf : pendulumField p₀ + pendulumPertField p₀ ε =
      pendulumField p₀ + ε • pendulumPertField p₀ 1 := by
    rw [pendulumPertField_smul p₀ ε]
  have hcongr : TauCeti.flowOfLipschitz (pendulumField p₀ + pendulumPertField p₀ ε)
      ((lipschitzWith_pendulumField p₀).add (lipschitzWith_pendulumPertField p₀ ε)) =
      TauCeti.flowOfLipschitz (pendulumField p₀ + ε • pendulumPertField p₀ 1)
        ((lipschitzWith_pendulumField p₀).add hε_lip) :=
    flowOfLipschitz_congr_field hvf _ _
  have hgron := abs_koopmanDensity_pendulum_sub_linearized_le hθ_lip p₀ ε t x
  rw [hcongr] at hgron
  have hs := hsplit t ht
  change |koopmanDensity (TauCeti.flowOfLipschitz (pendulumField p₀ + ε • pendulumPertField p₀ 1)
      ((lipschitzWith_pendulumField p₀).add hε_lip)) t θ x -
    (1 / 2 : ℝ) * (koopmanDensity (pendulumFlow p₀) t
      (koopmanDensity (TauCeti.flowOfLipschitz (ε • pendulumPertField p₀ 1) hε_lip) t θ) x +
      koopmanDensity (TauCeti.flowOfLipschitz (ε • pendulumPertField p₀ 1) hε_lip) t
        (koopmanDensity (pendulumFlow p₀) t θ) x)| ≤ C * |t| ^ 3 at hs
  rw [hscale_fun, hscale_pt] at hs
  calc |koopmanDensity (pendulumFlow (p₀ + ε)) t θ x - _|
      ≤ |koopmanDensity (pendulumFlow (p₀ + ε)) t θ x -
          koopmanDensity (TauCeti.flowOfLipschitz (pendulumField p₀ + ε • pendulumPertField p₀ 1)
            ((lipschitzWith_pendulumField p₀).add hε_lip)) t θ x| +
        |koopmanDensity (TauCeti.flowOfLipschitz (pendulumField p₀ + ε • pendulumPertField p₀ 1)
            ((lipschitzWith_pendulumField p₀).add hε_lip)) t θ x - _| := abs_sub_le _ _ _
    _ ≤ Kθ * ε ^ 2 * |t| * Real.exp (max 1 ((p₀ + ε) ^ 2) * |t|) + C * |t| ^ 3 :=
        add_le_add hgron hs
    _ = C * |t| ^ 3 + Kθ * ε ^ 2 * |t| * Real.exp (max 1 ((p₀ + ε) ^ 2) * |t|) := by ring

/-- Concrete Perron--Frobenius parameter-splitting error bound for the perturbed simple pendulum
`pendulumField (p₀ + ε)` using `pendulumFlow p₀` and `pendulumPertFlow p₀ 1` at scaled time `ε * t`.
-/
theorem pendulum_pfDensity_param_symm_splitting_le (p₀ ε : ℝ) {Kρ : ℝ≥0}
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ_lip : LipschitzWith Kρ ρ) (hρ_s : ContDiff ℝ 3 ρ)
    (x : EuclideanSpace ℝ (Fin 2)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ T →
      |pfDensity (pendulumFlow (p₀ + ε)) t ρ x -
        (1 / 2 : ℝ) *
          (pfDensity (pendulumFlow p₀) t (pfDensity (pendulumPertFlow p₀ 1) (ε * t) ρ) x +
          pfDensity (pendulumPertFlow p₀ 1) (ε * t) (pfDensity (pendulumFlow p₀) t ρ) x)| ≤
        C * |t| ^ 3 + Kρ * ε ^ 2 * |t| * Real.exp (max 1 ((p₀ + ε) ^ 2) * |t|) := by
  let hε_lip := lipschitzWith_const_smul_field (lipschitzWith_pendulumPertField p₀ 1) ε
  have hε_s : ContDiff ℝ 4 (ε • pendulumPertField p₀ 1) :=
    (contDiff_const (c := ε)).smul ((contDiff_pendulumPertField p₀ 1).of_le le_top)
  obtain ⟨C, hC, hsplit⟩ := pfDensity_symm_splitting_error_le
    (lipschitzWith_pendulumField p₀) hε_lip ((contDiff_pendulumField p₀).of_le le_top) hε_s
    hρ_s x hT
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hscale_fun : pfDensity (TauCeti.flowOfLipschitz (ε • pendulumPertField p₀ 1) hε_lip) t ρ =
      pfDensity (pendulumPertFlow p₀ 1) (ε * t) ρ :=
    funext fun y ↦ pfDensity_flowOfLipschitz_smul (lipschitzWith_pendulumPertField p₀ 1) ε
      hε_lip t ρ y
  have hscale_pt : pfDensity (TauCeti.flowOfLipschitz (ε • pendulumPertField p₀ 1) hε_lip) t
      (pfDensity (pendulumFlow p₀) t ρ) x =
      pfDensity (pendulumPertFlow p₀ 1) (ε * t) (pfDensity (pendulumFlow p₀) t ρ) x :=
    pfDensity_flowOfLipschitz_smul (lipschitzWith_pendulumPertField p₀ 1) ε hε_lip t _ x
  have hvf : pendulumField p₀ + pendulumPertField p₀ ε =
      pendulumField p₀ + ε • pendulumPertField p₀ 1 := by
    rw [pendulumPertField_smul p₀ ε]
  have hcongr : TauCeti.flowOfLipschitz (pendulumField p₀ + pendulumPertField p₀ ε)
      ((lipschitzWith_pendulumField p₀).add (lipschitzWith_pendulumPertField p₀ ε)) =
      TauCeti.flowOfLipschitz (pendulumField p₀ + ε • pendulumPertField p₀ 1)
        ((lipschitzWith_pendulumField p₀).add hε_lip) :=
    flowOfLipschitz_congr_field hvf _ _
  have hgron := abs_pfDensity_pendulum_sub_linearized_le hρ_lip p₀ ε t x
  rw [hcongr] at hgron
  have hs := hsplit t ht
  change |pfDensity (TauCeti.flowOfLipschitz (pendulumField p₀ + ε • pendulumPertField p₀ 1)
      ((lipschitzWith_pendulumField p₀).add hε_lip)) t ρ x -
    (1 / 2 : ℝ) * (pfDensity (pendulumFlow p₀) t
      (pfDensity (TauCeti.flowOfLipschitz (ε • pendulumPertField p₀ 1) hε_lip) t ρ) x +
      pfDensity (TauCeti.flowOfLipschitz (ε • pendulumPertField p₀ 1) hε_lip) t
        (pfDensity (pendulumFlow p₀) t ρ) x)| ≤ C * |t| ^ 3 at hs
  rw [hscale_fun, hscale_pt] at hs
  calc |pfDensity (pendulumFlow (p₀ + ε)) t ρ x - _|
      ≤ |pfDensity (pendulumFlow (p₀ + ε)) t ρ x -
          pfDensity (TauCeti.flowOfLipschitz (pendulumField p₀ + ε • pendulumPertField p₀ 1)
            ((lipschitzWith_pendulumField p₀).add hε_lip)) t ρ x| +
        |pfDensity (TauCeti.flowOfLipschitz (pendulumField p₀ + ε • pendulumPertField p₀ 1)
            ((lipschitzWith_pendulumField p₀).add hε_lip)) t ρ x - _| := abs_sub_le _ _ _
    _ ≤ Kρ * ε ^ 2 * |t| * Real.exp (max 1 ((p₀ + ε) ^ 2) * |t|) + C * |t| ^ 3 :=
        add_le_add hgron hs
    _ = C * |t| ^ 3 + Kρ * ε ^ 2 * |t| * Real.exp (max 1 ((p₀ + ε) ^ 2) * |t|) := by ring

/-- Closed-form evaluation of the symmetric Perron--Frobenius splitting
$\frac{1}{2}(\mathcal{P}_g^t \mathcal{P}_{h_\varepsilon}^t \rho(x) +
\mathcal{P}_{h_\varepsilon}^t \mathcal{P}_g^t \rho(x))$ for the Duffing nominal saddle flow
`duffingNominalZeroFlow` ($g(x) = (x_2, x_1)$) and nonlinear shear flow `duffingPertFlow ε`
($h_\varepsilon(x) = (0, \varepsilon x_1^3)$). -/
theorem duffing_symm_pfDensity_eq (ε t : ℝ) (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) *
        (pfDensity duffingNominalZeroFlow t (pfDensity (duffingPertFlow ε) t ρ) x +
          pfDensity (duffingPertFlow ε) t (pfDensity duffingNominalZeroFlow t ρ) x) =
      (1 / 2 : ℝ) *
        (ρ (duffingPertFlow ε (-t) (duffingNominalZeroFlow (-t) x)) +
          ρ (duffingNominalZeroFlow (-t) (duffingPertFlow ε (-t) x))) := by
  have h1 : ∀ (σ : EuclideanSpace ℝ (Fin 2) → ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      pfDensity duffingNominalZeroFlow t σ y = σ (duffingNominalZeroFlow (-t) y) := fun σ y ↦ by
    rw [pfDensity_def, det_fderiv_duffingNominalZeroFlow, abs_one, mul_one]
  have h2 : ∀ (σ : EuclideanSpace ℝ (Fin 2) → ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      pfDensity (duffingPertFlow ε) t σ y = σ (duffingPertFlow ε (-t) y) := fun σ y ↦ by
    rw [pfDensity_def, det_fderiv_duffingPertFlow, abs_one, mul_one]
  rw [h1, h2, h2, h1]

/-- **Positive non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)`, the regularized two-rotlet
vector field `paperTwoRotletField 1` decomposes into two smooth, divergence-free, globally
Lipschitz rotlet fields whose Lie bracket is nonzero and whose flows do not commute, while their
symmetric Koopman and Perron--Frobenius splittings satisfy the $O(t^3)$ error bounds on $[-1, 1]$.
-/
theorem splitting_nonvacuity_witness :
    let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let g := rotletField c₁ 1 1
    let h := rotletField c₂ 1 1
    let hlip₁ := lipschitzWith_rotletField_const c₁ 1 one_ne_zero
    let hlip₂ := lipschitzWith_rotletField_const c₂ 1 one_ne_zero
    IsDivFree g ∧ IsDivFree h ∧
      VectorField.lieBracket ℝ g h ≠ 0 ∧
      (¬ ∀ s t x, rotletFlow c₁ 1 one_ne_zero s (rotletFlow c₂ 1 one_ne_zero t x) =
        rotletFlow c₂ 1 one_ne_zero t (rotletFlow c₁ 1 one_ne_zero s x)) ∧
      (∃ C ≥ 0, ∀ t : ℝ, |t| ≤ 1 →
        |pfDensity (TauCeti.flowOfLipschitz (paperTwoRotletField 1) (hlip₁.add hlip₂)) t
            (fun y ↦ Real.exp (-((y 0) ^ 2 + (y 1) ^ 2))) 0 -
          (1 / 2 : ℝ) *
            (pfDensity (rotletFlow c₁ 1 one_ne_zero) t
              (pfDensity (rotletFlow c₂ 1 one_ne_zero) t
                (fun y ↦ Real.exp (-((y 0) ^ 2 + (y 1) ^ 2)))) 0 +
            pfDensity (rotletFlow c₂ 1 one_ne_zero) t
              (pfDensity (rotletFlow c₁ 1 one_ne_zero) t
                (fun y ↦ Real.exp (-((y 0) ^ 2 + (y 1) ^ 2)))) 0)| ≤ C * |t| ^ 3) := by
  let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hc : c₁ ≠ c₂ := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp only [c₁, c₂, Matrix.cons_val_zero] at h0
    norm_num at h0
  have hdiv1 : IsDivFree (rotletField c₁ 1 1) :=
    ⟨(contDiff_rotletField c₁ 1 one_ne_zero).differentiable (by simp),
      fun x ↦ div_rotletField_eq_zero c₁ 1 one_ne_zero x⟩
  have hdiv2 : IsDivFree (rotletField c₂ 1 1) :=
    ⟨(contDiff_rotletField c₂ 1 one_ne_zero).differentiable (by simp),
      fun x ↦ div_rotletField_eq_zero c₂ 1 one_ne_zero x⟩
  have hgauss : ContDiff ℝ 3 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-((y 0) ^ 2 + (y 1) ^ 2))) :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.pow 2)).neg.exp).of_le le_top
  exact ⟨hdiv1, hdiv2, lieBracket_rotletField_ne_zero hc one_ne_zero one_ne_zero one_ne_zero,
    rotletFlows_not_commute hc one_ne_zero one_ne_zero one_ne_zero,
    twoRotlet_pfDensity_symm_splitting_le one_ne_zero hgauss 0 zero_le_one⟩

end BenchmarkSplitting

end Papers.arxiv_2511_07832
