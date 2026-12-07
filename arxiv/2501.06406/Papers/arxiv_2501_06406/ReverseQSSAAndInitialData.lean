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

public import Papers.arxiv_2501_06406.PerturbationReductions
public import PaperLib.Analysis.ODE.CompactExit

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Reverse QSSA, Fast Fibers, and Modified Initial Data

Formalization of Section 4.2 (rQSSA perturbation splitting, transcritical bifurcation
non-manifoldness, and Fenichel reductions), fast fibers and modified initial data (Appendix F),
and source discrepancy counterexamples for Srivastava, Eilertsen, Booth, and Schnell, *"Accuracy
versus
Predominance: Reassessing the validity of the quasi-steady-state approximation"*
(`arXiv:2501.06406v2`):

1. **Section 4.2 (`L840-888`)**: `mmField_eq_rQSSA_splitting`, `erratum_L846_counterexample`,
   `fderiv_rQSSALayerField_bifurcation`, non-submanifoldness and non-normal-hyperbolicity on
   `rQSSACriticalSet` / `rQSSACriticalSetNonneg`, normal hyperbolicity and Fenichel reductions
   `\eqref{cred}` / `\eqref{sred}` on `rQSSAOpenBranch1` / `rQSSAOpenBranch2`, and
   `sQSSARate_sub_rQSSABranch2Rate`.
2. **Fast fibers & modified initial data (`L906-912`, Appendix F `L1432-1512`)**: conservation of
   `s + c`, global existence/uniqueness on `[0, ∞)` from `(s₀, 0)` with exponential convergence to
   `(s₀ - e₀, e₀)` (`rQSSA_modified_initial_data`) and `(s̃, γ_s(s̃))`
   (`smallK2_fastFiber_convergence` via `appendixF_modifiedInitS_unique`), initial-rate
   discrepancy, and small-`e₀` contrast (`smallE0_init_on_criticalManifold`).
3. **Remaining errata witnesses**: `erratum_appendixF_L1494_counterexample` and
   `erratum_slowp_not_tangent`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_06406

noncomputable section

open Real Set
open scoped Topology

/-! ## Private Spectral, Submanifold, and Fiber-Convergence Helpers -/

private lemma isInvariantSpectralSubspace_span_singleton {V : Type*} [AddCommGroup V]
    [Module ℝ V] (L : V →ₗ[ℝ] V) {w₀ : V} {μ : ℝ} (hμ : μ ≠ 0) (hLw : L w₀ = μ • w₀) :
    Dynamics.IsInvariantSpectralSubspace L (Submodule.span ℝ {w₀}) {z : ℂ | z.re ≠ 0} := by
  let W : Submodule ℝ V := Submodule.span ℝ {w₀}
  have hW : ∀ w ∈ W, L w ∈ W := by
    rintro w hw; obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, hLw]; exact W.smul_mem r (W.smul_mem μ (Submodule.subset_span rfl))
  refine ⟨hW, fun z hz ↦ ?_⟩
  have hrest : L.restrict hW = μ • (LinearMap.id : ↥W →ₗ[ℝ] ↥W) := by
    ext ⟨w, hw⟩; obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change L (r • w₀) = μ • (r • w₀); rw [map_smul, hLw, smul_comm]
  have hbc : (L.restrict hW).baseChange ℂ =
      algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ ↥W)) (μ : ℂ) := by
    rw [hrest, LinearMap.baseChange_smul, LinearMap.baseChange_id]
    ext w; simp [Module.algebraMap_end_apply, TensorProduct.smul_tmul']
  rw [Dynamics.mem_complexifiedSpectrum_iff, spectrum.mem_iff, hbc, ← map_sub] at hz
  have hzeq : z = (μ : ℂ) := by_contra fun hne ↦ hz ((Ne.isUnit (sub_ne_zero.mpr hne)).map _)
  rw [hzeq]; change (μ : ℂ).re ≠ 0; rw [Complex.ofReal_re]; exact hμ

private lemma isCompl_span_pair_of_det_ne_zero {v₁ v₂ : ℝ × ℝ}
    (hdet : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0) :
    IsCompl (Submodule.span ℝ {v₁}) (Submodule.span ℝ {v₂}) := by
  let S₁ : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {v₁}
  let S₂ : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {v₂}
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; rintro x ⟨hx₁, hx₂⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx₂
    have h1 : b * v₂.1 = a * v₁.1 := congrArg Prod.fst hb
    have h2 : b * v₂.2 = a * v₁.2 := congrArg Prod.snd hb
    have ha0 : a * (v₁.1 * v₂.2 - v₁.2 * v₂.1) = 0 := by linear_combination v₂.1 * h2 - v₂.2 * h1
    simp [(mul_eq_zero.mp ha0).resolve_right hdet]
  · rw [eq_top_iff]; rintro ⟨x, y⟩ _
    let d := v₁.1 * v₂.2 - v₁.2 * v₂.1
    have hxy : (x, y) = ((x * v₂.2 - y * v₂.1) / d) • v₁ + ((v₁.1 * y - v₁.2 * x) / d) • v₂ := by
      ext <;> dsimp [d] <;> simp only [div_mul_eq_mul_div, ← add_div] <;>
        rw [eq_comm, div_eq_iff hdet] <;> ring
    rw [hxy]; exact Submodule.add_mem_sup (S₁.smul_mem _ (Submodule.subset_span rfl))
      (S₂.smul_mem _ (Submodule.subset_span rfl))

private lemma hasFastSpectralGap_of_eigenvector {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (piProj : V →L[ℝ] U) (ι : U →L[ℝ] V) (L : V →L[ℝ] V) (ν : ℝ) (hν : 0 < ν)
    (hι : ∀ u : U, L (ι u) = 0) (heig : ∀ w ∈ LinearMap.ker piProj.toLinearMap, L w = (-ν) • w) :
    Dynamics.HasFastSpectralGap piProj ι L ν :=
  ⟨hι, fun w hw ↦ by rw [heig w hw]; exact (LinearMap.ker piProj.toLinearMap).smul_mem (-ν) hw,
    hν, fun lam w _ hw ↦ by
      rw [heig w hw, neg_smul, sub_neg_eq_add, ← add_smul, norm_smul,
        Real.norm_of_nonneg (by linarith)]⟩

private lemma not_isCkSubmanifold_of_corner (S : Set (ℝ × ℝ)) (e₀ δ : ℝ)
    (h0 : (0, e₀) ∈ S) (hδ : 0 < δ)
    (h1 : ∀ t ∈ Ico 0 δ, (t, e₀) ∈ S) (h2 : ∀ u ∈ Ico 0 δ, (0, e₀ - u) ∈ S) :
    ¬ Dynamics.IsCkSubmanifold 1 Set.univ S 1 := by
  rintro ⟨_, _, hcharts⟩; obtain ⟨c⟩ := hcharts (0, e₀) h0
  have h1ne : ((1 : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
  have hφ' : HasFDerivAt c.φ (fderiv ℝ c.φ 0) (c.ψ (0, e₀)) := by
    rw [c.ψ_center]
    exact ((c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds c.zero_mem_U)).differentiableAt
      h1ne).hasFDerivAt
  have hψ' := ((c.contDiffOn_ψ.contDiffAt (c.isOpen_W.mem_nhds c.center_mem_W)).differentiableAt
    h1ne).hasFDerivAt
  have hcomp_fderiv := hφ'.comp (0, e₀) hψ'
  have hIco : Ico (0 : ℝ) δ ∈ 𝓝[Ici (0 : ℝ)] 0 := by
    rw [← Ici_inter_Iio]; exact inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hδ)
  have hray : ∀ {γ : ℝ → ℝ × ℝ} {w : ℝ × ℝ}, γ 0 = (0, e₀) → HasDerivAt γ w 0 →
      (∀ t ∈ Ico 0 δ, γ t ∈ S) → (fderiv ℝ c.φ 0) ((fderiv ℝ c.ψ (0, e₀)) w) = w := by
    intro γ w hγ0 hγd hγS
    have hγW : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, γ t ∈ c.W :=
      nhdsWithin_le_nhds (hγd.continuousAt.eventually
        (c.isOpen_W.mem_nhds (hγ0.symm ▸ c.center_mem_W)))
    have hγ_eq : γ =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun t ↦ c.φ (c.ψ (γ t)) := by
      filter_upwards [hIco, hγW] with t ht htW; exact (c.right_inv (γ t) ⟨hγS t ht, htW⟩).symm
    have hcomp' : HasFDerivAt (fun p ↦ c.φ (c.ψ p))
        ((fderiv ℝ c.φ 0).comp (fderiv ℝ c.ψ (0, e₀))) (γ 0) := hγ0.symm ▸ hcomp_fderiv
    have hd : HasDerivWithinAt γ ((fderiv ℝ c.φ 0) ((fderiv ℝ c.ψ (0, e₀)) w)) (Ici 0) 0 :=
      (hcomp'.comp_hasDerivAt 0 hγd).hasDerivWithinAt.congr_of_eventuallyEq hγ_eq
        (by simp [hγ0, c.ψ_center, c.φ_zero])
    exact UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) hd hγd.hasDerivWithinAt
  have hγ1 : HasDerivAt (fun t : ℝ ↦ (t, e₀)) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 e₀)
  have hγ2' : HasDerivAt (fun u : ℝ ↦ ((0 : ℝ), e₀ - u)) (0, 0 - 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_const 0 e₀).sub (hasDerivAt_id 0))
  have hr1 := hray rfl hγ1 h1; have hr2 := hray (by simp) (by simpa using hγ2') h2
  let u₁ : Fin 1 → ℝ := fderiv ℝ c.ψ (0, e₀) (1, 0)
  let u₂ : Fin 1 → ℝ := fderiv ℝ c.ψ (0, e₀) (0, -1)
  have hcolin : u₂ 0 • u₁ = u₁ 0 • u₂ := by ext i; fin_cases i; simp [mul_comm]
  have himg := congrArg (fderiv ℝ c.φ 0) hcolin; rw [map_smul, map_smul, hr1, hr2] at himg
  have hu₁ : u₁ = 0 := by
    ext i; fin_cases i
    have hs : (0 : ℝ) = -(u₁ 0) := by simpa [Prod.smul_snd] using congrArg Prod.snd himg
    exact neg_eq_zero.mp hs.symm
  rw [show (fderiv ℝ c.ψ (0, e₀)) (1, 0) = u₁ from rfl, hu₁, map_zero] at hr1
  exact absurd (congrArg Prod.fst hr1) (by simp)

private lemma sum_eq_of_hasDerivWithinAt_add_eq_zero {v : ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0I : (0 : ℝ) ∈ I) (hv : ∀ p : ℝ × ℝ, (v p).1 + (v p).2 = 0)
    {x : ℝ → ℝ × ℝ} (hx : ∀ t ∈ I, HasDerivWithinAt x (v (x t)) I t)
    {t : ℝ} (htI : t ∈ I) (ht0 : 0 ≤ t) : (x t).1 + (x t).2 = (x 0).1 + (x 0).2 := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfc : ContinuousOn (fun u ↦ L (x u)) I := fun u hu ↦
    L.continuous.continuousAt.comp_continuousWithinAt (hx u hu).continuousWithinAt
  have hfd : ∀ u ∈ interior I, HasDerivWithinAt (fun u ↦ L (x u)) 0 (interior I) u :=
    fun u hu ↦ by
      have hd := (L.hasFDerivAt.comp_hasDerivWithinAt u (hx u (interior_subset hu))).mono
        interior_subset
      rwa [show L (v (x u)) = 0 from hv (x u)] at hd
  exact le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos hI hfc hfd (fun _ _ ↦ le_rfl) h0I htI ht0)
    (monotoneOn_of_hasDerivWithinAt_nonneg hI hfc hfd (fun _ _ ↦ le_rfl) h0I htI ht0)

private lemma localODESol_snd_mem_Icc_of_invariant {v : ℝ × ℝ → ℝ × ℝ}
    {k₁ km₁ e₀ s₀ r T : ℝ} (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (he₀ : 0 ≤ e₀) (hs₀ : 0 ≤ s₀)
    (hr0 : 0 ≤ r) (hroot : k₁ * (e₀ - r) * (s₀ - r) - km₁ * r = 0)
    (hv_eq : ∀ p : ℝ × ℝ, p.1 + p.2 = s₀ →
      (v p).2 = k₁ * (e₀ - p.2) * (s₀ - p.2) - km₁ * p.2)
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsLocalForwardODESol v Set.univ (s₀, 0) T x)
    (hinv : ∀ t ∈ Icc 0 T, (x t).1 + (x t).2 = s₀) :
    ∀ t ∈ Icc 0 T, 0 ≤ (x t).2 ∧ (x t).2 ≤ r := by
  let c : ℝ → ℝ := fun t ↦ (x t).2
  have hc_cont : ContinuousOn c (Icc 0 T) := continuous_snd.comp_continuousOn hx.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  let M : ℝ := max r (max B 0)
  have hM_nn : 0 ≤ M := le_max_of_le_right (le_max_right _ _)
  have hcM : ∀ t ∈ Icc 0 T, |c t| ≤ M := fun t ht ↦
    (hB t ht).trans ((le_max_left _ _).trans (le_max_right _ _))
  let cl : ℝ → ℝ := fun u ↦ max (-M) (min M u)
  have hcl_bd : ∀ u, -M ≤ cl u ∧ cl u ≤ M := fun u ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl_id : ∀ {u}, -M ≤ u → u ≤ M → cl u = u := fun h1 h2 ↦ by
    dsimp [cl]; rw [min_eq_right h2, max_eq_right h1]
  have hcl_lip : ∀ u v : ℝ, |cl u - cl v| ≤ |u - v| := by
    have hhalf : ∀ u v : ℝ, cl u ≤ cl v + |u - v| := fun u v ↦ by
      have hmin : min M u ≤ min M v + |u - v| := by
        by_cases hv : M ≤ v
        · rw [min_eq_left hv]; linarith [min_le_left M u, abs_nonneg (u - v)]
        · rw [min_eq_right (le_of_not_ge hv)]; linarith [min_le_right M u, le_abs_self (u - v)]
      exact max_le (by linarith [(hcl_bd v).1, abs_nonneg (u - v)])
        (by linarith [le_max_right (-M) (min M v)])
    intro u v; rw [abs_le]
    exact ⟨by linarith [hhalf v u, abs_sub_comm u v], by linarith [hhalf u v]⟩
  let f : ℝ → ℝ := fun u ↦ k₁ * (e₀ - u) * (s₀ - u) - km₁ * u
  let F : ℝ → ℝ → ℝ := fun _ u ↦ f (cl u)
  let K : ℝ := k₁ * (2 * M + e₀ + s₀) + km₁
  have hK : 0 ≤ K := by positivity
  have hF_lip : ∀ t ∈ Ioo 0 T, ∀ y₁ y₂, y₂ ≤ y₁ → F t y₁ - F t y₂ ≤ K * (y₁ - y₂) := by
    intro _ _ y₁ y₂ hy; obtain ⟨h1a, h1b⟩ := hcl_bd y₁; obtain ⟨h2a, h2b⟩ := hcl_bd y₂
    have hfac : f (cl y₁) - f (cl y₂) =
        (cl y₁ - cl y₂) * (k₁ * (cl y₁ + cl y₂ - (e₀ + s₀)) - km₁) := by dsimp [f]; ring
    have hcb : |k₁ * (cl y₁ + cl y₂ - (e₀ + s₀)) - km₁| ≤ K := by
      have h1 := abs_sub (k₁ * (cl y₁ + cl y₂ - (e₀ + s₀))) km₁
      rw [abs_mul, abs_of_nonneg hk₁, abs_of_nonneg hkm₁] at h1
      have h2 : |cl y₁ + cl y₂ - (e₀ + s₀)| ≤ 2 * M + e₀ + s₀ := by
        rw [abs_le]; constructor <;> linarith
      dsimp [K]; nlinarith
    have habs : |F 0 y₁ - F 0 y₂| ≤ K * |y₁ - y₂| := by
      change |f (cl y₁) - f (cl y₂)| ≤ K * |y₁ - y₂|; rw [hfac, abs_mul]
      exact (mul_le_mul (hcl_lip y₁ y₂) hcb (abs_nonneg _) (abs_nonneg _)).trans_eq
        (mul_comm _ _)
    rw [abs_of_nonneg (sub_nonneg.mpr hy)] at habs; exact (le_abs_self _).trans habs
  have hc_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt c (F t (c t)) t := fun t ht ↦ by
    have hc' := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)
    have htIcc := Ioo_subset_Icc_self ht
    have hct := hcl_id (by linarith [(abs_le.mp (hcM t htIcc)).1]) (abs_le.mp (hcM t htIcc)).2
    rwa [show F t (c t) = (v (x t)).2 by dsimp [F, f]; rw [hct, hv_eq (x t) (hinv t htIcc)]]
  have hc0 : c 0 = 0 := by simp [c, hx.apply_zero]
  exact fun t ht ↦
    ⟨ODE.ode_comparison_le_of_le hK continuousOn_const hc_cont (fun t _ ↦ hasDerivAt_const t 0)
        hc_deriv hF_lip (fun _ _ ↦ by
          dsimp [F, f]; rw [hcl_id (by linarith) hM_nn]; nlinarith [mul_nonneg hk₁ he₀])
        (fun _ _ ↦ le_rfl) (by linarith) t ht,
      ODE.ode_comparison_le_of_le hK hc_cont continuousOn_const hc_deriv
        (fun t _ ↦ hasDerivAt_const t r) hF_lip (fun _ _ ↦ le_rfl)
        (fun _ _ ↦ by dsimp [F, f]; rw [hcl_id (by linarith) (le_max_left _ _), hroot])
        (by linarith) t ht⟩

private lemma fastFiber_global_convergence_of_quadratic {v : ℝ × ℝ → ℝ × ℝ}
    {k₁ km₁ e₀ s₀ cLim α : ℝ} (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (he₀ : 0 ≤ e₀)
    (hs₀ : 0 ≤ s₀) (hcLim_pos : 0 < cLim) (hcLim_le : cLim ≤ s₀) (hα : 0 < α)
    (hv_lip : LocallyLipschitzOn Set.univ v) (hv_sum : ∀ p : ℝ × ℝ, (v p).1 + (v p).2 = 0)
    (hv_eq : ∀ p : ℝ × ℝ, p.1 + p.2 = s₀ → (v p).2 = k₁ * (e₀ - p.2) * (s₀ - p.2) - km₁ * p.2)
    (hroot : k₁ * (e₀ - cLim) * (s₀ - cLim) - km₁ * cLim = 0)
    (hdecay : ∀ c : ℝ, 0 ≤ c → c ≤ cLim →
      -(k₁ * (e₀ - c) * (s₀ - c) - km₁ * c) ≤ -α * (cLim - c)) :
    ∃ x : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol v Set.univ (s₀, 0) x ∧
        (∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol v Set.univ (s₀, 0) y → EqOn y x (Ici 0)) ∧
        (∀ t ≥ 0, (x t).1 + (x t).2 = s₀ ∧ 0 ≤ (x t).1 ∧ 0 ≤ (x t).2 ∧ (x t).2 ≤ cLim ∧
          cLim - (x t).2 ≤ cLim * Real.exp (-α * t)) ∧
        Filter.Tendsto x Filter.atTop (𝓝 (s₀ - cLim, cLim)) := by
  let K : Set (ℝ × ℝ) := Icc 0 s₀ ×ˢ Icc 0 s₀
  have htrap : ∀ T ≥ 0, ∀ y : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol v Set.univ (s₀, 0) T y → ∀ t ∈ Icc 0 T, y t ∈ K := by
    intro T hT y hy t ht
    have hinv : ∀ u ∈ Icc 0 T, (y u).1 + (y u).2 = s₀ := fun u hu ↦ by
      simpa [hy.apply_zero] using sum_eq_of_hasDerivWithinAt_add_eq_zero (convex_Icc 0 T)
        ⟨le_rfl, hT⟩ hv_sum (fun s hs ↦ hy.hasDerivWithinAt hs) hu hu.1
    have hbd := localODESol_snd_mem_Icc_of_invariant hk₁ hkm₁ he₀ hs₀ hcLim_pos.le hroot
      hv_eq hy hinv t ht
    have hsum := hinv t ht; have hle := hbd.2.trans hcLim_le
    exact ⟨⟨by linarith, by linarith [hbd.1]⟩, ⟨hbd.1, hle⟩⟩
  obtain ⟨x, hx, _, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ hv_lip (isCompact_Icc.prod isCompact_Icc) (subset_univ K)
    ⟨⟨hs₀, le_rfl⟩, ⟨le_rfl, hs₀⟩⟩ htrap
  have hinv_all : ∀ u ≥ 0, (x u).1 + (x u).2 = s₀ := fun u hu ↦ by
    simpa [hx.apply_zero] using sum_eq_of_hasDerivWithinAt_add_eq_zero (convex_Ici 0) le_rfl
      hv_sum (fun s hs ↦ hx.hasDerivWithinAt hs) hu hu
  have hbd_all : ∀ u ≥ 0, 0 ≤ (x u).2 ∧ (x u).2 ≤ cLim := fun u hu ↦
    localODESol_snd_mem_Icc_of_invariant hk₁ hkm₁ he₀ hs₀ hcLim_pos.le hroot hv_eq
      (hx.restrict_Icc hu) (fun _ hs ↦ hinv_all _ hs.1) u ⟨hu, le_rfl⟩
  let V : ℝ → ℝ := fun t ↦ cLim - (x t).2
  have hV_cont : ContinuousOn V (Ici 0) :=
    continuousOn_const.sub (continuous_snd.comp_continuousOn hx.continuousOn)
  have hVd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt V (-(v (x u)).2) (Ici u) u := fun u hu ↦
    ((hasDerivWithinAt_const u (Ici u) cLim).sub
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
        (hx.hasDerivWithinAt_Ici hu))).congr_deriv (by simp)
  have hle : ∀ u ∈ Ici (0 : ℝ), -(v (x u)).2 ≤ -α * V u := fun u hu ↦ by
    rw [hv_eq (x u) (hinv_all u hu)]; exact hdecay (x u).2 (hbd_all u hu).1 (hbd_all u hu).2
  have hexp : ∀ t ≥ 0, (x t).1 + (x t).2 = s₀ ∧ 0 ≤ (x t).1 ∧ 0 ≤ (x t).2 ∧ (x t).2 ≤ cLim ∧
      cLim - (x t).2 ≤ cLim * Real.exp (-α * t) := fun t ht ↦ by
    obtain ⟨hc_nn, hc_le⟩ := hbd_all t ht; have hsum := hinv_all t ht
    have hdec := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hVd hle ht
    rw [show V 0 = cLim by simp [V, hx.apply_zero], sub_zero] at hdec
    exact ⟨hsum, by linarith [hc_le.trans hcLim_le], hc_nn, hc_le, hdec⟩
  refine ⟨x, hx, huniq, hexp, ?_⟩
  have hlim_exp : Filter.Tendsto (fun t : ℝ ↦ cLim * Real.exp (-α * t)) Filter.atTop (𝓝 0) := by
    have h1 := tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) Filter.tendsto_id)
    simpa using h1.const_mul cLim
  have hlim_diff : Filter.Tendsto (fun t : ℝ ↦ cLim - (x t).2) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ sub_nonneg.mpr (hexp t ht).2.2.2.1⟩)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hexp t ht).2.2.2.2⟩)
  have hlim_c : Filter.Tendsto (fun t : ℝ ↦ (x t).2) Filter.atTop (𝓝 cLim) := by
    simpa using (tendsto_const_nhds (x := cLim)).sub hlim_diff
  have hlim_s : Filter.Tendsto (fun t : ℝ ↦ (x t).1) Filter.atTop (𝓝 (s₀ - cLim)) :=
    ((tendsto_const_nhds (x := s₀)).sub hlim_c).congr'
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by linarith [(hexp t ht).1]⟩)
  exact (hlim_s.prodMk_nhds hlim_c).congr (fun _ ↦ Prod.mk.eta)

/-! ## Part 1: Section 4.2 Repaired rQSSA Splitting, Transcritical Bifurcation,
and Fenichel Reductions (`L840-888`) -/

/-- Layer vector field $f_0(s, c) = (-k_1(e_0 - c)s, k_1(e_0 - c)s)$ for the reverse QSSA in
Section 4.2 (`L840-848`). -/
def rQSSALayerField (k₁ e₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-k₁ * (e₀ - p.2) * p.1, k₁ * (e₀ - p.2) * p.1)
/-- Defining equality for `rQSSALayerField`. -/
theorem rQSSALayerField_def (k₁ e₀ : ℝ) :
    rQSSALayerField k₁ e₀ = fun p ↦ (-k₁ * (e₀ - p.2) * p.1, k₁ * (e₀ - p.2) * p.1) := by rfl
/-- Pointwise evaluation of `rQSSALayerField`. -/
@[simp, grind =]
theorem rQSSALayerField_apply (k₁ e₀ : ℝ) (p : ℝ × ℝ) :
    rQSSALayerField k₁ e₀ p = (-k₁ * (e₀ - p.2) * p.1, k₁ * (e₀ - p.2) * p.1) := by rfl

/-- First-order perturbation vector field $f_1(s, c) = (\widehat{k}_{-1} c,
-(\widehat{k}_{-1} + \widehat{k}_2) c)$ for the reverse QSSA ($k_{-1} = \varepsilon
\widehat{k}_{-1}$, $k_2 = \varepsilon \widehat{k}_2$). -/
def rQSSAPerturbField (km₁Hat k₂Hat : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (km₁Hat * p.2, -(km₁Hat + k₂Hat) * p.2)
/-- Defining equality for `rQSSAPerturbField`. -/
theorem rQSSAPerturbField_def (km₁Hat k₂Hat : ℝ) :
    rQSSAPerturbField km₁Hat k₂Hat = fun p ↦ (km₁Hat * p.2, -(km₁Hat + k₂Hat) * p.2) := by rfl
/-- Pointwise evaluation of `rQSSAPerturbField`. -/
@[simp, grind =]
theorem rQSSAPerturbField_apply (km₁Hat k₂Hat : ℝ) (p : ℝ × ℝ) :
    rQSSAPerturbField km₁Hat k₂Hat p = (km₁Hat * p.2, -(km₁Hat + k₂Hat) * p.2) := by rfl

/-- Exact TFPV layer splitting of `mmField` at $k_{-1} = \varepsilon \widehat{k}_{-1}$ and
$k_2 = \varepsilon \widehat{k}_2$ in Section 4.2. -/
theorem mmField_eq_rQSSA_splitting (k₁ ε km₁Hat k₂Hat e₀ : ℝ) (p : ℝ × ℝ) :
    mmField k₁ (ε * km₁Hat) (ε * k₂Hat) e₀ p =
      rQSSALayerField k₁ e₀ p + ε • rQSSAPerturbField km₁Hat k₂Hat p := by
  ext <;> simp [mmField_apply] <;> ring

/-- Literal compiled vector field from `L845-846` of the preprint, omitting the factor $c$ in the
linear decay terms $-\varepsilon \widehat{k}_{-1} - \varepsilon \widehat{k}_2$ of $\dot{c}$. -/
def rQSSABuggyField (k₁ ε km₁Hat k₂Hat e₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-k₁ * (e₀ - p.2) * p.1 + ε * km₁Hat * p.2,
    k₁ * (e₀ - p.2) * p.1 - ε * km₁Hat - ε * k₂Hat)
/-- Defining equality for `rQSSABuggyField`. -/
theorem rQSSABuggyField_def (k₁ ε km₁Hat k₂Hat e₀ : ℝ) :
    rQSSABuggyField k₁ ε km₁Hat k₂Hat e₀ = fun p ↦
      (-k₁ * (e₀ - p.2) * p.1 + ε * km₁Hat * p.2,
        k₁ * (e₀ - p.2) * p.1 - ε * km₁Hat - ε * k₂Hat) := by rfl
/-- Pointwise evaluation of `rQSSABuggyField`. -/
@[simp, grind =]
theorem rQSSABuggyField_apply (k₁ ε km₁Hat k₂Hat e₀ : ℝ) (p : ℝ × ℝ) :
    rQSSABuggyField k₁ ε km₁Hat k₂Hat e₀ p =
      (-k₁ * (e₀ - p.2) * p.1 + ε * km₁Hat * p.2,
        k₁ * (e₀ - p.2) * p.1 - ε * km₁Hat - ε * k₂Hat) := by rfl

/-- Counterexample witnessing the missing factor $c$ in `L846`:
`rQSSABuggyField 1 1 1 1 1 (0, 0)` equals `(0, -2) ≠ (0, 0) = mmField 1 1 1 1 (0, 0)`, and for all
$\varepsilon, \widehat{k}_{-1}, \widehat{k}_2 > 0$,
`(rQSSABuggyField ... (s, 0)).2 < mmDc ... (s, 0)`. -/
theorem erratum_L846_counterexample :
    rQSSABuggyField 1 1 1 1 1 (0, 0) = (0, -2) ∧
      mmField 1 1 1 1 (0, 0) = (0, 0) ∧
      rQSSABuggyField 1 1 1 1 1 (0, 0) ≠ mmField 1 1 1 1 (0, 0) ∧
      ∀ {k₁ ε km₁Hat k₂Hat e₀ s : ℝ}, 0 < ε → 0 < km₁Hat → 0 < k₂Hat →
        (rQSSABuggyField k₁ ε km₁Hat k₂Hat e₀ (s, 0)).2 <
          mmDc k₁ (ε * km₁Hat) (ε * k₂Hat) e₀ (s, 0) ∧
          (rQSSABuggyField k₁ ε km₁Hat k₂Hat e₀ (0, 0)).2 = -ε * (km₁Hat + k₂Hat) ∧
          (rQSSABuggyField k₁ ε km₁Hat k₂Hat e₀ (0, 0)).2 < 0 := by
  refine ⟨by norm_num [rQSSABuggyField_apply], by simp [mmField_apply],
    fun h ↦ by
      have := congrArg Prod.snd h; norm_num [rQSSABuggyField_apply, mmField_apply] at this,
    fun hε hkm₁ hk₂ ↦ ?_⟩
  simp only [rQSSABuggyField_apply, mmDc_apply, sub_zero, mul_zero]
  exact ⟨by linarith [mul_pos hε (add_pos hkm₁ hk₂)], by ring,
    by nlinarith [mul_pos hε (add_pos hkm₁ hk₂)]⟩

/-- Full critical set $S_0 = \{(s, c) \in \mathbb{R}^2 : s = 0 \lor c = e_0\}$ of
`rQSSALayerField`. -/
def rQSSACriticalSet (e₀ : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = e₀}
/-- Defining equality for `rQSSACriticalSet`. -/
theorem rQSSACriticalSet_def (e₀ : ℝ) :
    rQSSACriticalSet e₀ = {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = e₀} := by rfl
/-- Membership characterization for `rQSSACriticalSet`. -/
@[simp, grind =]
theorem mem_rQSSACriticalSet_iff {e₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ rQSSACriticalSet e₀ ↔ p.1 = 0 ∨ p.2 = e₀ := by rfl

/-- Equilibrium characterization `rQSSALayerField k₁ e₀ p = (0, 0) ↔ p ∈ rQSSACriticalSet e₀`
when $k_1 \ne 0$. -/
theorem rQSSALayerField_eq_zero_iff {k₁ e₀ : ℝ} (hk₁ : k₁ ≠ 0) (p : ℝ × ℝ) :
    rQSSALayerField k₁ e₀ p = (0, 0) ↔ p ∈ rQSSACriticalSet e₀ := by
  rw [rQSSALayerField_apply, Prod.mk.injEq, mem_rQSSACriticalSet_iff]
  refine ⟨fun ⟨_, h2⟩ ↦ ?_, fun h ↦ by rcases h with h | h <;> simp [h]⟩
  rcases mul_eq_zero.mp h2 with h | hp1
  · exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk₁)).symm
  · exact Or.inl hp1

/-- Nonnegative-orthant critical set $S_0 \cap \mathbb{R}^2_{\ge 0}$ for the reverse QSSA. -/
def rQSSACriticalSetNonneg (e₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (p.1 = 0 ∨ p.2 = e₀)}
/-- Defining equality for `rQSSACriticalSetNonneg`. -/
theorem rQSSACriticalSetNonneg_def (e₀ : ℝ) :
    rQSSACriticalSetNonneg e₀ = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (p.1 = 0 ∨ p.2 = e₀)} := by rfl
/-- Membership characterization for `rQSSACriticalSetNonneg`. -/
@[simp, grind =]
theorem mem_rQSSACriticalSetNonneg_iff {e₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ rQSSACriticalSetNonneg e₀ ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (p.1 = 0 ∨ p.2 = e₀) := by rfl

/-- Compact vertical branch $S_0^{(1)} = \{(0, c) : 0 \le c \le e_0 - \zeta_1\}$ (`L857`). -/
def rQSSABranch1 (e₀ ζ₁ : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Icc 0 (e₀ - ζ₁)}
/-- Defining equality for `rQSSABranch1`. -/
theorem rQSSABranch1_def (e₀ ζ₁ : ℝ) :
    rQSSABranch1 e₀ ζ₁ = {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Icc 0 (e₀ - ζ₁)} := by rfl
/-- Membership characterization for `rQSSABranch1`. -/
@[simp, grind =]
theorem mem_rQSSABranch1_iff {e₀ ζ₁ : ℝ} {p : ℝ × ℝ} :
    p ∈ rQSSABranch1 e₀ ζ₁ ↔ p.1 = 0 ∧ p.2 ∈ Icc 0 (e₀ - ζ₁) := by rfl
/-- Compactness of `rQSSABranch1`. -/
theorem isCompact_rQSSABranch1 (e₀ ζ₁ : ℝ) : IsCompact (rQSSABranch1 e₀ ζ₁) := by
  rw [show rQSSABranch1 e₀ ζ₁ = (fun c : ℝ ↦ (0, c)) '' Icc 0 (e₀ - ζ₁) by
    ext ⟨s, c⟩; simp [and_comm, eq_comm]]
  exact isCompact_Icc.image (continuous_const.prodMk continuous_id)

/-- Compact horizontal branch $S_0^{(2)} = \{(s, e_0) : \zeta_2 \le s \le s_0\}$ (`L858`). -/
def rQSSABranch2 (e₀ ζ₂ s₀ : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = e₀ ∧ p.1 ∈ Icc ζ₂ s₀}
/-- Defining equality for `rQSSABranch2`. -/
theorem rQSSABranch2_def (e₀ ζ₂ s₀ : ℝ) :
    rQSSABranch2 e₀ ζ₂ s₀ = {p : ℝ × ℝ | p.2 = e₀ ∧ p.1 ∈ Icc ζ₂ s₀} := by rfl
/-- Membership characterization for `rQSSABranch2`. -/
@[simp, grind =]
theorem mem_rQSSABranch2_iff {e₀ ζ₂ s₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ rQSSABranch2 e₀ ζ₂ s₀ ↔ p.2 = e₀ ∧ p.1 ∈ Icc ζ₂ s₀ := by rfl
/-- Compactness of `rQSSABranch2`. -/
theorem isCompact_rQSSABranch2 (e₀ ζ₂ s₀ : ℝ) : IsCompact (rQSSABranch2 e₀ ζ₂ s₀) := by
  rw [show rQSSABranch2 e₀ ζ₂ s₀ = (fun s : ℝ ↦ (s, e₀)) '' Icc ζ₂ s₀ by
    ext ⟨s, c⟩; simp [and_comm, eq_comm]]
  exact isCompact_Icc.image (continuous_id.prodMk continuous_const)

/-- Open vertical submanifold extension $\{(0, c) : c < e_0\}$ containing `rQSSABranch1`. -/
def rQSSAOpenBranch1 (e₀ : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0 ∧ p.2 < e₀}
/-- Defining equality for `rQSSAOpenBranch1`. -/
theorem rQSSAOpenBranch1_def (e₀ : ℝ) :
    rQSSAOpenBranch1 e₀ = {p : ℝ × ℝ | p.1 = 0 ∧ p.2 < e₀} := by rfl
/-- Membership characterization for `rQSSAOpenBranch1`. -/
@[simp, grind =]
theorem mem_rQSSAOpenBranch1_iff {e₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ rQSSAOpenBranch1 e₀ ↔ p.1 = 0 ∧ p.2 < e₀ := by rfl
/-- Containment `rQSSABranch1 e₀ ζ₁ ⊆ rQSSAOpenBranch1 e₀` whenever `0 < ζ₁`. -/
theorem rQSSABranch1_subset_open {e₀ ζ₁ : ℝ} (hζ₁ : 0 < ζ₁) :
    rQSSABranch1 e₀ ζ₁ ⊆ rQSSAOpenBranch1 e₀ := fun _ ⟨hp1, hp2⟩ ↦ ⟨hp1, by linarith [hp2.2]⟩

/-- Open horizontal submanifold extension $\{(s, e_0) : s > 0\}$ containing `rQSSABranch2`. -/
def rQSSAOpenBranch2 (e₀ : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.2 = e₀}
/-- Defining equality for `rQSSAOpenBranch2`. -/
theorem rQSSAOpenBranch2_def (e₀ : ℝ) :
    rQSSAOpenBranch2 e₀ = {p : ℝ × ℝ | 0 < p.1 ∧ p.2 = e₀} := by rfl
/-- Membership characterization for `rQSSAOpenBranch2`. -/
@[simp, grind =]
theorem mem_rQSSAOpenBranch2_iff {e₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ rQSSAOpenBranch2 e₀ ↔ 0 < p.1 ∧ p.2 = e₀ := by rfl
/-- Containment `rQSSABranch2 e₀ ζ₂ s₀ ⊆ rQSSAOpenBranch2 e₀` whenever `0 < ζ₂`. -/
theorem rQSSABranch2_subset_open {e₀ ζ₂ s₀ : ℝ} (hζ₂ : 0 < ζ₂) :
    rQSSABranch2 e₀ ζ₂ s₀ ⊆ rQSSAOpenBranch2 e₀ := fun _ ⟨hp2, hp1⟩ ↦ ⟨by linarith [hp1.1], hp2⟩

private lemma hasFDerivAt_rQSSALayerField (k₁ e₀ s c : ℝ) :
    HasFDerivAt (rQSSALayerField k₁ e₀)
      (((-k₁ * (e₀ - c)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (k₁ * s) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((k₁ * (e₀ - c)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-k₁ * s) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (s, c) := by
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (s, c))
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (s, c))
  have hsub : HasFDerivAt (fun p : ℝ × ℝ ↦ -k₁ * (e₀ - p.2))
      (k₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, c) :=
    (((hasFDerivAt_const e₀ (s, c)).sub hsnd).const_mul (-k₁)).congr_fderiv (by ext <;> simp)
  have hprod : HasFDerivAt (fun p : ℝ × ℝ ↦ (-k₁ * (e₀ - p.2)) * p.1)
      ((-k₁ * (e₀ - c)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (k₁ * s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, c) :=
    (hsub.mul hfst).congr_fderiv (by ext <;> [simp; (simp; ring)])
  exact (hprod.prodMk (hprod.neg.congr_fderiv (by ext <;> simp))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by simp [rQSSALayerField_apply])

/-- At the transcritical bifurcation point `(0, e₀)`, the Jacobian of `rQSSALayerField` vanishes
identically (`L878`). -/
theorem fderiv_rQSSALayerField_bifurcation (k₁ e₀ : ℝ) :
    fderiv ℝ (rQSSALayerField k₁ e₀) (0, e₀) = 0 := by
  rw [(hasFDerivAt_rQSSALayerField k₁ e₀ 0 e₀).fderiv]; ext <;> simp

/-- The full rQSSA critical set `rQSSACriticalSet e₀` is not a $1$-dimensional $C^1$ submanifold
of $\mathbb{R}^2$ (`L849-852`). -/
theorem not_isCkSubmanifold_rQSSACriticalSet (e₀ : ℝ) :
    ¬ Dynamics.IsCkSubmanifold 1 Set.univ (rQSSACriticalSet e₀) 1 :=
  not_isCkSubmanifold_of_corner (rQSSACriticalSet e₀) e₀ 1 (Or.inr rfl) zero_lt_one
    (fun _ _ ↦ Or.inr rfl) (fun _ _ ↦ Or.inl rfl)

/-- For `0 < e₀`, the nonnegative rQSSA critical set `rQSSACriticalSetNonneg e₀` is not a
$1$-dimensional $C^1$ submanifold of $\mathbb{R}^2$. -/
theorem not_isCkSubmanifold_rQSSACriticalSetNonneg {e₀ : ℝ} (he₀ : 0 < e₀) :
    ¬ Dynamics.IsCkSubmanifold 1 Set.univ (rQSSACriticalSetNonneg e₀) 1 :=
  not_isCkSubmanifold_of_corner (rQSSACriticalSetNonneg e₀) e₀ e₀ ⟨le_rfl, he₀.le, Or.inr rfl⟩ he₀
    (fun _ ht ↦ ⟨ht.1, he₀.le, Or.inr rfl⟩)
    (fun _ hu ↦ ⟨le_rfl, sub_nonneg.mpr hu.2.le, Or.inl rfl⟩)

/-- Consequently, `rQSSACriticalSet e₀` is not a $1$-dimensional normally hyperbolic equilibrium
submanifold for `rQSSALayerField`. -/
theorem not_isNormallyHyperbolicEquilSet_rQSSACriticalSet (k₁ e₀ : ℝ) :
    ¬ Dynamics.IsNormallyHyperbolicEquilSet (rQSSALayerField k₁ e₀) (rQSSACriticalSet e₀) 1 :=
  fun h ↦ not_isCkSubmanifold_rQSSACriticalSet e₀ h.1

/-- Consequently, for `0 < e₀`, `rQSSACriticalSetNonneg e₀` is not a $1$-dimensional normally
hyperbolic equilibrium submanifold for `rQSSALayerField`. -/
theorem not_isNormallyHyperbolicEquilSet_rQSSACriticalSetNonneg (k₁ : ℝ) {e₀ : ℝ} (he₀ : 0 < e₀) :
    ¬ Dynamics.IsNormallyHyperbolicEquilSet (rQSSALayerField k₁ e₀)
      (rQSSACriticalSetNonneg e₀) 1 :=
  fun h ↦ not_isCkSubmanifold_rQSSACriticalSetNonneg he₀ h.1

private lemma isNormallyHyperbolicEquilSet_rQSSA_branch (k₁ e₀ : ℝ)
    (v₀ w₀ : ℝ × ℝ) (U T : Set (ℝ × ℝ))
    (hU : IsOpen U) (hw₀ : w₀ ≠ 0) (hdet : w₀.1 * 1 - w₀.2 * (-1) ≠ 0)
    (hset : ((fun y : ℝ × ℝ ↦ v₀ + y) '' (Submodule.span ℝ {w₀} : Set (ℝ × ℝ))) ∩ U = T)
    (hT : ∀ p ∈ T, rQSSALayerField k₁ e₀ p = (0, 0) ∧ ∃ μ : ℝ, μ < 0 ∧
      (fderiv ℝ (rQSSALayerField k₁ e₀) p).toLinearMap ((-1 : ℝ), (1 : ℝ)) =
        μ • ((-1 : ℝ), (1 : ℝ))) :
    Dynamics.IsNormallyHyperbolicEquilSet (rQSSALayerField k₁ e₀) T 1 := by
  rw [← hset, ← finrank_span_singleton (K := ℝ) hw₀]
  refine Dynamics.isNormallyHyperbolicEquilSet_of_affineSubspace (v₀ := v₀) hU
    (fun p hp ↦ ⟨(hT p (hset ▸ hp)).1,
      (hasFDerivAt_rQSSALayerField k₁ e₀ p.1 p.2).differentiableAt⟩)
    fun p hp ↦ let ⟨_, μ, hμ, heig⟩ := hT p (hset ▸ hp)
      ⟨Submodule.span ℝ {((-1 : ℝ), (1 : ℝ))}, isCompl_span_pair_of_det_ne_zero hdet,
        isInvariantSpectralSubspace_span_singleton
          (fderiv ℝ (rQSSALayerField k₁ e₀) p).toLinearMap hμ.ne heig⟩

/-- Normal hyperbolicity (`Dynamics.IsNormallyHyperbolicEquilSet`) of `rQSSAOpenBranch2` for
`rQSSALayerField` when `0 < k₁`. -/
theorem isNormallyHyperbolicEquilSet_rQSSAOpenBranch2 {k₁ : ℝ} (hk₁ : 0 < k₁) (e₀ : ℝ) :
    Dynamics.IsNormallyHyperbolicEquilSet (rQSSALayerField k₁ e₀) (rQSSAOpenBranch2 e₀) 1 := by
  refine isNormallyHyperbolicEquilSet_rQSSA_branch k₁ e₀ (0, e₀) (1, 0) {p : ℝ × ℝ | 0 < p.1} _
    (continuous_fst.isOpen_preimage _ isOpen_Ioi) (by simp) (by norm_num)
    (by ext ⟨s, c⟩; simp only [mem_inter_iff, mem_image, SetLike.mem_coe,
          Submodule.mem_span_singleton, mem_rQSSAOpenBranch2_iff]
        exact ⟨fun ⟨⟨_, ⟨_, rfl⟩, hst⟩, hsU⟩ ↦ ⟨hsU, by simpa using (congrArg Prod.snd hst).symm⟩,
          fun ⟨hs, hc⟩ ↦ ⟨⟨(s, 0), ⟨s, by simp⟩, by simp [hc]⟩, hs⟩⟩)
    fun ⟨s, c⟩ ⟨hs, hc⟩ ↦ ?_
  dsimp only at hs hc; subst c
  refine ⟨by simp [rQSSALayerField_apply], -(k₁ * s), neg_lt_zero.mpr (mul_pos hk₁ hs), ?_⟩
  rw [(hasFDerivAt_rQSSALayerField k₁ e₀ s e₀).fderiv]; ext <;> simp

/-- Slow tangent inclusion $s \mapsto (s, 0)$ into $T_{(s, e_0)} S_0^{(2)}$. -/
def rQSSABranch2SlowIncl : ℝ →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.inl ℝ ℝ ℝ
/-- Defining equality for `rQSSABranch2SlowIncl`. -/
theorem rQSSABranch2SlowIncl_def : rQSSABranch2SlowIncl = ContinuousLinearMap.inl ℝ ℝ ℝ := by rfl
/-- Pointwise evaluation of `rQSSABranch2SlowIncl`. -/
@[simp, grind =]
theorem rQSSABranch2SlowIncl_apply (u : ℝ) : rQSSABranch2SlowIncl u = (u, 0) := by rfl

/-- Fenichel slow projection $\pi^s(x, y) = x + y$ onto $T_{(s, e_0)} S_0^{(2)}$ along the fast
eigenvector $(-1, 1)$. -/
def rQSSABranch2SlowProj : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
/-- Defining equality for `rQSSABranch2SlowProj`. -/
theorem rQSSABranch2SlowProj_def :
    rQSSABranch2SlowProj =
      ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ := by rfl
/-- Pointwise evaluation of `rQSSABranch2SlowProj`. -/
@[simp, grind =]
theorem rQSSABranch2SlowProj_apply (v : ℝ × ℝ) : rQSSABranch2SlowProj v = v.1 + v.2 := by rfl

/-- `(rQSSABranch2SlowProj, rQSSABranch2SlowIncl)` is an amplitude-equilibrium splitting. -/
theorem isAmplitudeSplitting_rQSSABranch2 :
    Dynamics.IsAmplitudeSplitting rQSSABranch2SlowProj rQSSABranch2SlowIncl := fun _ ↦ by simp

/-- Fast spectral gap of rate $k_1 s > 0$ along `rQSSAOpenBranch2` (`HasFastSpectralGap`). -/
theorem hasFastSpectralGap_rQSSAOpenBranch2 {k₁ s : ℝ} (hk₁ : 0 < k₁) (hs : 0 < s) (e₀ : ℝ) :
    Dynamics.HasFastSpectralGap rQSSABranch2SlowProj rQSSABranch2SlowIncl
      (fderiv ℝ (rQSSALayerField k₁ e₀) (s, e₀)) (k₁ * s) := by
  rw [(hasFDerivAt_rQSSALayerField k₁ e₀ s e₀).fderiv]
  refine hasFastSpectralGap_of_eigenvector _ _ _ _ (mul_pos hk₁ hs) (fun _ ↦ by simp)
    fun w hw ↦ ?_
  have hw2 : w.2 = -w.1 := by have : w.1 + w.2 = 0 := hw; linarith
  ext <;> [simp [hw2]; simp]

/-- Exact Fenichel reduction `\eqref{sred}` on Branch 2: $\varepsilon \iota(\pi^s f_1(s, e_0)) =
(-(\varepsilon \widehat{k}_2) e_0, 0)$. -/
theorem rQSSA_branch2_fenichel_reduction (ε km₁Hat k₂Hat s e₀ : ℝ) :
    ε • rQSSABranch2SlowIncl (rQSSABranch2SlowProj (rQSSAPerturbField km₁Hat k₂Hat (s, e₀))) =
      (-(ε * k₂Hat) * e₀, 0) := by
  simp only [rQSSAPerturbField_apply, rQSSABranch2SlowProj_apply, rQSSABranch2SlowIncl_apply,
    Prod.smul_mk, smul_eq_mul]; ext <;> [ring; simp]

/-- Normal hyperbolicity (`Dynamics.IsNormallyHyperbolicEquilSet`) of `rQSSAOpenBranch1` for
`rQSSALayerField` when `0 < k₁`. -/
theorem isNormallyHyperbolicEquilSet_rQSSAOpenBranch1 {k₁ : ℝ} (hk₁ : 0 < k₁) (e₀ : ℝ) :
    Dynamics.IsNormallyHyperbolicEquilSet (rQSSALayerField k₁ e₀) (rQSSAOpenBranch1 e₀) 1 := by
  refine isNormallyHyperbolicEquilSet_rQSSA_branch k₁ e₀ (0, 0) (0, 1) {p : ℝ × ℝ | p.2 < e₀} _
    (continuous_snd.isOpen_preimage _ isOpen_Iio) (by simp) (by norm_num)
    (by ext ⟨s, c⟩; simp only [mem_inter_iff, mem_image, SetLike.mem_coe,
          Submodule.mem_span_singleton, mem_rQSSAOpenBranch1_iff]
        exact ⟨fun ⟨⟨_, ⟨t, rfl⟩, hst⟩, hcU⟩ ↦
            ⟨by simpa using (congrArg Prod.fst hst).symm, hcU⟩,
          fun ⟨hs, hc⟩ ↦ ⟨⟨(0, c), ⟨c, by simp⟩, by simp [hs]⟩, hc⟩⟩)
    fun ⟨s, c⟩ ⟨hs, hc⟩ ↦ ?_
  dsimp only at hs hc; subst s
  refine ⟨by simp [rQSSALayerField_apply], -(k₁ * (e₀ - c)),
    neg_lt_zero.mpr (mul_pos hk₁ (sub_pos.mpr hc)), ?_⟩
  rw [(hasFDerivAt_rQSSALayerField k₁ e₀ 0 c).fderiv]; ext <;> simp

/-- Slow tangent inclusion $c \mapsto (0, c)$ into $T_{(0, c)} S_0^{(1)}$. -/
def rQSSABranch1SlowIncl : ℝ →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ ℝ
/-- Defining equality for `rQSSABranch1SlowIncl`. -/
theorem rQSSABranch1SlowIncl_def : rQSSABranch1SlowIncl = ContinuousLinearMap.inr ℝ ℝ ℝ := by rfl
/-- Pointwise evaluation of `rQSSABranch1SlowIncl`. -/
@[simp, grind =]
theorem rQSSABranch1SlowIncl_apply (u : ℝ) : rQSSABranch1SlowIncl u = (0, u) := by rfl

/-- Fenichel slow projection $\pi^s(x, y) = x + y$ onto $T_{(0, c)} S_0^{(1)}$ along the fast
eigenvector $(-1, 1)$. -/
def rQSSABranch1SlowProj : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
/-- Defining equality for `rQSSABranch1SlowProj`. -/
theorem rQSSABranch1SlowProj_def :
    rQSSABranch1SlowProj =
      ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ := by rfl
/-- Pointwise evaluation of `rQSSABranch1SlowProj`. -/
@[simp, grind =]
theorem rQSSABranch1SlowProj_apply (v : ℝ × ℝ) : rQSSABranch1SlowProj v = v.1 + v.2 := by rfl

/-- `(rQSSABranch1SlowProj, rQSSABranch1SlowIncl)` is an amplitude-equilibrium splitting. -/
theorem isAmplitudeSplitting_rQSSABranch1 :
    Dynamics.IsAmplitudeSplitting rQSSABranch1SlowProj rQSSABranch1SlowIncl := fun _ ↦ by simp

/-- Fast spectral gap of rate $k_1 (e_0 - c) > 0$ along `rQSSAOpenBranch1`
(`HasFastSpectralGap`). -/
theorem hasFastSpectralGap_rQSSAOpenBranch1 {k₁ e₀ c : ℝ} (hk₁ : 0 < k₁) (hc : c < e₀) :
    Dynamics.HasFastSpectralGap rQSSABranch1SlowProj rQSSABranch1SlowIncl
      (fderiv ℝ (rQSSALayerField k₁ e₀) (0, c)) (k₁ * (e₀ - c)) := by
  rw [(hasFDerivAt_rQSSALayerField k₁ e₀ 0 c).fderiv]
  refine hasFastSpectralGap_of_eigenvector _ _ _ _ (mul_pos hk₁ (sub_pos.mpr hc))
    (fun _ ↦ by simp) fun w hw ↦ ?_
  have hw1 : w.1 = -w.2 := by have : w.1 + w.2 = 0 := hw; linarith
  ext <;> [simp; simp [hw1]]

/-- Exact Fenichel reduction `\eqref{cred}` on Branch 1: $\varepsilon \iota(\pi^s f_1(0, c)) =
(0, -(\varepsilon \widehat{k}_2) c)$. -/
theorem rQSSA_branch1_fenichel_reduction (ε km₁Hat k₂Hat c : ℝ) :
    ε • rQSSABranch1SlowIncl (rQSSABranch1SlowProj (rQSSAPerturbField km₁Hat k₂Hat (0, c))) =
      (0, -(ε * k₂Hat) * c) := by
  simp only [rQSSAPerturbField_apply, rQSSABranch1SlowProj_apply, rQSSABranch1SlowIncl_apply,
    Prod.smul_mk, smul_eq_mul]; ext <;> [simp; ring]

/-- Quantitative rate comparison (`L885-888`) between the standard QSSA rate `sQSSARate` and the
rQSSA Branch 2 rate `-k₂ * e₀`: exact difference $k_2 e_0 K_M / (K_M + s)$ and asymptotic bound
$k_2 e_0 \varepsilon_{RS}^{-1}$ for $e_0 \le s$. -/
theorem sQSSARate_sub_rQSSABranch2Rate {k₁ km₁ k₂ e₀ s : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁)
    (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 ≤ s) :
    sQSSARate k₁ km₁ k₂ e₀ s - (-(k₂ * e₀)) =
        k₂ * e₀ * kmConst k₁ km₁ k₂ / (kmConst k₁ km₁ k₂ + s) ∧
      (e₀ ≤ s →
        |sQSSARate k₁ km₁ k₂ e₀ s - (-(k₂ * e₀))| ≤ k₂ * e₀ * (epsRS k₁ km₁ k₂ e₀)⁻¹) := by
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hden : kmConst k₁ km₁ k₂ + s ≠ 0 := by linarith
  have heq : sQSSARate k₁ km₁ k₂ e₀ s - (-(k₂ * e₀)) =
      k₂ * e₀ * kmConst k₁ km₁ k₂ / (kmConst k₁ km₁ k₂ + s) := by
    rw [sQSSARate_apply]; field_simp; ring
  refine ⟨heq, fun hes ↦ ?_⟩
  rw [heq, abs_of_nonneg (by positivity), epsRS_def, inv_div]
  have hle := div_le_div_of_nonneg_left hkm.le he₀ (by linarith : e₀ ≤ kmConst k₁ km₁ k₂ + s)
  calc k₂ * e₀ * kmConst k₁ km₁ k₂ / (kmConst k₁ km₁ k₂ + s)
      = (k₂ * e₀) * (kmConst k₁ km₁ k₂ / (kmConst k₁ km₁ k₂ + s)) := by ring
    _ ≤ (k₂ * e₀) * (kmConst k₁ km₁ k₂ / e₀) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = k₂ * e₀ * (kmConst k₁ km₁ k₂ / e₀) := by ring

/-! ## Part 2: Fast Fibers and Modified Initial Data (`L906-912`, Appendix F `L1432-1512`) -/

/-- Fast-fiber conservation law `s(t) + c(t) = s(0) + c(0)` along any forward solution of
`rQSSALayerField` on `Ici 0`. -/
theorem rQSSA_fastFiber_invariant {k₁ e₀ : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (rQSSALayerField k₁ e₀ (x t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : (x t).1 + (x t).2 = (x 0).1 + (x 0).2 :=
  sum_eq_of_hasDerivWithinAt_add_eq_zero (convex_Ici 0) le_rfl
    (fun p ↦ by simp [rQSSALayerField_apply]) hx ht ht

/-- Global fast-fiber existence, uniqueness, compact trapping, exponential convergence to the
modified initial condition `(s₀ - e₀, e₀)`, and rate `k₁ * (s₀ - e₀)` for rQSSA starting at
`(s₀, 0)` with `0 < e₀ < s₀` (`L908-912`). -/
theorem rQSSA_modified_initial_data {k₁ e₀ s₀ : ℝ} (hk₁ : 0 < k₁) (he₀ : 0 < e₀) (hs₀ : e₀ < s₀) :
    ∃ x : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (rQSSALayerField k₁ e₀) Set.univ (s₀, 0) x ∧
        (∀ y, ODE.IsGlobalForwardODESol (rQSSALayerField k₁ e₀) Set.univ (s₀, 0) y →
          EqOn y x (Ici 0)) ∧
        (∀ t ≥ 0, (x t).1 + (x t).2 = s₀ ∧ 0 ≤ (x t).1 ∧ 0 ≤ (x t).2 ∧ (x t).2 ≤ e₀ ∧
          e₀ - (x t).2 ≤ e₀ * Real.exp (-k₁ * (s₀ - e₀) * t)) ∧
        Filter.Tendsto x Filter.atTop (𝓝 (s₀ - e₀, e₀)) := by
  have hv_lip : LocallyLipschitzOn Set.univ (rQSSALayerField k₁ e₀) := by
    rw [show rQSSALayerField k₁ e₀ = mmField k₁ 0 0 e₀ by ext p <;> simp [mmField_apply]]
    exact ((contDiff_mmField k₁ 0 0 e₀).of_le le_top).contDiffOn.locallyLipschitzOn convex_univ
  obtain ⟨x, hx, huniq, hbd, hlim⟩ := fastFiber_global_convergence_of_quadratic
    (v := rQSSALayerField k₁ e₀) (k₁ := k₁) (km₁ := 0) (e₀ := e₀) (s₀ := s₀) (cLim := e₀)
    (α := k₁ * (s₀ - e₀)) hk₁.le le_rfl he₀.le (by linarith) he₀ hs₀.le
    (mul_pos hk₁ (sub_pos.mpr hs₀)) hv_lip (fun p ↦ by simp [rQSSALayerField_apply])
    (fun p hp ↦ by rw [rQSSALayerField_apply, ← hp]; ring) (by ring)
    fun c _ hc ↦ by
      have := mul_nonneg (sub_nonneg.mpr hc) (by linarith : 0 ≤ (s₀ - c) - (s₀ - e₀)); nlinarith
  exact ⟨x, hx, huniq, fun t ht ↦ by simpa [neg_mul] using hbd t ht, hlim⟩

/-- Initial-rate discrepancy (`L908-912`) when equipping `sQSSARate` with unmodified `s₀` instead
of the rQSSA modified initial value `s₀ - e₀` (`e₀ < s₀`). -/
theorem sQSSARate_modified_vs_unmodified_rQSSA {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : e₀ < s₀) :
    sQSSARate k₁ km₁ k₂ e₀ s₀ < sQSSARate k₁ km₁ k₂ e₀ (s₀ - e₀) ∧
      sQSSARate k₁ km₁ k₂ e₀ (s₀ - e₀) < 0 ∧
      sQSSARate k₁ km₁ k₂ e₀ (s₀ - e₀) - sQSSARate k₁ km₁ k₂ e₀ s₀ =
        k₂ * e₀ ^ 2 * kmConst k₁ km₁ k₂ /
          ((kmConst k₁ km₁ k₂ + (s₀ - e₀)) * (kmConst k₁ km₁ k₂ + s₀)) := by
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hd1 : 0 < kmConst k₁ km₁ k₂ + (s₀ - e₀) := by linarith
  have hd2 : 0 < kmConst k₁ km₁ k₂ + s₀ := by linarith
  have hdiff : sQSSARate k₁ km₁ k₂ e₀ (s₀ - e₀) - sQSSARate k₁ km₁ k₂ e₀ s₀ =
      k₂ * e₀ ^ 2 * kmConst k₁ km₁ k₂ /
        ((kmConst k₁ km₁ k₂ + (s₀ - e₀)) * (kmConst k₁ km₁ k₂ + s₀)) := by
    rw [sQSSARate_apply, sQSSARate_apply]; field_simp; ring
  have hneg : sQSSARate k₁ km₁ k₂ e₀ (s₀ - e₀) < 0 := by
    rw [sQSSARate_apply, neg_div]
    exact neg_lt_zero.mpr (div_pos (mul_pos (mul_pos hk₂ he₀) (sub_pos.mpr hs₀)) hd1)
  exact ⟨sub_pos.mp (by rw [hdiff]; exact div_pos (by positivity) (mul_pos hd1 hd2)), hneg, hdiff⟩

/-- Fast-fiber conservation law `s(t) + c(t) = s(0) + c(0)` along any forward solution of
`smallK2LayerField` on `Ici 0`. -/
theorem smallK2_fastFiber_invariant {k₁ km₁ e₀ : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (smallK2LayerField k₁ km₁ e₀ (x t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : (x t).1 + (x t).2 = (x 0).1 + (x 0).2 :=
  sum_eq_of_hasDerivWithinAt_add_eq_zero (convex_Ici 0) le_rfl
    (fun p ↦ by simp [smallK2LayerField_apply]) hx ht ht

/-- Unique characterization of `modifiedInitS` in Appendix F (`L1488-1495`): for positive
`k₁, km₁, e₀, s₀`, `s̃ = modifiedInitS k₁ km₁ e₀ s₀` satisfies `0 < s̃ < s₀`,
`s̃ + γ_s(s̃) = s₀`, `(s̃, γ_s(s̃)) ∈ smallK2CriticalManifold`, and uniqueness among `s ≥ 0`. -/
theorem appendixF_modifiedInitS_unique {k₁ km₁ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    let sTilde := modifiedInitS k₁ km₁ e₀ s₀
    0 < sTilde ∧ sTilde < s₀ ∧ sTilde + gammaS k₁ km₁ e₀ sTilde = s₀ ∧
      (sTilde, gammaS k₁ km₁ e₀ sTilde) ∈ smallK2CriticalManifold k₁ km₁ e₀ ∧
      ∀ s ≥ 0, s + gammaS k₁ km₁ e₀ s = s₀ → s = sTilde := by
  intro sTilde; have hks := ksConst_pos hk₁ hkm₁
  let b : ℝ := s₀ - e₀ - ksConst k₁ km₁; let D : ℝ := b ^ 2 + 4 * s₀ * ksConst k₁ km₁
  let r₁ : ℝ := (1 / 2 : ℝ) * (b + Real.sqrt D); let r₂ : ℝ := (1 / 2 : ℝ) * (b - Real.sqrt D)
  have hsT : sTilde = r₁ := modifiedInitS_def k₁ km₁ e₀ s₀
  have hD_gt : b ^ 2 < D := by dsimp [D]; linarith [mul_pos hs₀ hks]
  have hsqrt_gt : |b| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) hD_gt
  have hs_pos : 0 < sTilde := by rw [hsT]; dsimp [r₁]; linarith [(abs_lt.mp hsqrt_gt).1]
  have hD_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt ((sq_nonneg b).trans hD_gt.le)
  have hquad : sTilde ^ 2 - b * sTilde - s₀ * ksConst k₁ km₁ = 0 := by
    rw [hsT]; dsimp [r₁]; ring_nf; rw [hD_sq]; dsimp [D]; ring
  have hden_pos : 0 < ksConst k₁ km₁ + sTilde := add_pos hks hs_pos
  have hsum : sTilde + gammaS k₁ km₁ e₀ sTilde = s₀ := by
    rw [gammaS_apply]; field_simp [hden_pos.ne']; dsimp [b] at hquad; linear_combination hquad
  have hgam_pos : 0 < gammaS k₁ km₁ e₀ sTilde := by
    rw [gammaS_apply]; exact div_pos (mul_pos he₀ hs_pos) hden_pos
  have hmem : (sTilde, gammaS k₁ km₁ e₀ sTilde) ∈ smallK2CriticalManifold k₁ km₁ e₀ := by
    rw [mem_smallK2CriticalManifold_iff]; exact ⟨by linarith, rfl⟩
  refine ⟨hs_pos, by linarith, hsum, hmem, fun s hs heq ↦ ?_⟩
  have hsden : 0 < ksConst k₁ km₁ + s := by linarith
  rw [gammaS_apply] at heq
  have hq : s ^ 2 - b * s - s₀ * ksConst k₁ km₁ = 0 := by
    have hmul := congrArg (fun z ↦ z * (ksConst k₁ km₁ + s)) heq
    rw [add_mul, div_mul_cancel₀ _ hsden.ne'] at hmul; dsimp [b]; linarith
  have hr₂_neg : r₂ < 0 := by dsimp [r₂]; linarith [(abs_lt.mp hsqrt_gt).2]
  have hfac : (s - sTilde) * (s - r₂) = 0 := by
    have hsum_r : sTilde + r₂ = b := by rw [hsT]; dsimp [r₁, r₂]; ring
    have hprod_r : sTilde * r₂ = -(s₀ * ksConst k₁ km₁) := by
      rw [hsT]; dsimp [r₁, r₂]; ring_nf; rw [hD_sq]; dsimp [D]; ring
    linear_combination hq - s * hsum_r + hprod_r
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by linarith))

/-- Global fast-fiber existence, uniqueness, compact trapping, exponential convergence to the
modified initial point `(s̃, γ_s(s̃))`, and decay rate `km₁` for `smallK2LayerField` starting at
`(s₀, 0)` (`L1483-1500`). -/
theorem smallK2_fastFiber_convergence {k₁ km₁ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    let sTilde := modifiedInitS k₁ km₁ e₀ s₀
    let cTilde := gammaS k₁ km₁ e₀ sTilde
    ∃ x : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (smallK2LayerField k₁ km₁ e₀) Set.univ (s₀, 0) x ∧
        (∀ y, ODE.IsGlobalForwardODESol (smallK2LayerField k₁ km₁ e₀) Set.univ (s₀, 0) y →
          EqOn y x (Ici 0)) ∧
        (∀ t ≥ 0, 0 ≤ (x t).1 ∧ 0 ≤ (x t).2 ∧ (x t).1 + (x t).2 = s₀ ∧
          0 ≤ cTilde - (x t).2 ∧ cTilde - (x t).2 ≤ cTilde * Real.exp (-km₁ * t)) ∧
        Filter.Tendsto x Filter.atTop (𝓝 (sTilde, cTilde)) := by
  intro sTilde cTilde; have hks := ksConst_pos hk₁ hkm₁
  obtain ⟨hsT_pos, _, hsumT, _, _⟩ := appendixF_modifiedInitS_unique hk₁ hkm₁ he₀ hs₀
  change sTilde + cTilde = s₀ at hsumT
  have hcT_pos : 0 < cTilde := by
    dsimp [cTilde]; rw [gammaS_apply]; exact div_pos (mul_pos he₀ hsT_pos) (by linarith)
  have hcT_lt_e₀ : cTilde < e₀ := by
    dsimp [cTilde]; rw [gammaS_apply, div_lt_iff₀ (by linarith)]; nlinarith
  have hks_eq : k₁ * ksConst k₁ km₁ = km₁ := mul_ksConst hk₁.ne' km₁
  have hroot : k₁ * (e₀ - cTilde) * (s₀ - cTilde) - km₁ * cTilde = 0 := by
    have hc_eq : (ksConst k₁ km₁ + sTilde) * cTilde = e₀ * sTilde := by
      dsimp [cTilde]; rw [gammaS_apply, mul_comm, div_mul_cancel₀ _ (by linarith)]
    rw [show s₀ - cTilde = sTilde by linarith, ← hks_eq]; linear_combination -k₁ * hc_eq
  have hv_lip : LocallyLipschitzOn Set.univ (smallK2LayerField k₁ km₁ e₀) := by
    rw [smallK2LayerField_def]
    exact ((contDiff_mmField k₁ km₁ 0 e₀).of_le le_top).contDiffOn.locallyLipschitzOn convex_univ
  let r₂ : ℝ := e₀ + s₀ + ksConst k₁ km₁ - cTilde
  obtain ⟨x, hx, huniq, hbd, hlim⟩ := fastFiber_global_convergence_of_quadratic
    (v := smallK2LayerField k₁ km₁ e₀) (k₁ := k₁) (km₁ := km₁) (e₀ := e₀) (s₀ := s₀)
    (cLim := cTilde) (α := km₁) hk₁.le hkm₁.le he₀.le hs₀.le hcT_pos (by linarith) hkm₁ hv_lip
    (fun p ↦ by simp [smallK2LayerField_apply])
    (fun p hp ↦ by rw [smallK2LayerField_apply, ← hp]; ring) hroot
    fun c _ hc ↦ by
      have hfac : k₁ * (e₀ - c) * (s₀ - c) - km₁ * c = k₁ * (cTilde - c) * (r₂ - c) := by
        dsimp [r₂]; linear_combination hroot + (c - cTilde) * hks_eq
      have hr2_rate : km₁ ≤ k₁ * (r₂ - c) := by rw [← hks_eq]; dsimp [r₂]; nlinarith
      rw [hfac]; nlinarith [sub_nonneg.mpr hc]
  exact ⟨x, hx, huniq, fun t ht ↦ let ⟨h1, h2, h3, h4, h5⟩ := hbd t ht
    ⟨h2, h3, h1, sub_nonneg.mpr h4, h5⟩, by rwa [show s₀ - cTilde = sTilde by linarith] at hlim⟩

/-- Unmodified initial condition `(s₀, 0)` does not lie on `smallK2CriticalManifold` for positive
`k₁, km₁, e₀, s₀` (`L1477-1482`). -/
theorem smallK2_unmodified_init_discrepancy {k₁ km₁ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    (s₀, 0) ∉ smallK2CriticalManifold k₁ km₁ e₀ := by
  rw [mem_smallK2CriticalManifold_iff, gammaS_apply]; rintro ⟨_, h0⟩
  have := div_pos (mul_pos he₀ hs₀) (add_pos (ksConst_pos hk₁ hkm₁) hs₀); linarith

/-- By contrast, for small $e_0$, `(s₀, 0)` already lies on `smallE0CriticalManifold` for all
$k_1, k_{-1}, k_2 > 0$ and $s_0 \ge 0$ (`L1501-1509`). -/
theorem smallE0_init_on_criticalManifold {k₁ km₁ k₂ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (hs₀ : 0 ≤ s₀) :
    (s₀, 0) ∈ smallE0CriticalManifold k₁ km₁ k₂ :=
  nonnegAxis_subset_smallE0CriticalManifold hk₁ hkm₁ hk₂ ⟨hs₀, rfl⟩

/-! ## Part 3: Remaining Source Discrepancy Counterexamples -/

/-- Literal compiled formula from Appendix F (`L1494`) of the preprint, omitting the factor `4`
before `s₀ * K_S` inside the square root. -/
def paperAppendixFInitS (k₁ km₁ e₀ s₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (s₀ - e₀ - ksConst k₁ km₁ +
    Real.sqrt ((s₀ - e₀ - ksConst k₁ km₁) ^ 2 + s₀ * ksConst k₁ km₁))
/-- Defining equality for `paperAppendixFInitS`. -/
theorem paperAppendixFInitS_def (k₁ km₁ e₀ s₀ : ℝ) :
    paperAppendixFInitS k₁ km₁ e₀ s₀ = (1 / 2 : ℝ) * (s₀ - e₀ - ksConst k₁ km₁ +
      Real.sqrt ((s₀ - e₀ - ksConst k₁ km₁) ^ 2 + s₀ * ksConst k₁ km₁)) := by rfl

/-- Counterexample witnessing the missing factor `4` in Appendix F (`L1494`): at
`k₁ = 1, km₁ = 1, e₀ = 1, s₀ = 1`, `paperAppendixFInitS` strictly undershoots `modifiedInitS` and
fails the fiber conservation equation `s + γ_s(s) = 1`. -/
theorem erratum_appendixF_L1494_counterexample :
    0 ≤ paperAppendixFInitS 1 1 1 1 ∧
      paperAppendixFInitS 1 1 1 1 < modifiedInitS 1 1 1 1 ∧
      paperAppendixFInitS 1 1 1 1 + gammaS 1 1 1 (paperAppendixFInitS 1 1 1 1) < 1 ∧
      paperAppendixFInitS 1 1 1 1 + gammaS 1 1 1 (paperAppendixFInitS 1 1 1 1) ≠ 1 ∧
      modifiedInitS 1 1 1 1 + gammaS 1 1 1 (modifiedInitS 1 1 1 1) = 1 := by
  let sBad : ℝ := paperAppendixFInitS 1 1 1 1; let sGood : ℝ := modifiedInitS 1 1 1 1
  have hsBad_eq : sBad = (1 / 2 : ℝ) * (-1 + Real.sqrt 2) := by
    dsimp [sBad]; rw [paperAppendixFInitS_def, ksConst_def]; norm_num
  have hsGood_eq : sGood = (1 / 2 : ℝ) * (-1 + Real.sqrt 5) := by
    dsimp [sGood]; rw [modifiedInitS_def, ksConst_def]; norm_num
  have hsBad_nn : 0 ≤ sBad := by
    rw [hsBad_eq]; linarith [Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 2)]
  have hlt : sBad < sGood := by rw [hsBad_eq, hsGood_eq]; gcongr; norm_num
  have hgood_eq : sGood + gammaS 1 1 1 sGood = 1 :=
    (appendixF_modifiedInitS_unique (k₁ := 1) (km₁ := 1) (e₀ := 1) (s₀ := 1)
      one_pos one_pos one_pos one_pos).2.2.1
  have hgam_lt : gammaS 1 1 1 sBad < gammaS 1 1 1 sGood := by
    rw [gammaS_apply, gammaS_apply, ksConst_def]; norm_num
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
  have hsum_lt : sBad + gammaS 1 1 1 sBad < 1 := by linarith
  exact ⟨hsBad_nn, hlt, hsum_lt, hsum_lt.ne, hgood_eq⟩

/-- Counterexample witnessing non-tangency of `\eqref{slowp}` / `\eqref{slowp2}` (`L413`/`L1475`)
to `smallK2CriticalManifold`: at `(1, 1, 1, 1, 1)`, `(spQSSARate, spQSSADc)` lies outside
`Dynamics.geomTangentSubspace 1 (smallK2CriticalManifold 1 1 1) (1, gammaS 1 1 1 1)`, whereas
`(spQSSARate, spQSSATrueDc)` lies inside it. -/
theorem erratum_slowp_not_tangent :
    (spQSSARate 1 1 1 1 1, spQSSADc 1 1 1 1 1) ∉
        Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) (smallK2CriticalManifold 1 1 1)
          (1, gammaS 1 1 1 1) ∧
      (spQSSARate 1 1 1 1 1, spQSSATrueDc 1 1 1 1 1) ∈
        Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) (smallK2CriticalManifold 1 1 1)
          (1, gammaS 1 1 1 1) := by
  have hs : -ksConst 1 1 < (1 : ℝ) := by rw [ksConst_def]; norm_num
  have hdiff : spQSSATrueDc 1 1 1 1 1 - spQSSADc 1 1 1 1 1 = -1 / 5 := by
    rw [spQSSATrueDc_sub_spQSSADc 1 1 1 1 1 (by rw [ksConst_def]; norm_num),
      vanSlykeConst_def, ksConst_def]; norm_num
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · rw [mem_geomTangentSubspace_smallK2_iff hs] at hEq
    have htrue : spQSSATrueDc 1 1 1 1 1 =
        (ksConst 1 1 * 1 / (ksConst 1 1 + 1) ^ 2) * spQSSARate 1 1 1 1 1 := by
      rw [spQSSATrueDc_def]; dsimp only; ring
    linarith
  · rw [mem_geomTangentSubspace_smallK2_iff hs, spQSSATrueDc_def]; dsimp only; ring

end

end Papers.arxiv_2501_06406

end
