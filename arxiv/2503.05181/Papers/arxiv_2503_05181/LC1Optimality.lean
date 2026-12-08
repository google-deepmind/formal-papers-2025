module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangyu Lin, Toshiyuki Ohtsuka, "A Gap
   Penalty Reformulation for Mathematical Programming with Complementarity Constraints:
   Convergence Analysis", arXiv:2503.05181, https://arxiv.org/abs/2503.05181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05181.DirectionalOpt
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Optimality Conditions for $LC^1$-Perturbed Nonlinear Programs (`Theorem 1`, `Remark 1`)

Formalization of Section III.B (`Theorem 1`, `Remark 1`) and `Appendix A` of Kangyu Lin and
Toshiyuki Ohtsuka, *"A Gap Penalty Reformulation for Mathematical Programming with Complementarity
Constraints: Convergence Analysis"* (`arXiv:2503.05181`), proved under standard Lean axioms:

- `lc1NLP`, `IsLC1NLPKKT`: equality-constrained nonlinear program with smooth part `J` and $LC^1$
  part `g`, and its first-order KKT condition (`root.tex`, eqs. `(16)`–`(19)`).
- `lc1_nlp_first_order_necessary` (`Theorem 1`, Item 1): existence and uniqueness of KKT
  multipliers `γ*` under full row rank of `∇_x h(x*)`.
- `lc1_nlp_second_order_necessary_lagrangian` (`Theorem 1`, Item 2, general nonlinear constraints):
  second-order necessary condition `D^2(J(x*) + g(x*) + ∑ j, γ*_j h_j(x*); d, d) ≥ 0` on
  `criticalCone h x*` along a `C^2` feasible curve `γ(t) = x* + t d + t^2 p + o(t^2)`.
- `lc1_nlp_second_order_necessary`, `lc1_nlp_second_order_necessary_of_affine`: specialization to
  `D^2(J(x*) + g(x*); d, d) ≥ 0` (`root.tex`, eq. `(20)`) when the constraint curvature term
  `∑ j, γ*_j D^2(h_j(x*); d, d)` vanishes (in particular when `h` is affine).
- `lc1_unconstrained_second_order_necessary` (`Remark 1`, Ben-Tal & Zowe 1982 Theorem 2.1):
  unconstrained specialization `D^2(J(x*) + g(x*); d, d) ≥ 0` for all `d`.

## Main declarations

- `Papers.arxiv_2503_05181.lc1NLP`
- `Papers.arxiv_2503_05181.IsLC1NLPKKT`
- `Papers.arxiv_2503_05181.lc1_nlp_first_order_necessary`
- `Papers.arxiv_2503_05181.lc1_nlp_second_order_necessary_lagrangian`
- `Papers.arxiv_2503_05181.lc1_nlp_second_order_necessary`
- `Papers.arxiv_2503_05181.lc1_unconstrained_second_order_necessary`

## Source correspondence

- `root.tex`, eqs. `(16)`–`(20)`, Theorem 1 (`root.tex:340-358`), Remark 1 (`root.tex:364-368`),
  and Appendix A (`root.tex:705-750`): `lc1NLP`, `IsLC1NLPKKT`, `lc1_nlp_first_order_necessary`,
  `lc1_nlp_second_order_necessary_lagrangian`, `lc1_nlp_second_order_necessary`,
  `lc1_unconstrained_second_order_necessary`.

## Formalization notes

- In `arXiv:2503.05181v2`, Theorem 1 (`root.tex:354-356`, eq. `(20)`) states
  `D^2(J(x^*) + g(x^*); d, d) ≥ 0` on `C(x^*)` for general $LC^2$ equality constraints `h(x) = 0`,
  and Appendix A (`root.tex:705-750`, eqs. `(44)`–`(45)`) expands along `x^* + t d + t^2 d`. That
  arc is only feasible to second order when `h` is affine (or
  `∑ j, γ^*_j D^2(h_j(x^*); d, d) = 0`).
  For general nonlinear `C^2` constraints `h(x) = 0`, expanding along a feasible curve
  `γ(t) = x^* + t d + t^2 p + o(t^2)` yields `lc1_nlp_second_order_necessary_lagrangian`, which
  reduces to `lc1_nlp_second_order_necessary` when the constraint curvature term vanishes.
-/

public section

open Filter Set
open scoped Topology BigOperators NNReal

namespace Papers.arxiv_2503_05181

section Theorem1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Equality-constrained nonlinear program with smooth part `J`, $LC^1$ term `g`, and equality
constraints `h(x) = 0` (`root.tex`, eq. `(16)`). -/
@[expose] noncomputable def lc1NLP {m : ℕ} (J g : E → ℝ) (h : E → EuclideanSpace ℝ (Fin m)) :
    Optimization.NonlinearProgram E (Fin m) Empty where
  obj := fun y ↦ J y + g y
  eqCon := fun j y ↦ h y j
  ineqCon := Empty.elim

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
theorem lc1NLP_def {m : ℕ} (J g : E → ℝ) (h : E → EuclideanSpace ℝ (Fin m)) :
    lc1NLP J g h =
      { obj := fun y ↦ J y + g y
        eqCon := fun j y ↦ h y j
        ineqCon := Empty.elim } := rfl

/-- First-order KKT condition for `lc1NLP J g h` at `(x*, γ*)` (`root.tex`, eq. `(19)`). -/
def IsLC1NLPKKT {m : ℕ} (J g : E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (xStar : E) (gammaStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  h xStar = 0 ∧
    DifferentiableAt ℝ J xStar ∧
    DifferentiableAt ℝ g xStar ∧
    (∀ j : Fin m, DifferentiableAt ℝ (fun y ↦ h y j) xStar) ∧
    fderiv ℝ J xStar + fderiv ℝ g xStar +
      ∑ j : Fin m, gammaStar j • fderiv ℝ (fun y ↦ h y j) xStar = 0

omit [CompleteSpace E] in
theorem isLC1NLPKKT_iff {m : ℕ} (J g : E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (xStar : E) (gammaStar : EuclideanSpace ℝ (Fin m)) :
    IsLC1NLPKKT J g h xStar gammaStar ↔ (h xStar = 0 ∧
      DifferentiableAt ℝ J xStar ∧
      DifferentiableAt ℝ g xStar ∧
      (∀ j : Fin m, DifferentiableAt ℝ (fun y ↦ h y j) xStar) ∧
      fderiv ℝ J xStar + fderiv ℝ g xStar +
        ∑ j : Fin m, gammaStar j • fderiv ℝ (fun y ↦ h y j) xStar = 0) := Iff.rfl

/-- `Theorem 1`, Item 1 (`root.tex`, eq. `(19)`): if `x*` is a local minimizer of `J + g` subject
to `h(x) = 0` and `{∇_x h_j(x*)}` is linearly independent (full row rank), there exists a unique
Lagrange multiplier `γ*` satisfying the KKT condition. -/
theorem lc1_nlp_first_order_necessary {m : ℕ} {J g : E → ℝ}
    {h : E → EuclideanSpace ℝ (Fin m)} {xStar : E}
    (hfeas : h xStar = 0)
    (hmin : IsLocalMinOn (fun y ↦ J y + g y) {y | h y = 0} xStar)
    (hJ : DifferentiableAt ℝ J xStar)
    (hg : DifferentiableAt ℝ g xStar)
    (hh : ∀ j : Fin m, ContDiffAt ℝ 1 (fun y ↦ h y j) xStar)
    (hrank : LinearIndependent ℝ (fun j : Fin m ↦ fderiv ℝ (fun y ↦ h y j) xStar)) :
    ∃! gammaStar : EuclideanSpace ℝ (Fin m), IsLC1NLPKKT J g h xStar gammaStar := by
  let Q := lc1NLP J g h
  have hQ_feas : Q.IsFeasible xStar :=
    ⟨fun j ↦ congr_fun (congrArg WithLp.ofLp hfeas) j, fun j ↦ j.elim⟩
  have hQ_set : Q.feasibleSet = {y | h y = 0} := by
    ext y
    simp only [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff, Q, lc1NLP, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hy, _⟩; ext j; exact hy j
    · intro hy; exact ⟨fun j ↦ congr_fun (congrArg WithLp.ofLp hy) j, fun j ↦ j.elim⟩
  have hQ_min : IsLocalMinOn Q.obj Q.feasibleSet xStar := by
    rwa [hQ_set]
  have hQ_licq : Q.HasLICQ xStar := by
    rw [Optimization.NonlinearProgram.hasLICQ_iff]
    let e : Fin m ⊕ {j : Empty // Q.ineqCon j xStar = 0} ≃ Fin m :=
      Equiv.sumEmpty (Fin m) {j : Empty // Q.ineqCon j xStar = 0}
    have hcomp : Sum.elim (fun j : Fin m ↦ fderiv ℝ (Q.eqCon j) xStar)
        (fun j : {j : Empty // Q.ineqCon j xStar = 0} ↦ fderiv ℝ (Q.ineqCon j.1) xStar) =
        (fun j : Fin m ↦ fderiv ℝ (fun y ↦ h y j) xStar) ∘ e := by
      funext k; rcases k with j | ⟨j, _⟩
      · rfl
      · exact j.elim
    rw [hcomp]
    exact hrank.comp e e.injective
  obtain ⟨⟨μ₀, lam₀⟩, hkkt₀, huniq₀⟩ :=
    Q.existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hQ_feas hQ_min
      (hJ.add hg) hh (fun j ↦ j.elim) hQ_licq
  refine ⟨WithLp.toLp 2 (-μ₀), ?_, ?_⟩
  · refine ⟨hfeas, hJ, hg, fun j ↦ (hh j).differentiableAt one_ne_zero, ?_⟩
    have hstat := hkkt₀.stationarity
    simp only [Q, lc1NLP, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hstat
    rw [fderiv_fun_add hJ hg] at hstat
    have hsum : (∑ j : Fin m, (WithLp.toLp 2 (-μ₀)) j • fderiv ℝ (fun y ↦ h y j) xStar) =
        -(∑ j : Fin m, μ₀ j • fderiv ℝ (fun y ↦ h y j) xStar) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hsum, ← sub_eq_add_neg]
    exact hstat
  · intro gamma hkkt
    have hkkt' : Q.IsKKTPoint xStar (-gamma.ofLp) Empty.elim := by
      refine ⟨hQ_feas, fun j ↦ j.elim, fun j ↦ j.elim, ?_⟩
      simp only [Q, lc1NLP, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Pi.neg_apply]
      rw [fderiv_fun_add hJ hg]
      have hstat := hkkt.2.2.2.2
      have hsum : (∑ j : Fin m, (-gamma.ofLp j) • fderiv ℝ (fun y ↦ h y j) xStar) =
          -(∑ j : Fin m, gamma j • fderiv ℝ (fun y ↦ h y j) xStar) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [neg_smul]
      rw [hsum, sub_neg_eq_add]
      exact hstat
    have heq := congr_arg Prod.fst (huniq₀ (-gamma.ofLp, Empty.elim) hkkt')
    ext j
    have hj := congr_fun heq j
    simp only [Pi.neg_apply] at hj
    simp [← hj]

/-- `Theorem 1`, Item 2 (general nonlinear equality constraints; `Appendix A` along a $C^2$
feasible curve): for `d ∈ criticalCone h x*`, the Lagrangian satisfies
`D^2(J(x*) + g(x*) + ∑ j, γ*_j h_j(x*); d, d) ≥ 0`. -/
theorem lc1_nlp_second_order_necessary_lagrangian {m : ℕ} {J g : E → ℝ}
    {h : E → EuclideanSpace ℝ (Fin m)} {xStar : E} {gammaStar : EuclideanSpace ℝ (Fin m)}
    (hmin : IsLocalMinOn (fun y ↦ J y + g y) {y | h y = 0} xStar)
    (hkkt : IsLC1NLPKKT J g h xStar gammaStar)
    (hJ : ContDiffAt ℝ 2 J xStar)
    (hg_lc1 : IsLC1 g)
    (hh : ∀ j : Fin m, ContDiffAt ℝ 2 (fun y ↦ h y j) xStar)
    (hrank : LinearIndependent ℝ (fun j : Fin m ↦ fderiv ℝ (fun y ↦ h y j) xStar))
    {d : E} (hd : d ∈ criticalCone h xStar)
    (hg_d2 : HasSecondDirDeriv g xStar d d (secondDirDeriv g xStar d d)) :
    0 ≤ secondDirDeriv (fun y ↦ J y + g y + ∑ j : Fin m, gammaStar j * h y j) xStar d d := by
  classical
  let Q := lc1NLP J g h
  have hQ_licq : Q.HasLICQ xStar := by
    rw [Optimization.NonlinearProgram.hasLICQ_iff]
    let e : Fin m ⊕ {j : Empty // Q.ineqCon j xStar = 0} ≃ Fin m :=
      Equiv.sumEmpty (Fin m) {j : Empty // Q.ineqCon j xStar = 0}
    have hcomp : Sum.elim (fun j : Fin m ↦ fderiv ℝ (Q.eqCon j) xStar)
        (fun j : {j : Empty // Q.ineqCon j xStar = 0} ↦ fderiv ℝ (Q.ineqCon j.1) xStar) =
        (fun j : Fin m ↦ fderiv ℝ (fun y ↦ h y j) xStar) ∘ e := by
      funext k; rcases k with j | ⟨j, _⟩
      · rfl
      · exact j.elim
    rw [hcomp]
    exact hrank.comp e e.injective
  let F : E → (Fin m → ℝ) := fun y j ↦ h y j
  let DF : E →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun j : Fin m ↦ fderiv ℝ (F · j) xStar
  have hF_c2 : ContDiffAt ℝ 2 F xStar := contDiffAt_pi.2 hh
  have hF_deriv : HasFDerivAt F DF xStar :=
    hasFDerivAt_pi.2 fun j ↦ (hh j).differentiableAt (by norm_num) |>.hasFDerivAt
  have hFx : F xStar = 0 := funext fun j ↦ congr_fun (congrArg WithLp.ofLp hkkt.1) j
  have hDF_surj : LinearMap.range DF.toLinearMap = ⊤ := by
    have hr := (Q.hasLICQ_iff_range_eq_top xStar).1 hQ_licq
    let e : Fin m ⊕ {j : Empty // Q.ineqCon j xStar = 0} ≃ Fin m :=
      Equiv.sumEmpty (Fin m) {j : Empty // Q.ineqCon j xStar = 0}
    rw [eq_top_iff]
    intro y _
    obtain ⟨v, hv⟩ := (eq_top_iff.1 hr) (trivial : y ∘ e ∈ ⊤)
    refine ⟨v, funext fun j ↦ ?_⟩
    have h1 := congr_fun hv (Sum.inl j)
    exact h1
  obtain ⟨Pker, hPker⟩ := DF.ker_closedComplemented_of_finiteDimensional_range
  let L_lin : E ≃ₗ[ℝ] (Fin m → ℝ) × DF.ker :=
    DF.toLinearMap.equivProdOfSurjectiveOfIsCompl Pker hDF_surj
      (LinearMap.range_eq_of_proj hPker) (LinearMap.isCompl_of_proj hPker)
  let L_clm : E →L[ℝ] (Fin m → ℝ) × DF.ker := DF.prod Pker
  have hL_coe : (L_clm : E →ₗ[ℝ] (Fin m → ℝ) × DF.ker) = L_lin.toLinearMap := by
    ext v <;> rfl
  let L : E ≃L[ℝ] (Fin m → ℝ) × DF.ker :=
    ContinuousLinearEquiv.ofBijective L_clm (by rw [hL_coe]; exact L_lin.ker)
      (by rw [hL_coe]; exact L_lin.range)
  let prodFun : E → (Fin m → ℝ) × DF.ker := fun u ↦ (F u, Pker (u - xStar))
  have hProd_c2 : ContDiffAt ℝ 2 prodFun xStar :=
    hF_c2.prodMk (Pker.contDiff.contDiffAt.comp xStar
      (contDiffAt_id.sub contDiffAt_const))
  have hProd_deriv : HasFDerivAt prodFun (L : E →L[ℝ] (Fin m → ℝ) × DF.ker) xStar := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    have hPker_d : HasFDerivAt (fun u ↦ Pker (u - xStar)) Pker xStar := by
      convert Pker.hasFDerivAt.comp xStar ((hasFDerivAt_id xStar).sub_const xStar) using 1
      · ext v; simp [map_sub]
      · exact Pker.comp_id.symm
    exact hF_deriv.prodMk hPker_d
  have hProd_strict : HasStrictFDerivAt prodFun (L : E →L[ℝ] (Fin m → ℝ) × DF.ker) xStar :=
    hProd_c2.hasStrictFDerivAt hProd_deriv (by norm_num)
  let inv := ContDiffAt.localInverse hProd_c2 hProd_deriv (by norm_num)
  let line : ℝ → (Fin m → ℝ) × DF.ker := fun t ↦ prodFun xStar + t • L d
  let γ : ℝ → E := fun t ↦ inv (line t)
  have hline0 : line 0 = prodFun xStar := by simp [line]
  have hγ0 : γ 0 = xStar := by
    change inv (line 0) = xStar
    rw [hline0]
    exact ContDiffAt.localInverse_apply_image hProd_c2 hProd_deriv (by norm_num)
  have hline_c2 : ContDiff ℝ 2 line :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hinv_c2 : ContDiffAt ℝ 2 inv (prodFun xStar) :=
    ContDiffAt.to_localInverse hProd_c2 hProd_deriv (by norm_num)
  have hγ_c2 : ContDiffAt ℝ 2 γ 0 := by
    rw [← hline0] at hinv_c2
    exact hinv_c2.comp 0 hline_c2.contDiffAt
  have hline_deriv : HasDerivAt line (L d) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const (L d)).const_add (prodFun xStar) using 1
    · funext t; simp [line]
    · simp
  have hγ_deriv : HasDerivAt γ d 0 := by
    have hinv_d : HasFDerivAt inv (L.symm : (Fin m → ℝ) × DF.ker →L[ℝ] E) (line 0) := by
      rw [hline0]; exact hProd_strict.to_localInverse.hasFDerivAt
    simpa [γ, Function.comp_def, L.symm_apply_apply d] using hinv_d.comp_hasDerivAt 0 hline_deriv
  have hγ_fderiv0 : fderiv ℝ γ 0 1 = d := by
    rw [hγ_deriv.hasFDerivAt.fderiv]
    simp
  have hh_diff : DifferentiableAt ℝ h xStar := by
    let e :=
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have h_equiv : h = e ∘ (fun y ↦ (h y).ofLp) := by ext y j; rfl
    rw [h_equiv]
    exact e.differentiableAt.comp xStar ((contDiffAt_pi.2 hh).differentiableAt (by norm_num))
  have hDFd : DF d = 0 := by
    funext j
    let pj : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hfd : fderiv ℝ (fun y ↦ h y j) xStar = pj.comp (fderiv ℝ h xStar) :=
      (pj.hasFDerivAt.comp xStar hh_diff.hasFDerivAt).fderiv
    rw [mem_criticalCone_iff] at hd
    simp [DF, F, hfd, hd.2, pj]
  have hγ_feas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), h (γ t) = 0 := by
    have htend : Tendsto line (𝓝 (0 : ℝ)) (𝓝 (prodFun xStar)) := by
      simpa [hline0] using hline_deriv.continuousAt.tendsto
    filter_upwards [nhdsWithin_le_nhds (htend.eventually hProd_strict.eventually_right_inverse)]
      with t ht
    have hfst : F (γ t) = F xStar + t • (L d).1 := congr_arg Prod.fst ht
    have hLd1 : (L d).1 = DF d := rfl
    rw [hFx, zero_add, hLd1, hDFd, smul_zero] at hfst
    ext j
    exact congr_fun hfst j
  let p : E := (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ γ) 0 1 1
  have hγ_taylor : Tendsto (fun t : ℝ ↦ ‖γ t - xStar - t • d - (t ^ 2) • p‖ / t ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let dγ : ℝ → E := fun s ↦ fderiv ℝ γ s 1
    have hdγ_c1 : ContDiffAt ℝ 1 dγ 0 :=
      (hγ_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hdγ_fderiv : fderiv ℝ dγ 0 1 = fderiv ℝ (fderiv ℝ γ) 0 1 1 := by
      have hclm : HasFDerivAt dγ ((fderiv ℝ (fderiv ℝ γ) 0).flip 1) 0 := by
        have hfd1 : HasFDerivAt (fderiv ℝ γ) (fderiv ℝ (fderiv ℝ γ) 0) 0 :=
          ((hγ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        have h1c : HasFDerivAt (fun _ : ℝ ↦ (1 : ℝ)) (0 : ℝ →L[ℝ] ℝ) 0 :=
          hasFDerivAt_const (1 : ℝ) (0 : ℝ)
        convert hfd1.clm_apply h1c using 1
        ext; simp
      rw [hclm.fderiv]
      rfl
    have hdγ_deriv : HasDerivAt dγ (fderiv ℝ (fderiv ℝ γ) 0 1 1) 0 := by
      rw [← hdγ_fderiv]
      exact (hdγ_c1.differentiableAt one_ne_zero).hasFDerivAt.hasDerivAt
    let ψ : ℝ → E := fun s ↦ dγ s - d - (2 * s) • p
    have hψ0 : ψ 0 = 0 := by
      simp only [ψ, dγ, mul_zero, zero_smul, sub_zero]
      exact sub_eq_zero.mpr hγ_fderiv0
    have hψ_deriv : HasDerivAt ψ 0 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (2 * s) • p) ((2 : ℝ) • p) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const p
      have hp2 : fderiv ℝ (fderiv ℝ γ) 0 1 1 - (2 : ℝ) • p = 0 := by
        simp [p, smul_smul]
      rw [← hp2]
      exact (hdγ_deriv.sub_const d).sub hlin
    have hψ_bound : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), ‖ψ s‖ ≤ (ε / 2) * |s| := by
      have hlo := Asymptotics.isLittleO_iff.1 hψ_deriv.hasFDerivAt.isLittleO (half_pos hε)
      filter_upwards [hlo] with s hs
      simpa [hψ0, Real.norm_eq_abs] using hs
    have hγ_diff_ev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ s :=
      (hγ_c2.eventually (by norm_num)).mono
        fun (z : ℝ) (hz : ContDiffAt ℝ 2 γ z) ↦ hz.differentiableAt (by norm_num)
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.1 (hγ_diff_ev.and hψ_bound)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr₁),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht_ball ht0
    have ht0_pos : 0 < t := ht0
    have htr₁ : t < r₁ := by simpa [Real.norm_eq_abs, abs_of_pos ht0_pos] using ht_ball
    let φ : ℝ → E := fun s ↦ γ s - xStar - s • d - (s ^ 2) • p
    have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt φ (ψ s) (Icc (0 : ℝ) t) s := by
      intro s hs
      have hs_ball : dist s 0 < r₁ := by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
        linarith [hs.2, htr₁]
      have hγs : HasDerivAt γ (dγ s) s := (hball₁ hs_ball).1.hasFDerivAt.hasDerivAt
      have hsd : HasDerivAt (fun u : ℝ ↦ u • d) d s := by
        simpa using (hasDerivAt_id s).smul_const d
      have hsp : HasDerivAt (fun u : ℝ ↦ (u ^ 2) • p) ((2 * s) • p) s := by
        convert ((hasDerivAt_id s).mul (hasDerivAt_id s)).smul_const p using 1
        · ext u; simp [sq]
        · simp [two_mul]
      exact (((hγs.sub_const xStar).sub hsd).sub hsp).hasDerivWithinAt
    have hφ_norm : ∀ s ∈ Icc (0 : ℝ) t, ‖ψ s‖ ≤ (ε / 2) * t := by
      intro s hs
      have hs_ball : dist s 0 < r₁ := by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
        linarith [hs.2, htr₁]
      calc ‖ψ s‖ ≤ (ε / 2) * |s| := (hball₁ hs_ball).2
        _ = (ε / 2) * s := by rw [abs_of_nonneg hs.1]
        _ ≤ (ε / 2) * t := mul_le_mul_of_nonneg_left hs.2 (half_pos hε).le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_norm
      (convex_Icc 0 t) (left_mem_Icc.2 ht0_pos.le) (right_mem_Icc.2 ht0_pos.le)
    have hφ0 : φ 0 = 0 := by simp [φ, hγ0]
    rw [hφ0, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_pos ht0_pos] at hmvt
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg _),
      abs_of_pos (sq_pos_of_pos ht0_pos), div_lt_iff₀ (sq_pos_of_pos ht0_pos)]
    calc ‖φ t‖ ≤ (ε / 2) * t * t := hmvt
      _ < ε * t ^ 2 := by nlinarith [sq_pos_of_pos ht0_pos]
  have hγ_tend : Tendsto γ (𝓝[>] 0) (𝓝 xStar) := by
    have h0 : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 xStar) := by
      simpa [hγ0] using hγ_deriv.continuousAt.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  let S : E → ℝ := fun y ↦ J y + ∑ j : Fin m, gammaStar j * h y j
  have hS_c2 : ContDiffAt ℝ 2 S xStar :=
    hJ.add (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hh j))
  have hS_arc : Tendsto (fun t : ℝ ↦ (S (γ t) - S xStar - t * fderiv ℝ S xStar d) / t ^ 2)
      (𝓝[>] 0) (𝓝 (secondDirDeriv S xStar d d + fderiv ℝ S xStar (p - d))) := by
    have h1 := tendsto_second_order_taylor_arc hS_c2 hγ_taylor
    rw [secondDirDeriv_of_contDiffAt_two hS_c2 d d, map_sub]
    convert h1 using 2
    ring
  have hg_arc : Tendsto (fun t : ℝ ↦ (g (γ t) - g xStar - t * fderiv ℝ g xStar d) / t ^ 2)
      (𝓝[>] 0) (𝓝 (secondDirDeriv g xStar d d + fderiv ℝ g xStar (p - d))) := by
    obtain ⟨Kl, U, hU, hLip⟩ := hg_lc1.2 xStar
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 hU
    let y₁ : ℝ → E := fun t ↦ xStar + t • d + (t ^ 2) • d
    let rRem : ℝ → E := fun t ↦ γ t - xStar - t • d - (t ^ 2) • p
    let ψ : E → ℝ := fun y ↦ g y - fderiv ℝ g xStar y
    have hψ_fderiv : ∀ y : E, HasFDerivAt ψ (fderiv ℝ g y - fderiv ℝ g xStar) y := fun y ↦
      (hg_lc1.1 y).hasFDerivAt.sub (fderiv ℝ g xStar).hasFDerivAt
    have hy₁_tend : Tendsto y₁ (𝓝[>] 0) (𝓝 xStar) := by
      have hcont : Continuous y₁ := by fun_prop
      have h0 : Tendsto y₁ (𝓝 (0 : ℝ)) (𝓝 xStar) := by
        simpa [y₁] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    have hrem_tend : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ • rRem t) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      refine hγ_taylor.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (sq_pos_of_pos ht), div_eq_inv_mul]
    have hdiff_tend : Tendsto (fun t : ℝ ↦ (g (γ t) - g (y₁ t)) / t ^ 2)
        (𝓝[>] 0) (𝓝 (fderiv ℝ g xStar (p - d))) := by
      have hlin_tend : Tendsto (fun t : ℝ ↦ fderiv ℝ g xStar ((p - d) + (t ^ 2)⁻¹ • rRem t))
          (𝓝[>] 0) (𝓝 (fderiv ℝ g xStar (p - d))) := by
        have hadd : Tendsto (fun t : ℝ ↦ (p - d) + (t ^ 2)⁻¹ • rRem t)
            (𝓝[>] 0) (𝓝 ((p - d) + 0)) := tendsto_const_nhds.add hrem_tend
        rw [add_zero] at hadd
        exact ((fderiv ℝ g xStar).continuous.tendsto (p - d)).comp hadd
      have hψ_tend : Tendsto (fun t : ℝ ↦ (ψ (γ t) - ψ (y₁ t)) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
        have hρ_tend : Tendsto (fun t : ℝ ↦
            (Kl : ℝ) * (max ‖y₁ t - xStar‖ ‖γ t - xStar‖ + t ^ 3) *
              (‖p - d‖ + ‖(t ^ 2)⁻¹ • rRem t‖)) (𝓝[>] 0) (𝓝 0) := by
          have hy₁n : Tendsto (fun t : ℝ ↦ ‖y₁ t - xStar‖) (𝓝[>] 0) (𝓝 0) := by
            simpa using tendsto_zero_iff_norm_tendsto_zero.1
              (by simpa using hy₁_tend.sub (tendsto_const_nhds (x := xStar)))
          have hγn : Tendsto (fun t : ℝ ↦ ‖γ t - xStar‖) (𝓝[>] 0) (𝓝 0) := by
            simpa using tendsto_zero_iff_norm_tendsto_zero.1
              (by simpa using hγ_tend.sub (tendsto_const_nhds (x := xStar)))
          have ht3 : Tendsto (fun t : ℝ ↦ t ^ 3) (𝓝[>] 0) (𝓝 0) := by
            have hcont : Continuous (fun t : ℝ ↦ t ^ 3) := by fun_prop
            have h0 : Tendsto (fun t : ℝ ↦ t ^ 3) (𝓝 (0 : ℝ)) (𝓝 0) := by
              simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
            exact h0.mono_left nhdsWithin_le_nhds
          have h1 : Tendsto (fun t : ℝ ↦
              (Kl : ℝ) * (max ‖y₁ t - xStar‖ ‖γ t - xStar‖ + t ^ 3)) (𝓝[>] 0) (𝓝 0) := by
            simpa using tendsto_const_nhds.mul ((hy₁n.max hγn).add ht3)
          have h2 : Tendsto (fun t : ℝ ↦ ‖p - d‖ + ‖(t ^ 2)⁻¹ • rRem t‖)
              (𝓝[>] 0) (𝓝 (‖p - d‖ + 0)) :=
            tendsto_const_nhds.add (tendsto_zero_iff_norm_tendsto_zero.1 hrem_tend)
          simpa using h1.mul h2
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hρ_tend
        have hy₁_r : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖y₁ t - xStar‖ < r / 2 :=
          (tendsto_zero_iff_norm_tendsto_zero.1
            (by simpa using hy₁_tend.sub (tendsto_const_nhds (x := xStar)))).eventually
            (Iio_mem_nhds (half_pos hr))
        have hγ_r : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖γ t - xStar‖ < r / 2 :=
          (tendsto_zero_iff_norm_tendsto_zero.1
            (by simpa using hγ_tend.sub (tendsto_const_nhds (x := xStar)))).eventually
            (Iio_mem_nhds (half_pos hr))
        have ht3_r : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ^ 3 < r / 2 := by
          have hcont : Continuous (fun t : ℝ ↦ t ^ 3) := by fun_prop
          have h0 : Tendsto (fun t : ℝ ↦ t ^ 3) (𝓝 (0 : ℝ)) (𝓝 0) := by
            simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
          exact (h0.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (half_pos hr))
        filter_upwards [hy₁_r, hγ_r, ht3_r, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with
          t hy₁t hγt ht3t ht0
        have ht0' : t ≠ 0 := ne_of_gt ht0
        let ρ : ℝ := max ‖y₁ t - xStar‖ ‖γ t - xStar‖ + t ^ 3
        have hρ_pos : 0 < ρ :=
          add_pos_of_nonneg_of_pos (le_max_of_le_left (norm_nonneg _)) (pow_pos ht0 3)
        have hρ_lt : ρ < r := by
          have hm : max ‖y₁ t - xStar‖ ‖γ t - xStar‖ < r / 2 := max_lt hy₁t hγt
          linarith
        have hball_sub : Metric.ball xStar ρ ⊆ U :=
          (Metric.ball_subset_ball hρ_lt.le).trans hball
        have hy₁_mem : y₁ t ∈ Metric.ball xStar ρ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hm : ‖y₁ t - xStar‖ ≤ max ‖y₁ t - xStar‖ ‖γ t - xStar‖ := le_max_left _ _
          linarith [pow_pos ht0 3]
        have hγ_mem : γ t ∈ Metric.ball xStar ρ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hm : ‖γ t - xStar‖ ≤ max ‖y₁ t - xStar‖ ‖γ t - xStar‖ := le_max_right _ _
          linarith [pow_pos ht0 3]
        have hmvi : ‖ψ (γ t) - ψ (y₁ t)‖ ≤ ((Kl : ℝ) * ρ) * ‖γ t - y₁ t‖ := by
          refine Convex.norm_image_sub_le_of_norm_fderiv_le
            (fun z _ ↦ (hψ_fderiv z).differentiableAt) (fun z hz ↦ ?_) (convex_ball xStar ρ)
            hy₁_mem hγ_mem
          have hdist : dist (fderiv ℝ g z) (fderiv ℝ g xStar) ≤ (Kl : ℝ) * dist z xStar :=
            (lipschitzOnWith_iff_dist_le_mul.1 hLip) z (hball_sub hz) xStar
              (hball (Metric.mem_ball_self hr))
          rw [dist_eq_norm] at hdist
          have hz_lt : dist z xStar < ρ := Metric.mem_ball.1 hz
          calc ‖fderiv ℝ ψ z‖
              = ‖fderiv ℝ g z - fderiv ℝ g xStar‖ := by rw [(hψ_fderiv z).fderiv]
            _ ≤ (Kl : ℝ) * dist z xStar := hdist
            _ ≤ (Kl : ℝ) * ρ := mul_le_mul_of_nonneg_left hz_lt.le Kl.2
        have hγ_sub : γ t - y₁ t = t ^ 2 • ((p - d) + (t ^ 2)⁻¹ • rRem t) := by
          have hsq : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0'
          have h_inv1 : t ^ 2 * ((t ^ 2)⁻¹ * t) = t := by
            calc t ^ 2 * ((t ^ 2)⁻¹ * t) = (t ^ 2 * (t ^ 2)⁻¹) * t := by ring
              _ = t := by simp [mul_inv_cancel₀ hsq]
          have h_inv2 : t ^ 2 * ((t ^ 2)⁻¹ * t ^ 2) = t ^ 2 := by
            calc t ^ 2 * ((t ^ 2)⁻¹ * t ^ 2) = (t ^ 2 * (t ^ 2)⁻¹) * t ^ 2 := by ring
              _ = t ^ 2 := by simp [mul_inv_cancel₀ hsq]
          have h_inv0 : t ^ 2 * (t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hsq
          simp only [y₁, rRem, smul_add, smul_sub, smul_smul, h_inv1, h_inv2, h_inv0]
          module
        have hnorm_sub : ‖γ t - y₁ t‖ ≤ t ^ 2 * (‖p - d‖ + ‖(t ^ 2)⁻¹ • rRem t‖) := by
          rw [hγ_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos ht0)]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg t)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht0),
          div_le_iff₀ (sq_pos_of_pos ht0)]
        calc ‖ψ (γ t) - ψ (y₁ t)‖
            ≤ ((Kl : ℝ) * ρ) * ‖γ t - y₁ t‖ := hmvi
          _ ≤ ((Kl : ℝ) * ρ) * (t ^ 2 * (‖p - d‖ + ‖(t ^ 2)⁻¹ • rRem t‖)) :=
              mul_le_mul_of_nonneg_left hnorm_sub (by positivity)
          _ = (Kl : ℝ) * ρ * (‖p - d‖ + ‖(t ^ 2)⁻¹ • rRem t‖) * t ^ 2 := by ring
      have htot := hψ_tend.add hlin_tend
      rw [zero_add] at htot
      refine htot.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      have ht0' : t ≠ 0 := ne_of_gt ht
      have hsq : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0'
      have h_inv1 : t ^ 2 * ((t ^ 2)⁻¹ * t) = t := by
        calc t ^ 2 * ((t ^ 2)⁻¹ * t) = (t ^ 2 * (t ^ 2)⁻¹) * t := by ring
          _ = t := by simp [mul_inv_cancel₀ hsq]
      have h_inv2 : t ^ 2 * ((t ^ 2)⁻¹ * t ^ 2) = t ^ 2 := by
        calc t ^ 2 * ((t ^ 2)⁻¹ * t ^ 2) = (t ^ 2 * (t ^ 2)⁻¹) * t ^ 2 := by ring
          _ = t ^ 2 := by simp [mul_inv_cancel₀ hsq]
      have h_inv0 : t ^ 2 * (t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hsq
      have hγ_sub : γ t - y₁ t = t ^ 2 • ((p - d) + (t ^ 2)⁻¹ • rRem t) := by
        simp only [y₁, rRem, smul_add, smul_sub, smul_smul, h_inv1, h_inv2, h_inv0]
        module
      have hlin_val : fderiv ℝ g xStar (γ t) - fderiv ℝ g xStar (y₁ t) =
          t ^ 2 * fderiv ℝ g xStar ((p - d) + (t ^ 2)⁻¹ • rRem t) := by
        rw [← map_sub, hγ_sub, map_smul, smul_eq_mul]
      simp only [ψ]
      have h1 : (t ^ 2 * fderiv ℝ g xStar ((p - d) + (t ^ 2)⁻¹ • rRem t)) / t ^ 2 =
          fderiv ℝ g xStar ((p - d) + (t ^ 2)⁻¹ • rRem t) :=
        mul_div_cancel_left₀ _ hsq
      rw [← h1, ← add_div, ← hlin_val]
      congr 1
      ring
    rcases hg_d2 with ⟨vg, hvg, hwg⟩
    have hv_eq : vg = fderiv ℝ g xStar d :=
      hvg.unique (hasFirstDirDeriv_of_differentiableAt (hg_lc1.1 xStar) d)
    rw [hv_eq] at hwg
    have hsum := hdiff_tend.add hwg
    rw [add_comm] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht0' : t ≠ 0 := ne_of_gt ht
    simp only [y₁]
    field_simp [ht0']
    ring
  let Lag : E → ℝ := fun y ↦ J y + g y + ∑ j : Fin m, gammaStar j * h y j
  have hLag_fderiv : fderiv ℝ Lag xStar = 0 := by
    have hSd : HasFDerivAt S (fderiv ℝ J xStar +
        ∑ j : Fin m, gammaStar j • fderiv ℝ (fun y ↦ h y j) xStar) xStar :=
      (hJ.differentiableAt (by norm_num)).hasFDerivAt.add
        (HasFDerivAt.fun_sum fun j _ ↦
          ((hh j).differentiableAt (by norm_num)).hasFDerivAt.const_smul (gammaStar j))
    have hLd : HasFDerivAt Lag (fderiv ℝ J xStar + fderiv ℝ g xStar +
        ∑ j : Fin m, gammaStar j • fderiv ℝ (fun y ↦ h y j) xStar) xStar := by
      convert hSd.add (hg_lc1.1 xStar).hasFDerivAt using 1
      · ext y; simp [Lag, S]; ring
      · abel
    rw [hLd.fderiv, hkkt.2.2.2.2]
  have hLag_dd_val : secondDirDeriv Lag xStar d d =
      secondDirDeriv S xStar d d + secondDirDeriv g xStar d d := by
    have h1 := hasSecondDirDeriv_of_contDiffAt_two hS_c2 d d
    have htot := h1.add hg_d2
    have hfun : (fun y ↦ S y + g y) = Lag := by ext y; simp [Lag, S]; ring
    rw [hfun] at htot
    rw [htot.secondDirDeriv_eq, h1.secondDirDeriv_eq]
  have hLag_lim : Tendsto (fun t : ℝ ↦ (Lag (γ t) - Lag xStar) / t ^ 2)
      (𝓝[>] 0) (𝓝 (secondDirDeriv Lag xStar d d)) := by
    have hsum := hS_arc.add hg_arc
    have hlim_eq : (secondDirDeriv S xStar d d + fderiv ℝ S xStar (p - d)) +
        (secondDirDeriv g xStar d d + fderiv ℝ g xStar (p - d)) =
        secondDirDeriv Lag xStar d d := by
      have hfd_pd : fderiv ℝ S xStar (p - d) + fderiv ℝ g xStar (p - d) = 0 := by
        have hSg : (fun y ↦ S y + g y) = Lag := by ext y; simp [Lag, S]; ring
        have hfd : fderiv ℝ Lag xStar = fderiv ℝ S xStar + fderiv ℝ g xStar := by
          rw [← hSg]
          exact fderiv_add (hS_c2.differentiableAt (by norm_num)) (hg_lc1.1 xStar)
        have h0 := congr_arg (fun L : StrongDual ℝ E ↦ L (p - d)) (hfd.symm.trans hLag_fderiv)
        simpa [add_apply] using h0
      linarith [hLag_dd_val]
    rw [hlim_eq] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht0' : t ≠ 0 := ne_of_gt ht
    have hfd_d : fderiv ℝ S xStar d + fderiv ℝ g xStar d = 0 := by
      have hSg : (fun y ↦ S y + g y) = Lag := by ext y; simp [Lag, S]; ring
      have hfd : fderiv ℝ Lag xStar = fderiv ℝ S xStar + fderiv ℝ g xStar := by
        rw [← hSg]
        exact fderiv_add (hS_c2.differentiableAt (by norm_num)) (hg_lc1.1 xStar)
      have h0 := congr_arg (fun L : StrongDual ℝ E ↦ L d) (hfd.symm.trans hLag_fderiv)
      simpa [add_apply] using h0
    have h1 : (S (γ t) - S xStar - t * fderiv ℝ S xStar d) / t ^ 2 +
        (g (γ t) - g xStar - t * fderiv ℝ g xStar d) / t ^ 2 =
        (Lag (γ t) - Lag xStar - t * (fderiv ℝ S xStar d + fderiv ℝ g xStar d)) / t ^ 2 := by
      simp only [Lag, S]
      ring
    rw [h1, hfd_d, mul_zero, sub_zero]
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ (Lag (γ t) - Lag xStar) / t ^ 2 := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
    filter_upwards [hγ_tend.eventually hmin, hγ_feas,
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht_min ht_feas ht0
    have hle : J xStar + g xStar ≤ J (γ t) + g (γ t) := ht_min ht_feas
    have hLag_x : Lag xStar = J xStar + g xStar := by
      simp [Lag, hkkt.1]
    have hLag_γ : Lag (γ t) = J (γ t) + g (γ t) := by
      simp [Lag, ht_feas]
    exact div_nonneg (by linarith) (sq_nonneg t)
  exact ge_of_tendsto hLag_lim hnonneg

/-- `Theorem 1`, Item 2 (`root.tex`, eq. `(20)`): when the constraint curvature term
`∑ j, γ*_j h_j''(x*)(d, d)` vanishes along `d ∈ C(x*)` (in particular for affine equality
constraints), `D^2(J(x*) + g(x*); d, d) ≥ 0`. -/
theorem lc1_nlp_second_order_necessary {m : ℕ} {J g : E → ℝ}
    {h : E → EuclideanSpace ℝ (Fin m)} {xStar : E} {gammaStar : EuclideanSpace ℝ (Fin m)}
    (hmin : IsLocalMinOn (fun y ↦ J y + g y) {y | h y = 0} xStar)
    (hkkt : IsLC1NLPKKT J g h xStar gammaStar)
    (hJ : ContDiffAt ℝ 2 J xStar)
    (hg_lc1 : IsLC1 g)
    (hh : ∀ j : Fin m, ContDiffAt ℝ 2 (fun y ↦ h y j) xStar)
    (hrank : LinearIndependent ℝ (fun j : Fin m ↦ fderiv ℝ (fun y ↦ h y j) xStar))
    {d : E} (hd : d ∈ criticalCone h xStar)
    (hg_d2 : HasSecondDirDeriv g xStar d d (secondDirDeriv g xStar d d))
    (hcurv : ∑ j : Fin m, gammaStar j * fderiv ℝ (fderiv ℝ (fun y ↦ h y j)) xStar d d = 0) :
    0 ≤ secondDirDeriv (fun y ↦ J y + g y) xStar d d := by
  have hlag := lc1_nlp_second_order_necessary_lagrangian hmin hkkt hJ hg_lc1 hh hrank hd hg_d2
  have h1 := hasSecondDirDeriv_of_contDiffAt_two hJ d d
  have h3 : HasSecondDirDeriv (fun y ↦ ∑ j : Fin m, gammaStar j * h y j) xStar d d
      (∑ j : Fin m, gammaStar j *
        (fderiv ℝ (fun z ↦ h z j) xStar d +
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun z ↦ h z j)) xStar d d)) :=
    HasSecondDirDeriv.sum Finset.univ fun j _ ↦
      (hasSecondDirDeriv_of_contDiffAt_two (hh j) d d).const_mul (gammaStar j)
  have hobj : HasSecondDirDeriv (fun y ↦ J y + g y) xStar d d
      (secondDirDeriv J xStar d d + secondDirDeriv g xStar d d) := by
    convert h1.add hg_d2 using 1
    rw [h1.secondDirDeriv_eq]
  have htot := hobj.add h3
  have hfun : (fun y ↦ (J y + g y) + ∑ j : Fin m, gammaStar j * h y j) =
      fun y ↦ J y + g y + ∑ j : Fin m, gammaStar j * h y j := rfl
  rw [hfun, htot.secondDirDeriv_eq] at hlag
  have hh_diff : DifferentiableAt ℝ h xStar := by
    have h_equiv : h =
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘
          (fun y ↦ (h y).ofLp) := by
      ext y j; rfl
    rw [h_equiv]
    let e :=
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact e.differentiableAt.comp xStar ((contDiffAt_pi.2 hh).differentiableAt (by norm_num))
  have hhd : ∀ j : Fin m, fderiv ℝ (fun z ↦ h z j) xStar d = 0 := by
    intro j
    let pj : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hfd : fderiv ℝ (fun y ↦ h y j) xStar = pj.comp (fderiv ℝ h xStar) :=
      (pj.hasFDerivAt.comp xStar hh_diff.hasFDerivAt).fderiv
    rw [mem_criticalCone_iff] at hd
    simp [hfd, hd.2, pj]
  have h3_zero : (∑ j : Fin m, gammaStar j *
      (fderiv ℝ (fun z ↦ h z j) xStar d +
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun z ↦ h z j)) xStar d d)) = 0 := by
    simp_rw [hhd, zero_add]
    calc (∑ j : Fin m, gammaStar j * ((1 / 2 : ℝ) *
            fderiv ℝ (fderiv ℝ (fun z ↦ h z j)) xStar d d))
        = (1 / 2 : ℝ) * ∑ j : Fin m, gammaStar j *
            fderiv ℝ (fderiv ℝ (fun z ↦ h z j)) xStar d d := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hcurv, mul_zero]
  rw [hobj.secondDirDeriv_eq]
  linarith

/-- Specialization of `Theorem 1`, Item 2 (`root.tex`, eq. `(20)`) to affine equality constraints
`h(x) = A x + b`. -/
theorem lc1_nlp_second_order_necessary_of_affine {m : ℕ} {J g : E → ℝ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    {xStar : E} {gammaStar : EuclideanSpace ℝ (Fin m)}
    (hmin : IsLocalMinOn (fun y ↦ J y + g y) {y | A y + b = 0} xStar)
    (hkkt : IsLC1NLPKKT J g (fun y ↦ A y + b) xStar gammaStar)
    (hJ : ContDiffAt ℝ 2 J xStar)
    (hg_lc1 : IsLC1 g)
    (hrank : LinearIndependent ℝ (fun j : Fin m ↦
      fderiv ℝ (fun y ↦ (A y + b) j) xStar))
    {d : E} (hd : d ∈ criticalCone (fun y ↦ A y + b) xStar)
    (hg_d2 : HasSecondDirDeriv g xStar d d (secondDirDeriv g xStar d d)) :
    0 ≤ secondDirDeriv (fun y ↦ J y + g y) xStar d d := by
  have hh : ∀ j : Fin m, ContDiffAt ℝ 2 (fun y ↦ (A y + b) j) xStar := fun j ↦
    ((EuclideanSpace.proj j).contDiff.comp (A.contDiff.add contDiff_const)).contDiffAt
  refine lc1_nlp_second_order_necessary hmin hkkt hJ hg_lc1 hh hrank hd hg_d2 ?_
  have h2zero : ∀ j : Fin m, fderiv ℝ (fderiv ℝ (fun y ↦ (A y + b) j)) xStar = 0 := by
    intro j
    have h1 : fderiv ℝ (fun y ↦ (A y + b) j) =
        fun _ : E ↦ (EuclideanSpace.proj j).comp A := by
      funext y
      have hd_j : HasFDerivAt (fun z : E ↦ (A z + b) j)
          ((EuclideanSpace.proj j).comp A) y := by
        simpa [add_apply] using (((EuclideanSpace.proj j).comp A).hasFDerivAt.add_const (b j))
      exact hd_j.fderiv
    rw [h1]
    exact fderiv_const_apply _
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [h2zero j]
  simp

/-- `Remark 1` (Ben-Tal & Zowe 1982, Theorem 2.1): unconstrained second-order necessary optimality
condition `D^2(J(x*) + g(x*); d, d) ≥ 0` for all `d`. -/
theorem lc1_unconstrained_second_order_necessary {J g : E → ℝ} {xStar : E}
    (hmin : IsLocalMin (fun y ↦ J y + g y) xStar)
    (hJ : ContDiffAt ℝ 2 J xStar)
    (hg_lc1 : IsLC1 g)
    (d : E)
    (hg_d2 : HasSecondDirDeriv g xStar d d (secondDirDeriv g xStar d d)) :
    0 ≤ secondDirDeriv (fun y ↦ J y + g y) xStar d d := by
  let h0 : E → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
  have hminOn : IsLocalMinOn (fun y ↦ J y + g y) {y | h0 y = 0} xStar :=
    hmin.isLocalMinOn {y | h0 y = 0}
  have hkkt : IsLC1NLPKKT J g h0 xStar 0 := by
    refine ⟨rfl, hJ.differentiableAt (by norm_num), hg_lc1.1 xStar, fun j ↦ j.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact IsLocalMin.hasFDerivAt_eq_zero hmin
      ((hJ.differentiableAt (by norm_num)).hasFDerivAt.add (hg_lc1.1 xStar).hasFDerivAt)
  exact lc1_nlp_second_order_necessary hminOn hkkt hJ hg_lc1 (fun j ↦ j.elim0)
    (linearIndependent_empty_type) ⟨differentiableAt_const _, by ext j; exact j.elim0⟩
    hg_d2 (by simp)

end Theorem1

end Papers.arxiv_2503_05181
