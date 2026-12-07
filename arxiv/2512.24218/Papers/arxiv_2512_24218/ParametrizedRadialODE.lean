module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
https://arxiv.org/abs/2512.24218 (DOI: 10.23952/cot.2027.11). Original paper copyright (c)
2025-2026 Yuhki Hosoya, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Star
public import Papers.arxiv_2512_24218.Defs
public import Papers.arxiv_2512_24218.NikliborcPDE

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Parametrized Radial ODE Family: Lipschitz, Quantitative Monotonicity, and `C^k` Regularity

Local Lipschitz, strict monotonicity, quantitative sensitivity lower-bound, and `C^k` regularity
results for the two-endpoint parametrized radial ODE family `c(t; a, b, z)` solving
`c'(t) = ⟪f((1 - t) • a + t • b, c(t)), b - a⟫`, `c(0) = z` on `[0, 1]`, for Yuhki Hosoya's
"An Equivalence Result on the Order of Differentiability in Frobenius' Theorem"
(`arXiv:2512.24218v3`).

## Main declarations

- `TotalDiffEq.exists_paramRadialODE_lipschitzOn`: joint `L`-Lipschitz existence on `[0, 1]` for
  nearby `(a, b, z)`, strict monotonicity in `z`, and quantitative lower bound
  `(1 / 2) * (z₂ - z₁) ≤ c 1 a b z₂ - c 1 a b z₁` when `L * ‖b - a‖ ≤ 1 / 2`.
- `TotalDiffEq.exists_paramRadialODE_contDiffOn`: `ℕ∞`-order `C^k` smoothness of
  `(a, b, z) ↦ c 1 a b z` when `f` is `C^k`.
- `TotalDiffEq.exists_paramRadialODE_contDiffOn_nat`: `ℕ`-order wrapper for
  `TotalDiffEq.exists_paramRadialODE_contDiffOn`.

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 3.3, Proposition 2 (`\label{LEV}`, lines 350-357): local Lipschitz, `z`-monotonicity,
  and uniqueness invariance of the parametrized radial ODE family `z(t; x)`.
- Section 3.4, Theorem 1 (`\label{ODE2}`, lines 420-465): quantitative `z`-derivative lower bound
  and `C^k` smoothness of `(a, b, z) ↦ c(1; a, b, z)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Gradient NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

section ParametrizedRadialODE

private lemma ray_eq_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (xStar x : E) (t : ℝ) :
    (1 - t) • xStar + t • x = xStar + t • (x - xStar) := by
  rw [sub_smul, one_smul, smul_sub]; abel

private lemma dist_fst_le {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (p q : α × β) : dist p.1 q.1 ≤ dist p q := by
  rw [Prod.dist_eq]; exact le_max_left _ _

private lemma dist_snd_le {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (p q : α × β) : dist p.2 q.2 ≤ dist p q := by
  rw [Prod.dist_eq]; exact le_max_right _ _

private lemma hasDerivAt_proj_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → E × F} {d : E × F} {t : ℝ}
    (hγ : HasDerivAt γ d t) : HasDerivAt (fun r ↦ (γ r).2) d.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t hγ

private structure ParamRadialODECutoffData {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m) × ℝ))
    (f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) (z₀ : ℝ) where
  r : ℝ
  hr_pos : 0 < r
  hball_U : closedBall x₀ r ×ˢ closedBall z₀ r ⊆ U
  χ : EuclideanSpace ℝ (Fin m) × ℝ → ℝ
  hχ_cd : ContDiff ℝ ∞ χ
  hχ_int : closedBall x₀ (r / 2) ×ˢ closedBall z₀ (r / 2) ⊆ interior (χ ⁻¹' {1})
  hχ_tsupp : tsupport χ ⊆ ball x₀ r ×ˢ ball z₀ r
  φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  hφ_cd : ContDiff ℝ ∞ φ
  hφ_eq : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) (r + 1), φ w = w
  Bφ : ℝ
  hBφ_nn : 0 ≤ Bφ
  hφ_bound : ∀ w, ‖φ w‖ ≤ Bφ
  fCut : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)
  hfCut_def : fCut = fun p ↦ χ p • f p
  Bf : ℝ
  hBf_nn : 0 ≤ Bf
  hfCut_bound : ∀ p, ‖fCut p‖ ≤ Bf
  Lf : ℝ≥0
  hf_lip_box : LipschitzOnWith Lf f (closedBall x₀ (r / 2) ×ˢ closedBall z₀ (r / 2))
  LH : ℝ≥0
  hH_lip : LipschitzWith LH (radialODEFlowVec fCut φ)
  ε : ℝ
  hε_pos : 0 < ε
  hε_le : ε ≤ r / 2
  hc_mem : ∀ a ∈ closedBall x₀ ε, ∀ b ∈ closedBall x₀ ε, ∀ z ∈ closedBall z₀ ε,
    ∀ t ∈ Icc (0 : ℝ) 1,
      (ODE.globalSolution (radialODEFlowVec fCut φ) hH_lip (a, b - a, z) t).2.2 ∈
        closedBall z₀ (r / 2)

private lemma exists_paramRadialODECutoffData {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : LocallyLipschitzOn U f) {x₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (hx₀z₀ : (x₀, z₀) ∈ U) :
    Nonempty (ParamRadialODECutoffData U f x₀ z₀) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hx₀z₀)
  let r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_pos
  have hball_U : closedBall x₀ r₀ ×ˢ closedBall z₀ r₀ ⊆ U := fun p hp ↦
    hr_sub (mem_ball.2 <| (Prod.dist_eq (x := p) (y := (x₀, z₀))).symm ▸ max_lt
      ((mem_closedBall.1 hp.1).trans_lt (half_lt_self hr_pos))
      ((mem_closedBall.1 hp.2).trans_lt (half_lt_self hr_pos)))
  have hK_box_comp : IsCompact (closedBall x₀ (r₀ / 2) ×ˢ closedBall z₀ (r₀ / 2)) :=
    (isCompact_closedBall x₀ (r₀ / 2)).prod (isCompact_closedBall z₀ (r₀ / 2))
  have hK_box_sub :
      closedBall x₀ (r₀ / 2) ×ˢ closedBall z₀ (r₀ / 2) ⊆ ball x₀ r₀ ×ˢ ball z₀ r₀ :=
    Set.prod_mono (closedBall_subset_ball (half_lt_self hr₀_pos))
      (closedBall_subset_ball (half_lt_self hr₀_pos))
  obtain ⟨χ, hχ_cd, hχ_range, hχ_int, hχ_cpt, hχ_tsupp⟩ :=
    hK_box_comp.exists_contDiff_cutoff (isOpen_ball.prod isOpen_ball) hK_box_sub
  obtain ⟨Lχ, hχ_lip⟩ := hχ_cd.lipschitzWith_of_hasCompactSupport hχ_cpt (by simp)
  have hball_r₀_U : ball x₀ r₀ ×ˢ ball z₀ r₀ ⊆ U :=
    (Set.prod_mono ball_subset_closedBall ball_subset_closedBall).trans hball_U
  have htsupp_U : tsupport χ ⊆ U := hχ_tsupp.trans hball_r₀_U
  obtain ⟨Lf_ts, hfLip_ts⟩ := (hf.mono htsupp_U).exists_lipschitzOnWith_of_compact hχ_cpt
  obtain ⟨Lf_box, hfLip_box⟩ :=
    (hf.mono (hK_box_sub.trans hball_r₀_U)).exists_lipschitzOnWith_of_compact hK_box_comp
  obtain ⟨Bf₀, hBf₀⟩ := hχ_cpt.exists_bound_of_continuousOn
    ((hf.continuousOn.mono htsupp_U).norm)
  let Bf : ℝ := max Bf₀ 0
  have hBf_nn : 0 ≤ Bf := le_max_right _ _
  have hf_bound_ts : ∀ p ∈ tsupport χ, ‖f p‖ ≤ Bf := fun p hp ↦
    le_trans (by simpa only [Real.norm_eq_abs, abs_norm] using hBf₀ p hp) (le_max_left _ _)
  let fCut : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) := fun p ↦ χ p • f p
  obtain ⟨hfCut_lip, hfCut_bound⟩ := cutoff_smul_bounds hχ_lip
    (fun p ↦ hχ_range (mem_range_self p)) subset_rfl hfLip_ts hf_bound_ts hBf_nn
  obtain ⟨φ, Lφ, Bφ, hφ_cd, hBφ_nn, hφ_lip, hφ_bound, hφ_eq⟩ := exists_id_cutoff (m := m) (r₀ + 1)
  let LH : ℝ≥0 := max 1 (Bf.toNNReal * Lφ + Bφ.toNNReal * (Lf_ts + Lχ * Bf.toNNReal))
  have hH_lip : LipschitzWith LH (radialODEFlowVec fCut φ) :=
    lipschitzWith_radialODEFlowVec hfCut_lip hfCut_bound hBf_nn hφ_lip hφ_bound hBφ_nn
  have hconst_sol : ∀ t : ℝ,
      ODE.globalSolution (radialODEFlowVec fCut φ) hH_lip (x₀, 0, z₀) t = (x₀, 0, z₀) := fun t ↦ by
    have h0 : φ 0 = 0 := hφ_eq 0 (mem_closedBall_zero_iff.2 (by rw [norm_zero]; linarith))
    have hd : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ (x₀, (0 : EuclideanSpace ℝ (Fin m)), z₀))
        (radialODEFlowVec fCut φ (x₀, (0 : EuclideanSpace ℝ (Fin m)), z₀)) s := fun s ↦ by
      simpa [radialODEFlowVec_apply, h0] using
        (hasDerivAt_const s x₀).prodMk
          ((hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin m))).prodMk (hasDerivAt_const s z₀))
    exact (congrFun (ODE.eq_globalSolution _ hH_lip hd) t).symm
  have hc_cont : Continuous fun p :
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ) × ℝ ↦
      (ODE.globalSolution (radialODEFlowVec fCut φ) hH_lip
        (p.1.1, p.1.2.1 - p.1.1, p.1.2.2) p.2).2.2 := by
    have h1 : Continuous fun p :
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ) × ℝ ↦
        (p.2, (p.1.1, p.1.2.1 - p.1.1, p.1.2.2)) := by fun_prop
    exact continuous_snd.comp (continuous_snd.comp
      ((ODE.continuous_globalSolution (radialODEFlowVec fCut φ) hH_lip).comp h1))
  have hnear : ∀ᶠ q in 𝓝 (x₀, x₀, z₀), ∀ t ∈ Icc (0 : ℝ) 1,
      (ODE.globalSolution (radialODEFlowVec fCut φ) hH_lip
        (q.1, q.2.1 - q.1, q.2.2) t).2.2 ∈ ball z₀ (r₀ / 2) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ ↦ ?_
    have hmem : (ODE.globalSolution (radialODEFlowVec fCut φ) hH_lip
        (x₀, x₀ - x₀, z₀) t).2.2 ∈ ball z₀ (r₀ / 2) := by
      rw [sub_self, hconst_sol t]
      exact mem_ball_self (half_pos hr₀_pos)
    exact (hc_cont.continuousAt (x := ((x₀, x₀, z₀), t))).eventually (isOpen_ball.mem_nhds hmem)
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhds_iff.1 hnear
  let ε : ℝ := min (r₀ / 2) (δ / 2)
  have hc_mem : ∀ a ∈ closedBall x₀ ε, ∀ b ∈ closedBall x₀ ε, ∀ z ∈ closedBall z₀ ε,
      ∀ t ∈ Icc (0 : ℝ) 1,
        (ODE.globalSolution (radialODEFlowVec fCut φ) hH_lip (a, b - a, z) t).2.2 ∈
          closedBall z₀ (r₀ / 2) := fun a ha b hb z hz t ht ↦ by
    have hlt : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hq : (a, b, z) ∈ ball (x₀, x₀, z₀) δ := by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
      exact max_lt ((mem_closedBall.1 ha).trans_lt hlt)
        (max_lt ((mem_closedBall.1 hb).trans_lt hlt) ((mem_closedBall.1 hz).trans_lt hlt))
    exact ball_subset_closedBall (hδ_mem hq t ht)
  exact ⟨⟨r₀, hr₀_pos, hball_U, χ, hχ_cd, hχ_int, hχ_tsupp, φ, hφ_cd, hφ_eq, Bφ, hBφ_nn,
    hφ_bound, fCut, rfl, Bf, hBf_nn, hfCut_bound, Lf_box, hfLip_box, LH, hH_lip, ε,
    lt_min (half_pos hr₀_pos) (half_pos hδ_pos), min_le_left _ _, hc_mem⟩⟩

private lemma paramRadialODE_solves_and_lipschitz {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)}
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (d : ParamRadialODECutoffData U f x₀ z₀) :
    let c : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ :=
      fun t a b z ↦
        (ODE.globalSolution (radialODEFlowVec d.fCut d.φ) d.hH_lip (a, b - a, z) t).2.2
    (∀ a ∈ closedBall x₀ d.ε, ∀ b ∈ closedBall x₀ d.ε, ∀ z ∈ closedBall z₀ d.ε,
      IsRadialODESolutionOnUnit U f a b z (fun t ↦ c t a b z)) ∧
    LipschitzOnWith (Real.toNNReal (d.Bf * d.Bφ + 2 * Real.exp d.LH))
      (fun q : ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        c q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Icc 0 1 ×ˢ closedBall x₀ d.ε ×ˢ closedBall x₀ d.ε ×ˢ closedBall z₀ d.ε) := by
  let c : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ :=
    fun t a b z ↦
      (ODE.globalSolution (radialODEFlowVec d.fCut d.φ) d.hH_lip (a, b - a, z) t).2.2
  have hbox_U' : closedBall x₀ (d.r / 2) ×ˢ closedBall z₀ (d.r / 2) ⊆ U :=
    (Set.prod_mono (closedBall_subset_closedBall (half_le_self d.hr_pos.le))
      (closedBall_subset_closedBall (half_le_self d.hr_pos.le))).trans d.hball_U
  have hsol : ∀ a ∈ closedBall x₀ d.ε, ∀ b ∈ closedBall x₀ d.ε, ∀ z ∈ closedBall z₀ d.ε,
      IsRadialODESolutionOnUnit U f a b z (fun t ↦ c t a b z) := fun a ha b hb z hz ↦ by
    have ha' : a ∈ closedBall x₀ (d.r / 2) := closedBall_subset_closedBall d.hε_le ha
    have hb' : b ∈ closedBall x₀ (d.r / 2) := closedBall_subset_closedBall d.hε_le hb
    have hbox_seg : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • a + t • b, c t a b z) ∈
        closedBall x₀ (d.r / 2) ×ˢ closedBall z₀ (d.r / 2) := fun t ht ↦
      ⟨(convex_closedBall x₀ (d.r / 2)) ha' hb' (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t),
        d.hc_mem a ha b hb z hz t ht⟩
    have hba_norm : ‖b - a‖ ≤ d.r + 1 := by
      calc ‖b - a‖ ≤ ‖b - x₀‖ + ‖x₀ - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ d.r / 2 + d.r / 2 := add_le_add (mem_closedBall.1 hb')
            (by rw [norm_sub_rev]; exact mem_closedBall.1 ha')
        _ ≤ d.r + 1 := by linarith
    have hφ1 : d.φ (b - a) = b - a := d.hφ_eq _ (mem_closedBall_zero_iff.2 hba_norm)
    rw [isRadialODESolutionOnUnit_iff]
    refine ⟨?_, by simp [c], fun t ht ↦ hbox_U' (hbox_seg t ht), fun t ht ↦ ?_⟩
    · exact (continuous_snd.comp (continuous_snd.comp
        (ODE.continuous_globalSolution_apply (radialODEFlowVec d.fCut d.φ)
          d.hH_lip (a, b - a, z)))).continuousOn
    · have hχ1 : d.χ ((1 - t) • a + t • b, c t a b z) = 1 :=
        interior_subset (d.hχ_int (hbox_seg t (Ico_subset_Icc_self ht)))
      have hfst := radialODEFlow_fst d.hH_lip a (b - a) z t
      rw [← ray_eq_add_smul] at hfst
      have hmid := radialODEFlow_snd_fst d.hH_lip a (b - a) z t
      have hd := hasDerivAt_proj_snd (hasDerivAt_proj_snd
        (ODE.hasDerivAt_globalSolution (radialODEFlowVec d.fCut d.φ) d.hH_lip (a, b - a, z) t))
      have hχf : d.fCut ((1 - t) • a + t • b, c t a b z) =
          f ((1 - t) • a + t • b, c t a b z) := by
        simp [d.hfCut_def, hχ1]
      rw [radialODEFlowVec_apply, hfst, hmid, hφ1] at hd
      change HasDerivAt (fun s ↦ c s a b z)
        ⟪d.fCut ((1 - t) • a + t • b, c t a b z), b - a⟫ t at hd
      rw [hχf] at hd
      exact hd.hasDerivWithinAt
  have hlip : LipschitzOnWith (Real.toNNReal (d.Bf * d.Bφ + 2 * Real.exp d.LH))
      (fun q : ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        c q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Icc 0 1 ×ˢ closedBall x₀ d.ε ×ˢ closedBall x₀ d.ε ×ˢ closedBall z₀ d.ε) := by
    refine LipschitzOnWith.of_dist_le_mul fun q₁ _ q₂ hq₂ ↦ ?_
    have ht_diff : |c q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 - c q₂.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2| ≤
        (d.Bf * d.Bφ) * dist q₁.1 q₂.1 := by
      let γ := fun t ↦ c t q₁.2.1 q₁.2.2.1 q₁.2.2.2
      have hγ_deriv : ∀ t : ℝ, HasDerivWithinAt γ
          (⟪d.fCut ((1 - t) • q₁.2.1 + t • q₁.2.2.1, γ t), d.φ (q₁.2.2.1 - q₁.2.1)⟫)
          univ t := fun t ↦ by
        have hfst := radialODEFlow_fst d.hH_lip q₁.2.1 (q₁.2.2.1 - q₁.2.1) q₁.2.2.2 t
        rw [← ray_eq_add_smul] at hfst
        have hmid := radialODEFlow_snd_fst d.hH_lip q₁.2.1 (q₁.2.2.1 - q₁.2.1) q₁.2.2.2 t
        have hd := hasDerivAt_proj_snd (hasDerivAt_proj_snd
          (ODE.hasDerivAt_globalSolution (radialODEFlowVec d.fCut d.φ) d.hH_lip
            (q₁.2.1, q₁.2.2.1 - q₁.2.1, q₁.2.2.2) t))
        simpa only [radialODEFlowVec_apply, hfst, hmid] using hd.hasDerivWithinAt
      have hγ_bound : ∀ t ∈ univ,
          ‖⟪d.fCut ((1 - t) • q₁.2.1 + t • q₁.2.2.1, γ t), d.φ (q₁.2.2.1 - q₁.2.1)⟫‖ ≤
            d.Bf * d.Bφ := fun t _ ↦
        (Real.norm_eq_abs _).symm ▸ (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (d.hfCut_bound _) (d.hφ_bound _) (norm_nonneg _) d.hBf_nn)
      simpa only [Real.norm_eq_abs, ← Real.dist_eq] using
        convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ ↦ hγ_deriv t) hγ_bound
          (mem_univ q₂.1) (mem_univ q₁.1)
    have hx_diff : |c q₂.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 - c q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2| ≤
        (2 * Real.exp d.LH) * dist q₁ q₂ := by
      have hdist := ODE.dist_globalSolution_le (radialODEFlowVec d.fCut d.φ) d.hH_lip
        (q₁.2.1, q₁.2.2.1 - q₁.2.1, q₁.2.2.2) (q₂.2.1, q₂.2.2.1 - q₂.2.1, q₂.2.2.2) q₂.1
      have hd2 : |c q₂.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 - c q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2| ≤
          dist (ODE.globalSolution (radialODEFlowVec d.fCut d.φ) d.hH_lip
              (q₁.2.1, q₁.2.2.1 - q₁.2.1, q₁.2.2.2) q₂.1)
            (ODE.globalSolution (radialODEFlowVec d.fCut d.φ) d.hH_lip
              (q₂.2.1, q₂.2.2.1 - q₂.2.1, q₂.2.2.2) q₂.1) := by
        rw [← Real.dist_eq]
        exact (dist_snd_le _ _).trans (dist_snd_le _ _)
      have ha : dist q₁.2.1 q₂.2.1 ≤ dist q₁ q₂ :=
        (dist_fst_le q₁.2 q₂.2).trans (dist_snd_le q₁ q₂)
      have hb : dist q₁.2.2.1 q₂.2.2.1 ≤ dist q₁ q₂ :=
        (dist_fst_le q₁.2.2 q₂.2.2).trans ((dist_snd_le q₁.2 q₂.2).trans (dist_snd_le q₁ q₂))
      have hz : dist q₁.2.2.2 q₂.2.2.2 ≤ dist q₁ q₂ :=
        (dist_snd_le q₁.2.2 q₂.2.2).trans ((dist_snd_le q₁.2 q₂.2).trans (dist_snd_le q₁ q₂))
      have hw : dist (q₁.2.2.1 - q₁.2.1) (q₂.2.2.1 - q₂.2.1) ≤ 2 * dist q₁ q₂ := by
        rw [dist_eq_norm, show (q₁.2.2.1 - q₁.2.1) - (q₂.2.2.1 - q₂.2.1) =
          (q₁.2.2.1 - q₂.2.2.1) - (q₁.2.1 - q₂.2.1) by abel]
        calc ‖(q₁.2.2.1 - q₂.2.2.1) - (q₁.2.1 - q₂.2.1)‖
            ≤ dist q₁.2.2.1 q₂.2.2.1 + dist q₁.2.1 q₂.2.1 := by
              simpa only [dist_eq_norm] using norm_sub_le _ _
          _ ≤ 2 * dist q₁ q₂ := by linarith
      have hq_exp : dist (q₁.2.1, q₁.2.2.1 - q₁.2.1, q₁.2.2.2)
          (q₂.2.1, q₂.2.2.1 - q₂.2.1, q₂.2.2.2) ≤ 2 * dist q₁ q₂ := by
        rw [Prod.dist_eq, Prod.dist_eq]
        dsimp only
        have hdn : 0 ≤ dist q₁ q₂ := dist_nonneg
        exact max_le (by linarith) (max_le hw (by linarith))
      have hexp_le : Real.exp ((d.LH : ℝ) * |q₂.1|) ≤ Real.exp (d.LH : ℝ) := by
        have ht2 : |q₂.1| ≤ 1 := abs_le.2 ⟨by linarith [hq₂.1.1], hq₂.1.2⟩
        exact Real.exp_le_exp.2 (mul_le_of_le_one_right d.LH.coe_nonneg ht2)
      calc |c q₂.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 - c q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2|
          ≤ dist (q₁.2.1, q₁.2.2.1 - q₁.2.1, q₁.2.2.2)
              (q₂.2.1, q₂.2.2.1 - q₂.2.1, q₂.2.2.2) * Real.exp ((d.LH : ℝ) * |q₂.1|) :=
            hd2.trans hdist
        _ ≤ (2 * dist q₁ q₂) * Real.exp (d.LH : ℝ) := by gcongr
        _ = (2 * Real.exp (d.LH : ℝ)) * dist q₁ q₂ := by ring
    have htri : |c q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 - c q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2| ≤
        |c q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 - c q₂.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2| +
          |c q₂.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 - c q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2| := by
      simpa only [sub_add_sub_cancel] using abs_add_le
        (c q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 - c q₂.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2)
        (c q₂.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 - c q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2)
    rw [Real.dist_eq,
      Real.coe_toNNReal _ (add_nonneg (mul_nonneg d.hBf_nn d.hBφ_nn) (by positivity))]
    calc |c q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 - c q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2|
        ≤ (d.Bf * d.Bφ) * dist q₁.1 q₂.1 + (2 * Real.exp (d.LH : ℝ)) * dist q₁ q₂ :=
          htri.trans (add_le_add ht_diff hx_diff)
      _ ≤ (d.Bf * d.Bφ) * dist q₁ q₂ + (2 * Real.exp (d.LH : ℝ)) * dist q₁ q₂ := by
          gcongr; exacts [mul_nonneg d.hBf_nn d.hBφ_nn, dist_fst_le q₁ q₂]
      _ = (d.Bf * d.Bφ + 2 * Real.exp (d.LH : ℝ)) * dist q₁ q₂ := by ring
  exact ⟨hsol, hlip⟩

/-- **Parametrized radial ODE family (`\label{LEV}`, `LI4.tex` lines 350-357,
420-465):** near any `(x₀, z₀) ∈ U`, there exist `ε > 0`, `L ≥ 1`, and a family `c t a b z` solving
the two-endpoint radial ODE `c'(t) = ⟪f((1 - t) • a + t • b, c(t)), b - a⟫`, `c(0) = z` on
`[0, 1]` for all `a, b ∈ closedBall x₀ ε` and `z ∈ closedBall z₀ ε`, jointly `L`-Lipschitz on
`[0, 1] × closedBall x₀ ε × closedBall x₀ ε × closedBall z₀ ε`, strictly increasing in `z`, and
satisfying the quantitative lower bound `(1 / 2) * (z₂ - z₁) ≤ c 1 a b z₂ - c 1 a b z₁` whenever
`L * ‖b - a‖ ≤ 1 / 2`. -/
theorem exists_paramRadialODE_lipschitzOn {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : LocallyLipschitzOn U f) {x₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (hx₀z₀ : (x₀, z₀) ∈ U) :
    ∃ (ε : ℝ) (L : ℝ≥0)
      (c : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ),
      0 < ε ∧ 1 ≤ (L : ℝ) ∧
      (closedBall x₀ ε ×ˢ closedBall z₀ ε ⊆ U) ∧
      (∀ a ∈ closedBall x₀ ε, ∀ b ∈ closedBall x₀ ε, ∀ z ∈ closedBall z₀ ε,
        IsRadialODESolutionOnUnit U f a b z (fun t ↦ c t a b z)) ∧
      LipschitzOnWith L
        (fun q : ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ ↦
          c q.1 q.2.1 q.2.2.1 q.2.2.2)
        (Icc 0 1 ×ˢ closedBall x₀ ε ×ˢ closedBall x₀ ε ×ˢ closedBall z₀ ε) ∧
      (∀ a ∈ closedBall x₀ ε, ∀ b ∈ closedBall x₀ ε,
        ∀ z₁ ∈ closedBall z₀ ε, ∀ z₂ ∈ closedBall z₀ ε, z₁ < z₂ →
          ∀ t ∈ Icc (0 : ℝ) 1, c t a b z₁ < c t a b z₂) ∧
      (∀ a ∈ closedBall x₀ ε, ∀ b ∈ closedBall x₀ ε,
        ∀ z₁ ∈ closedBall z₀ ε, ∀ z₂ ∈ closedBall z₀ ε, z₁ ≤ z₂ →
          (L : ℝ) * ‖b - a‖ ≤ 1 / 2 →
            (1 / 2 : ℝ) * (z₂ - z₁) ≤ c 1 a b z₂ - c 1 a b z₁) := by
  obtain ⟨d⟩ := exists_paramRadialODECutoffData hU hf hx₀z₀
  let c : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ :=
    fun t a b z ↦
      (ODE.globalSolution (radialODEFlowVec d.fCut d.φ) d.hH_lip (a, b - a, z) t).2.2
  obtain ⟨hsol, hlip_c⟩ := paramRadialODE_solves_and_lipschitz d
  let Lc : ℝ≥0 := Real.toNNReal (d.Bf * d.Bφ + 2 * Real.exp d.LH)
  let L : ℝ≥0 := max 1 (max Lc (d.Lf * Lc))
  have h1L : 1 ≤ (L : ℝ) := by exact_mod_cast le_max_left 1 (max Lc (d.Lf * Lc))
  have hLcL : Lc ≤ L := (le_max_left Lc (d.Lf * Lc)).trans (le_max_right 1 _)
  have hLfLcL : d.Lf * Lc ≤ L := (le_max_right Lc (d.Lf * Lc)).trans (le_max_right 1 _)
  have hbox_U : closedBall x₀ d.ε ×ˢ closedBall z₀ d.ε ⊆ U :=
    (Set.prod_mono (closedBall_subset_closedBall (d.hε_le.trans (half_le_self d.hr_pos.le)))
      (closedBall_subset_closedBall (d.hε_le.trans (half_le_self d.hr_pos.le)))).trans d.hball_U
  have hmono : ∀ a ∈ closedBall x₀ d.ε, ∀ b ∈ closedBall x₀ d.ε,
      ∀ z₁ ∈ closedBall z₀ d.ε, ∀ z₂ ∈ closedBall z₀ d.ε, z₁ < z₂ →
        ∀ t ∈ Icc (0 : ℝ) 1, c t a b z₁ < c t a b z₂ := by
    intro a ha b hb z₁ hz₁ z₂ hz₂ hlt t ht
    by_contra! hle
    let g : ℝ → ℝ := fun s ↦ c s a b z₁ - c s a b z₂
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      ((isRadialODESolutionOnUnit_iff.1 (hsol a ha b hb z₁ hz₁)).1.mono
        (Icc_subset_Icc_right ht.2)).sub
        ((isRadialODESolutionOnUnit_iff.1 (hsol a ha b hb z₂ hz₂)).1.mono
          (Icc_subset_Icc_right ht.2))
    have h0_mem : 0 ∈ Icc (g 0) (g t) :=
      ⟨by simp only [g, c, ODE.globalSolution_zero]; linarith, sub_nonneg.2 hle⟩
    obtain ⟨tStar, -, htStar_eq⟩ := intermediate_value_Icc ht.1 hg_cont h0_mem
    have heq_tStar : c tStar a b z₁ = c tStar a b z₂ := sub_eq_zero.1 htStar_eq
    have hfst₁ := radialODEFlow_fst d.hH_lip a (b - a) z₁ tStar
    have hfst₂ := radialODEFlow_fst d.hH_lip a (b - a) z₂ tStar
    have hmid₁ := radialODEFlow_snd_fst d.hH_lip a (b - a) z₁ tStar
    have hmid₂ := radialODEFlow_snd_fst d.hH_lip a (b - a) z₂ tStar
    have hstate : ODE.globalSolution (radialODEFlowVec d.fCut d.φ) d.hH_lip (a, b - a, z₁) tStar =
        ODE.globalSolution (radialODEFlowVec d.fCut d.φ) d.hH_lip (a, b - a, z₂) tStar :=
      Prod.ext (hfst₁.trans hfst₂.symm) (Prod.ext (hmid₁.trans hmid₂.symm) heq_tStar)
    have h0_eq : (a, b - a, z₁) = (a, b - a, z₂) := by
      rw [← ODE.globalSolution_zero (radialODEFlowVec d.fCut d.φ) d.hH_lip (a, b - a, z₁),
        ← add_neg_cancel tStar, ODE.globalSolution_add, hstate, ← ODE.globalSolution_add,
        add_neg_cancel, ODE.globalSolution_zero]
    exact hlt.ne (congrArg (fun p ↦ p.2.2) h0_eq)
  have hlower : ∀ a ∈ closedBall x₀ d.ε, ∀ b ∈ closedBall x₀ d.ε,
      ∀ z₁ ∈ closedBall z₀ d.ε, ∀ z₂ ∈ closedBall z₀ d.ε, z₁ ≤ z₂ →
        (L : ℝ) * ‖b - a‖ ≤ 1 / 2 →
          (1 / 2 : ℝ) * (z₂ - z₁) ≤ c 1 a b z₂ - c 1 a b z₁ := by
    intro a ha b hb z₁ hz₁ z₂ hz₂ hle hba
    have ha' : a ∈ closedBall x₀ (d.r / 2) := closedBall_subset_closedBall d.hε_le ha
    have hb' : b ∈ closedBall x₀ (d.r / 2) := closedBall_subset_closedBall d.hε_le hb
    have hbox_U' : closedBall x₀ (d.r / 2) ×ˢ closedBall z₀ (d.r / 2) ⊆ U :=
      (Set.prod_mono (closedBall_subset_closedBall (half_le_self d.hr_pos.le))
        (closedBall_subset_closedBall (half_le_self d.hr_pos.le))).trans d.hball_U
    have hbox_seg (z : ℝ) (hz : z ∈ closedBall z₀ d.ε) : ∀ t ∈ Icc (0 : ℝ) 1,
        ((1 - t) • a + t • b, c t a b z) ∈ closedBall x₀ (d.r / 2) ×ˢ closedBall z₀ (d.r / 2) :=
      fun t ht ↦ ⟨(convex_closedBall x₀ (d.r / 2)) ha' hb' (sub_nonneg.2 ht.2) ht.1
        (sub_add_cancel 1 t), d.hc_mem a ha b hb z hz t ht⟩
    have hseg_cont (z : ℝ) (hz : z ∈ closedBall z₀ d.ε) : ContinuousOn
        (fun t : ℝ ↦ ⟪f ((1 - t) • a + t • b, c t a b z), b - a⟫) (Icc 0 1) :=
      ((hf.continuousOn.mono hbox_U').comp ((by fun_prop : Continuous fun t : ℝ ↦
        (1 - t) • a + t • b).continuousOn.prodMk
          (isRadialODESolutionOnUnit_iff.1 (hsol a ha b hb z hz)).1)
        (hbox_seg z hz)).inner continuousOn_const
    have hint_form (z : ℝ) (hz : z ∈ closedBall z₀ d.ε) :
        c 1 a b z - z = ∫ t in (0 : ℝ)..1, ⟪f ((1 - t) • a + t • b, c t a b z), b - a⟫ := by
      have hba_norm : ‖b - a‖ ≤ d.r + 1 := by
        calc ‖b - a‖ ≤ ‖b - x₀‖ + ‖x₀ - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ d.r / 2 + d.r / 2 := add_le_add (mem_closedBall.1 hb')
              (by rw [norm_sub_rev]; exact mem_closedBall.1 ha')
          _ ≤ d.r + 1 := by linarith
      have hφ1 : d.φ (b - a) = b - a := d.hφ_eq _ (mem_closedBall_zero_iff.2 hba_norm)
      have hderiv_seg : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ c s a b z)
          ⟪f ((1 - t) • a + t • b, c t a b z), b - a⟫ t := fun t ht ↦ by
        have hχ1 : d.χ ((1 - t) • a + t • b, c t a b z) = 1 :=
          interior_subset (d.hχ_int (hbox_seg z hz t (Ioo_subset_Icc_self ht)))
        have hfst := radialODEFlow_fst d.hH_lip a (b - a) z t
        rw [← ray_eq_add_smul] at hfst
        have hmid := radialODEFlow_snd_fst d.hH_lip a (b - a) z t
        have hd := hasDerivAt_proj_snd (hasDerivAt_proj_snd
          (ODE.hasDerivAt_globalSolution (radialODEFlowVec d.fCut d.φ) d.hH_lip (a, b - a, z) t))
        have hχf : d.fCut ((1 - t) • a + t • b, c t a b z) =
            f ((1 - t) • a + t • b, c t a b z) := by
          simp [d.hfCut_def, hχ1]
        rw [radialODEFlowVec_apply, hfst, hmid, hφ1] at hd
        change HasDerivAt (fun s ↦ c s a b z)
          ⟪d.fCut ((1 - t) • a + t • b, c t a b z), b - a⟫ t at hd
        rw [hχf] at hd
        exact hd
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (isRadialODESolutionOnUnit_iff.1 (hsol a ha b hb z hz)).1 hderiv_seg
        ((hseg_cont z hz).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      simpa [c] using hFTC.symm
    let φ₁ : ℝ → ℝ := fun t ↦ ⟪f ((1 - t) • a + t • b, c t a b z₁), b - a⟫
    let φ₂ : ℝ → ℝ := fun t ↦ ⟪f ((1 - t) • a + t • b, c t a b z₂), b - a⟫
    have hdiff_int : (c 1 a b z₂ - c 1 a b z₁) - (z₂ - z₁) =
        ∫ t in (0 : ℝ)..1, (φ₂ t - φ₁ t) := by
      have hi (z : ℝ) (hz : z ∈ closedBall z₀ d.ε) :
          IntervalIntegrable (fun t ↦ ⟪f ((1 - t) • a + t • b, c t a b z), b - a⟫) volume 0 1 :=
        ((hseg_cont z hz).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      rw [intervalIntegral.integral_sub (hi z₂ hz₂) (hi z₁ hz₁),
        ← hint_form z₂ hz₂, ← hint_form z₁ hz₁]
      ring
    have hbound_int : ‖∫ t in (0 : ℝ)..1, (φ₂ t - φ₁ t)‖ ≤ (1 / 2 : ℝ) * (z₂ - z₁) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 / 2 : ℝ) * (z₂ - z₁))
        fun t ht ↦ ?_).trans (by rw [sub_zero, abs_one, mul_one])
      rw [uIoc_of_le zero_le_one] at ht
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hcf : ‖f ((1 - t) • a + t • b, c t a b z₂) -
          f ((1 - t) • a + t • b, c t a b z₁)‖ ≤ (d.Lf : ℝ) * |c t a b z₂ - c t a b z₁| := by
        rw [← dist_eq_norm]
        refine (d.hf_lip_box.dist_le_mul _ (hbox_seg z₂ hz₂ t ht_icc) _
          (hbox_seg z₁ hz₁ t ht_icc)).trans_eq ?_
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      have hcc : |c t a b z₂ - c t a b z₁| ≤ (Lc : ℝ) * (z₂ - z₁) := by
        rw [← Real.dist_eq]
        refine (hlip_c.dist_le_mul (t, a, b, z₂) ⟨ht_icc, ha, hb, hz₂⟩
          (t, a, b, z₁) ⟨ht_icc, ha, hb, hz₁⟩).trans_eq ?_
        dsimp only [Lc]
        simp only [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hle)]
        rw [max_eq_right (sub_nonneg.2 hle), max_eq_right (sub_nonneg.2 hle),
          max_eq_right (sub_nonneg.2 hle)]
      have hLfLc : ((d.Lf : ℝ) * (Lc : ℝ)) ≤ (L : ℝ) := by exact_mod_cast hLfLcL
      rw [Real.norm_eq_abs]
      calc |φ₂ t - φ₁ t|
          = |⟪f ((1 - t) • a + t • b, c t a b z₂) -
              f ((1 - t) • a + t • b, c t a b z₁), b - a⟫| := by
            simp only [φ₁, φ₂, inner_sub_left]
        _ ≤ ‖f ((1 - t) • a + t • b, c t a b z₂) -
              f ((1 - t) • a + t • b, c t a b z₁)‖ * ‖b - a‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ((d.Lf : ℝ) * |c t a b z₂ - c t a b z₁|) * ‖b - a‖ := by gcongr
        _ ≤ ((d.Lf : ℝ) * ((Lc : ℝ) * (z₂ - z₁))) * ‖b - a‖ := by gcongr
        _ = ((d.Lf : ℝ) * (Lc : ℝ)) * ‖b - a‖ * (z₂ - z₁) := by ring
        _ ≤ (L : ℝ) * ‖b - a‖ * (z₂ - z₁) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLfLc (norm_nonneg _))
              (sub_nonneg.2 hle)
        _ ≤ (1 / 2 : ℝ) * (z₂ - z₁) :=
            mul_le_mul_of_nonneg_right hba (sub_nonneg.2 hle)
    rw [Real.norm_eq_abs] at hbound_int
    linarith [(abs_le.1 hbound_int).1]
  exact ⟨d.ε, L, c, d.hε_pos, h1L, hbox_U, hsol, hlip_c.weaken hLcL, hmono, hlower⟩

/-- **Smoothness upgrade for the parametrized radial ODE (`LI4.tex` line 464):** if `f` is `C^k`
(`k : ℕ∞`) on `U` and `c t a b z` solves the two-endpoint radial ODE on `[0, 1]` for all
`a, b ∈ closedBall x₀ ε` and `z ∈ closedBall z₀ ε`, then `(a, b, z) ↦ c 1 a b z` is `C^k` on
`ball x₀ ε₁ ×ˢ ball x₀ ε₁ ×ˢ ball z₀ ε₁` for some `0 < ε₁ ≤ ε`. -/
theorem exists_paramRadialODE_contDiffOn {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : LocallyLipschitzOn U f) {k : ℕ∞} (hf_cd : ContDiffOn ℝ k f U)
    {x₀ : EuclideanSpace ℝ (Fin m)} {z₀ ε : ℝ}
    (hx₀z₀ : (x₀, z₀) ∈ U) (hε : 0 < ε)
    {c : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hc : ∀ a ∈ closedBall x₀ ε, ∀ b ∈ closedBall x₀ ε, ∀ z ∈ closedBall z₀ ε,
      IsRadialODESolutionOnUnit U f a b z (fun t ↦ c t a b z)) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ ε ∧
      ContDiffOn ℝ k
        (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ ↦
          c 1 q.1 q.2.1 q.2.2)
        (ball x₀ ε₁ ×ˢ ball x₀ ε₁ ×ˢ ball z₀ ε₁) := by
  obtain ⟨d⟩ := exists_paramRadialODECutoffData hU hf hx₀z₀
  let c₀ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ :=
    fun t a b z ↦
      (ODE.globalSolution (radialODEFlowVec d.fCut d.φ) d.hH_lip (a, b - a, z) t).2.2
  obtain ⟨hsol₀, hlip₀⟩ := paramRadialODE_solves_and_lipschitz d
  let ε₁ : ℝ := min ε d.ε
  have hε₁_pos : 0 < ε₁ := lt_min hε d.hε_pos
  have heq : EqOn
      (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ ↦ c 1 q.1 q.2.1 q.2.2)
      (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ ↦ c₀ 1 q.1 q.2.1 q.2.2)
      (ball x₀ ε₁ ×ˢ ball x₀ ε₁ ×ˢ ball z₀ ε₁) := by
    rintro ⟨a, b, z⟩ ⟨ha, hb, hz⟩
    exact eqOn_Icc_of_isRadialODESolutionOnUnit hU hf
      (hc a (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) ha))
        b (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hb))
        z (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hz)))
      (hsol₀ a (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) ha))
        b (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hb))
        z (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hz)))
      (right_mem_Icc.2 zero_le_one)
  have htsupp_U : tsupport d.χ ⊆ U := d.hχ_tsupp.trans <|
    (Set.prod_mono ball_subset_closedBall ball_subset_closedBall).trans d.hball_U
  have h_succ (n : ℕ∞) (hf_n : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f U) :
      ContDiffOn ℝ ((n : ℕ∞ω) + 1)
        (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ ↦ c₀ 1 q.1 q.2.1 q.2.2)
        univ := by
    have hfCut_cd : ContDiff ℝ ((n : ℕ∞ω) + 1) d.fCut := by
      rw [d.hfCut_def]
      exact hf_n.contDiff_smul_of_tsupport_subset hU (d.hχ_cd.of_le (by simp)).contDiffOn htsupp_U
    have hH_cd := contDiff_radialODEFlowVec hfCut_cd (d.hφ_cd.of_le (by simp))
    have hsol_cd := ODE.contDiff_globalSolution (radialODEFlowVec d.fCut d.φ) d.hH_lip
      (n := n) hH_cd
    have hcomp : ContDiff ℝ ((n : ℕ∞ω) + 1)
        (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ ↦
          ((q.1, q.2.1 - q.1, q.2.2), (1 : ℝ))) :=
      (contDiff_fst.prodMk ((contDiff_snd.fst.sub contDiff_fst).prodMk contDiff_snd.snd)).prodMk
        contDiff_const
    exact (contDiff_snd.snd.comp (hsol_cd.comp hcomp)).contDiffOn
  have hc₀_cd : ContDiffOn ℝ k
      (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ ↦ c₀ 1 q.1 q.2.1 q.2.2)
      (ball x₀ ε₁ ×ˢ ball x₀ ε₁ ×ˢ ball z₀ ε₁) := by
    induction k using ENat.recTopCoe with
    | top =>
      have htop : ((⊤ : ℕ∞) : ℕ∞ω) + 1 = ∞ := by
        rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
      rw [← htop]
      exact (h_succ ⊤ (by simpa [htop] using hf_cd)).mono (subset_univ _)
    | coe k =>
      cases k with
      | zero =>
        rw [Nat.cast_zero, WithTop.coe_zero, contDiffOn_zero]
        have hsub : (ball x₀ ε₁ ×ˢ ball x₀ ε₁ ×ˢ ball z₀ ε₁) ⊆
            (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ ↦
              ((1 : ℝ), q)) ⁻¹'
              (Icc 0 1 ×ˢ closedBall x₀ d.ε ×ˢ closedBall x₀ d.ε ×ˢ closedBall z₀ d.ε) := by
          rintro ⟨a, b, z⟩ ⟨ha, hb, hz⟩
          exact ⟨right_mem_Icc.2 zero_le_one,
            ball_subset_closedBall (ball_subset_ball (min_le_right _ _) ha),
            ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hb),
            ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hz)⟩
        exact hlip₀.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsub
      | succ k =>
        simpa [Nat.cast_add] using (h_succ k (by exact_mod_cast hf_cd)).mono (subset_univ _)
  exact ⟨ε₁, hε₁_pos, min_le_left _ _, hc₀_cd.congr heq⟩

/-- Natural-order wrapper for `TotalDiffEq.exists_paramRadialODE_contDiffOn`. -/
theorem exists_paramRadialODE_contDiffOn_nat {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : LocallyLipschitzOn U f) {k : ℕ} (hf_cd : ContDiffOn ℝ k f U)
    {x₀ : EuclideanSpace ℝ (Fin m)} {z₀ ε : ℝ}
    (hx₀z₀ : (x₀, z₀) ∈ U) (hε : 0 < ε)
    {c : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hc : ∀ a ∈ closedBall x₀ ε, ∀ b ∈ closedBall x₀ ε, ∀ z ∈ closedBall z₀ ε,
      IsRadialODESolutionOnUnit U f a b z (fun t ↦ c t a b z)) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ ε ∧
      ContDiffOn ℝ k
        (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ ↦
          c 1 q.1 q.2.1 q.2.2)
        (ball x₀ ε₁ ×ˢ ball x₀ ε₁ ×ˢ ball z₀ ε₁) := by
  exact_mod_cast exists_paramRadialODE_contDiffOn hU hf (k := (k : ℕ∞))
    (by exact_mod_cast hf_cd) hx₀z₀ hε hc

end ParametrizedRadialODE

end TotalDiffEq

end Papers.arxiv_2512_24218
