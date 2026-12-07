module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Djameleddine Belgoumri, Mohamed
   Reda Bouadjenek, Hakim Hacid, Imran Razzak, Sunil Aryal, "Rolling Ball Optimizer: Learning by
   ironing out loss landscape wrinkles", arXiv:2505.19527 (v3),
   https://arxiv.org/abs/2505.19527. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19527.OffsetManifold
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries

/-!
# Weak Ironing, Parameterized Surface Ironing, and the Strong Ironing Conjecture

This module formalizes weak ironing, the parameterized-surface ironing corollary, the motivating
Riemann-function smoothing example, and the strong ironing conjecture of `arXiv:2505.19527v3`
under standard Lean axioms.

## Main declarations

- `weak_ironing`, `weak_ironing_uniformOn_compact`, `weak_ironing_of_bddAbove`,
  `weak_ironing_upperOffsetSet`: locally uniform convergence `φ_ρ - ρ → sup φ` as `ρ → +∞` for
  bounded functions (generalizing away continuity on `φ` as noted in Footnote 6 of the appendix)
  together with the upper-offset-manifold Hausdorff formulation for continuous bounded `φ`.
- `riemannFunction`, `continuous_riemannFunction`, `isBounded_range_riemannFunction`,
  `weak_ironing_riemannFunction`: convergence, continuity, boundedness, and weak ironing for the
  Riemann function `f(θ) = ∑_{n=1}^∞ (1 / n²) sin(n² θ)`.
- `upperOffsetSet_range_eq_graph_of_large`, `ironing_corollary`: surface ironing on maps
  `Φ : ℝ^d → ℝ^(d + 1)` with bounded vertical coordinate whose image intersects every vertical
  line.
- `StrongIroningConjecture`, `strongIroning_const_shift`, `strongIroning_zero_one_witness`:
  statement of the strong ironing conjecture via `Metric.IsQuasiIsometry 1 (ε ρ)` together with
  constant-shift witnesses.

## Source correspondence

- `analysis.tex`: Riemann function (`\label{fig:smoothing}`),
  Lemma 1 (`\label{lemma:weak-ironing}`), and Conjecture 3 (`\label{conj:strong-ironing}`).
- `proofs.tex`: proof of Lemma 1 (`\label{lemma:weak-ironing}`),
  Corollary 3 (`\label{lemma:ironing}` and Footnote 6), and Conjecture 4
  (`\label{conj:strong-ironing}` restatement).
-/

public section

namespace Papers.arxiv_2505_19527

open Filter Metric Set Topology
open scoped InnerProductSpace

section WeakIroning

variable {d : ℕ}

private theorem radius_sub_sqrt_le {r ρ A ε : ℝ} (hr0 : 0 ≤ r) (hrA : r ≤ A)
    (hAρ : A < ρ) (hlt_eps : 2 * A ^ 2 < ρ * ε) :
    ρ - Real.sqrt (ρ ^ 2 - r ^ 2) < ε / 2 := by
  have hρpos : 0 < ρ := (hr0.trans hrA).trans_lt hAρ
  have hsq_nn : 0 ≤ ρ ^ 2 - r ^ 2 := by nlinarith [hrA.trans_lt hAρ]
  set s := Real.sqrt (ρ ^ 2 - r ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = ρ ^ 2 - r ^ 2 := Real.sq_sqrt hsq_nn
  have hs_le : s ≤ ρ := by nlinarith
  have hprod : (ρ - s) * (ρ + s) = r ^ 2 := by
    calc (ρ - s) * (ρ + s) = ρ ^ 2 - s ^ 2 := by ring
      _ = r ^ 2 := by rw [hs_sq]; ring
  nlinarith

/-- Uniform convergence on compact sets for `upperOffset φ ρ - ρ → sSup (Set.range φ)`
assuming only that `φ` is bounded above. -/
theorem weak_ironing_uniformOn_compact_of_bddAbove {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : BddAbove (Set.range φ)) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun ρ θ ↦ upperOffset φ ρ θ - ρ)
      (fun _ ↦ sSup (Set.range φ)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set M : ℝ := sSup (Set.range φ)
  have hne : (Set.range φ).Nonempty := ⟨φ 0, 0, rfl⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨θ₁, hθ₁⟩
  · exact Eventually.of_forall fun _ _ hθ ↦ False.elim hθ
  obtain ⟨_, ⟨θ₀, rfl⟩, hy₀⟩ := exists_lt_of_lt_csSup hne (sub_lt_self M (half_pos hε))
  obtain ⟨A, hA⟩ := hK.bddAbove_image ((continuous_const.sub continuous_id).norm.continuousOn)
  have hA_nn : 0 ≤ A := (norm_nonneg (θ₀ - θ₁)).trans (hA ⟨θ₁, hθ₁, rfl⟩)
  set B := max A (2 * A ^ 2 / ε)
  refine eventually_atTop.mpr ⟨B + 1, fun ρ hρ θ hθ ↦ ?_⟩
  have hBρ : B < ρ := lt_of_lt_of_le (lt_add_one B) hρ
  have hAρ : A < ρ := (le_max_left _ _).trans_lt hBρ
  have hlt_eps : 2 * A ^ 2 < ρ * ε := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hBρ)
  have hρpos : 0 < ρ := hA_nn.trans_lt hAρ
  have hθA : ‖θ₀ - θ‖ ≤ A := hA ⟨θ, hθ, rfl⟩
  have hM_all : ∀ θ', φ θ' ≤ M := fun θ' ↦ le_csSup hbdd ⟨θ', rfl⟩
  have hup := upperOffset_le_add_radius hρpos hM_all θ
  have hlo := add_sqrt_le_upperOffset hρpos (hθA.trans_lt hAρ)
    (upperOffset_set_bddAbove hρpos.le hM_all θ)
  have hgap := radius_sub_sqrt_le (norm_nonneg _) hθA hAρ hlt_eps
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith only [hup, hlo, hgap, hy₀, hε]

/-- Locally uniform convergence for `upperOffset φ ρ - ρ → sSup (Set.range φ)` when `φ` is
bounded above. -/
theorem weak_ironing_of_bddAbove {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : BddAbove (Set.range φ)) :
    TendstoLocallyUniformly (fun ρ θ ↦ upperOffset φ ρ θ - ρ)
      (fun _ ↦ sSup (Set.range φ)) atTop :=
  tendstoLocallyUniformly_iff_forall_isCompact.mpr
    fun _ hK ↦ weak_ironing_uniformOn_compact_of_bddAbove hbdd hK

/-- Weak ironing: for every bounded function `φ : ℝ^d → ℝ` (including all bounded continuous
functions), `φ_ρ - ρ → sup φ` locally uniformly as `ρ → +∞`. -/
theorem weak_ironing {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : Bornology.IsBounded (Set.range φ)) :
    TendstoLocallyUniformly (fun ρ θ ↦ upperOffset φ ρ θ - ρ)
      (fun _ ↦ sSup (Set.range φ)) atTop :=
  weak_ironing_of_bddAbove hbdd.bddAbove

/-- Compact-uniform specialization of `weak_ironing`: for every bounded `φ : ℝ^d → ℝ` and every
compact `K ⊂ ℝ^d`, `φ_ρ - ρ → sup φ` uniformly on `K`. -/
theorem weak_ironing_uniformOn_compact {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : Bornology.IsBounded (Set.range φ))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun ρ θ ↦ upperOffset φ ρ θ - ρ)
      (fun _ ↦ sSup (Set.range φ)) atTop K :=
  weak_ironing_uniformOn_compact_of_bddAbove hbdd.bddAbove hK

/-- Geometric upper-offset-manifold formulation of weak ironing for continuous bounded
`φ : ℝ^d → ℝ`:
for every `ρ > 0`, `upperOffsetSet (graph φ) ρ = graph (upperOffset φ ρ)`, and on every compact
`K ⊂ ℝ^d`, `S(graph φ, ρ) ∩ (K × ℝ)` converges in Hausdorff distance to `K × {ρ + sup φ}` as
`ρ → +∞`. -/
theorem weak_ironing_upperOffsetSet {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) (hbdd : Bornology.IsBounded (Set.range φ))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    (∀ ρ : ℝ, 0 < ρ → upperOffsetSet (graph φ) ρ = graph (upperOffset φ ρ)) ∧
      Tendsto
        (fun ρ ↦ Metric.hausdorffDist
          (upperOffsetSet (graph φ) ρ ∩ (paramProj d ⁻¹' K))
          ((fun θ ↦ graphPt d θ (ρ + sSup (Set.range φ))) '' K))
        atTop (𝓝 0) := by
  refine ⟨fun ρ hρ ↦ upperOffsetSet_graph_eq hφ hρ, ?_⟩
  set M := sSup (Set.range φ)
  have hunif := weak_ironing_uniformOn_compact hbdd hK
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ :=
    eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε))
  refine ⟨max R₀ 1, fun ρ hρ ↦ ?_⟩
  have hρ₀ : R₀ ≤ ρ := (le_max_left _ _).trans hρ
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hρ)
  rw [upperOffsetSet_graph_eq hφ hρ_pos, graph_inter_paramProj_preimage,
    Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  have hle : Metric.hausdorffDist ((fun θ ↦ graphPt d θ (upperOffset φ ρ θ)) '' K)
      ((fun θ ↦ graphPt d θ (ρ + M)) '' K) ≤ ε / 2 := by
    refine Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_
    · rintro _ ⟨θ, hθ, rfl⟩
      refine ⟨graphPt d θ (ρ + M), ⟨θ, hθ, rfl⟩, ?_⟩
      rw [dist_graphPt_same]
      have h := hR₀ ρ hρ₀ θ hθ; rw [Real.dist_eq, abs_sub_comm] at h
      simpa [sub_sub] using h.le
    · rintro _ ⟨θ, hθ, rfl⟩
      refine ⟨graphPt d θ (upperOffset φ ρ θ), ⟨θ, hθ, rfl⟩, ?_⟩
      rw [dist_graphPt_same,
        show ρ + M - upperOffset φ ρ θ = M - (upperOffset φ ρ θ - ρ) by ring]
      exact (Real.dist_eq _ _ ▸ hR₀ ρ hρ₀ θ hθ).le
  linarith

/-- The 1D Riemann function `f(θ) = ∑_{n=1}^∞ (1 / n²) sin(n² θ)` used to illustrate oscillatory
landscape smoothing. -/
noncomputable def riemannFunction (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ∑' n : ℕ, (1 / ((n + 1 : ℝ) ^ 2)) * Real.sin (((n + 1 : ℝ) ^ 2) * θ 0)

private theorem summable_inv_succ_sq : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ 2)) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  exact h.congr fun n ↦ by push_cast; rfl

private theorem norm_riemannTerm_le (n : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) :
    ‖(1 / ((n + 1 : ℝ) ^ 2)) * Real.sin (((n + 1 : ℝ) ^ 2) * θ 0)‖ ≤
      1 / ((n + 1 : ℝ) ^ 2) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- Continuity of `riemannFunction` via the Weierstrass M-test. -/
theorem continuous_riemannFunction : Continuous riemannFunction := by
  refine continuous_tsum (fun n ↦ ?_) summable_inv_succ_sq norm_riemannTerm_le
  exact continuous_const.mul
    (Real.continuous_sin.comp (continuous_const.mul (EuclideanSpace.proj 0).continuous))

/-- Global boundedness of `riemannFunction`. -/
theorem isBounded_range_riemannFunction : Bornology.IsBounded (Set.range riemannFunction) := by
  set B := ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ 2)
  refine (isCompact_Icc (a := -B) (b := B)).isBounded.subset ?_
  rintro _ ⟨θ, rfl⟩
  rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]
  have hle : ∀ n : ℕ,
      ‖(1 / ((n + 1 : ℝ) ^ 2)) * Real.sin (((n + 1 : ℝ) ^ 2) * θ 0)‖ ≤
        1 / ((n + 1 : ℝ) ^ 2) := fun n ↦ norm_riemannTerm_le n θ
  have hsum : Summable (fun n : ℕ ↦
      (1 / ((n + 1 : ℝ) ^ 2)) * Real.sin (((n + 1 : ℝ) ^ 2) * θ 0)) :=
    summable_inv_succ_sq.of_norm_bounded hle
  exact (norm_tsum_le_tsum_norm hsum.norm).trans
    (Summable.tsum_le_tsum hle hsum.norm summable_inv_succ_sq)

/-- Weak ironing instantiated on `riemannFunction`: `riemannFunction_ρ - ρ` converges locally
uniformly to `sSup (Set.range riemannFunction)` as `ρ → +∞`. -/
theorem weak_ironing_riemannFunction :
    Continuous riemannFunction ∧ Bornology.IsBounded (Set.range riemannFunction) ∧
      TendstoLocallyUniformly (fun ρ θ ↦ upperOffset riemannFunction ρ θ - ρ)
        (fun _ ↦ sSup (Set.range riemannFunction)) atTop :=
  ⟨continuous_riemannFunction, isBounded_range_riemannFunction,
    weak_ironing isBounded_range_riemannFunction⟩

end WeakIroning

section GeneralSurfaceIroning

variable {d : ℕ}

private noncomputable def fiberSup (Γ : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {y : ℝ | graphPt d θ y ∈ Γ}

private theorem fiberSup_bounds {Γ : Set (EuclideanSpace ℝ (Fin (d + 1)))} {m M : ℝ}
    (hvert : ∀ θ : EuclideanSpace ℝ (Fin d), ∃ y : ℝ, graphPt d θ y ∈ Γ)
    (hbounds : ∀ p ∈ Γ, m ≤ heightProj d p ∧ heightProj d p ≤ M)
    (θ : EuclideanSpace ℝ (Fin d)) :
    m ≤ fiberSup Γ θ ∧ fiberSup Γ θ ≤ M := by
  obtain ⟨y₀, hy₀⟩ := hvert θ
  have hbd : BddAbove {y : ℝ | graphPt d θ y ∈ Γ} :=
    ⟨M, fun y hy ↦ by simpa [heightProj_graphPt] using (hbounds _ hy).2⟩
  have hlo : m ≤ y₀ := by simpa [heightProj_graphPt] using (hbounds _ hy₀).1
  exact ⟨hlo.trans (le_csSup hbd hy₀),
    csSup_le ⟨y₀, hy₀⟩ fun y hy ↦ by simpa [heightProj_graphPt] using (hbounds _ hy).2⟩

private theorem bddAbove_thickening_fiber {Γ : Set (EuclideanSpace ℝ (Fin (d + 1)))} {m M : ℝ}
    (hbounds : ∀ p ∈ Γ, m ≤ heightProj d p ∧ heightProj d p ≤ M)
    {ρ : ℝ} (hρ : 0 < ρ) (θ : EuclideanSpace ℝ (Fin d)) :
    BddAbove {y : ℝ | graphPt d θ y ∈ Metric.thickening ρ Γ} := by
  refine ⟨M + ρ, fun y hy ↦ ?_⟩
  change graphPt d θ y ∈ Metric.thickening ρ Γ at hy
  rw [graphPt_mem_thickening_iff hρ.le] at hy
  rcases hy with ⟨p, hp, hlt⟩
  have hysq : (y - heightProj d p) ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg ‖paramProj d p - θ‖]
  have hy_lt : y - heightProj d p < ρ := by nlinarith
  linarith [(hbounds p hp).2]

private theorem setUpperOffset_eq_upperOffset_fiberSup
    {Γ : Set (EuclideanSpace ℝ (Fin (d + 1)))} {m M : ℝ}
    (hvert : ∀ θ : EuclideanSpace ℝ (Fin d), ∃ y : ℝ, graphPt d θ y ∈ Γ)
    (hbounds : ∀ p ∈ Γ, m ≤ heightProj d p ∧ heightProj d p ≤ M)
    {ρ : ℝ} (hρ : 0 < ρ) (θ : EuclideanSpace ℝ (Fin d)) :
    setUpperOffset Γ ρ θ = upperOffset (fiberSup Γ) ρ θ := by
  have hφ := fiberSup_bounds hvert hbounds
  obtain ⟨y₀, hy₀⟩ := hvert θ
  have hne_set : {y : ℝ | graphPt d θ y ∈ Metric.thickening ρ Γ}.Nonempty :=
    ⟨y₀, Metric.self_subset_thickening hρ _ hy₀⟩
  have hbdd_uo := upperOffset_set_bddAbove hρ.le (fun θ' ↦ (hφ θ').2) θ
  have hbdd_set := bddAbove_thickening_fiber hbounds hρ θ
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_set fun y hy ↦ ?_
    change graphPt d θ y ∈ Metric.thickening ρ Γ at hy
    rw [graphPt_mem_thickening_iff hρ.le] at hy
    rcases hy with ⟨p, hp, hlt⟩
    have hnorm_lt : ‖paramProj d p - θ‖ < ρ := by
      have : ‖paramProj d p - θ‖ ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg (y - heightProj d p)]
      nlinarith [norm_nonneg (paramProj d p - θ)]
    have hr_nn : 0 ≤ ρ ^ 2 - ‖paramProj d p - θ‖ ^ 2 := by
      linarith [sq_nonneg (y - heightProj d p)]
    have hy_le : y ≤ heightProj d p + Real.sqrt (ρ ^ 2 - ‖paramProj d p - θ‖ ^ 2) := by
      have hsq : (y - heightProj d p) ^ 2 < Real.sqrt (ρ ^ 2 - ‖paramProj d p - θ‖ ^ 2) ^ 2 := by
        rw [Real.sq_sqrt hr_nn]; linarith
      nlinarith [Real.sqrt_nonneg (ρ ^ 2 - ‖paramProj d p - θ‖ ^ 2)]
    have hp_fib : heightProj d p ≤ fiberSup Γ (paramProj d p) := by
      refine le_csSup ⟨M, fun z hz ↦ by simpa [heightProj_graphPt] using (hbounds _ hz).2⟩ ?_
      change graphPt d (paramProj d p) (heightProj d p) ∈ Γ
      simpa [graphPt_paramProj_heightProj] using hp
    linarith [add_sqrt_le_upperOffset hρ hnorm_lt hbdd_uo]
  · rw [upperOffset_eq_sSup_sqrt hρ θ hbdd_uo]
    refine csSup_le ⟨fiberSup Γ θ + Real.sqrt (ρ ^ 2 - ‖θ - θ‖ ^ 2), θ, by simpa, rfl⟩ ?_
    rintro _ ⟨θ', hθ', rfl⟩
    have hr_pos : 0 < ρ ^ 2 - ‖θ' - θ‖ ^ 2 := by nlinarith [norm_nonneg (θ' - θ)]
    set S := Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hr_pos
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨y₀', hy₀'⟩ := hvert θ'
    obtain ⟨y', hy'_mem, hy'_gt⟩ := exists_lt_of_lt_csSup
      (⟨y₀', hy₀'⟩ : {y' : ℝ | graphPt d θ' y' ∈ Γ}.Nonempty)
      (sub_lt_self (fiberSup Γ θ') (half_pos hε))
    set δ := min (ε / 2) (S / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hS_pos)
    have hδ_lt : δ < S := (min_le_right _ _).trans_lt (half_lt_self hS_pos)
    have hy_thick : graphPt d θ (y' + (S - δ)) ∈ Metric.thickening ρ Γ := by
      rw [graphPt_mem_thickening_iff hρ.le]
      refine ⟨graphPt d θ' y', hy'_mem, ?_⟩
      rw [paramProj_graphPt, heightProj_graphPt, show y' + (S - δ) - y' = S - δ by ring]
      have hsq_lt : (S - δ) ^ 2 < S ^ 2 := by nlinarith [sub_nonneg.mpr hδ_lt.le]
      rw [Real.sq_sqrt hr_pos.le] at hsq_lt; linarith
    have hy_le : y' + (S - δ) ≤ setUpperOffset Γ ρ θ := le_csSup hbdd_set hy_thick
    linarith [min_le_left (ε / 2) (S / 2)]

private theorem graphPt_mem_thickening_of_between_M_and_upperOffset
    {Γ : Set (EuclideanSpace ℝ (Fin (d + 1)))} {m M : ℝ}
    (hvert : ∀ θ : EuclideanSpace ℝ (Fin d), ∃ y : ℝ, graphPt d θ y ∈ Γ)
    (hbounds : ∀ p ∈ Γ, m ≤ heightProj d p ∧ heightProj d p ≤ M)
    {ρ : ℝ} (hρ : 0 < ρ) {θ : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (hM : M < y) (hy : y < upperOffset (fiberSup Γ) ρ θ) :
    graphPt d θ y ∈ Metric.thickening ρ Γ := by
  have hsuo := setUpperOffset_eq_upperOffset_fiberSup hvert hbounds hρ θ
  obtain ⟨y₀, hy₀⟩ := hvert θ
  obtain ⟨y', hy'_thick, hy'_gt⟩ := exists_lt_of_lt_csSup
    (⟨y₀, Metric.self_subset_thickening hρ _ hy₀⟩ :
      {z : ℝ | graphPt d θ z ∈ Metric.thickening ρ Γ}.Nonempty) (hsuo ▸ hy)
  change graphPt d θ y' ∈ Metric.thickening ρ Γ at hy'_thick
  rw [graphPt_mem_thickening_iff hρ.le] at hy'_thick ⊢
  rcases hy'_thick with ⟨q, hq, hq_lt⟩
  exact ⟨q, hq, by nlinarith [(hbounds q hq).2]⟩

/-- For any `Γ ⊂ ℝ^(d + 1)` with heights in `[m, M]` meeting every vertical line and `ρ > 0`,
`(θ, (fiberSup Γ)_ρ(θ))` lies in `frontier (Metric.thickening ρ Γ)`. -/
theorem graphPt_upperOffset_fiberSup_mem_frontier
    {Γ : Set (EuclideanSpace ℝ (Fin (d + 1)))} {m M : ℝ}
    (hvert : ∀ θ : EuclideanSpace ℝ (Fin d), ∃ y : ℝ, graphPt d θ y ∈ Γ)
    (hbounds : ∀ p ∈ Γ, m ≤ heightProj d p ∧ heightProj d p ≤ M)
    {ρ : ℝ} (hρ : 0 < ρ) (θ : EuclideanSpace ℝ (Fin d)) :
    graphPt d θ (upperOffset (sSup {y : ℝ | graphPt d · y ∈ Γ}) ρ θ) ∈
      frontier (Metric.thickening ρ Γ) := by
  change graphPt d θ (upperOffset (fiberSup Γ) ρ θ) ∈ frontier (Metric.thickening ρ Γ)
  rw [Metric.isOpen_thickening.frontier_eq]
  have hsuo := setUpperOffset_eq_upperOffset_fiberSup hvert hbounds hρ θ
  have hbdd := bddAbove_thickening_fiber hbounds hρ θ
  obtain ⟨y₀, hy₀⟩ := hvert θ
  have hne : {y : ℝ | graphPt d θ y ∈ Metric.thickening ρ Γ}.Nonempty :=
    ⟨y₀, Metric.self_subset_thickening hρ _ hy₀⟩
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨y, hy_mem, hy_gt⟩ :=
      exists_lt_of_lt_csSup hne (sub_lt_self (setUpperOffset Γ ρ θ) hε)
    have hy_le : y ≤ setUpperOffset Γ ρ θ := le_csSup hbdd hy_mem
    refine ⟨graphPt d θ y, hy_mem, ?_⟩
    rw [dist_graphPt_same, abs_of_nonneg (by linarith)]; linarith
  · rcases Metric.isOpen_iff.mp Metric.isOpen_thickening _ hmem with ⟨δ, hδ_pos, hball⟩
    have hmem' : graphPt d θ (upperOffset (fiberSup Γ) ρ θ + δ / 2) ∈ Metric.thickening ρ Γ :=
      hball (by
        rw [Metric.mem_ball, dist_graphPt_same, add_sub_cancel_left,
          abs_of_pos (half_pos hδ_pos)]
        linarith)
    have hle : upperOffset (fiberSup Γ) ρ θ + δ / 2 ≤ setUpperOffset Γ ρ θ := le_csSup hbdd hmem'
    linarith

private theorem height_le_upperOffset_fiberSup_of_mem_closure
    {Γ : Set (EuclideanSpace ℝ (Fin (d + 1)))} {m M : ℝ}
    (hvert : ∀ θ : EuclideanSpace ℝ (Fin d), ∃ y : ℝ, graphPt d θ y ∈ Γ)
    (hbounds : ∀ p ∈ Γ, m ≤ heightProj d p ∧ heightProj d p ≤ M)
    {ρ : ℝ} (hρ_large : M - m < ρ) {θ : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (hmem : graphPt d θ y ∈ closure (Metric.thickening ρ Γ)) :
    y ≤ upperOffset (fiberSup Γ) ρ θ := by
  have hmM : m ≤ M := by obtain ⟨y₀, hy₀⟩ := hvert 0; linarith [hbounds _ hy₀]
  have hρ : 0 < ρ := by linarith
  have hφ := fiberSup_bounds hvert hbounds
  have hbddθ := upperOffset_set_bddAbove hρ.le (fun θ' ↦ (hφ θ').2) θ
  by_contra hlt; push Not at hlt
  set η := (y - upperOffset (fiberSup Γ) ρ θ) / 2 with hη_def
  have hη_pos : 0 < η := by linarith
  set γ := y - η - M with hγ_def
  have hγ_pos : 0 < γ := by linarith [add_radius_le_upperOffset hρ θ hbddθ, (hφ θ).1]
  set δ := min (min (η / 2) ρ) (η * γ / (4 * ρ))
  have hδ : 0 < δ := lt_min (lt_min (by positivity) hρ) (by positivity)
  have hδ_le_η : δ ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_ρ : δ ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_div : δ ≤ η * γ / (4 * ρ) := min_le_right _ _
  have hδ_mul : 4 * ρ * δ ≤ η * γ := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ρ)).mp hδ_le_div
    linarith
  rcases Metric.mem_closure_iff.mp hmem δ hδ with ⟨p, hp_mem, hp_dist⟩
  rw [← graphPt_paramProj_heightProj p, graphPt_mem_thickening_iff hρ.le] at hp_mem
  rcases hp_mem with ⟨q, hq_mem, hq_lt⟩
  have hdist_norm : ‖p - graphPt d θ y‖ < δ := by rwa [dist_comm, dist_eq_norm] at hp_dist
  have hp_ht : |heightProj d p - y| < δ := by
    have h := abs_heightProj_le (p - graphPt d θ y)
    rw [map_sub, heightProj_graphPt] at h; exact h.trans_lt hdist_norm
  have hp_pr : ‖paramProj d p - θ‖ < δ := by
    have h := norm_paramProj_le (p - graphPt d θ y)
    rw [map_sub, paramProj_graphPt] at h; exact h.trans_lt hdist_norm
  have hqM : heightProj d q ≤ M := (hbounds q hq_mem).2
  have hsq_drop :
      (y - η - heightProj d q) ^ 2 + η * γ < (heightProj d p - heightProj d q) ^ 2 := by
    have h1 : γ ≤ y - η - heightProj d q := by linarith
    have h2 : η / 2 < (heightProj d p - heightProj d q) - (y - η - heightProj d q) := by
      linarith [(abs_lt.mp hp_ht).1]
    nlinarith
  have hu_lt : ‖paramProj d q - paramProj d p‖ < ρ := by
    have : ‖paramProj d q - paramProj d p‖ ^ 2 < ρ ^ 2 := by
      linarith [sq_nonneg (heightProj d p - heightProj d q)]
    nlinarith [norm_nonneg (paramProj d q - paramProj d p)]
  have hq_tri : ‖paramProj d q - θ‖ ≤ ‖paramProj d q - paramProj d p‖ + ‖paramProj d p - θ‖ := by
    simpa [sub_add_sub_cancel] using
      norm_add_le (paramProj d q - paramProj d p) (paramProj d p - θ)
  have hq_sq_le : ‖paramProj d q - θ‖ ^ 2 ≤
      ‖paramProj d q - paramProj d p‖ ^ 2 + 2 * ρ * δ + δ ^ 2 := by
    nlinarith [norm_nonneg (paramProj d q - θ), norm_nonneg (paramProj d q - paramProj d p)]
  have hthick : graphPt d θ (y - η) ∈ Metric.thickening ρ Γ :=
    (graphPt_mem_thickening_iff hρ.le).mpr ⟨q, hq_mem, by nlinarith⟩
  have hle_set : y - η ≤ setUpperOffset Γ ρ θ :=
    le_csSup (bddAbove_thickening_fiber hbounds hρ θ) hthick
  rw [setUpperOffset_eq_upperOffset_fiberSup hvert hbounds hρ θ] at hle_set
  linarith

private theorem slab_subset_thickening {Γ : Set (EuclideanSpace ℝ (Fin (d + 1)))} {m M : ℝ}
    (hvert : ∀ θ : EuclideanSpace ℝ (Fin d), ∃ y : ℝ, graphPt d θ y ∈ Γ)
    (hbounds : ∀ p ∈ Γ, m ≤ heightProj d p ∧ heightProj d p ≤ M)
    {ρ : ℝ} (hρ_large : M - m < ρ) (θ : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y ∈ Set.Icc m M) :
    graphPt d θ y ∈ Metric.thickening ρ Γ := by
  obtain ⟨z, hz⟩ := hvert θ
  have hzb := hbounds _ hz; simp only [heightProj_graphPt] at hzb
  refine Metric.mem_thickening_iff.mpr ⟨graphPt d θ z, hz, ?_⟩
  rw [dist_graphPt_same]
  have habs : |y - z| ≤ M - m :=
    abs_sub_le_iff.mpr ⟨by linarith [hy.2, hzb.1], by linarith [hy.1, hzb.2]⟩
  linarith

/-- For `Γ ⊂ ℝ^(d + 1)` with heights in `[m, M]` meeting every vertical line and `ρ > M - m`,
`upperOffsetSet Γ ρ` equals `graph (upperOffset (sSup {y | (·, y) ∈ Γ}) ρ)`. -/
theorem upperOffsetSet_eq_graph_fiberSup
    {Γ : Set (EuclideanSpace ℝ (Fin (d + 1)))} {m M : ℝ}
    (hvert : ∀ θ : EuclideanSpace ℝ (Fin d), ∃ y : ℝ, graphPt d θ y ∈ Γ)
    (hbounds : ∀ p ∈ Γ, m ≤ heightProj d p ∧ heightProj d p ≤ M)
    {ρ : ℝ} (hρ_large : M - m < ρ) :
    upperOffsetSet Γ ρ = graph (upperOffset (fun θ ↦ sSup {y : ℝ | graphPt d θ y ∈ Γ}) ρ) := by
  change upperOffsetSet Γ ρ = graph (upperOffset (fiberSup Γ) ρ)
  have hmM : m ≤ M := by obtain ⟨y₀, hy₀⟩ := hvert 0; linarith [hbounds _ hy₀]
  have hρ : 0 < ρ := by linarith
  ext p
  simp only [mem_upperOffsetSet_iff, mem_graph_iff]
  constructor
  · rintro ⟨hp_fr, hp_max⟩
    have hp_cl :
        graphPt d (paramProj d p) (heightProj d p) ∈ closure (Metric.thickening ρ Γ) := by
      rw [graphPt_paramProj_heightProj]; exact frontier_subset_closure hp_fr
    refine le_antisymm
      (height_le_upperOffset_fiberSup_of_mem_closure hvert hbounds hρ_large hp_cl) ?_
    by_contra hlt; push Not at hlt
    exact hp_max _ hlt (frontier_subset_closure
      (graphPt_upperOffset_fiberSup_mem_frontier hvert hbounds hρ (paramProj d p)))
  · intro hp
    have hp_eq : p = graphPt d (paramProj d p) (upperOffset (fiberSup Γ) ρ (paramProj d p)) := by
      conv_lhs => rw [← graphPt_paramProj_heightProj p, hp]
    refine ⟨hp_eq ▸ graphPt_upperOffset_fiberSup_mem_frontier hvert hbounds hρ (paramProj d p),
      fun y hy hcl ↦ by
        linarith [height_le_upperOffset_fiberSup_of_mem_closure hvert hbounds hρ_large hcl]⟩

/-- Every frontier point of `Metric.thickening ρ Γ` strictly above `M` (when `ρ > M - m`) has
height equal to `upperOffset (sSup {y | (·, y) ∈ Γ}) ρ`. -/
theorem height_eq_upperOffset_fiberSup_of_mem_frontier_gt
    {Γ : Set (EuclideanSpace ℝ (Fin (d + 1)))} {m M : ℝ}
    (hvert : ∀ θ : EuclideanSpace ℝ (Fin d), ∃ y : ℝ, graphPt d θ y ∈ Γ)
    (hbounds : ∀ p ∈ Γ, m ≤ heightProj d p ∧ heightProj d p ≤ M)
    {ρ : ℝ} (hρ_large : M - m < ρ) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hpF : p ∈ frontier (Metric.thickening ρ Γ)) (hgt : M < heightProj d p) :
    heightProj d p =
      upperOffset (fun θ ↦ sSup {y : ℝ | graphPt d θ y ∈ Γ}) ρ (paramProj d p) := by
  change heightProj d p = upperOffset (fiberSup Γ) ρ (paramProj d p)
  have hmM : m ≤ M := by obtain ⟨y₀, hy₀⟩ := hvert 0; linarith [hbounds _ hy₀]
  have hρ : 0 < ρ := by linarith
  have hp_cl : graphPt d (paramProj d p) (heightProj d p) ∈ closure (Metric.thickening ρ Γ) := by
    rw [graphPt_paramProj_heightProj]; exact frontier_subset_closure hpF
  refine le_antisymm
    (height_le_upperOffset_fiberSup_of_mem_closure hvert hbounds hρ_large hp_cl) ?_
  by_contra hlt; push Not at hlt
  exact hpF.2 (by
    rw [Metric.isOpen_thickening.interior_eq, ← graphPt_paramProj_heightProj p]
    exact graphPt_mem_thickening_of_between_M_and_upperOffset hvert hbounds hρ hgt hlt)

/-- Continuity of `upperOffset` of the fiber-supremum envelope when `ρ > M - m`. -/
theorem continuous_upperOffset_fiberSup
    {Γ : Set (EuclideanSpace ℝ (Fin (d + 1)))} {m M : ℝ}
    (hvert : ∀ θ : EuclideanSpace ℝ (Fin d), ∃ y : ℝ, graphPt d θ y ∈ Γ)
    (hbounds : ∀ p ∈ Γ, m ≤ heightProj d p ∧ heightProj d p ≤ M)
    {ρ : ℝ} (hρ_large : M - m < ρ) :
    Continuous (upperOffset (fun θ ↦ sSup {y : ℝ | graphPt d θ y ∈ Γ}) ρ) := by
  change Continuous (upperOffset (fiberSup Γ) ρ)
  have hmM : m ≤ M := by obtain ⟨y₀, hy₀⟩ := hvert 0; linarith [hbounds _ hy₀]
  have hρ : 0 < ρ := by linarith
  have hφ := fiberSup_bounds hvert hbounds
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hsuo₀ := setUpperOffset_eq_upperOffset_fiberSup hvert hbounds hρ θ₀
  obtain ⟨y₀, hy₀⟩ := hvert θ₀
  obtain ⟨y_lo, hy_lo_thick, hy_lo_gt⟩ := exists_lt_of_lt_csSup
    (⟨y₀, Metric.self_subset_thickening hρ _ hy₀⟩ :
      {y : ℝ | graphPt d θ₀ y ∈ Metric.thickening ρ Γ}.Nonempty)
    (sub_lt_self (setUpperOffset Γ ρ θ₀) (half_pos hε))
  change graphPt d θ₀ y_lo ∈ Metric.thickening ρ Γ at hy_lo_thick
  rcases Metric.isOpen_iff.mp Metric.isOpen_thickening _ hy_lo_thick with ⟨δ₁, hδ₁, hball₁⟩
  set u₀ := upperOffset (fiberSup Γ) ρ θ₀
  have hnot_cl : graphPt d θ₀ (u₀ + ε / 2) ∉ closure (Metric.thickening ρ Γ) := fun hcl ↦ by
    linarith [height_le_upperOffset_fiberSup_of_mem_closure hvert hbounds hρ_large hcl]
  rcases Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ hnot_cl with ⟨δ₂, hδ₂, hball₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ hθ ↦ ?_⟩
  have hθ_lo : y_lo ≤ upperOffset (fiberSup Γ) ρ θ := by
    rw [← setUpperOffset_eq_upperOffset_fiberSup hvert hbounds hρ θ]
    refine le_csSup (bddAbove_thickening_fiber hbounds hρ θ) (hball₁ ?_)
    rw [Metric.mem_ball, dist_graphPt_same_height]; exact hθ.trans_le (min_le_left _ _)
  have hθ_hi : upperOffset (fiberSup Γ) ρ θ ≤ u₀ + ε / 2 := by
    by_contra hbig; push Not at hbig
    have hu₀_gt_M : M < u₀ + ε / 2 := by
      have hbd₀ := upperOffset_set_bddAbove hρ.le (fun θ' ↦ (hφ θ').2) θ₀
      linarith [add_radius_le_upperOffset hρ θ₀ hbd₀, (hφ θ₀).1]
    have hmem_mid :=
      graphPt_mem_thickening_of_between_M_and_upperOffset hvert hbounds hρ hu₀_gt_M hbig
    have hdist_mid : dist (graphPt d θ (u₀ + ε / 2)) (graphPt d θ₀ (u₀ + ε / 2)) < δ₂ := by
      rw [dist_graphPt_same_height]; exact hθ.trans_le (min_le_right _ _)
    exact hball₂ hdist_mid (subset_closure hmem_mid)
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- Connected-component identification for `upperOffsetSet Γ ρ` when `ρ > M - m`. -/
theorem upperOffsetSet_eq_connectedComponent_fiberSup
    {Γ : Set (EuclideanSpace ℝ (Fin (d + 1)))} {m M : ℝ}
    (hvert : ∀ θ : EuclideanSpace ℝ (Fin d), ∃ y : ℝ, graphPt d θ y ∈ Γ)
    (hbounds : ∀ p ∈ Γ, m ≤ heightProj d p ∧ heightProj d p ≤ M)
    {ρ : ℝ} (hρ_large : M - m < ρ) :
    upperOffsetSet Γ ρ =
      Subtype.val '' connectedComponent
        (⟨graphPt d 0 (upperOffset (fun θ ↦ sSup {y : ℝ | graphPt d θ y ∈ Γ}) ρ 0),
          graphPt_upperOffset_fiberSup_mem_frontier hvert hbounds
            (by obtain ⟨y₀, hy₀⟩ := hvert 0; linarith [hbounds _ hy₀]) 0⟩ :
          ↥(frontier (Metric.thickening ρ Γ))) := by
  have hmM : m ≤ M := by obtain ⟨y₀, hy₀⟩ := hvert 0; linarith [hbounds _ hy₀]
  have hρ : 0 < ρ := by linarith
  have hφ := fiberSup_bounds hvert hbounds
  have heq := upperOffsetSet_eq_graph_fiberSup hvert hbounds hρ_large
  change upperOffsetSet Γ ρ = graph (upperOffset (fiberSup Γ) ρ) at heq
  change upperOffsetSet Γ ρ =
    Subtype.val '' connectedComponent
      (⟨graphPt d 0 (upperOffset (fiberSup Γ) ρ 0),
        graphPt_upperOffset_fiberSup_mem_frontier hvert hbounds hρ 0⟩ :
        ↥(frontier (Metric.thickening ρ Γ)))
  rw [heq]
  set F := frontier (Metric.thickening ρ Γ)
  have hsub : graph (upperOffset (fiberSup Γ) ρ) ⊆ F := by rw [← heq]; exact fun _ hp ↦ hp.1
  have hzero_mem : graphPt d 0 (upperOffset (fiberSup Γ) ρ 0) ∈
      graph (upperOffset (fiberSup Γ) ρ) := graphPt_self_mem_graph _ 0
  set p₀ : ↥F := ⟨graphPt d 0 (upperOffset (fiberSup Γ) ρ 0), hsub hzero_mem⟩
  have hpre_sub : (Subtype.val ⁻¹' graph (upperOffset (fiberSup Γ) ρ) : Set ↥F) ⊆
      connectedComponent p₀ := by
    refine IsPreconnected.subset_connectedComponent ?_ hzero_mem
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.mpr hsub, graph_eq_range, ← Set.image_univ]
    exact isPreconnected_univ.image _
      (continuous_graph_embed
        (continuous_upperOffset_fiberSup hvert hbounds hρ_large)).continuousOn
  have hupper_eq : {p : ↥F | M < heightProj d p.1} =
      Subtype.val ⁻¹' graph (upperOffset (fiberSup Γ) ρ) := by
    ext ⟨p, hpF⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_graph_iff]
    refine ⟨height_eq_upperOffset_fiberSup_of_mem_frontier_gt hvert hbounds hρ_large hpF,
      fun h ↦ ?_⟩
    have hbd := upperOffset_set_bddAbove hρ.le (fun θ' ↦ (hφ θ').2) (paramProj d p)
    linarith [add_radius_le_upperOffset hρ (paramProj d p) hbd, (hφ (paramProj d p)).1]
  have hlower_eq : {p : ↥F | heightProj d p.1 < m} =
      (Subtype.val ⁻¹' graph (upperOffset (fiberSup Γ) ρ))ᶜ := by
    ext ⟨p, hpF⟩
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rw [← hupper_eq]
    simp only [Set.mem_ofPred_eq, not_lt]
    have hns : heightProj d p ∉ Set.Icc m M := fun hmem ↦ hpF.2 (by
      rw [Metric.isOpen_thickening.interior_eq, ← graphPt_paramProj_heightProj p]
      exact slab_subset_thickening hvert hbounds hρ_large (paramProj d p) hmem)
    simp only [Set.mem_Icc, not_and_or, not_le] at hns
    exact ⟨fun hlt ↦ by linarith, fun hle ↦ hns.resolve_right (by linarith)⟩
  have hopen_upper : IsOpen (Subtype.val ⁻¹' graph (upperOffset (fiberSup Γ) ρ) : Set ↥F) := by
    rw [← hupper_eq]
    exact isOpen_lt continuous_const ((heightProj d).continuous.comp continuous_subtype_val)
  have hopen_lower : IsOpen (Subtype.val ⁻¹' graph (upperOffset (fiberSup Γ) ρ) : Set ↥F)ᶜ := by
    rw [← hlower_eq]
    exact isOpen_lt ((heightProj d).continuous.comp continuous_subtype_val) continuous_const
  have hcomp_sub : connectedComponent p₀ ⊆ Subtype.val ⁻¹' graph (upperOffset (fiberSup Γ) ρ) :=
    isPreconnected_connectedComponent.subset_left_of_subset_union hopen_upper hopen_lower
      disjoint_compl_right (by rw [Set.union_compl_self]; exact Set.subset_univ _)
      ⟨p₀, mem_connectedComponent, hzero_mem⟩
  rw [le_antisymm hcomp_sub hpre_sub, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hsub]

private theorem range_vertical_bounds
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hbdd : Bornology.IsBounded (Set.range (fun θ ↦ heightProj d (Φ θ))))
    (hvert : ∀ θ : EuclideanSpace ℝ (Fin d),
      ∃ θ' : EuclideanSpace ℝ (Fin d), paramProj d (Φ θ') = θ) :
    (∀ θ, ∃ y, graphPt d θ y ∈ Set.range Φ) ∧
      (∀ p ∈ Set.range Φ,
        sInf (Set.range (fun θ ↦ heightProj d (Φ θ))) ≤ heightProj d p ∧
          heightProj d p ≤ sSup (Set.range (fun θ ↦ heightProj d (Φ θ)))) :=
  ⟨fun θ ↦ let ⟨θ', hθ'⟩ := hvert θ
    ⟨heightProj d (Φ θ'), θ', by rw [← hθ', graphPt_paramProj_heightProj]⟩,
   fun _ ⟨θ', hθ'⟩ ↦ hθ' ▸ ⟨csInf_le hbdd.bddBelow ⟨θ', rfl⟩, le_csSup hbdd.bddAbove ⟨θ', rfl⟩⟩⟩

private theorem sSup_fiberSup_eq_sSup_range
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hbdd : Bornology.IsBounded (Set.range (fun θ ↦ heightProj d (Φ θ))))
    (hvert : ∀ θ : EuclideanSpace ℝ (Fin d),
      ∃ θ' : EuclideanSpace ℝ (Fin d), paramProj d (Φ θ') = θ) :
    sSup (Set.range (fiberSup (Set.range Φ))) =
      sSup (Set.range (fun θ ↦ heightProj d (Φ θ))) := by
  set M := sSup (Set.range (fun θ ↦ heightProj d (Φ θ)))
  obtain ⟨hvert', hbounds⟩ := range_vertical_bounds hbdd hvert
  have hφ := fiberSup_bounds hvert' hbounds
  refine le_antisymm
    (csSup_le ⟨fiberSup (Set.range Φ) 0, 0, rfl⟩ fun _ ⟨θ, hθ⟩ ↦ hθ ▸ (hφ θ).2)
    (csSup_le ⟨heightProj d (Φ 0), 0, rfl⟩ fun _ ⟨θ', hθ'⟩ ↦ ?_)
  subst hθ'
  have hbd_fib : BddAbove {y : ℝ | graphPt d (paramProj d (Φ θ')) y ∈ Set.range Φ} :=
    ⟨M, fun y hy ↦ by simpa [heightProj_graphPt] using (hbounds _ hy).2⟩
  have hbd_rng : BddAbove (Set.range (fiberSup (Set.range Φ))) :=
    ⟨M, fun _ ⟨θ, hθ⟩ ↦ hθ ▸ (hφ θ).2⟩
  exact (le_csSup hbd_fib ⟨θ', by rw [graphPt_paramProj_heightProj]⟩).trans
    (le_csSup hbd_rng ⟨paramProj d (Φ θ'), rfl⟩)

/-- For any map `Φ : ℝ^d → ℝ^(d + 1)` with bounded vertical coordinate whose image intersects
every vertical line, and for `ρ > sSup (height) - sInf (height)`, `S(range Φ, ρ)` equals the
graph of `upperOffset φ ρ` (where `φ θ = sSup {y | (θ, y) ∈ range Φ}`), which is continuous and
forms the upper connected component of `frontier (thickening ρ (range Φ))`. -/
theorem upperOffsetSet_range_eq_graph_of_large
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hbdd : Bornology.IsBounded (Set.range (fun θ ↦ heightProj d (Φ θ))))
    (hvert : ∀ θ : EuclideanSpace ℝ (Fin d),
      ∃ θ' : EuclideanSpace ℝ (Fin d), paramProj d (Φ θ') = θ)
    {ρ : ℝ}
    (hρ : sSup (Set.range (fun θ ↦ heightProj d (Φ θ))) -
      sInf (Set.range (fun θ ↦ heightProj d (Φ θ))) < ρ) :
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ sSup {y : ℝ | graphPt d θ y ∈ Set.range Φ}
    upperOffsetSet (Set.range Φ) ρ = graph (upperOffset φ ρ) ∧
      Continuous (upperOffset φ ρ) ∧
      ∃ hfr : graphPt d 0 (upperOffset φ ρ 0) ∈ frontier (Metric.thickening ρ (Set.range Φ)),
        upperOffsetSet (Set.range Φ) ρ =
          Subtype.val '' connectedComponent
            (⟨graphPt d 0 (upperOffset φ ρ 0), hfr⟩ :
              ↥(frontier (Metric.thickening ρ (Set.range Φ)))) := by
  obtain ⟨hvert', hbounds⟩ := range_vertical_bounds hbdd hvert
  have hmM : sInf (Set.range (fun θ ↦ heightProj d (Φ θ))) ≤
      sSup (Set.range (fun θ ↦ heightProj d (Φ θ))) := by
    obtain ⟨y₀, hy₀⟩ := hvert' 0; linarith [hbounds _ hy₀]
  exact ⟨upperOffsetSet_eq_graph_fiberSup hvert' hbounds hρ,
    continuous_upperOffset_fiberSup hvert' hbounds hρ,
    graphPt_upperOffset_fiberSup_mem_frontier hvert' hbounds (by linarith) 0,
    upperOffsetSet_eq_connectedComponent_fiberSup hvert' hbounds hρ⟩

/-- Parameterized surface ironing: for any map `Φ : ℝ^d → ℝ^(d + 1)` with bounded last coordinate
whose image intersects every vertical line (including all continuous parameterizations), and any
compact `K ⊂ ℝ^d`, `hausdorffDist (S(range Φ, ρ) ∩ (K × ℝ), K × {ρ + M}) → 0` as `ρ → +∞`, where
`M = sSup (heightProj ∘ Φ)`. -/
theorem ironing_corollary
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hbdd : Bornology.IsBounded (Set.range (fun θ ↦ heightProj d (Φ θ))))
    (hvert : ∀ θ : EuclideanSpace ℝ (Fin d),
      ∃ θ' : EuclideanSpace ℝ (Fin d), paramProj d (Φ θ') = θ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    Tendsto
      (fun ρ ↦ Metric.hausdorffDist
        (upperOffsetSet (Set.range Φ) ρ ∩ (paramProj d ⁻¹' K))
        ((fun θ ↦ graphPt d θ (ρ + sSup (Set.range (fun θ' ↦ heightProj d (Φ θ'))))) '' K))
      atTop (𝓝 0) := by
  set M := sSup (Set.range (fun θ ↦ heightProj d (Φ θ)))
  set m := sInf (Set.range (fun θ ↦ heightProj d (Φ θ)))
  set φ : EuclideanSpace ℝ (Fin d) → ℝ := fiberSup (Set.range Φ)
  obtain ⟨hvert', hbounds⟩ := range_vertical_bounds hbdd hvert
  have hφ := fiberSup_bounds hvert' hbounds
  have hunif : TendstoUniformlyOn (fun ρ θ ↦ upperOffset φ ρ θ - ρ) (fun _ ↦ M) atTop K := by
    simpa [sSup_fiberSup_eq_sSup_range hbdd hvert] using
      weak_ironing_uniformOn_compact_of_bddAbove ⟨M, fun _ ⟨θ, hθ⟩ ↦ hθ ▸ (hφ θ).2⟩ hK
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ :=
    eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε))
  refine ⟨max R₀ (M - m + 1), fun ρ hρ ↦ ?_⟩
  have hρ₀ : R₀ ≤ ρ := (le_max_left _ _).trans hρ
  have hρ_large : M - m < ρ := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hρ)
  have heq_graph : upperOffsetSet (Set.range Φ) ρ = graph (upperOffset φ ρ) :=
    upperOffsetSet_eq_graph_fiberSup hvert' hbounds hρ_large
  rw [heq_graph, graph_inter_paramProj_preimage, Real.dist_eq, sub_zero,
    abs_of_nonneg Metric.hausdorffDist_nonneg]
  have hle : Metric.hausdorffDist ((fun θ ↦ graphPt d θ (upperOffset φ ρ θ)) '' K)
      ((fun θ ↦ graphPt d θ (ρ + M)) '' K) ≤ ε / 2 := by
    refine Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_
    · rintro _ ⟨θ, hθ, rfl⟩
      refine ⟨graphPt d θ (ρ + M), ⟨θ, hθ, rfl⟩, ?_⟩
      rw [dist_graphPt_same]
      have h := hR₀ ρ hρ₀ θ hθ; rw [Real.dist_eq, abs_sub_comm] at h
      simpa [sub_sub] using h.le
    · rintro _ ⟨θ, hθ, rfl⟩
      refine ⟨graphPt d θ (upperOffset φ ρ θ), ⟨θ, hθ, rfl⟩, ?_⟩
      rw [dist_graphPt_same,
        show ρ + M - upperOffset φ ρ θ = M - (upperOffset φ ρ θ - ρ) by ring]
      exact (Real.dist_eq _ _ ▸ hR₀ ρ hρ₀ θ hθ).le
  linarith

end GeneralSurfaceIroning

section StrongIroning

/-- Strong ironing conjecture: if two continuous functions `f, g : ℝ^d → ℝ` have graphs at finite
Hausdorff distance, then there exists `ε : ℝ → ℝ` with `ε ρ → 0` as `ρ → +∞` such that eventually
`S(graph f, ρ)` and `S(graph g, ρ)` are `ε ρ`-almost isometric
(`Metric.IsQuasiIsometry 1 (ε ρ)`). -/
@[expose] def StrongIroningConjecture (d : ℕ) : Prop :=
  ∀ (f g : EuclideanSpace ℝ (Fin d) → ℝ),
    Continuous f → Continuous g → Metric.hausdorffEDist (graph g) (graph f) < ⊤ →
      ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ ρ in atTop,
          ∃ ψ : ↥(upperOffsetSet (graph f) ρ) → ↥(upperOffsetSet (graph g) ρ),
            Metric.IsQuasiIsometry 1 (ε ρ) ψ

/-- Definitional unfolding of `StrongIroningConjecture`. -/
theorem strongIroningConjecture_def (d : ℕ) :
    StrongIroningConjecture d =
      (∀ (f g : EuclideanSpace ℝ (Fin d) → ℝ),
        Continuous f → Continuous g → Metric.hausdorffEDist (graph g) (graph f) < ⊤ →
          ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ ρ in atTop,
            ∃ ψ : ↥(upperOffsetSet (graph f) ρ) → ↥(upperOffsetSet (graph g) ρ),
              Metric.IsQuasiIsometry 1 (ε ρ) ψ) :=
  rfl

/-- Logical characterization of `StrongIroningConjecture`. -/
@[simp]
theorem strongIroningConjecture_iff (d : ℕ) :
    StrongIroningConjecture d ↔
      ∀ (f g : EuclideanSpace ℝ (Fin d) → ℝ),
        Continuous f → Continuous g → Metric.hausdorffEDist (graph g) (graph f) < ⊤ →
          ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ ρ in atTop,
            ∃ ψ : ↥(upperOffsetSet (graph f) ρ) → ↥(upperOffsetSet (graph g) ρ),
              Metric.IsQuasiIsometry 1 (ε ρ) ψ :=
  Iff.rfl

/-- Non-vacuity witness for `StrongIroningConjecture`: for any continuous `f : ℝ^d → ℝ` and
constant shift `g θ = f θ + c`, `graph g` and `graph f` have finite Hausdorff distance and for
every `ρ > 0`, `upperOffsetSet (graph f) ρ` and `upperOffsetSet (graph g) ρ` are isometric
(`Metric.IsQuasiIsometry 1 0`). -/
theorem strongIroning_const_shift {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (c : ℝ) :
    Continuous (fun θ ↦ f θ + c) ∧
      Metric.hausdorffEDist (graph (fun θ ↦ f θ + c)) (graph f) < ⊤ ∧
      ∀ ρ : ℝ, 0 < ρ →
        ∃ ψ : ↥(upperOffsetSet (graph f) ρ) → ↥(upperOffsetSet (graph (fun θ ↦ f θ + c)) ρ),
          Metric.IsQuasiIsometry 1 0 ψ := by
  have hg : Continuous (fun θ ↦ f θ + c) := hf.add continuous_const
  refine ⟨hg, ?_, fun ρ hρ ↦ ?_⟩
  · have hle :
        Metric.hausdorffEDist (graph (fun θ ↦ f θ + c)) (graph f) ≤ ENNReal.ofReal |c| := by
      refine Metric.hausdorffEDist_le_of_mem_edist (fun p hp ↦ ?_) (fun q hq ↦ ?_)
      · refine ⟨graphPt d (paramProj d p) (f (paramProj d p)), graphPt_self_mem_graph f _, ?_⟩
        rw [edist_dist,
          show p = graphPt d (paramProj d p) (f (paramProj d p) + c) by
            conv_lhs => rw [← graphPt_paramProj_heightProj p, mem_graph_iff.mp hp],
          paramProj_graphPt, dist_graphPt_same, add_sub_cancel_left]
      · refine ⟨graphPt d (paramProj d q) (f (paramProj d q) + c),
          graphPt_self_mem_graph (fun θ ↦ f θ + c) _, ?_⟩
        rw [edist_dist,
          show q = graphPt d (paramProj d q) (f (paramProj d q)) by
            conv_lhs => rw [← graphPt_paramProj_heightProj q, mem_graph_iff.mp hq],
          paramProj_graphPt, dist_graphPt_same,
          show f (paramProj d q) - (f (paramProj d q) + c) = -c by ring, abs_neg]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  · have him : ∀ p : EuclideanSpace ℝ (Fin (d + 1)),
        p ∈ upperOffsetSet (graph f) ρ ↔
          p + graphPt d 0 c ∈ upperOffsetSet (graph (fun θ ↦ f θ + c)) ρ := fun p ↦ by
      rw [upperOffsetSet_graph_eq hf hρ, upperOffsetSet_graph_eq hg hρ,
        mem_graph_iff, mem_graph_iff, map_add, map_add, paramProj_graphPt, heightProj_graphPt,
        add_zero, upperOffset_add_const hf c hρ]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    let ψ : ↥(upperOffsetSet (graph f) ρ) ≃ᵢ ↥(upperOffsetSet (graph (fun θ ↦ f θ + c)) ρ) :=
      { toFun := fun p ↦ ⟨p.1 + graphPt d 0 c, (him p.1).mp p.2⟩
        invFun := fun q ↦ ⟨q.1 + -graphPt d 0 c, (him (q.1 + -graphPt d 0 c)).mpr (by simp [q.2])⟩
        left_inv := fun p ↦ by ext1; simp
        right_inv := fun q ↦ by ext1; simp
        isometry_toFun := Isometry.of_dist_eq fun p q ↦ by simp [Subtype.dist_eq, dist_eq_norm] }
    exact ⟨ψ, ψ.isQuasiIsometry⟩

/-- Explicit constant-shift witness `(f = 0, g = 1)` for `StrongIroningConjecture` in arbitrary
dimension `d`. -/
theorem strongIroning_zero_one_witness (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ψ : ↥(upperOffsetSet (graph (0 : EuclideanSpace ℝ (Fin d) → ℝ)) ρ) →
        ↥(upperOffsetSet (graph (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) ρ),
      Metric.IsQuasiIsometry 1 0 ψ := by
  have heq : (fun θ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d) → ℝ) θ + 1) =
      fun _ ↦ (1 : ℝ) := by ext θ; simp
  have h := (strongIroning_const_shift (f := (0 : EuclideanSpace ℝ (Fin d) → ℝ))
    continuous_zero 1).2.2 ρ hρ
  rwa [heq] at h

end StrongIroning

end Papers.arxiv_2505_19527
