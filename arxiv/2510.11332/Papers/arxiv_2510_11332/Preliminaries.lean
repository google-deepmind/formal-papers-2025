module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geivison Ribeiro, "Operator Ranges and
   Spaceability: Extending a Result of Kitson and Timoney", arXiv:2510.11332 (v2),
   https://arxiv.org/abs/2510.11332v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Pairing
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.LocallyConvex.Bipolar

/-!
# Analytic and Geometric Preliminaries for Operator Ranges and Spaceability

This module formalizes the analytic and geometric preliminaries of Geivison Ribeiro,
*Operator Ranges and Spaceability: Extending a Result of Kitson and Timoney* (`arXiv:2510.11332v2`),
together with the separable Fréchet dual-polar biorthogonal synthesis engine in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2510_11332.balanced_iff_forall_mem_smul`,
  `Papers.arxiv_2510_11332.balanced_closedBall_and_not_balanced_singleton`: pointwise
  scalar-multiplication characterization of `Balanced 𝕜 B` over `RCLike` fields and closed-unit-ball
  vs. singleton sanity witness.
- `Papers.arxiv_2510_11332.tsum_liminf_le`,
  `Papers.arxiv_2510_11332.exists_tsum_liminf_lt`: Fatou's lemma for `ℝ≥0∞`-valued series and
  strict-inequality witness.
- `Papers.arxiv_2510_11332.tsum_iSup_of_monotone`,
  `Papers.arxiv_2510_11332.tendsto_tsum_of_monotone`: monotone convergence for `ℝ≥0∞`-valued
  series in supremum and filter-limit forms.
- `Papers.arxiv_2510_11332.IsUnboundedDualSet`,
  `Papers.arxiv_2510_11332.isUnboundedDualSet_def`,
  `Papers.arxiv_2510_11332.isUnboundedDualSet_iff`,
  `Papers.arxiv_2510_11332.exists_isUnboundedDualSet`: balanced convex zero-containing subsets
  of the continuous dual `F₀ →L[𝕜] 𝕜` not dominated by any continuous seminorm on `F₀`, together
  with a non-vacuity witness on `ℕ → 𝕜`.
- `Papers.arxiv_2510_11332.exists_closed_inf_dim_disjoint_iUnion_of_isUnboundedDualSet`: in a
  separable Fréchet space `F₀` with a dense subspace `D₀` contained in a sequence of subspaces
  `R N`, if each `R N` is pointwise bounded against an `IsUnboundedDualSet` `ℰ N`, then the
  complement of `⋃ N, R N` together with `{0}` contains a closed infinite-dimensional subspace.

## Source correspondence

- `Kitson_open_problem.tex`:
  - Definition 2.1 (`Kitson_open_problem.tex:178-181`):
    `balanced_iff_forall_mem_smul`, `balanced_closedBall_and_not_balanced_singleton`.
  - Lemma 2.2 (`\label{lem:fatou-series}`, `Kitson_open_problem.tex:187-193`):
    `tsum_liminf_le`, `exists_tsum_liminf_lt`.
  - Lemma 2.3 (`\label{lem:monotone-series}`, `Kitson_open_problem.tex:195-201`):
    `tsum_iSup_of_monotone`, `tendsto_tsum_of_monotone`.
  - Dual-polar biorthogonal synthesis engine underlying Theorem 2.4,
    Theorem 3.1, and Remark 4.1:
    `IsUnboundedDualSet`, `exists_closed_inf_dim_disjoint_iUnion_of_isUnboundedDualSet`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_11332

open Filter Set Topology
open scoped Cardinal ENNReal NNReal

/-! ### Balanced sets -/

/-- Pointwise scalar-multiplication characterization of balanced subsets of a module over `ℝ` or
`ℂ`: `B` is balanced if and only if `c • x ∈ B` for all `x ∈ B` and all scalars `c` with
`‖c‖ ≤ 1`. -/
theorem balanced_iff_forall_mem_smul {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {B : Set E} :
    Balanced 𝕜 B ↔ ∀ x ∈ B, ∀ c : 𝕜, ‖c‖ ≤ 1 → c • x ∈ B := by
  rw [balanced_iff_smul_mem]
  exact ⟨fun h x hx c hc ↦ h hc hx, fun h c hc x hx ↦ h x hx c hc⟩

/-- Sanity check on balanced sets over `𝕜`: the closed unit ball around `0` is balanced, whereas
the singleton `{1}` is not balanced. -/
theorem balanced_closedBall_and_not_balanced_singleton (𝕜 : Type*) [RCLike 𝕜] :
    Balanced 𝕜 (Metric.closedBall (0 : 𝕜) 1) ∧ ¬ Balanced 𝕜 ({(1 : 𝕜)} : Set 𝕜) := by
  refine ⟨?_, ?_⟩
  · rw [balanced_iff_smul_mem]
    intro c hc x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg x) hc).trans hx
  · intro h
    have h0 : (0 : 𝕜) • (1 : 𝕜) ∈ ({(1 : 𝕜)} : Set 𝕜) :=
      h.smul_mem (by simp) (Set.mem_singleton (1 : 𝕜))
    simp at h0

/-! ### Fatou's lemma and monotone convergence for nonnegative series -/

/-- Fatou's lemma for infinite series of extended nonnegative real numbers: the series of
pointwise `liminf`s is bounded above by the `liminf` of the series. -/
theorem tsum_liminf_le (a : ℕ → ℕ → ℝ≥0∞) :
    (∑' n : ℕ, Filter.liminf (fun t ↦ a t n) Filter.atTop) ≤
      Filter.liminf (fun t ↦ ∑' n : ℕ, a t n) Filter.atTop := by
  simp_rw [← MeasureTheory.lintegral_count]
  exact MeasureTheory.lintegral_liminf_le fun t ↦ measurable_of_countable (a t)

/-- Strict-inequality witness for Fatou's lemma on nonnegative series: a unit mass escaping to
infinity has vanishing termwise `liminf` sum and unit `liminf` of sums. -/
theorem exists_tsum_liminf_lt :
    ∃ a : ℕ → ℕ → ℝ≥0∞,
      (∑' n : ℕ, Filter.liminf (fun t ↦ a t n) Filter.atTop) <
        Filter.liminf (fun t ↦ ∑' n : ℕ, a t n) Filter.atTop := by
  refine ⟨fun t n ↦ if t = n then 1 else 0, ?_⟩
  have hterm : ∀ n : ℕ, Filter.liminf (fun t ↦ if t = n then (1 : ℝ≥0∞) else 0) atTop = 0 := by
    intro n
    have hev : (fun t ↦ if t = n then (1 : ℝ≥0∞) else 0) =ᶠ[atTop] fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [eventually_gt_atTop n] with t ht
      exact ite_eq_right ht.ne'
    rw [liminf_congr hev, liminf_const]
  have hsum : ∀ t : ℕ, (∑' n : ℕ, if t = n then (1 : ℝ≥0∞) else 0) = 1 := by
    intro t
    have heq : (fun n : ℕ ↦ if t = n then (1 : ℝ≥0∞) else 0) =
        fun n : ℕ ↦ if n = t then (1 : ℝ≥0∞) else 0 := by
      ext n
      by_cases h : t = n <;> simp [h, eq_comm]
    rw [heq, tsum_ite_eq]
  simp [hterm, hsum]

/-- Monotone convergence for infinite series in `ℝ≥0∞` (supremum form): for a sequence of series
whose terms are monotone in the first index, summation commutes with `⨆`. -/
theorem tsum_iSup_of_monotone {b : ℕ → ℕ → ℝ≥0∞}
    (hmono : ∀ n, Monotone (fun r ↦ b r n)) :
    (∑' n : ℕ, ⨆ r : ℕ, b r n) = ⨆ r : ℕ, ∑' n : ℕ, b r n := by
  simp_rw [← MeasureTheory.lintegral_count]
  exact MeasureTheory.lintegral_iSup (fun r ↦ measurable_of_countable (b r))
    (fun r₁ r₂ hr n ↦ hmono n hr)

/-- Monotone convergence for infinite series in `ℝ≥0∞` (filter-limit form): if `r ↦ b r n` is
monotone and converges to `bLim n` for each `n`, then `∑' n, b r n` converges to `∑' n, bLim n`. -/
theorem tendsto_tsum_of_monotone {b : ℕ → ℕ → ℝ≥0∞} {bLim : ℕ → ℝ≥0∞}
    (hmono : ∀ n, Monotone (fun r ↦ b r n))
    (htend : ∀ n, Filter.Tendsto (fun r ↦ b r n) Filter.atTop (𝓝 (bLim n))) :
    Filter.Tendsto (fun r ↦ ∑' n : ℕ, b r n) Filter.atTop (𝓝 (∑' n : ℕ, bLim n)) := by
  have hsup : ∀ n, bLim n = ⨆ r : ℕ, b r n :=
    fun n ↦ (iSup_eq_of_tendsto (hmono n) (htend n)).symm
  simp_rw [hsup, tsum_iSup_of_monotone hmono]
  exact tendsto_atTop_iSup fun r₁ r₂ hr ↦ tsum_le_tsum (fun n ↦ hmono n hr)

/-! ### Separable Fréchet dual-polar biorthogonal synthesis engine -/

/-- A subset `Eset` of the continuous dual `F₀ →L[𝕜] 𝕜` is an unbounded balanced convex dual disk
if it is `𝕜`-balanced, `ℝ`-convex, contains `0`, and is not uniformly bounded on `F₀` by any
continuous `𝕜`-seminorm. -/
@[expose]
def IsUnboundedDualSet (𝕜 : Type*) [RCLike 𝕜] {F₀ : Type*} [AddCommGroup F₀] [Module 𝕜 F₀]
    [TopologicalSpace F₀] (Eset : Set (F₀ →L[𝕜] 𝕜)) : Prop :=
  Balanced 𝕜 Eset ∧ Convex ℝ Eset ∧ (0 : F₀ →L[𝕜] 𝕜) ∈ Eset ∧
    ¬ ∃ q : Seminorm 𝕜 F₀, Continuous q ∧ ∀ f ∈ Eset, ∀ x : F₀, ‖f x‖ ≤ q x

/-- Definitional unfolding of `IsUnboundedDualSet`. -/
theorem isUnboundedDualSet_def (𝕜 : Type*) [RCLike 𝕜] {F₀ : Type*} [AddCommGroup F₀]
    [Module 𝕜 F₀] [TopologicalSpace F₀] (Eset : Set (F₀ →L[𝕜] 𝕜)) :
    IsUnboundedDualSet 𝕜 Eset =
      (Balanced 𝕜 Eset ∧ Convex ℝ Eset ∧ (0 : F₀ →L[𝕜] 𝕜) ∈ Eset ∧
        ¬ ∃ q : Seminorm 𝕜 F₀, Continuous q ∧ ∀ f ∈ Eset, ∀ x : F₀, ‖f x‖ ≤ q x) := rfl

/-- Characterization of `IsUnboundedDualSet` by balancedness, convexity, origin membership, and
failure of continuous-seminorm domination. -/
@[simp, grind =]
theorem isUnboundedDualSet_iff {𝕜 F₀ : Type*} [RCLike 𝕜] [AddCommGroup F₀] [Module 𝕜 F₀]
    [TopologicalSpace F₀] {Eset : Set (F₀ →L[𝕜] 𝕜)} :
    IsUnboundedDualSet 𝕜 Eset ↔
      Balanced 𝕜 Eset ∧ Convex ℝ Eset ∧ (0 : F₀ →L[𝕜] 𝕜) ∈ Eset ∧
        ¬ ∃ q : Seminorm 𝕜 F₀, Continuous q ∧ ∀ f ∈ Eset, ∀ x : F₀, ‖f x‖ ≤ q x := Iff.rfl

/-- Non-vacuity witness for `IsUnboundedDualSet`: on `ℕ → 𝕜`, the balanced convex hull of the
coordinate projections `ContinuousLinearMap.proj n` is not dominated by any continuous seminorm.
-/
theorem exists_isUnboundedDualSet (𝕜 : Type*) [RCLike 𝕜] :
    ∃ Eset : Set ((ℕ → 𝕜) →L[𝕜] 𝕜), IsUnboundedDualSet 𝕜 Eset := by
  classical
  open ComplexOrder in
  let proj : ℕ → ((ℕ → 𝕜) →L[𝕜] 𝕜) := fun n ↦
    ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ℕ ↦ 𝕜) n
  let Eset : Set ((ℕ → 𝕜) →L[𝕜] 𝕜) := absConvexHull 𝕜 (Set.range proj)
  have hAbs : AbsConvex 𝕜 Eset := absConvex_absConvexHull
  have hNe : Eset.Nonempty := ⟨proj 0, subset_absConvexHull (Set.mem_range_self 0)⟩
  refine ⟨Eset, hAbs.1, convex_RCLike_iff_convex_real.mp hAbs.2, hAbs.1.zero_mem hNe, ?_⟩
  rintro ⟨q, hqCont, hqBdd⟩
  have hNhds : q.ball 0 1 ∈ 𝓝 (0 : ℕ → 𝕜) := q.ball_mem_nhds hqCont zero_lt_one
  rw [nhds_pi, Filter.mem_pi] at hNhds
  obtain ⟨S, hS_fin, t, ht, hPiSub⟩ := hNhds
  let m : ℕ := hS_fin.toFinset.sup id + 1
  have hm_not : m ∉ S := fun hm ↦ by
    have hle : m ≤ hS_fin.toFinset.sup id := Finset.le_sup (f := id) (hS_fin.mem_toFinset.mpr hm)
    omega
  let e_m : ℕ → 𝕜 := Pi.single m 1
  have hqm_zero : q e_m = 0 := by
    by_contra hne
    have hq_pos : 0 < q e_m := lt_of_le_of_ne (apply_nonneg q e_m) (Ne.symm hne)
    let R : ℝ := (q e_m)⁻¹ + 1
    have hR_pos : 0 < R := add_pos (inv_pos.mpr hq_pos) zero_lt_one
    have hMem : ((R : 𝕜) • e_m) ∈ q.ball 0 1 := by
      apply hPiSub
      intro i hi
      have him : i ≠ m := fun h ↦ hm_not (h ▸ hi)
      have hval : ((R : 𝕜) • e_m) i = 0 := by simp [e_m, Pi.single_eq_of_ne him]
      rw [hval]
      exact mem_of_mem_nhds (ht i)
    rw [Seminorm.mem_ball_zero, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hR_pos] at hMem
    have hge : 1 < R * q e_m := by
      dsimp [R]
      rw [add_mul, inv_mul_cancel₀ hq_pos.ne', one_mul]
      linarith
    linarith
  have hMemE : proj m ∈ Eset := subset_absConvexHull (Set.mem_range_self m)
  have hle := hqBdd (proj m) hMemE e_m
  norm_num [proj, e_m, hqm_zero] at hle

/-! #### Step 1: Finite-annihilator stability of `IsUnboundedDualSet` -/

private theorem isUnboundedDualSet_inter_ker_singleton
    {𝕜 F₀ : Type*} [RCLike 𝕜] [AddCommGroup F₀] [Module 𝕜 F₀] [TopologicalSpace F₀]
    {Eset : Set (F₀ →L[𝕜] 𝕜)} (hE : IsUnboundedDualSet 𝕜 Eset)
    {v₀ : F₀} (hbdd : ∃ C : ℝ, ∀ f ∈ Eset, ‖f v₀‖ ≤ C) :
    IsUnboundedDualSet 𝕜 {f ∈ Eset | f v₀ = 0} := by
  rcases hE with ⟨hBal, hConv, hZero, hUnb⟩
  have hBal' : Balanced 𝕜 {f ∈ Eset | f v₀ = 0} := by
    rw [balanced_iff_smul_mem]
    rintro c hc f ⟨hfE, hfv⟩
    exact ⟨hBal.smul_mem hc hfE, by simp [hfv]⟩
  have hConv' : Convex ℝ {f ∈ Eset | f v₀ = 0} := by
    rintro f₁ ⟨hf₁E, hf₁v⟩ f₂ ⟨hf₂E, hf₂v⟩ a b ha hb hab
    refine ⟨hConv hf₁E hf₂E ha hb hab, ?_⟩
    simp [hf₁v, hf₂v]
  have hZero' : (0 : F₀ →L[𝕜] 𝕜) ∈ {f ∈ Eset | f v₀ = 0} := ⟨hZero, rfl⟩
  refine ⟨hBal', hConv', hZero', ?_⟩
  by_cases hAll : ∀ f ∈ Eset, f v₀ = 0
  · have hEq : {f ∈ Eset | f v₀ = 0} = Eset :=
      Set.ext fun f ↦ ⟨fun h ↦ h.1, fun hf ↦ ⟨hf, hAll f hf⟩⟩
    rwa [hEq]
  · push Not at hAll
    obtain ⟨f₀, hf₀E, hf₀_ne⟩ := hAll
    obtain ⟨C, hC⟩ := hbdd
    let C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hC'_bdd : ∀ f ∈ Eset, ‖f v₀‖ ≤ C' :=
      fun f hf ↦ (hC f hf).trans (le_max_left C 1)
    have hf₀_pos : 0 < ‖f₀ v₀‖ := norm_pos_iff.mpr hf₀_ne
    let K : ℝ := C' / ‖f₀ v₀‖
    have hK_pos : 0 < K := div_pos hC'_pos hf₀_pos
    have h1K_pos : 0 < 1 + K := by linarith
    let θ : ℝ := (1 + K)⁻¹
    have hθ_nonneg : 0 ≤ θ := inv_nonneg.mpr h1K_pos.le
    have h1θ_nonneg : 0 ≤ 1 - θ := by
      have hθ_le : θ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    rintro ⟨q, hq_cont, hq_bdd⟩
    apply hUnb
    let q₀ : Seminorm 𝕜 F₀ := (normSeminorm 𝕜 𝕜).comp f₀.toLinearMap
    have hq₀_cont : Continuous q₀ := continuous_norm.comp f₀.continuous
    let Q : Seminorm 𝕜 F₀ := (1 + K).toNNReal • q + K.toNNReal • q₀
    have hQ_cont : Continuous Q :=
      (hq_cont.const_smul (1 + K).toNNReal).add (hq₀_cont.const_smul K.toNNReal)
    refine ⟨Q, hQ_cont, fun f hf x ↦ ?_⟩
    let lam : 𝕜 := f v₀ / f₀ v₀
    have hlam_norm : ‖lam‖ ≤ K := by
      rw [norm_div]
      exact div_le_div_of_nonneg_right (hC'_bdd f hf) hf₀_pos.le
    let μ : 𝕜 := -(lam / (K : 𝕜))
    have hμ_norm : ‖μ‖ ≤ 1 := by
      rw [norm_neg, norm_div, RCLike.norm_ofReal, abs_of_pos hK_pos]
      exact (div_le_one hK_pos).mpr hlam_norm
    let u₂ : F₀ →L[𝕜] 𝕜 := μ • f₀
    have hu₂E : u₂ ∈ Eset := hBal.smul_mem hμ_norm hf₀E
    let g : F₀ →L[𝕜] 𝕜 := θ • f + (1 - θ) • u₂
    have hgE : g ∈ Eset := hConv hf hu₂E hθ_nonneg h1θ_nonneg (add_sub_cancel θ 1)
    have h1θ_eq : 1 - θ = K * θ := by
      dsimp [θ]
      field_simp [h1K_pos.ne']
      ring
    have hg_apply : ∀ z : F₀, g z = (θ : 𝕜) * (f z - lam * f₀ z) := by
      intro z
      have hK_ne : (K : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hK_pos.ne'
      simp only [g, u₂, μ, add_apply, smul_apply,
        RCLike.real_smul_eq_coe_mul, smul_eq_mul, h1θ_eq, RCLike.ofReal_mul]
      calc
        (θ : 𝕜) * f z + (K : 𝕜) * (θ : 𝕜) * (-(lam / (K : 𝕜)) * f₀ z)
            = (θ : 𝕜) * f z - (θ : 𝕜) * (((K : 𝕜) * (lam / (K : 𝕜))) * f₀ z) := by ring
        _ = (θ : 𝕜) * f z - (θ : 𝕜) * (lam * f₀ z) := by rw [mul_div_cancel₀ _ hK_ne]
        _ = (θ : 𝕜) * (f z - lam * f₀ z) := by ring
    have hgv₀ : g v₀ = 0 := by
      rw [hg_apply, div_mul_cancel₀ _ hf₀_ne, sub_self, mul_zero]
    have hg_mem : g ∈ {h ∈ Eset | h v₀ = 0} := ⟨hgE, hgv₀⟩
    have hgx_le : ‖g x‖ ≤ q x := hq_bdd g hg_mem x
    have hf_sub : ‖f x - lam * f₀ x‖ ≤ (1 + K) * q x := by
      have hθ_pos : 0 < θ := inv_pos.mpr h1K_pos
      have hnorm_g : ‖g x‖ = θ * ‖f x - lam * f₀ x‖ := by
        rw [hg_apply, norm_mul, RCLike.norm_ofReal, abs_of_pos hθ_pos]
      have hmul := mul_le_mul_of_nonneg_left hgx_le h1K_pos.le
      rw [hnorm_g, ← mul_assoc, mul_inv_cancel₀ h1K_pos.ne', one_mul] at hmul
      exact hmul
    have hfx_le : ‖f x‖ ≤ (1 + K) * q x + K * ‖f₀ x‖ := by
      calc
        ‖f x‖ = ‖(f x - lam * f₀ x) + lam * f₀ x‖ := by ring_nf
        _ ≤ ‖f x - lam * f₀ x‖ + ‖lam * f₀ x‖ := norm_add_le _ _
        _ = ‖f x - lam * f₀ x‖ + ‖lam‖ * ‖f₀ x‖ := by rw [norm_mul]
        _ ≤ (1 + K) * q x + K * ‖f₀ x‖ :=
          add_le_add hf_sub (mul_le_mul_of_nonneg_right hlam_norm (norm_nonneg _))
    simpa [Q, q₀, add_apply, smul_apply, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ h1K_pos.le, Real.coe_toNNReal _ hK_pos.le] using hfx_le

private theorem isUnboundedDualSet_inter_ker_finset
    {𝕜 F₀ : Type*} [RCLike 𝕜] [AddCommGroup F₀] [Module 𝕜 F₀] [TopologicalSpace F₀]
    {Eset : Set (F₀ →L[𝕜] 𝕜)} (hE : IsUnboundedDualSet 𝕜 Eset)
    (S : Finset F₀) (hbdd : ∀ v ∈ S, ∃ C : ℝ, ∀ f ∈ Eset, ‖f v‖ ≤ C) :
    IsUnboundedDualSet 𝕜 {f ∈ Eset | ∀ v ∈ S, f v = 0} := by
  classical
  induction S using Finset.induction with
  | empty =>
    simpa using hE
  | @insert v₀ S hv₀ ih =>
    have hIH : IsUnboundedDualSet 𝕜 {f ∈ Eset | ∀ v ∈ S, f v = 0} :=
      ih fun v hv ↦ hbdd v (Finset.mem_insert_of_mem hv)
    obtain ⟨C, hC⟩ := hbdd v₀ (Finset.mem_insert_self v₀ S)
    have hStep := isUnboundedDualSet_inter_ker_singleton hIH ⟨C, fun f hf ↦ hC f hf.1⟩
    convert hStep using 1
    ext f
    simp only [Set.mem_ofPred_eq, Finset.forall_mem_insert]
    tauto

/-! #### Step 2: Continuous finite-codimensional projections and dense dual-kernel approximation -/

private theorem exists_continuous_proj_finset_dual
    {𝕜 F₀ : Type*} [RCLike 𝕜] [AddCommGroup F₀] [Module 𝕜 F₀] [TopologicalSpace F₀]
    [IsTopologicalAddGroup F₀] [ContinuousSMul 𝕜 F₀]
    {D₀ : Submodule 𝕜 F₀} (hD₀ : Dense (D₀ : Set F₀)) (L : Finset (F₀ →L[𝕜] 𝕜)) :
    ∃ (π : F₀ →L[𝕜] F₀) (G : Finset F₀),
      (G : Set F₀) ⊆ (D₀ : Set F₀) ∧
      (∀ x : F₀, ∀ l ∈ L, l (π x) = 0) ∧
      (∀ x : F₀, x - π x ∈ Submodule.span 𝕜 (G : Set F₀)) ∧
      (∀ x : F₀, (∀ l ∈ L, l x = 0) → π x = x) := by
  classical
  induction L using Finset.induction with
  | empty =>
    refine ⟨ContinuousLinearMap.id 𝕜 F₀, ∅, by simp, by simp, ?_, ?_⟩
    · intro x
      simp
    · intro x _
      simp
  | @insert l₀ L hl₀ ih =>
    obtain ⟨π, G, hGD₀, hKer, hSpan, hFix⟩ := ih
    by_cases hVanish : ∀ y ∈ D₀, l₀ (π y) = 0
    · have hVanishAll : ∀ x : F₀, l₀ (π x) = 0 := by
        intro x
        have hClosed : IsClosed {z : F₀ | l₀ (π z) = 0} :=
          isClosed_eq (l₀.continuous.comp π.continuous) continuous_const
        exact closure_minimal (fun y hy ↦ hVanish y hy) hClosed (hD₀ x)
      refine ⟨π, G, hGD₀, ?_, hSpan, ?_⟩
      · intro x l hl
        rcases Finset.mem_insert.mp hl with rfl | hlL
        · exact hVanishAll x
        · exact hKer x l hlL
      · intro x hx
        exact hFix x fun l hl ↦ hx l (Finset.mem_insert_of_mem hl)
    · push Not at hVanish
      obtain ⟨y₀, hy₀D, hy₀_ne⟩ := hVanish
      let c₀ : 𝕜 := l₀ (π y₀)
      have hc₀_ne : c₀ ≠ 0 := hy₀_ne
      let w₀ : F₀ := c₀⁻¹ • π y₀
      have hπy₀_D : π y₀ ∈ D₀ := by
        have hsub : y₀ - π y₀ ∈ D₀ := Submodule.span_le.mpr hGD₀ (hSpan y₀)
        have hEq : π y₀ = y₀ - (y₀ - π y₀) := by abel
        rw [hEq]
        exact D₀.sub_mem hy₀D hsub
      have hw₀_D : w₀ ∈ D₀ := D₀.smul_mem c₀⁻¹ hπy₀_D
      have hl₀w₀ : l₀ w₀ = 1 := by
        simp [w₀, c₀, inv_mul_cancel₀ hc₀_ne]
      have hLw₀ : ∀ l ∈ L, l w₀ = 0 := by
        intro l hl
        simp [w₀, hKer y₀ l hl]
      let π' : F₀ →L[𝕜] F₀ := π - (l₀.comp π).smulRight w₀
      let G' : Finset F₀ := insert w₀ G
      refine ⟨π', G', ?_, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset hw₀_D hGD₀
      · intro x l hl
        simp only [π', sub_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, map_sub, map_smul, smul_eq_mul]
        rcases Finset.mem_insert.mp hl with rfl | hlL
        · rw [hl₀w₀, mul_one, sub_self]
        · rw [hKer x l hlL, hLw₀ l hlL, mul_zero, sub_zero]
      · intro x
        have hdecomp : x - π' x = (x - π x) + l₀ (π x) • w₀ := by
          simp only [π', sub_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.comp_apply]
          abel
        rw [hdecomp, Finset.coe_insert]
        refine Submodule.add_mem _ ?_ ?_
        · exact Submodule.span_mono (Set.subset_insert w₀ (G : Set F₀)) (hSpan x)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert w₀ (G : Set F₀)))
      · intro x hx
        have hxL : ∀ l ∈ L, l x = 0 := fun l hl ↦ hx l (Finset.mem_insert_of_mem hl)
        have hπx : π x = x := hFix x hxL
        have hl₀x : l₀ x = 0 := hx l₀ (Finset.mem_insert_self l₀ L)
        simp [π', hπx, hl₀x]

private theorem exists_dense_step_of_isUnboundedDualSet
    {𝕜 F₀ : Type*} [RCLike 𝕜] [AddCommGroup F₀] [Module 𝕜 F₀] [TopologicalSpace F₀]
    [IsTopologicalAddGroup F₀] [ContinuousSMul 𝕜 F₀]
    {D₀ : Submodule 𝕜 F₀} (hD₀ : Dense (D₀ : Set F₀))
    {Eset : Set (F₀ →L[𝕜] 𝕜)} (hE_unb : IsUnboundedDualSet 𝕜 Eset)
    (hE_bdd : ∀ y ∈ D₀, ∃ C : ℝ, ∀ f ∈ Eset, ‖f y‖ ≤ C)
    (S_prev : Finset F₀) (hS_prev : (S_prev : Set F₀) ⊆ (D₀ : Set F₀))
    (L : Finset (F₀ →L[𝕜] 𝕜))
    {p : Seminorm 𝕜 F₀} (hp : Continuous p)
    {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 0 < B) :
    ∃ (u : F₀) (f : F₀ →L[𝕜] 𝕜),
      u ∈ D₀ ∧ (∀ l ∈ L, l u = 0) ∧ p u < ε ∧
      f ∈ Eset ∧ (∀ v ∈ S_prev, f v = 0) ∧ f u = (B : 𝕜) := by
  classical
  obtain ⟨π, G, hGD₀, hKer, hSpan, _⟩ := exists_continuous_proj_finset_dual hD₀ L
  let S_all : Finset F₀ := S_prev ∪ G
  have hS_all : (S_all : Set F₀) ⊆ (D₀ : Set F₀) := by
    rw [Finset.coe_union]
    exact Set.union_subset hS_prev hGD₀
  have hUnbAll : IsUnboundedDualSet 𝕜 {f ∈ Eset | ∀ v ∈ S_all, f v = 0} :=
    isUnboundedDualSet_inter_ker_finset hE_unb S_all fun v hv ↦ hE_bdd v (hS_all hv)
  have hB1_pos : 0 < B + 1 := by linarith
  have hScale_pos : 0 < 2 * (B + 1) / ε := div_pos (by linarith) hε
  let q_test : Seminorm 𝕜 F₀ := (2 * (B + 1) / ε).toNNReal • (p.comp π.toLinearMap)
  have hq_test_cont : Continuous q_test :=
    (hp.comp π.continuous).const_smul (2 * (B + 1) / ε).toNNReal
  have hNotBdd := hUnbAll.2.2.2
  have hEx : ∃ f ∈ {f ∈ Eset | ∀ v ∈ S_all, f v = 0}, ∃ x₀ : F₀, q_test x₀ < ‖f x₀‖ := by
    by_contra! hContra
    exact hNotBdd ⟨q_test, hq_test_cont, hContra⟩
  obtain ⟨f, ⟨hfE, hfVanish⟩, x₀, hx₀⟩ := hEx
  have hf_spanG : ∀ w ∈ Submodule.span 𝕜 (G : Set F₀), f w = 0 := by
    intro w hw
    refine Submodule.span_induction ?_ (map_zero f)
      (fun a b _ _ ha hb ↦ by simp [ha, hb])
      (fun c a _ ha ↦ by simp [ha]) hw
    intro g hg
    exact hfVanish g (Finset.mem_union_right S_prev hg)
  have hf_π : ∀ x : F₀, f (π x) = f x := by
    intro x
    have hsub : f (x - π x) = 0 := hf_spanG (x - π x) (hSpan x)
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub.symm
  have hfx₀_pos : 0 < ‖f x₀‖ := (apply_nonneg q_test x₀).trans_lt hx₀
  let c : 𝕜 := ((B + 1) / ‖f x₀‖ : ℝ)
  have hc_norm : ‖c‖ = (B + 1) / ‖f x₀‖ := by
    rw [RCLike.norm_ofReal, abs_of_pos (div_pos hB1_pos hfx₀_pos)]
  let z : F₀ := c • π x₀
  have hfz_norm : ‖f z‖ = B + 1 := by
    rw [map_smul, smul_eq_mul, norm_mul, hc_norm, hf_π x₀, div_mul_cancel₀ _ hfx₀_pos.ne']
  have hpz_lt : p z < ε / 2 := by
    have hq_eval : q_test x₀ = (2 * (B + 1) / ε) * p (π x₀) := by
      simp [q_test, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hScale_pos.le]
    rw [hq_eval] at hx₀
    have hp_smul : p z = ((B + 1) / ‖f x₀‖) * p (π x₀) := by
      rw [map_smul_eq_mul, hc_norm]
    rw [hp_smul]
    have hpπ_lt : p (π x₀) < ‖f x₀‖ * (ε / (2 * (B + 1))) := by
      have h1 : 2 * (B + 1) * p (π x₀) / ε < ‖f x₀‖ := by
        simpa only [div_mul_eq_mul_div] using hx₀
      have h2 : p (π x₀) * (2 * (B + 1)) < ‖f x₀‖ * ε := by
        linarith [(div_lt_iff₀ hε).mp h1]
      have h3 : p (π x₀) < (‖f x₀‖ * ε) / (2 * (B + 1)) :=
        (lt_div_iff₀ (by positivity : 0 < 2 * (B + 1))).mpr h2
      simpa only [mul_div_assoc] using h3
    calc
      ((B + 1) / ‖f x₀‖) * p (π x₀)
          < ((B + 1) / ‖f x₀‖) * (‖f x₀‖ * (ε / (2 * (B + 1)))) :=
            mul_lt_mul_of_pos_left hpπ_lt (div_pos hB1_pos hfx₀_pos)
      _ = ε / 2 := by
        field_simp [hfx₀_pos.ne', hB1_pos.ne']
  have hπ_lin : π (c • x₀) = z := map_smul π c x₀
  let U₁ : Set F₀ := {w : F₀ | p w < ε}
  have hU₁_nhds : U₁ ∈ 𝓝 z := by
    have hOpen : IsOpen U₁ := isOpen_lt hp continuous_const
    exact hOpen.mem_nhds (hpz_lt.trans (half_lt_self hε))
  let U₂ : Set F₀ := {w : F₀ | B < ‖f w‖}
  have hU₂_nhds : U₂ ∈ 𝓝 z := by
    have hOpen : IsOpen U₂ := isOpen_lt continuous_const (continuous_norm.comp f.continuous)
    refine hOpen.mem_nhds ?_
    change B < ‖f z‖
    linarith [hfz_norm]
  have hPre_nhds : π ⁻¹' (U₁ ∩ U₂) ∈ 𝓝 (c • x₀) := by
    apply π.continuous.continuousAt.preimage_mem_nhds
    rw [hπ_lin]
    exact Filter.inter_mem hU₁_nhds hU₂_nhds
  obtain ⟨d, hdD₀, hdPre⟩ := hD₀.inter_nhds_nonempty hPre_nhds
  let y : F₀ := π d
  have hyD₀ : y ∈ D₀ := by
    have hsub : d - π d ∈ D₀ := Submodule.span_le.mpr hGD₀ (hSpan d)
    have hEq : y = d - (d - π d) := by dsimp [y]; abel
    rw [hEq]
    exact D₀.sub_mem hdD₀ hsub
  have hyKer : ∀ l ∈ L, l y = 0 := fun l hl ↦ hKer d l hl
  have hyp : p y < ε := hdPre.1
  have hyf : B < ‖f y‖ := hdPre.2
  have hfy_pos : 0 < ‖f y‖ := hB.trans hyf
  have hfy_ne : f y ≠ 0 := norm_pos_iff.mp hfy_pos
  let α : 𝕜 := (B : 𝕜) / f y
  have hα_lt : ‖α‖ < 1 := by
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hB]
    exact (div_lt_one hfy_pos).mpr hyf
  let u : F₀ := α • y
  refine ⟨u, f, D₀.smul_mem α hyD₀, ?_, ?_, hfE, ?_, ?_⟩
  · intro l hl
    simp [u, hyKer l hl]
  · calc
      p u = ‖α‖ * p y := map_smul_eq_mul p α y
      _ ≤ 1 * p y := mul_le_mul_of_nonneg_right hα_lt.le (apply_nonneg p y)
      _ = p y := one_mul _
      _ < ε := hyp
  · intro v hv
    exact hfVanish v (Finset.mem_union_left G hv)
  · simp [u, α, div_mul_cancel₀ _ hfy_ne]

/-! #### Step 3: Countable separating dual sequence on a separable Fréchet space -/

private theorem exists_countable_separating_dual
    {𝕜 F₀ : Type*} [RCLike 𝕜] [AddCommGroup F₀] [Module 𝕜 F₀] [UniformSpace F₀]
    [hF : IsFrechetSpace 𝕜 F₀] [TopologicalSpace.SeparableSpace F₀] :
    ∃ χ : ℕ → (F₀ →L[𝕜] 𝕜), ∀ x : F₀, (∀ m : ℕ, χ m x = 0) → x = 0 := by
  classical
  open ComplexOrder in
  have := hF.isUniformAddGroup
  have := hF.t2Space
  let : Module ℝ F₀ := Module.compHom F₀ (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 F₀ := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : LocallyConvexSpace ℝ F₀ := IsFrechetSpace.locallyConvexSpace (𝕜 := 𝕜) (E := F₀)
  obtain ⟨p, _, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := F₀)
  have : Nonempty F₀ := ⟨0⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq F₀
  have hchoose : ∀ m : ℕ, ∃ φ : F₀ →L[𝕜] 𝕜,
      0 < p (Nat.unpair m).2 (d (Nat.unpair m).1) →
        (∀ x : F₀, ‖φ x‖ ≤ p (Nat.unpair m).2 x) ∧
        p (Nat.unpair m).2 (d (Nat.unpair m).1) / 2 < ‖φ (d (Nat.unpair m).1)‖ := by
    intro m
    let n := (Nat.unpair m).1
    let k := (Nat.unpair m).2
    by_cases hpos : 0 < p k (d n)
    · let s : Set F₀ := (p k).closedBall 0 1
      have hs_abs : AbsConvex 𝕜 s := by
        refine ⟨(p k).balanced_closedBall_zero 1, ?_⟩
        rw [convex_RCLike_iff_convex_real]
        exact (p k).convex_closedBall 0 1
      have hs_ne : s.Nonempty := ⟨0, (p k).mem_closedBall_self zero_le_one⟩
      have hs_closed : IsClosed s := by
        change IsClosed ((p k).closedBall 0 1)
        rw [(p k).closedBall_zero_eq]
        exact isClosed_le (hp.continuous_seminorm k) continuous_const
      let z : F₀ := ((2 / p k (d n) : ℝ) : 𝕜) • d n
      have hz_not_mem : z ∉ closure s := by
        rw [hs_closed.closure_eq, (p k).mem_closedBall_zero, not_le,
          map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (div_pos zero_lt_two hpos),
          div_mul_cancel₀ _ hpos.ne']
        exact one_lt_two
      obtain ⟨φ, hφ_pol, hφ_gt⟩ := hs_abs.exists_mem_polar_norm_apply_gt_one hs_ne hz_not_mem
      refine ⟨φ, fun _ ↦ ⟨?_, ?_⟩⟩
      · intro x
        have hpol : ∀ y ∈ s, ‖φ y‖ ≤ 1 := by
          rwa [StrongDual.mem_polar_iff] at hφ_pol
        by_cases hx0 : p k x = 0
        · rw [hx0]
          by_contra! hneg
          let M : ℝ := (2 / ‖φ x‖)
          have hM_pos : 0 < M := div_pos zero_lt_two hneg
          have hMx_mem : ((M : ℝ) : 𝕜) • x ∈ s := by
            rw [(p k).mem_closedBall_zero, map_smul_eq_mul, hx0, mul_zero]
            exact zero_le_one
          have hle1 := hpol _ hMx_mem
          rw [map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hM_pos,
            div_mul_cancel₀ _ hneg.ne'] at hle1
          linarith
        · have hx_pos : 0 < p k x := lt_of_le_of_ne (apply_nonneg (p k) x) (Ne.symm hx0)
          have hscale_mem : (((p k x)⁻¹ : ℝ) : 𝕜) • x ∈ s := by
            rw [(p k).mem_closedBall_zero, map_smul_eq_mul, RCLike.norm_ofReal,
              abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
          have hle1 := hpol _ hscale_mem
          rw [map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
            abs_of_pos (inv_pos.mpr hx_pos)] at hle1
          have hmul := mul_le_mul_of_nonneg_left hle1 hx_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul, mul_one] at hmul
      · rw [map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
          abs_of_pos (div_pos zero_lt_two hpos)] at hφ_gt
        have hmul := mul_lt_mul_of_pos_left hφ_gt (half_pos hpos)
        have hlhs : p k (d n) / 2 * 1 = p k (d n) / 2 := mul_one _
        have hrhs : p k (d n) / 2 * (2 / p k (d n) * ‖φ (d n)‖) = ‖φ (d n)‖ := by
          field_simp [hpos.ne']
        linarith
    · exact ⟨0, fun h ↦ (hpos h).elim⟩
  choose χ hχ using hchoose
  refine ⟨χ, fun x hx ↦ ?_⟩
  by_contra hx0
  obtain ⟨k, hpk_ne⟩ := hp.separating_of_T1 x hx0
  have hpk_pos : 0 < p k x := lt_of_le_of_ne (apply_nonneg (p k) x) (Ne.symm hpk_ne)
  let U : Set F₀ := {y : F₀ | p k (y - x) < p k x / 3}
  have hU_nhds : U ∈ 𝓝 x := by
    have hOpen : IsOpen U :=
      isOpen_lt ((hp.continuous_seminorm k).comp (continuous_id.sub continuous_const))
        continuous_const
    refine hOpen.mem_nhds ?_
    simp [U, div_pos hpk_pos zero_lt_three]
  obtain ⟨n, hn⟩ := hd.mem_nhds hU_nhds
  have hdn_sub : p k (d n - x) < p k x / 3 := hn
  have hdn_gt : 2 * p k x / 3 < p k (d n) := by
    have htri : p k x ≤ p k (d n) + p k (x - d n) := by
      simpa using map_add_le_add (p k) (d n) (x - d n)
    have hsym : p k (x - d n) = p k (d n - x) := map_sub_rev (p k) x (d n)
    linarith
  have hdn_pos : 0 < p k (d n) := by linarith
  let m := Nat.pair n k
  have hm1 : (Nat.unpair m).1 = n := by simp [m]
  have hm2 : (Nat.unpair m).2 = k := by simp [m]
  have hχm := hχ m (by simpa [hm1, hm2] using hdn_pos)
  have h_le : ∀ z : F₀, ‖χ m z‖ ≤ p k z := by simpa [hm2] using hχm.1
  have h_gt : p k (d n) / 2 < ‖χ m (d n)‖ := by simpa [hm1, hm2] using hχm.2
  have hχm_dn : ‖χ m (d n)‖ ≤ p k (d n - x) := by
    have heq : χ m (d n) = χ m (d n - x) := by rw [map_sub, hx m, sub_zero]
    rw [heq]
    exact h_le (d n - x)
  linarith

/-! #### Step 4: Triple coding, recursive biorthogonal sequence, and synthesis -/

private def tripleCode : ℕ × ℕ × ℕ ≃ ℕ :=
  (Equiv.prodCongrRight fun _ ↦ Nat.pairEquiv).trans Nat.pairEquiv

private theorem trd_le_tripleCode (j N b : ℕ) : b ≤ tripleCode (j, N, b) :=
  (Nat.right_le_pair N b).trans (Nat.right_le_pair j (Nat.pair N b))

private theorem seminorm_finset_sum_le
    {𝕜 F₀ ι : Type*} [SeminormedRing 𝕜] [AddCommGroup F₀] [Module 𝕜 F₀]
    (q : Seminorm 𝕜 F₀) (t : Finset ι) (g : ι → F₀) :
    q (∑ m ∈ t, g m) ≤ ∑ m ∈ t, q (g m) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add q (g a) (∑ m ∈ s, g m)).trans (add_le_add_right ih _)

private theorem summable_of_monotone_seminorms
    {𝕜 F₀ : Type*} [RCLike 𝕜] [AddCommGroup F₀] [Module 𝕜 F₀] [UniformSpace F₀]
    [IsUniformAddGroup F₀] [CompleteSpace F₀]
    {p : ℕ → Seminorm 𝕜 F₀} (hp_mono : Monotone p) (hp : WithSeminorms p)
    {g : ℕ → F₀} {w : ℕ → ℝ} (hw : Summable w)
    (hg : ∀ k m : ℕ, k ≤ m → p k (g m) ≤ w m) :
    Summable g := by
  rw [summable_iff_vanishing]
  intro U hU
  obtain ⟨⟨S, r⟩, hr, hSr⟩ := hp.hasBasis_zero_ball.mem_iff.mp hU
  let K : ℕ := S.sup id
  have hK : ∀ i ∈ S, i ≤ K := fun i hi ↦ Finset.le_sup (f := id) hi
  have hCau := cauchySeq_finset_iff_sum_vanishing.mp hw.hasSum.cauchySeq
    (Metric.ball (0 : ℝ) r) (Metric.ball_mem_nhds 0 hr)
  obtain ⟨A, hA⟩ := hCau
  refine ⟨A ∪ Finset.range K, fun t ht ↦ hSr ?_⟩
  rw [Seminorm.mem_ball_zero]
  refine Seminorm.finset_sup_apply_lt hr fun i hi ↦ ?_
  have htA : Disjoint t A := Disjoint.mono_right Finset.subset_union_left ht
  have htK : ∀ m ∈ t, K ≤ m := by
    intro m hm
    by_contra hlt
    exact Finset.disjoint_left.mp (Disjoint.mono_right Finset.subset_union_right ht)
      hm (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
  have hsum_le : p i (∑ m ∈ t, g m) ≤ ∑ m ∈ t, w m := by
    calc
      p i (∑ m ∈ t, g m) ≤ ∑ m ∈ t, p i (g m) := seminorm_finset_sum_le (p i) t g
      _ ≤ ∑ m ∈ t, p K (g m) := Finset.sum_le_sum fun m _ ↦ hp_mono (hK i hi) (g m)
      _ ≤ ∑ m ∈ t, w m := Finset.sum_le_sum fun m hm ↦ hg K m (htK m hm)
  have hw_nonneg : 0 ≤ ∑ m ∈ t, w m := Finset.sum_nonneg fun m hm ↦
    (apply_nonneg (p K) (g m)).trans (hg K m (htK m hm))
  have hw_lt : ∑ m ∈ t, w m < r := by
    have hball := hA t htA
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hw_nonneg] at hball
    exact hball
  exact hsum_le.trans_lt hw_lt

private theorem exists_step_given_prefix
    {𝕜 F₀ : Type*} [RCLike 𝕜] [AddCommGroup F₀] [Module 𝕜 F₀] [UniformSpace F₀]
    [hF : IsFrechetSpace 𝕜 F₀]
    (D₀ : Submodule 𝕜 F₀) (hD₀ : Dense (D₀ : Set F₀))
    (ℰ : ℕ → Set (F₀ →L[𝕜] 𝕜))
    (hℰ_unb : ∀ N, IsUnboundedDualSet 𝕜 (ℰ N))
    (hℰ_bddD : ∀ N, ∀ y ∈ D₀, ∃ C : ℝ, ∀ f ∈ ℰ N, ‖f y‖ ≤ C)
    (p : ℕ → Seminorm 𝕜 F₀) (hp : WithSeminorms p)
    (χ : ℕ → (F₀ →L[𝕜] 𝕜)) (s : ℕ)
    (prev : Fin s → {uf : F₀ × (F₀ →L[𝕜] 𝕜) // uf.1 ∈ D₀}) :
    ∃ uf : {uf : F₀ × (F₀ →L[𝕜] 𝕜) // uf.1 ∈ D₀},
      p s uf.1.1 < (1 / 2 : ℝ) ^ s ∧
      (∀ r < (tripleCode.symm s).1, χ r uf.1.1 = 0) ∧
      (∀ t : Fin s, (prev t).1.2 uf.1.1 = 0) ∧
      uf.1.2 ∈ ℰ (tripleCode.symm s).2.1 ∧
      (∀ t : Fin s, uf.1.2 (prev t).1.1 = 0) ∧
      uf.1.2 uf.1.1 = ((s + 1 : ℕ) : 𝕜) := by
  classical
  have := hF.isUniformAddGroup
  have := hF.t2Space
  let j_s := (tripleCode.symm s).1
  let N_s := (tripleCode.symm s).2.1
  have hε : 0 < (1 / 2 : ℝ) ^ s := pow_pos (by norm_num) s
  have hB : 0 < ((s + 1 : ℕ) : ℝ) := by positivity
  let S_prev : Finset F₀ := Finset.univ.image fun t : Fin s ↦ (prev t).1.1
  have hS_prev : (S_prev : Set F₀) ⊆ (D₀ : Set F₀) := by
    rintro v hv
    rcases Finset.mem_image.mp hv with ⟨t, -, rfl⟩
    exact (prev t).2
  let L_prev : Finset (F₀ →L[𝕜] 𝕜) :=
    (Finset.range j_s).image χ ∪ Finset.univ.image fun t : Fin s ↦ (prev t).1.2
  obtain ⟨u, f, huD, huL, hup, hfE, hfS, hfu⟩ :=
    exists_dense_step_of_isUnboundedDualSet hD₀ (hℰ_unb N_s) (hℰ_bddD N_s)
      S_prev hS_prev L_prev (hp.continuous_seminorm s) hε hB
  refine ⟨⟨(u, f), huD⟩, hup, ?_, ?_, hfE, ?_, ?_⟩
  · intro r hr
    exact huL (χ r) (Finset.mem_union_left _
      (Finset.mem_image_of_mem χ (Finset.mem_range.mpr hr)))
  · intro t
    exact huL (prev t).1.2 (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
  · intro t
    exact hfS (prev t).1.1 (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  · simpa using hfu

private theorem exists_biorthogonal_system
    {𝕜 F₀ : Type*} [RCLike 𝕜] [AddCommGroup F₀] [Module 𝕜 F₀] [UniformSpace F₀]
    [hF : IsFrechetSpace 𝕜 F₀]
    (D₀ : Submodule 𝕜 F₀) (hD₀ : Dense (D₀ : Set F₀))
    (ℰ : ℕ → Set (F₀ →L[𝕜] 𝕜))
    (hℰ_unb : ∀ N, IsUnboundedDualSet 𝕜 (ℰ N))
    (hℰ_bddD : ∀ N, ∀ y ∈ D₀, ∃ C : ℝ, ∀ f ∈ ℰ N, ‖f y‖ ≤ C)
    (p : ℕ → Seminorm 𝕜 F₀) (hp : WithSeminorms p)
    (χ : ℕ → (F₀ →L[𝕜] 𝕜)) :
    ∃ (u : ℕ → F₀) (f : ℕ → (F₀ →L[𝕜] 𝕜)),
      (∀ s, u s ∈ D₀) ∧
      (∀ s, p s (u s) < (1 / 2 : ℝ) ^ s) ∧
      (∀ s r, r < (tripleCode.symm s).1 → χ r (u s) = 0) ∧
      (∀ s, f s ∈ ℰ (tripleCode.symm s).2.1) ∧
      (∀ s s', s ≠ s' → f s (u s') = 0) ∧
      (∀ s, f s (u s) = ((s + 1 : ℕ) : 𝕜)) := by
  classical
  let Elem := {uf : F₀ × (F₀ →L[𝕜] 𝕜) // uf.1 ∈ D₀}
  let nextElem : ∀ (s : ℕ), (Fin s → Elem) → Elem :=
    fun s prev ↦ (exists_step_given_prefix D₀ hD₀ ℰ hℰ_unb hℰ_bddD p hp χ s prev).choose
  let prefixSeq : ∀ n : ℕ, Fin n → Elem :=
    Nat.rec Fin.elim0 fun s prev ↦ Fin.snoc prev (nextElem s prev)
  have hprefix_castSucc : ∀ (s : ℕ) (i : Fin s),
      prefixSeq (s + 1) i.castSucc = prefixSeq s i :=
    fun s i ↦ Fin.snoc_castSucc _ _ i
  have hprefix_last : ∀ s : ℕ,
      prefixSeq (s + 1) (Fin.last s) = nextElem s (prefixSeq s) :=
    fun s ↦ Fin.snoc_last _ _
  have hprefix_mono : ∀ {a b : ℕ} (hab : a ≤ b) (i : Fin a),
      prefixSeq b (Fin.castLE hab i) = prefixSeq a i := by
    intro a b hab
    induction hab with
    | refl =>
      intro i
      rfl
    | @step m ham ih =>
      intro i
      have hcast : Fin.castLE (Nat.le_succ_of_le ham) i = (Fin.castLE ham i).castSucc := rfl
      rw [hcast, hprefix_castSucc, ih]
  let seqElem : ℕ → Elem := fun s ↦ nextElem s (prefixSeq s)
  have hprefix_eq_seq : ∀ (s : ℕ) (t : Fin s), prefixSeq s t = seqElem t.1 := by
    intro s t
    have ht1 : t.1 + 1 ≤ s := t.2
    have h1 := hprefix_mono ht1 (Fin.last t.1)
    have hcast : Fin.castLE ht1 (Fin.last t.1) = t := by
      ext
      rfl
    rw [hcast, hprefix_last] at h1
    exact h1
  let u : ℕ → F₀ := fun s ↦ (seqElem s).1.1
  let f : ℕ → (F₀ →L[𝕜] 𝕜) := fun s ↦ (seqElem s).1.2
  have hSpec : ∀ s : ℕ,
      u s ∈ D₀ ∧
      p s (u s) < (1 / 2 : ℝ) ^ s ∧
      (∀ r < (tripleCode.symm s).1, χ r (u s) = 0) ∧
      (∀ t < s, f t (u s) = 0) ∧
      f s ∈ ℰ (tripleCode.symm s).2.1 ∧
      (∀ t < s, f s (u t) = 0) ∧
      f s (u s) = ((s + 1 : ℕ) : 𝕜) := by
    intro s
    have hsp :=
      (exists_step_given_prefix D₀ hD₀ ℰ hℰ_unb hℰ_bddD p hp χ s (prefixSeq s)).choose_spec
    refine ⟨(seqElem s).2, hsp.1, hsp.2.1, ?_, hsp.2.2.2.1, ?_, hsp.2.2.2.2.2⟩
    · intro t ht
      have hpre := hprefix_eq_seq s ⟨t, ht⟩
      simpa [u, f, seqElem, nextElem, hpre] using hsp.2.2.1 ⟨t, ht⟩
    · intro t ht
      have hpre := hprefix_eq_seq s ⟨t, ht⟩
      simpa [u, f, seqElem, nextElem, hpre] using hsp.2.2.2.2.1 ⟨t, ht⟩
  refine ⟨u, f, fun s ↦ (hSpec s).1, fun s ↦ (hSpec s).2.1,
    fun s r hr ↦ (hSpec s).2.2.1 r hr, fun s ↦ (hSpec s).2.2.2.2.1, ?_,
    fun s ↦ (hSpec s).2.2.2.2.2.2⟩
  intro s s' hne
  rcases lt_trichotomy s s' with hlt | rfl | hgt
  · exact (hSpec s').2.2.2.1 s hlt
  · exact (hne rfl).elim
  · exact (hSpec s).2.2.2.2.2.1 s' hgt

/-- **Separable Fréchet dual-polar biorthogonal synthesis engine**: if `F₀` is a separable Fréchet
space, `D₀` is a dense subspace contained in a countable family of subspaces `R N`, and each `R N`
is pointwise bounded against an `IsUnboundedDualSet` `ℰ N` in the continuous dual `F₀ →L[𝕜] 𝕜`,
then `F₀` contains a closed infinite-dimensional subspace `M` whose nonzero vectors avoid
`⋃ N, R N`. -/
theorem exists_closed_inf_dim_disjoint_iUnion_of_isUnboundedDualSet
    {𝕜 F₀ : Type*} [RCLike 𝕜] [AddCommGroup F₀] [Module 𝕜 F₀] [UniformSpace F₀]
    [hF : IsFrechetSpace 𝕜 F₀] [TopologicalSpace.SeparableSpace F₀]
    (D₀ : Submodule 𝕜 F₀) (hD₀ : Dense (D₀ : Set F₀))
    (R : ℕ → Submodule 𝕜 F₀) (hDR : ∀ N, D₀ ≤ R N)
    (ℰ : ℕ → Set (F₀ →L[𝕜] 𝕜))
    (hℰ_unb : ∀ N, IsUnboundedDualSet 𝕜 (ℰ N))
    (hℰ_bdd : ∀ N, ∀ y ∈ R N, ∃ C : ℝ, ∀ f ∈ ℰ N, ‖f y‖ ≤ C) :
    ∃ M : Submodule 𝕜 F₀, IsClosed (M : Set F₀) ∧ ℵ₀ ≤ Module.rank 𝕜 M ∧
      (M : Set F₀) ⊆ (⋃ N : ℕ, (R N : Set F₀))ᶜ ∪ {0} := by
  classical
  have := hF.isUniformAddGroup
  have := hF.t2Space
  have := hF.completeSpace
  obtain ⟨p, hp_mono, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := F₀)
  obtain ⟨χ, hχ_sep⟩ := exists_countable_separating_dual (𝕜 := 𝕜) (F₀ := F₀)
  have hℰ_bddD : ∀ N, ∀ y ∈ D₀, ∃ C : ℝ, ∀ f ∈ ℰ N, ‖f y‖ ≤ C :=
    fun N y hy ↦ hℰ_bdd N y (hDR N hy)
  obtain ⟨u, f, _, hup, huχ, hfE, hbiorth, hfdiag⟩ :=
    exists_biorthogonal_system D₀ hD₀ ℰ hℰ_unb hℰ_bddD p hp χ
  let g : ℕ → ℕ → F₀ := fun j m ↦ u (tripleCode (j, (Nat.unpair m).1, (Nat.unpair m).2))
  have hg_summable : ∀ j : ℕ, Summable (g j) := by
    intro j
    have hw : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine summable_of_monotone_seminorms hp_mono hp hw fun k m hkm ↦ ?_
    let s := tripleCode (j, (Nat.unpair m).1, (Nat.unpair m).2)
    have hms : m ≤ s := by
      have hp_eq : s = Nat.pair j m := by
        change Nat.pair j (Nat.pair (Nat.unpair m).1 (Nat.unpair m).2) = Nat.pair j m
        rw [Nat.pair_unpair]
      rw [hp_eq]
      exact Nat.right_le_pair j m
    have hks : k ≤ s := hkm.trans hms
    calc
      p k (g j m) ≤ p s (u s) := hp_mono hks (u s)
      _ ≤ (1 / 2 : ℝ) ^ s := (hup s).le
      _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) hms
  let v : ℕ → F₀ := fun j ↦ ∑' m : ℕ, g j m
  have hfv : ∀ (j₀ N b j : ℕ),
      f (tripleCode (j₀, N, b)) (v j) =
        if j = j₀ then ((tripleCode (j₀, N, b) + 1 : ℕ) : 𝕜) else 0 := by
    intro j₀ N b j
    let s₀ := tripleCode (j₀, N, b)
    change f s₀ (∑' m : ℕ, g j m) = if j = j₀ then ((s₀ + 1 : ℕ) : 𝕜) else 0
    rw [(f s₀).map_tsum (hg_summable j)]
    by_cases hjj : j = j₀
    · subst hjj
      let m₀ := Nat.pair N b
      have hterm : ∀ m : ℕ, f s₀ (g j m) = if m = m₀ then ((s₀ + 1 : ℕ) : 𝕜) else 0 := by
        intro m
        by_cases hmm : m = m₀
        · subst hmm
          have hs_eq : tripleCode (j, (Nat.unpair m₀).1, (Nat.unpair m₀).2) = s₀ := by
            simp [s₀, m₀]
          rw [ite_eq_left rfl]
          simpa [g, hs_eq] using hfdiag s₀
        · rw [ite_eq_right hmm]
          apply hbiorth
          intro hEq
          have hinj := tripleCode.injective hEq.symm
          have hNb := (Prod.mk.inj hinj).2
          have hN := (Prod.mk.inj hNb).1
          have hb := (Prod.mk.inj hNb).2
          apply hmm
          calc
            m = Nat.pair (Nat.unpair m).1 (Nat.unpair m).2 := (Nat.pair_unpair m).symm
            _ = Nat.pair N b := by rw [hN, hb]
            _ = m₀ := rfl
      simp_rw [hterm]
      simp [tsum_ite_eq]
    · rw [ite_eq_right hjj]
      have hzero : ∀ m : ℕ, f s₀ (g j m) = 0 := by
        intro m
        apply hbiorth
        intro hEq
        have hinj := tripleCode.injective hEq.symm
        exact hjj (Prod.mk.inj hinj).1
      simp [hzero]
  have hχv : ∀ (r j : ℕ), r < j → χ r (v j) = 0 := by
    intro r j hrj
    change χ r (∑' m : ℕ, g j m) = 0
    rw [(χ r).map_tsum (hg_summable j)]
    have hzero : ∀ m : ℕ, χ r (g j m) = 0 := by
      intro m
      let s := tripleCode (j, (Nat.unpair m).1, (Nat.unpair m).2)
      have hs1 : (tripleCode.symm s).1 = j := by simp [s]
      exact huχ s r (by simpa [hs1] using hrj)
    simp [hzero]
  let ψ : ℕ → (F₀ →L[𝕜] 𝕜) :=
    fun j₀ ↦ (((tripleCode (j₀, 0, 0) + 1 : ℕ) : 𝕜))⁻¹ • f (tripleCode (j₀, 0, 0))
  have hψv : ∀ j₀ j : ℕ, ψ j₀ (v j) = if j = j₀ then 1 else 0 := by
    intro j₀ j
    have hne : (((tripleCode (j₀, 0, 0) + 1 : ℕ) : 𝕜)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (tripleCode (j₀, 0, 0)))
    simp only [ψ, smul_apply, smul_eq_mul, hfv j₀ 0 0 j]
    split_ifs with h
    · exact inv_mul_cancel₀ hne
    · simp
  let V₀ : Submodule 𝕜 F₀ := Submodule.span 𝕜 (Set.range v)
  let M : Submodule 𝕜 F₀ := V₀.topologicalClosure
  have hM_closed : IsClosed (M : Set F₀) := V₀.isClosed_topologicalClosure
  have hv_mem : ∀ j : ℕ, v j ∈ M :=
    fun j ↦ V₀.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self j))
  let vM : ℕ → M := fun j ↦ ⟨v j, hv_mem j⟩
  have hvM_indep : LinearIndependent 𝕜 vM := by
    rw [linearIndependent_iff']
    intro S c hsum j₀ hj₀
    have hval : (∑ i ∈ S, c i • v i : F₀) = 0 := by
      simpa [vM] using congr_arg Subtype.val hsum
    have hψ_eval := congr_arg (ψ j₀) hval
    rw [map_zero, map_sum] at hψ_eval
    have hsum_eq : (∑ i ∈ S, ψ j₀ (c i • v i)) = c j₀ := by
      calc
        (∑ i ∈ S, ψ j₀ (c i • v i))
            = ∑ i ∈ S, c i * ψ j₀ (v i) := by simp [map_smul, smul_eq_mul]
        _ = ∑ i ∈ S, if i = j₀ then c i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hψv j₀ i]
          split_ifs <;> simp
        _ = c j₀ := by simp [hj₀]
    exact hsum_eq.symm.trans hψ_eval
  have hM_rank : ℵ₀ ≤ Module.rank 𝕜 M := hvM_indep.aleph0_le_rank
  have hx_mem_closure : ∀ {x : F₀}, x ∈ M → x ∈ closure (V₀ : Set F₀) := by
    intro x hx
    have hx' : x ∈ (V₀.topologicalClosure : Set F₀) := hx
    rwa [Submodule.topologicalClosure_coe] at hx'
  have hf_on_M : ∀ (j₀ N b : ℕ), ∀ x ∈ M,
      f (tripleCode (j₀, N, b)) x =
        ((tripleCode (j₀, N, b) + 1 : ℕ) : 𝕜) * ψ j₀ x := by
    intro j₀ N b x hx
    let s₀ := tripleCode (j₀, N, b)
    have hClosed : IsClosed {w : F₀ | f s₀ w = ((s₀ + 1 : ℕ) : 𝕜) * ψ j₀ w} :=
      isClosed_eq (f s₀).continuous (continuous_const.mul (ψ j₀).continuous)
    refine closure_minimal (s := (V₀ : Set F₀)) ?_ hClosed (hx_mem_closure hx)
    intro w hw
    refine Submodule.span_induction
      (p := fun w _ ↦ f s₀ w = ((s₀ + 1 : ℕ) : 𝕜) * ψ j₀ w)
      ?_ (by simp)
      (fun a₁ a₂ _ _ ha₁ ha₂ ↦ by rw [map_add, map_add, ha₁, ha₂, mul_add])
      (fun c a _ ha ↦ by
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha, mul_left_comm]) hw
    rintro _ ⟨j, rfl⟩
    change f (tripleCode (j₀, N, b)) (v j) =
      ((tripleCode (j₀, N, b) + 1 : ℕ) : 𝕜) * ψ j₀ (v j)
    rw [hfv j₀ N b j, hψv j₀ j]
    split_ifs <;> simp
  have hχ_on_M : ∀ r : ℕ, ∀ x ∈ M,
      χ r x = ∑ j ∈ Finset.range (r + 1), χ r (v j) * ψ j x := by
    intro r x hx
    have hClosed : IsClosed {w : F₀ | χ r w = ∑ j ∈ Finset.range (r + 1), χ r (v j) * ψ j w} :=
      isClosed_eq (χ r).continuous
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (ψ j).continuous)
    refine closure_minimal (s := (V₀ : Set F₀)) ?_ hClosed (hx_mem_closure hx)
    intro w hw
    refine Submodule.span_induction
      (p := fun w _ ↦ χ r w = ∑ j ∈ Finset.range (r + 1), χ r (v j) * ψ j w)
      ?_ (by simp)
      (fun a₁ a₂ _ _ ha₁ ha₂ ↦ by
        rw [map_add, ha₁, ha₂, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [map_add, mul_add])
      (fun c a _ ha ↦ by
        rw [map_smul, smul_eq_mul, ha, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, smul_eq_mul]
          ring) hw
    rintro _ ⟨j₀, rfl⟩
    by_cases hj₀ : j₀ < r + 1
    · have hsum_eq : (∑ j ∈ Finset.range (r + 1), χ r (v j) * ψ j (v j₀)) = χ r (v j₀) := by
        calc
          (∑ j ∈ Finset.range (r + 1), χ r (v j) * ψ j (v j₀))
              = ∑ j ∈ Finset.range (r + 1), if j = j₀ then χ r (v j) else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hψv j j₀]
            by_cases h : j = j₀
            · subst h
              simp
            · have h' : j₀ ≠ j := Ne.symm h
              simp [h, h']
          _ = χ r (v j₀) := by simp [Finset.mem_range.mpr hj₀]
      exact hsum_eq.symm
    · have hr_lt : r < j₀ := Nat.lt_of_succ_le (Nat.le_of_not_lt hj₀)
      rw [hχv r j₀ hr_lt]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_ne : j₀ ≠ j := (lt_of_lt_of_le (Finset.mem_range.mp hj) hr_lt).ne'
      simp [hψv j j₀, hj_ne]
  refine ⟨M, hM_closed, hM_rank, fun x hxM ↦ ?_⟩
  by_cases hx0 : x = 0
  · exact Or.inr hx0
  · refine Or.inl fun hxUnion ↦ ?_
    obtain ⟨j₀, hψx_ne⟩ : ∃ j₀ : ℕ, ψ j₀ x ≠ 0 := by
      by_contra! hAllZero
      apply hx0
      apply hχ_sep x
      intro r
      rw [hχ_on_M r x hxM]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hAllZero j]
    rcases Set.mem_iUnion.mp hxUnion with ⟨N, hxR⟩
    obtain ⟨C, hC⟩ := hℰ_bdd N x hxR
    have hψ_pos : 0 < ‖ψ j₀ x‖ := norm_pos_iff.mpr hψx_ne
    obtain ⟨b, hb⟩ := exists_nat_gt (max C 0 / ‖ψ j₀ x‖)
    let s₀ := tripleCode (j₀, N, b)
    have hbs₀ : (b : ℝ) ≤ (s₀ + 1 : ℕ) := by
      exact_mod_cast (trd_le_tripleCode j₀ N b).trans (Nat.le_succ s₀)
    have hf_mem : f s₀ ∈ ℰ N := by
      have hsN : (tripleCode.symm s₀).2.1 = N := by simp [s₀]
      simpa [hsN] using hfE s₀
    have hbound : ‖f s₀ x‖ ≤ C := hC (f s₀) hf_mem
    have hnorm_eq : ‖f s₀ x‖ = (s₀ + 1 : ℕ) * ‖ψ j₀ x‖ := by
      rw [hf_on_M j₀ N b x hxM, norm_mul, RCLike.norm_natCast]
    have hgt : C < ‖f s₀ x‖ := by
      have h1 : max C 0 < (b : ℝ) * ‖ψ j₀ x‖ := (div_lt_iff₀ hψ_pos).mp hb
      have h2 : (b : ℝ) * ‖ψ j₀ x‖ ≤ (s₀ + 1 : ℕ) * ‖ψ j₀ x‖ :=
        mul_le_mul_of_nonneg_right hbs₀ hψ_pos.le
      have hC_le : C ≤ max C 0 := le_max_left C 0
      linarith [hnorm_eq]
    linarith

end Papers.arxiv_2510_11332
