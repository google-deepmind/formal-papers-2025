/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Maximiliano Lioi,
   Emilio Vilches, "Inexact Catching-Up Algorithm for Moreau's Sweeping Processes",
   arXiv:2501.04781, https://arxiv.org/abs/2501.04781. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04781.Defs

import Papers.arxiv_2501_04781.CatchingUpGrid
import Papers.arxiv_2501_04781.CatchingUpScheme
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Bochner Representation and Weak-$L^2$ Derivative Compactness

Piecewise-derivative Bochner integral representation and weak-$L^2$ compactness with Mazur's
convex-hull limit (`[Lemma 2.2]{MR3626639}`) used in Sections 4, 5, and 6 of
Garrido–Lioi–Vilches (`arXiv:2501.04781`).

## Main declarations

- `Papers.arxiv_2501_04781.inexactCatchingUpDeriv`
- `Papers.arxiv_2501_04781.inexactCatchingUpDeriv_eq_of_mem_Ioo`
- `Papers.arxiv_2501_04781.inexactCatchingUpInterp_isAbsolutelyContinuousOn`
- `Papers.arxiv_2501_04781.exists_intervalIntegrable_deriv_mazur_of_tendsto`

## Source correspondence

- `Inexact_Catching-Up_Algorithm_for_Moreau_s_Sweeping_Processes_arxiv.tex` (`arXiv:2501.04781`):
  - Sections 4, 5, and 6: weak derivative compactness (`[Lemma 2.2]{MR3626639}`).

## Formalization Notes

None.
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2501_04781

/-! ### Bochner Integral Representation of Piecewise Interpolants -/

section PiecewiseIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Piecewise derivative formula for `inexactCatchingUpInterp T n f xGrid` on `[0, T]`. -/
noncomputable def inexactCatchingUpDeriv (T : ℝ) (n : ℕ) (f : ℝ → H → H)
    (xGrid : ℕ → H) (t : ℝ) : H :=
  let k : ℕ := if t = T then n - 1 else ⌊t / (T / (n : ℝ))⌋₊
  let μ : ℝ := T / (n : ℝ)
  let tk : ℝ := gridTime T n k
  μ⁻¹ • (xGrid (k + 1) - xGrid k - ∫ s in tk..(tk + μ), f s (xGrid k)) + f t (xGrid k)

omit [CompleteSpace H] in
/-- On `(gridTime T n k, gridTime T n (k + 1))`, `inexactCatchingUpDeriv` simplifies to the
explicit cell formula. -/
theorem inexactCatchingUpDeriv_eq_of_mem_Ioo {T : ℝ} (hT : 0 < T) {n k : ℕ} (hn : 0 < n)
    (hk : k < n) (f : ℝ → H → H) (xGrid : ℕ → H) {t : ℝ}
    (ht : t ∈ Set.Ioo (gridTime T n k) (gridTime T n (k + 1))) :
    inexactCatchingUpDeriv T n f xGrid t =
      (T / (n : ℝ))⁻¹ •
        (xGrid (k + 1) - xGrid k - ∫ s in gridTime T n k..gridTime T n (k + 1), f s (xGrid k)) +
      f t (xGrid k) := by
  have hμ : 0 < T / (n : ℝ) := div_pos hT (Nat.cast_pos.mpr hn)
  have htT : t ≠ T := by
    have hle : gridTime T n (k + 1) ≤ T := (gridTime_mem_Icc hT.le hn (Nat.succ_le_of_lt hk)).2
    linarith [ht.2]
  have hfl : ⌊t / (T / (n : ℝ))⌋₊ = k := by
    rw [Nat.floor_eq_iff (div_nonneg ((gridTime_mem_Icc hT.le hn hk.le).1.trans ht.1.le) hμ.le)]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hμ]; simpa [gridTime_def] using ht.1.le
    · rw [div_lt_iff₀ hμ]; simpa [gridTime_def, Nat.cast_add, Nat.cast_one] using ht.2
  simp [inexactCatchingUpDeriv, htT, hfl, gridTime_succ]

/-- `inexactCatchingUpInterp T n f xGrid` is represented on `[0, T]` as the Bochner integral of
`inexactCatchingUpDeriv T n f xGrid`. -/
theorem inexactCatchingUpInterp_isAbsolutelyContinuousOn {T : ℝ} (hT : 0 < T) {n : ℕ}
    (hn : 0 < n) (f : ℝ → H → H) (xGrid : ℕ → H)
    (hint : ∀ k < n, IntervalIntegrable (fun s ↦ f s (xGrid k)) volume 0 T) :
    IntervalIntegrable (inexactCatchingUpDeriv T n f xGrid) volume 0 T ∧
      ∀ t ∈ Set.Icc 0 T,
        inexactCatchingUpInterp T n f xGrid t =
          xGrid 0 + ∫ s in (0 : ℝ)..t, inexactCatchingUpDeriv T n f xGrid s := by
  set μ : ℝ := T / (n : ℝ)
  have hμ_pos : 0 < μ := div_pos hT (Nat.cast_pos.mpr hn)
  let dx : ℝ → H := inexactCatchingUpDeriv T n f xGrid
  let x : ℝ → H := inexactCatchingUpInterp T n f xGrid
  have hcell : ∀ k < n,
      IntervalIntegrable dx volume (gridTime T n k) (gridTime T n (k + 1)) ∧
      ∀ t ∈ Set.Icc (gridTime T n k) (gridTime T n (k + 1)),
        x t = x (gridTime T n k) + ∫ s in gridTime T n k..t, dx s := by
    intro k hk
    set tk : ℝ := gridTime T n k
    set tk1 : ℝ := gridTime T n (k + 1)
    have htk_mem : tk ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn hk.le
    have htk1_mem : tk1 ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn (Nat.succ_le_of_lt hk)
    have htk_le : tk ≤ tk1 := gridTime_mono hT.le n (Nat.le_succ k)
    let c_k : H := μ⁻¹ • (xGrid (k + 1) - xGrid k - ∫ s in tk..tk1, f s (xGrid k))
    let g_k : ℝ → H := fun s ↦ c_k + f s (xGrid k)
    have hf_sub : IntervalIntegrable (fun s ↦ f s (xGrid k)) volume tk tk1 := by
      refine (hint k hk).mono_set ?_
      rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le htk_le]
      exact Set.Icc_subset_Icc htk_mem.1 htk1_mem.2
    have hg_int : IntervalIntegrable g_k volume tk tk1 :=
      (intervalIntegrable_const (c := c_k)).add hf_sub
    have hae_eq : ∀ᵐ s ∂volume, s ∈ Set.uIoc tk tk1 → dx s = g_k s := by
      have hae_ne_l : ∀ᵐ s : ℝ, s ≠ tk := by simp [ae_iff, measure_singleton]
      have hae_ne_r : ∀ᵐ s : ℝ, s ≠ tk1 := by simp [ae_iff, measure_singleton]
      filter_upwards [hae_ne_l, hae_ne_r] with s _ hsr hs
      rw [Set.uIoc_of_le htk_le] at hs
      exact inexactCatchingUpDeriv_eq_of_mem_Ioo hT hn hk f xGrid
        ⟨hs.1, lt_of_le_of_ne hs.2 hsr⟩
    have hdx_cell : IntervalIntegrable dx volume tk tk1 :=
      hg_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (hae_eq.mono fun s hs hmem ↦ (hs hmem).symm))
    refine ⟨hdx_cell, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp
    · have hsub_t : Set.uIcc tk t ⊆ Set.uIcc tk tk1 := by
        rw [Set.uIcc_of_le hlt.le, Set.uIcc_of_le htk_le]
        exact Set.Icc_subset_Icc_right ht.2
      have hae_eq_t : ∀ᵐ s ∂volume, s ∈ Set.uIoc tk t → dx s = g_k s := by
        filter_upwards [hae_eq] with s hs hmem
        exact hs (Set.uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub_t hmem)
      have hint_eq : ∫ s in tk..t, dx s = ∫ s in tk..t, g_k s :=
        intervalIntegral.integral_congr_ae hae_eq_t
      have hg_eval : ∫ s in tk..t, g_k s = (t - tk) • c_k + ∫ s in tk..t, f s (xGrid k) := by
        rw [intervalIntegral.integral_add (intervalIntegrable_const) (hf_sub.mono_set hsub_t),
          intervalIntegral.integral_const]
      dsimp [x]
      rw [hint_eq, hg_eval,
        inexactCatchingUpInterp_eq_of_mem_Ioc hT hn hk f xGrid ⟨hlt, ht.2⟩,
        inexactCatchingUpInterp_gridTime hT hn hk.le f xGrid]
      dsimp [c_k]
      rw [smul_smul, div_eq_mul_inv, mul_comm (t - tk) μ⁻¹]
      abel
  have hnodes : ∀ k ≤ n,
      IntervalIntegrable dx volume 0 (gridTime T n k) ∧
      x (gridTime T n k) = xGrid 0 + ∫ s in (0 : ℝ)..(gridTime T n k), dx s := by
    intro k hk
    induction k with
    | zero =>
      dsimp [x]
      rw [inexactCatchingUpInterp_gridTime hT hn (Nat.zero_le n)]
      simp
    | succ j ih =>
      have hj : j < n := Nat.lt_of_succ_le hk
      obtain ⟨hint_j, hrep_j⟩ := ih hj.le
      obtain ⟨hint_step, hrep_step⟩ := hcell j hj
      have htk1_mem : gridTime T n (j + 1) ∈ Set.Icc (gridTime T n j) (gridTime T n (j + 1)) :=
        ⟨gridTime_mono hT.le n (Nat.le_succ j), le_rfl⟩
      refine ⟨hint_j.trans hint_step, ?_⟩
      rw [hrep_step _ htk1_mem, hrep_j, add_assoc,
        intervalIntegral.integral_add_adjacent_intervals hint_j hint_step]
  obtain ⟨hint_n, _⟩ := hnodes n le_rfl
  rw [gridTime_self hn] at hint_n
  refine ⟨hint_n, fun t ht ↦ ?_⟩
  obtain ⟨hk, _, _, ht_sub⟩ := grid_index_spec hT hn ht
  set k : ℕ := if t = T then n - 1 else ⌊t / (T / (n : ℝ))⌋₊
  obtain ⟨hint_k, hrep_k⟩ := hnodes k hk.le
  obtain ⟨hint_cell, hrep_cell⟩ := hcell k hk
  have hsub_t : Set.uIcc (gridTime T n k) t ⊆ Set.uIcc (gridTime T n k) (gridTime T n (k + 1)) := by
    rw [Set.uIcc_of_le ht_sub.1, Set.uIcc_of_le (gridTime_mono hT.le n (Nat.le_succ k))]
    exact Set.Icc_subset_Icc_right ht_sub.2
  dsimp [x, dx] at hrep_cell hrep_k
  rw [hrep_cell t ht_sub, hrep_k, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals hint_k (hint_cell.mono_set hsub_t)]

end PiecewiseIntegral

/-! ### Weak-$L^2$ Compactness and Mazur Convex-Hull Limit (`[Lemma 2.2]{MR3626639}`) -/

section WeakCompactMazur

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Weak-$L^2$ compactness + Mazur's lemma (`[Lemma 2.2]{MR3626639}`)**: if `xSeq n` converges
pointwise on `[0, T]` to `x`, and each `xSeq n` is represented as `xSeq n 0 + ∫_0^t dx n s` with
`‖dx n t‖ ≤ K` a.e. on `[0, T]`, then there exists an interval-integrable density `v : ℝ → H`
such that `x t = x 0 + ∫_0^t v s` for all `t ∈ [0, T]`, `HasDerivAt x (v t) t` and `‖v t‖ ≤ K`
a.e. on `[0, T]`, and `v t ∈ closure (convexHull ℝ {dx k t | k ≥ m})` for all `m` a.e. on
`[0, T]`. -/
theorem exists_intervalIntegrable_deriv_mazur_of_tendsto [CompleteSpace H]
    {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    {xSeq : ℕ → ℝ → H} {x : ℝ → H} {dx : ℕ → ℝ → H}
    (hx_lim : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ xSeq n t) atTop (𝓝 (x t)))
    (hdx_int : ∀ n : ℕ, IntervalIntegrable (dx n) volume 0 T)
    (hdx_rep : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, xSeq n t = xSeq n 0 + ∫ s in (0 : ℝ)..t, dx n s)
    (hdx_bdd : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖dx n t‖ ≤ K) :
    ∃ v : ℝ → H,
      IntervalIntegrable v volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, v s) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), HasDerivAt x (v t) t ∧ ‖v t‖ ≤ K) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        ∀ m : ℕ, v t ∈ closure (convexHull ℝ {y : H | ∃ k ≥ m, dx k t = y})) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have hμ₀_fin : IsFiniteMeasure μ₀ :=
    ⟨by simp [μ₀, Real.volume_Icc, ENNReal.ofReal_lt_top]⟩
  have hμ₀_eq_Ioc : μ₀ = volume.restrict (Set.Ioc 0 T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  have hdx_meas : ∀ n : ℕ, AEStronglyMeasurable (dx n) μ₀ := fun n ↦ by
    have h1 := (hdx_int n).1
    rw [IntegrableOn, ← hμ₀_eq_Ioc] at h1
    exact h1.aestronglyMeasurable
  have hdx_memLp : ∀ n : ℕ, MemLp (dx n) 2 μ₀ := fun n ↦
    MemLp.of_bound (hdx_meas n) K (hdx_bdd n)
  let g : ℕ → Lp H 2 μ₀ := fun n ↦ (hdx_memLp n).toLp (dx n)
  let C_univ : ℝ := (μ₀ Set.univ).toReal ^ (1 / (2 : ℝ))
  have hC_univ_nn : 0 ≤ C_univ := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let R : ℝ := K * C_univ
  have hg_norm : ∀ n : ℕ, ‖g n‖ ≤ R := fun n ↦ by
    rw [Lp.norm_def]
    have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ⊤) (by norm_num) (hdx_meas n)
    have he_top : eLpNorm (dx n) ⊤ μ₀ ≤ ENNReal.ofReal K := by
      rw [eLpNorm_exponent_top (hdx_meas n)]
      exact eLpNormEssSup_le_of_ae_bound (hdx_bdd n)
    have hcoe : eLpNorm (g n) 2 μ₀ = eLpNorm (dx n) 2 μ₀ :=
      eLpNorm_congr_ae (MemLp.coeFn_toLp (hdx_memLp n))
    rw [hcoe]
    have hfin_top : eLpNorm (dx n) ⊤ μ₀ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top he_top
    have hfin_univ : μ₀ Set.univ ≠ ⊤ := measure_ne_top μ₀ Set.univ
    have h1 : (eLpNorm (dx n) 2 μ₀).toReal ≤
        (eLpNorm (dx n) ⊤ μ₀).toReal *
          (μ₀ Set.univ ^ (1 / (2 : ℝ) - 1 / (⊤ : ℝ≥0∞).toReal)).toReal := by
      have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin_top (ENNReal.rpow_ne_top_of_nonneg
        (by simp) hfin_univ)) he
      rwa [ENNReal.toReal_mul] at hle
    simp only [ENNReal.toReal_top, div_zero, sub_zero, ← ENNReal.toReal_rpow] at h1
    have h2 : (eLpNorm (dx n) ⊤ μ₀).toReal ≤ K :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top he_top).trans_eq (ENNReal.toReal_ofReal hK)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hC_univ_nn)
  -- Reflexivity of `Lp H 2 μ₀` gives weak compactness of `closedBall 0 R`.
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp H 2 μ₀)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := H) (μ := μ₀)
      (p := 2) (by norm_num) (by norm_num)
  have hcomp : IsCompact (toWeakSpace ℝ (Lp H 2 μ₀) '' Metric.closedBall (0 : Lp H 2 μ₀) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 R
  have hg_mem_ball : ∀ n : ℕ,
      toWeakSpace ℝ (Lp H 2 μ₀) (g n) ∈
        toWeakSpace ℝ (Lp H 2 μ₀) '' Metric.closedBall (0 : Lp H 2 μ₀) R := fun n ↦
    ⟨g n, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hg_norm n), rfl⟩
  -- Extract a weak cluster point `g₀` of `(g n)` in `closedBall 0 R`.
  have hne_bot : (Filter.map (fun n ↦ toWeakSpace ℝ (Lp H 2 μ₀) (g n)) atTop).NeBot :=
    Filter.map_neBot
  have hle_prin : Filter.map (fun n ↦ toWeakSpace ℝ (Lp H 2 μ₀) (g n)) atTop ≤
      Filter.principal (toWeakSpace ℝ (Lp H 2 μ₀) '' Metric.closedBall (0 : Lp H 2 μ₀) R) :=
    Filter.le_principal_iff.mpr
      (Filter.eventually_map.mpr (Filter.Eventually.of_forall hg_mem_ball))
  obtain ⟨wg₀, _, hclust⟩ := hcomp.exists_clusterPt hle_prin
  let g₀ : Lp H 2 μ₀ := (toWeakSpace ℝ (Lp H 2 μ₀)).symm wg₀
  have hwg₀_eq : toWeakSpace ℝ (Lp H 2 μ₀) g₀ = wg₀ :=
    (toWeakSpace ℝ (Lp H 2 μ₀)).apply_symm_apply wg₀
  rw [← hwg₀_eq] at hclust
  -- By Mazur's lemma (`Convex.toWeakSpace_closure`), for every `m` there is a convex combination
  -- `w m` of `{g k | k ≥ m}` within `1 / (m + 1)` of `g₀` in `Lp H 2 μ₀`.
  have hmem_norm_clos : ∀ m : ℕ,
      g₀ ∈ closure (convexHull ℝ {u : Lp H 2 μ₀ | ∃ k ≥ m, g k = u}) := by
    intro m
    set S_m : Set (Lp H 2 μ₀) := convexHull ℝ {u : Lp H 2 μ₀ | ∃ k ≥ m, g k = u}
    have hweak_mem : toWeakSpace ℝ (Lp H 2 μ₀) g₀ ∈
        closure (toWeakSpace ℝ (Lp H 2 μ₀) '' S_m) := by
      rw [mem_closure_iff_nhds]
      intro U hU
      have hinf := Filter.frequently_map.mp (hclust.frequently (Filter.eventually_mem_set.mpr hU))
      have hev_ge : ∀ᶠ n in atTop, m ≤ n := Filter.eventually_ge_atTop m
      obtain ⟨k, hgkU, hkm⟩ := (hinf.and_eventually hev_ge).exists
      exact ⟨toWeakSpace ℝ (Lp H 2 μ₀) (g k), hgkU,
        ⟨g k, subset_convexHull ℝ _ ⟨k, hkm, rfl⟩, rfl⟩⟩
    rw [← (convex_convexHull ℝ _).toWeakSpace_closure ℝ] at hweak_mem
    obtain ⟨u, hu_clos, hu_eq⟩ := hweak_mem
    rwa [(toWeakSpace ℝ (Lp H 2 μ₀)).injective hu_eq] at hu_clos
  have hex_comb : ∀ m : ℕ, ∃ (s : Finset ℕ) (c : ℕ → ℝ),
      (∀ i ∈ s, m ≤ i ∧ 0 ≤ c i) ∧ (∑ i ∈ s, c i = 1) ∧
      ‖(∑ i ∈ s, c i • g i) - g₀‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨w, hw_hull, hw_dist⟩ :=
      Metric.mem_closure_iff.mp (hmem_norm_clos m) (1 / ((m : ℝ) + 1)) (by positivity)
    rw [dist_comm, dist_eq_norm] at hw_dist
    rw [mem_convexHull_iff_exists_fintype] at hw_hull
    obtain ⟨ι, _, c', z', hc'_nn, hc'_sum, hz'_mem, hw_eq⟩ := hw_hull
    choose idx hidx_ge hidx_eq using hz'_mem
    let s : Finset ℕ := Finset.univ.image idx
    let c : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), c' j
    refine ⟨s, c, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨hidx_ge j, Finset.sum_nonneg fun l _ ↦ hc'_nn l⟩
    · dsimp [s, c]
      rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := idx)
        (t := Finset.univ.image idx) (f := c')
        (fun j _ ↦ Finset.mem_image_of_mem idx (Finset.mem_univ j))]
      exact hc'_sum
    · have hsum_eq : ∑ i ∈ s, c i • g i = w := by
        dsimp [s, c]
        rw [← hw_eq]
        have h1 : ∑ i ∈ Finset.univ.image idx,
            (∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), c' j) • g i =
            ∑ i ∈ Finset.univ.image idx,
              ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), c' j • g (idx j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [(Finset.mem_filter.mp hj).2]
        rw [h1, Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := idx)
          (t := Finset.univ.image idx) (f := fun j ↦ c' j • g (idx j))
          (fun j _ ↦ Finset.mem_image_of_mem idx (Finset.mem_univ j))]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hidx_eq j]
      rwa [hsum_eq]
  choose s_m c_m hc_m_props hc_m_sum hw_m_lt using hex_comb
  let y_m : ℕ → ℝ → H := fun m t ↦ ∑ i ∈ s_m m, c_m m i • dx i t
  let w_m : ℕ → Lp H 2 μ₀ := fun m ↦ ∑ i ∈ s_m m, c_m m i • g i
  have hw_m_tendsto : Tendsto w_m atTop (𝓝 g₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (hw_m_lt m).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  -- `y_m m =ᵐ[μ₀] (w_m m : ℝ → H)` for every `m`.
  have hym_ae_wm : ∀ m : ℕ, y_m m =ᵐ[μ₀] (w_m m : ℝ → H) := by
    intro m
    have hall : ∀ i ∈ s_m m, (g i : ℝ → H) =ᵐ[μ₀] dx i := fun i _ ↦ MemLp.coeFn_toLp (hdx_memLp i)
    have hfin_ae : ∀ᵐ t ∂μ₀, ∀ i ∈ s_m m, (g i : ℝ → H) t = dx i t :=
      (eventually_all_finset (s_m m)).mpr hall
    -- Induction over `Finset` for `Lp` finite sum coercion
    have hcoe_sum : ∀ (t_set : Finset ℕ),
        (↑(∑ i ∈ t_set, c_m m i • g i : Lp H 2 μ₀) : ℝ → H) =ᵐ[μ₀]
          fun t ↦ ∑ i ∈ t_set, c_m m i • (g i : ℝ → H) t := by
      intro t_set
      induction t_set using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero H 2 μ₀] with t ht
        rw [Finset.sum_empty, ht]
        simp
      | @insert a t' ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c_m m a • g a) (∑ i ∈ t', c_m m i • g i),
          Lp.coeFn_smul (c_m m a) (g a), ih] with t hadd hsmul hrest
        simp only [Pi.add_apply, Pi.smul_apply] at hadd hsmul hrest
        rw [hadd, hsmul, hrest, Finset.sum_insert ha]
    filter_upwards [hcoe_sum (s_m m), hfin_ae] with t hsum hpt
    dsimp [y_m, w_m]
    rw [hsum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hpt i hi]
  -- Extract a subsequence `ψ` such that `y_m (ψ k) t → (g₀ : ℝ → H) t` for `μ₀`-a.e. `t`.
  have heLp_tendsto : Tendsto (fun m ↦ eLpNorm (y_m m - (g₀ : ℝ → H)) 2 μ₀) atTop (𝓝 0) := by
    have heq : (fun m ↦ eLpNorm (y_m m - (g₀ : ℝ → H)) 2 μ₀) =
        fun m ↦ ENNReal.ofReal ‖w_m m - g₀‖ := by
      ext m
      have hae_sub : y_m m - (g₀ : ℝ → H) =ᵐ[μ₀] (↑(w_m m - g₀ : Lp H 2 μ₀) : ℝ → H) := by
        filter_upwards [hym_ae_wm m, Lp.coeFn_sub (w_m m) g₀] with t h1 h2
        simp only [Pi.sub_apply] at h1 h2 ⊢
        rw [h1, h2]
      rw [eLpNorm_congr_ae hae_sub, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    rw [heq]
    have hnorm0 : Tendsto (fun m ↦ ‖w_m m - g₀‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hw_m_tendsto)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm0
  have hmeas_tendsto : TendstoInMeasure μ₀ y_m atTop (g₀ : ℝ → H) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp_tendsto
  obtain ⟨ψ, hψ_mono, hae_ym_lim⟩ := hmeas_tendsto.exists_seq_tendsto_ae
  let v : ℝ → H := (g₀ : ℝ → H)
  have hv_memLp : MemLp v 2 μ₀ := Lp.memLp g₀
  have hv_int_μ₀ : Integrable v μ₀ := hv_memLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hv_int : IntervalIntegrable v volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le, IntegrableOn, ← hμ₀_eq_Ioc]
    exact hv_int_μ₀
  -- Show `v t ∈ closure (convexHull ℝ {dx k t | k ≥ m})` and `‖v t‖ ≤ K` for `μ₀`-a.e. `t`.
  have hae_all_bdd : ∀ᵐ t ∂μ₀, ∀ k : ℕ, ‖dx k t‖ ≤ K :=
    ae_all_iff.mpr hdx_bdd
  have hae_v_props : ∀ᵐ t ∂μ₀,
      ‖v t‖ ≤ K ∧ ∀ m : ℕ, v t ∈ closure (convexHull ℝ {y : H | ∃ k ≥ m, dx k t = y}) := by
    filter_upwards [hae_ym_lim, hae_all_bdd] with t ht_lim ht_bdd
    have hym_mem_hull : ∀ m : ℕ, y_m m t ∈ convexHull ℝ {y : H | ∃ k ≥ m, dx k t = y} := by
      intro m
      rw [mem_convexHull_iff_exists_fintype]
      refine ⟨↥(s_m m), inferInstance, fun i ↦ c_m m i.1, fun i ↦ dx i.1 t,
        fun i ↦ (hc_m_props m i.1 i.2).2, (Finset.sum_coe_sort (s_m m) (c_m m)).trans (hc_m_sum m),
        fun i ↦ ⟨i.1, (hc_m_props m i.1 i.2).1, rfl⟩, ?_⟩
      dsimp [y_m]
      exact Finset.sum_coe_sort (s_m m) (fun i ↦ c_m m i • dx i t)
    have hv_clos : ∀ m : ℕ, v t ∈ closure (convexHull ℝ {y : H | ∃ k ≥ m, dx k t = y}) := by
      intro m
      refine isClosed_closure.mem_of_tendsto ht_lim ?_
      filter_upwards [Filter.eventually_ge_atTop m] with k hkm
      exact subset_closure ((convexHull_mono (by
        rintro _ ⟨j, hj, rfl⟩
        exact ⟨j, (hkm.trans (hψ_mono.id_le k)).trans hj, rfl⟩)) (hym_mem_hull (ψ k)))
    refine ⟨?_, hv_clos⟩
    have hym_norm : ∀ m : ℕ, ‖y_m m t‖ ≤ K := fun m ↦ by
      have hmem := hym_mem_hull m
      have hsub : convexHull ℝ {y : H | ∃ k ≥ m, dx k t = y} ⊆ Metric.closedBall 0 K :=
        convexHull_min (by
          rintro _ ⟨k, _, rfl⟩
          exact Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using ht_bdd k))
          (convex_closedBall 0 K)
      simpa [Metric.mem_closedBall, dist_zero_right] using hsub hmem
    exact le_of_tendsto (ht_lim.norm) (Filter.Eventually.of_forall fun k ↦ hym_norm (ψ k))
  -- Identify `x t = x 0 + ∫ s in 0..t, v s` for all `t ∈ Set.Icc 0 T`.
  have hrep : ∀ t ∈ Set.Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, v s := by
    intro t ht
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_add_left]
    -- Continuous linear functional `Φ : Lp H 2 μ₀ →L[ℝ] ℝ` integrating `⟪·, u⟫` on `[0, t]`.
    have hΦ_bound : ∀ f' : Lp H 2 μ₀,
        |∫ s in (0 : ℝ)..t, ⟪(f' : ℝ → H) s, u⟫| ≤ (‖u‖ * C_univ) * ‖f'‖ := by
      intro f'
      have hf'_int : Integrable (f' : ℝ → H) μ₀ :=
        (Lp.memLp f').integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have hsub : Set.uIoc 0 t ⊆ Set.Icc 0 T := by
        rw [Set.uIoc_of_le ht.1]
        exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)
      have hf'_i : IntervalIntegrable (f' : ℝ → H) volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
        exact (IntegrableOn.mono_set hf'_int
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)))
      have hcomm : ∫ s in (0 : ℝ)..t, ⟪(f' : ℝ → H) s, u⟫ =
          ∫ s in (0 : ℝ)..t, innerSL ℝ u ((f' : ℝ → H) s) :=
        intervalIntegral.integral_congr fun s _ ↦ real_inner_comm _ _
      have hinner_eq : ∫ s in (0 : ℝ)..t, ⟪(f' : ℝ → H) s, u⟫ =
          ⟪∫ s in (0 : ℝ)..t, (f' : ℝ → H) s, u⟫ := by
        rw [hcomm, (innerSL ℝ u).intervalIntegral_comp_comm hf'_i, innerSL_apply_apply,
          real_inner_comm]
      rw [hinner_eq]
      have hcs : |⟪∫ s in (0 : ℝ)..t, (f' : ℝ → H) s, u⟫| ≤
          ‖∫ s in (0 : ℝ)..t, (f' : ℝ → H) s‖ * ‖u‖ :=
        abs_real_inner_le_norm _ _
      have hint_norm :
          ‖∫ s in (0 : ℝ)..t, (f' : ℝ → H) s‖ ≤ ∫ s in Set.Icc 0 T, ‖(f' : ℝ → H) s‖ := by
        calc ‖∫ s in (0 : ℝ)..t, (f' : ℝ → H) s‖
            ≤ ∫ s in (0 : ℝ)..t, ‖(f' : ℝ → H) s‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht.1
          _ = ∫ s in Set.Ioc 0 t, ‖(f' : ℝ → H) s‖ :=
              intervalIntegral.integral_of_le ht.1
          _ ≤ ∫ s in Set.Icc 0 T, ‖(f' : ℝ → H) s‖ :=
              MeasureTheory.setIntegral_mono_set hf'_int.norm
                (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Filter.Eventually.of_forall fun _ h ↦
                  Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2) h)
      have hL1_L2 : ∫ s in Set.Icc 0 T, ‖(f' : ℝ → H) s‖ ≤ C_univ * ‖f'‖ := by
        have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
          (Lp.aestronglyMeasurable f')
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f')] at h1
        have hfin_2 : eLpNorm (f' : ℝ → H) 2 μ₀ ≠ ⊤ := Lp.eLpNorm_ne_top f'
        have hfin_u : μ₀ Set.univ ≠ ⊤ := measure_ne_top μ₀ Set.univ
        have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin_2
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin_u)) h1
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
          ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f')] at h2
        have hhalf : (1 : ℝ)⁻¹ - 2⁻¹ = 2⁻¹ := by norm_num
        simp only [ENNReal.toReal_one, one_div, ENNReal.toReal_ofNat] at h2
        rw [hhalf] at h2
        simpa [μ₀, Lp.norm_def, C_univ, mul_comm] using h2
      nlinarith [norm_nonneg u, hC_univ_nn, norm_nonneg f']
    let Φ : Lp H 2 μ₀ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun f' ↦ ∫ s in (0 : ℝ)..t, ⟪(f' : ℝ → H) s, u⟫
          map_add' := fun f₁ f₂ ↦ by
            have h1_in : IntervalIntegrable (fun s ↦ ⟪(f₁ : ℝ → H) s, u⟫) volume 0 t := by
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
              have hint1 : Integrable (fun s ↦ ⟪(f₁ : ℝ → H) s, u⟫) μ₀ := by
                simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
                  (innerSL ℝ u).integrable_comp ((Lp.memLp f₁).integrable (by norm_num))
              exact IntegrableOn.mono_set hint1
                (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
            have h2_in : IntervalIntegrable (fun s ↦ ⟪(f₂ : ℝ → H) s, u⟫) volume 0 t := by
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
              have hint2 : Integrable (fun s ↦ ⟪(f₂ : ℝ → H) s, u⟫) μ₀ := by
                simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
                  (innerSL ℝ u).integrable_comp ((Lp.memLp f₂).integrable (by norm_num))
              exact IntegrableOn.mono_set hint2
                (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
            have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t →
                ⟪(↑(f₁ + f₂ : Lp H 2 μ₀) : ℝ → H) s, u⟫ =
                  ⟪(f₁ : ℝ → H) s, u⟫ + ⟪(f₂ : ℝ → H) s, u⟫ := by
              have hsub_ae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
                  (↑(f₁ + f₂ : Lp H 2 μ₀) : ℝ → H) s = (f₁ : ℝ → H) s + (f₂ : ℝ → H) s :=
                Lp.coeFn_add f₁ f₂
              rw [ae_restrict_iff' measurableSet_Icc] at hsub_ae
              filter_upwards [hsub_ae] with s hs hmem
              rw [Set.uIoc_of_le ht.1] at hmem
              rw [hs (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2) hmem),
                inner_add_left]
            rw [intervalIntegral.integral_congr_ae hae,
              intervalIntegral.integral_add h1_in h2_in]
          map_smul' := fun r f' ↦ by
            have h1 : IntervalIntegrable (f' : ℝ → H) volume 0 t := by
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
              exact IntegrableOn.mono_set ((Lp.memLp f').integrable (by norm_num))
                (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
            have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t →
                ⟪(↑(r • f' : Lp H 2 μ₀) : ℝ → H) s, u⟫ = r * ⟪(f' : ℝ → H) s, u⟫ := by
              have hsub_ae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
                  (↑(r • f' : Lp H 2 μ₀) : ℝ → H) s = r • (f' : ℝ → H) s :=
                Lp.coeFn_smul r f'
              rw [ae_restrict_iff' measurableSet_Icc] at hsub_ae
              filter_upwards [hsub_ae] with s hs hmem
              rw [Set.uIoc_of_le ht.1] at hmem
              rw [hs (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2) hmem),
                real_inner_smul_left]
            rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
              smul_eq_mul, RingHom.id_apply] }
        (‖u‖ * C_univ) hΦ_bound
    have hΦ_g : ∀ k : ℕ, Φ (g k) = ⟪xSeq k t - xSeq k 0, u⟫ := by
      intro k
      have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t →
          ⟪(g k : ℝ → H) s, u⟫ = ⟪dx k s, u⟫ := by
        have hsub_ae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
            (↑(MemLp.toLp (dx k) (hdx_memLp k)) : ℝ → H) s = dx k s :=
          MemLp.coeFn_toLp (hdx_memLp k)
        rw [ae_restrict_iff' measurableSet_Icc] at hsub_ae
        filter_upwards [hsub_ae] with s hs hmem
        rw [Set.uIoc_of_le ht.1] at hmem
        dsimp [g]
        rw [hs (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2) hmem)]
      have hdx_sub : IntervalIntegrable (dx k) volume 0 t := by
        refine (hdx_int k).mono_set ?_
        rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le ht.1]
        exact Set.Icc_subset_Icc_right ht.2
      have hcomm : ∫ s in (0 : ℝ)..t, ⟪dx k s, u⟫ = ∫ s in (0 : ℝ)..t, innerSL ℝ u (dx k s) :=
        intervalIntegral.integral_congr fun s _ ↦ real_inner_comm _ _
      change ∫ s in (0 : ℝ)..t, ⟪(g k : ℝ → H) s, u⟫ = _
      rw [intervalIntegral.integral_congr_ae hae, hcomm,
        (innerSL ℝ u).intervalIntegral_comp_comm hdx_sub, innerSL_apply_apply,
        real_inner_comm, hdx_rep k t ht, add_sub_cancel_left]
    have hΦ_g_lim : Tendsto (fun k ↦ Φ (g k)) atTop (𝓝 ⟪x t - x 0, u⟫) := by
      simp_rw [hΦ_g]
      exact ((hx_lim t ht).sub (hx_lim 0 (Set.left_mem_Icc.mpr hT.le))).inner tendsto_const_nhds
    have hΦ_wm_lim : Tendsto (fun m ↦ Φ (w_m m)) atTop (𝓝 ⟪x t - x 0, u⟫) := by
      rw [Metric.tendsto_atTop] at hΦ_g_lim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hΦ_g_lim ε hε
      refine ⟨N, fun m hm ↦ ?_⟩
      have hwm_map : Φ (w_m m) = ∑ i ∈ s_m m, c_m m i * Φ (g i) := by
        dsimp [w_m]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      rw [hwm_map, ← one_mul ⟪x t - x 0, u⟫, ← hc_m_sum m, Finset.sum_mul,
        Real.dist_eq, ← Finset.sum_sub_distrib]
      calc |∑ i ∈ s_m m, (c_m m i * Φ (g i) - c_m m i * ⟪x t - x 0, u⟫)|
          ≤ ∑ i ∈ s_m m, |c_m m i * Φ (g i) - c_m m i * ⟪x t - x 0, u⟫| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ i ∈ s_m m, c_m m i * ε := by
            have hne_s : (s_m m).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              have := hc_m_sum m
              simp [hempty] at this
            refine Finset.sum_lt_sum (fun i hi ↦ ?_) ?_
            · rw [← mul_sub, abs_mul, abs_of_nonneg (hc_m_props m i hi).2]
              have hle := (hN i (hm.trans (hc_m_props m i hi).1)).le
              rw [Real.dist_eq] at hle
              exact mul_le_mul_of_nonneg_left hle (hc_m_props m i hi).2
            · obtain ⟨i₀, hi₀⟩ := hne_s
              -- At least one `c_m m i₀ > 0` since `∑ c_m m i = 1 > 0`
              have hex_pos : ∃ i₀ ∈ s_m m, 0 < c_m m i₀ := by
                by_contra hno
                push Not at hno
                have hle0 : ∑ i ∈ s_m m, c_m m i ≤ 0 := Finset.sum_nonpos hno
                linarith [hc_m_sum m]
              obtain ⟨j₀, hj₀, hcj₀⟩ := hex_pos
              refine ⟨j₀, hj₀, ?_⟩
              rw [← mul_sub, abs_mul, abs_of_nonneg hcj₀.le]
              have hlt := hN j₀ (hm.trans (hc_m_props m j₀ hj₀).1)
              rw [Real.dist_eq] at hlt
              exact mul_lt_mul_of_pos_left hlt hcj₀
        _ = (∑ i ∈ s_m m, c_m m i) * ε := (Finset.sum_mul _ _ _).symm
        _ = ε := by rw [hc_m_sum m, one_mul]
    have hΦ_g₀ : Φ g₀ = ⟪∫ s in (0 : ℝ)..t, v s, u⟫ := by
      have hv_sub : IntervalIntegrable v volume 0 t := by
        refine hv_int.mono_set ?_
        rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le ht.1]
        exact Set.Icc_subset_Icc_right ht.2
      have hcomm : ∫ s in (0 : ℝ)..t, ⟪v s, u⟫ = ∫ s in (0 : ℝ)..t, innerSL ℝ u (v s) :=
        intervalIntegral.integral_congr fun s _ ↦ real_inner_comm _ _
      change ∫ s in (0 : ℝ)..t, ⟪v s, u⟫ = _
      rw [hcomm, (innerSL ℝ u).intervalIntegral_comp_comm hv_sub, innerSL_apply_apply,
        real_inner_comm]
    have heq_inner : ⟪∫ s in (0 : ℝ)..t, v s, u⟫ = ⟪x t - x 0, u⟫ :=
      tendsto_nhds_unique (Φ.continuous.tendsto g₀ |>.comp hw_m_tendsto) hΦ_wm_lim ▸ hΦ_g₀.symm
    linarith [inner_sub_left (𝕜 := ℝ) (x t) (x 0) u]
  refine ⟨v, hv_int, hrep, ?_, ?_⟩
  · filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv_int hrep, hae_v_props]
      with t hdt hv
    exact ⟨hdt, hv.1⟩
  · filter_upwards [hae_v_props] with t hv
    exact hv.2

end WeakCompactMazur

end Papers.arxiv_2501_04781
