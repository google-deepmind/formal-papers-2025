module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Yang, Yi Zhou, Zhaosong Lu, "Nested
   Stochastic Algorithm for Generalized Sinkhorn distance-Regularized Distributionally Robust
   Optimization", arXiv:2503.22923v2, https://arxiv.org/abs/2503.22923v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22923.DualityInner

import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Process.PartitionFiltration
import TauCeti.MeasureTheory.OptimalTransport.Disintegration

/-!
# Outer Strong Duality and Minimax Equivalence for Generalized Sinkhorn DRO

Outer strong duality (`dualOuterObj_le_sinkhornPrimalValue`,
`sinkhornPrimalValue_eq_dualOuterObj`) and outer-infimum minimax equivalence
(`iInf_sinkhornPrimalValue_eq_iInf_dualOuterObj`,
`iInf_sinkhornPrimalValue_eq_coe_iInf_dualOuterObj`) for generalized Sinkhorn-regularized DRO
(`arXiv:2503.22923v2`, Theorem `\ref{thm: dual formulation}`, Eq. `\eqref{dual2}`) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22923.dualOuterObj_le_sinkhornPrimalValue`: outer strong duality inequality
  via countable-filtration approximation and measurable kernel selection.
* `Papers.arxiv_2503_22923.sinkhornPrimalValue_eq_dualOuterObj`: pointwise strong duality
  `sinkhornPrimalValue = dualOuterObj` (`Theorem \ref{thm: dual formulation}`).
* `Papers.arxiv_2503_22923.iInf_sinkhornPrimalValue_eq_iInf_dualOuterObj`: minimax equivalence
  in `EReal` over `x : E`.
* `Papers.arxiv_2503_22923.iInf_sinkhornPrimalValue_eq_coe_iInf_dualOuterObj`: minimax
  equivalence with the coerced real infimum when `E` is nonempty and `dualOuterObj` is bounded
  below.

## Source correspondence

From `main.tex` (`arXiv:2503.22923v2`):

* Theorem `\ref{thm: dual formulation}`, Eq. `\eqref{dual2}` (strong duality and outer infimum):
  `dualOuterObj_le_sinkhornPrimalValue`, `sinkhornPrimalValue_eq_dualOuterObj`,
  `iInf_sinkhornPrimalValue_eq_iInf_dualOuterObj`,
  `iInf_sinkhornPrimalValue_eq_coe_iInf_dualOuterObj`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_22923

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal Topology

section Helpers

private lemma measurable_comp_nonneg {Ω : Type*} [MeasurableSpace Ω] {r : Ω → ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) (hr_m : Measurable r) (hr_nn : ∀ ξ, 0 ≤ r ξ) :
    Measurable (fun ξ ↦ g (r ξ)) :=
  (continuousOn_iff_continuous_domRestrict.mp hg).measurable.comp (hr_m.subtype_mk (h := hr_nn))

private lemma measurable_choice_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [AddCommMonoid β] [MeasurableAdd₂ β] {k : α → ℕ} {N : ℕ} (hk_m : Measurable k)
    (hk_le : ∀ a, k a ≤ N) {F : ℕ → α → β} (hF : ∀ j, Measurable (F j)) :
    Measurable (fun a ↦ F (k a) a) := by
  rw [show (fun a ↦ F (k a) a) =
      fun a ↦ ∑ j ∈ Finset.range (N + 1), if k a = j then F j a else 0 from
    funext fun a ↦ by
      rw [Finset.sum_eq_single (k a) (fun b _ hb ↦ by simp [hb.symm])
        (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk_le a))) hm)]
      simp]
  exact Finset.measurable_sum _ fun j _ ↦
    Measurable.ite (hk_m (MeasurableSet.singleton j)) (hF j) measurable_const

private lemma measurable_runningArgmax {α : Type*} [MeasurableSpace α] (G : ℕ → α → ℝ)
    (hG : ∀ j, Measurable (G j)) : ∃ k : ℕ → α → ℕ, ∀ n, Measurable (k n) ∧
      (∀ a, k n a ≤ n) ∧ (∀ a j, j ≤ n → G j a ≤ G (k n a) a) := by
  let k : ℕ → α → ℕ := Nat.rec (fun _ ↦ 0) fun n prev a ↦
    if G (prev a) a < G (n + 1) a then n + 1 else prev a
  refine ⟨k, fun n ↦ ?_⟩
  induction n with
  | zero =>
    exact ⟨measurable_const, fun _ ↦ le_rfl, fun a j hj ↦ by
      rcases Nat.le_zero.mp hj with rfl
      exact le_rfl⟩
  | succ n ih =>
    obtain ⟨hm, hle, hmax⟩ := ih
    refine ⟨Measurable.ite (measurableSet_lt (measurable_choice_fin hm hle hG) (hG (n + 1)))
      measurable_const hm, fun a ↦ ?_, fun a j hj ↦ ?_⟩
    · dsimp [k]
      split_ifs <;> [exact le_rfl; exact (hle a).trans (Nat.le_succ _)]
    · dsimp [k]
      rcases eq_or_lt_of_le hj with rfl | hlt
      · split_ifs with hlt2 <;> [exact le_rfl; exact le_of_not_gt hlt2]
      · split_ifs with hlt2
        · exact (hmax a j (Nat.lt_succ_iff.mp hlt)).trans hlt2.le
        · exact hmax a j (Nat.lt_succ_iff.mp hlt)

private lemma tendsto_innerObj_of_bdd {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {lam beta : ℝ} {f : ℝ → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → Ω → ℝ} {u_lim h : Ω → ℝ} (hh : Integrable h ν) (hf_cont : ContinuousOn f (Set.Ici 0))
    {C : ℝ} (hlb : 0 < lam * beta)
    (hu : ∀ᶠ i in l, Measurable (u i) ∧ ∀ ξ, 0 ≤ u i ξ ∧ u i ξ ≤ C)
    (hu_nn : ∀ ξ, 0 ≤ u_lim ξ)
    (hu_lim : ∀ᵐ ξ ∂ν, Tendsto (fun i ↦ u i ξ) l (𝓝 (u_lim ξ))) :
    Tendsto (fun i ↦ ∫ ξ, (h ξ * u i ξ - lam * beta * f (u i ξ)) ∂ν) l
      (𝓝 (∫ ξ, (h ξ * u_lim ξ - lam * beta * f (u_lim ξ)) ∂ν)) := by
  set C' := max 0 C
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont.mono (Icc_subset_Ici_self : Set.Icc (0 : ℝ) C' ⊆ Set.Ici 0))
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ |h ξ| * C' + lam * beta * B)
    (hu.mono fun i hi ↦ (hh.aestronglyMeasurable.mul hi.1.aestronglyMeasurable).sub
      (aestronglyMeasurable_const.mul (measurable_comp_nonneg hf_cont hi.1
        (fun ξ ↦ (hi.2 ξ).1)).aestronglyMeasurable))
    (hu.mono fun i hi ↦ ae_of_all _ fun ξ ↦ by
      have hm : u i ξ ∈ Set.Icc (0 : ℝ) C' := ⟨(hi.2 ξ).1, (hi.2 ξ).2.trans (le_max_right _ _)⟩
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hlb, abs_of_nonneg hm.1]
      exact add_le_add (mul_le_mul_of_nonneg_left hm.2 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (by simpa using hB _ hm) hlb.le))
    ((hh.abs.mul_const C').add (integrable_const _))
    (hu_lim.mono fun ξ hξ ↦ (tendsto_const_nhds.mul hξ).sub (tendsto_const_nhds.mul
      ((hf_cont _ (hu_nn ξ)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hξ
          (hu.mono fun i hi ↦ (hi.2 ξ).1)))))

private lemma compProd_const_withDensity_eq {Ω : Type*} [MeasurableSpace Ω] (P ν : Measure Ω)
    [SFinite P] [SFinite ν] {r : Ω → Ω → ℝ} (hm : Measurable (Function.uncurry r))
    (hmk : IsSFiniteKernel ((Kernel.const Ω ν).withDensity fun ζ ξ ↦ ENNReal.ofReal (r ζ ξ))) :
    let κ := (Kernel.const Ω ν).withDensity (fun ζ ξ ↦ ENNReal.ofReal (r ζ ξ))
    P ⊗ₘ κ = (P.prod ν).withDensity (fun p : Ω × Ω ↦ ENNReal.ofReal (r p.1 p.2)) := by
  intro κ
  have hρ : Measurable (Function.uncurry fun ζ ξ ↦ ENNReal.ofReal (r ζ ξ)) :=
    ENNReal.measurable_ofReal.comp hm
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.compProd_apply hS, withDensity_apply _ hS, ← lintegral_indicator hS]
  refine (lintegral_congr fun ζ ↦ ?_).trans
    (lintegral_prod _ (hρ.indicator hS).aemeasurable).symm
  rw [Kernel.withDensity_apply _ hρ ζ, Kernel.const_apply,
    withDensity_apply _ (measurable_prodMk_left hS),
    ← lintegral_indicator (measurable_prodMk_left hS)]
  rfl

private lemma rational_density_approx {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {lam beta : ℝ} {f : ℝ → ℝ} (hlam : 0 < lam)
    (hbeta : 0 < beta) (hf : ConvexOn ℝ (Set.Ici 0) f) (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    ∃ (r_seq : ℕ → Ω → ℝ) (C_seq : ℕ → ℝ), r_seq 0 = (fun _ ↦ 1) ∧ C_seq 0 = 1 ∧
      (∀ k, Measurable (r_seq k) ∧ (∀ ξ, 0 ≤ r_seq k ξ) ∧ 0 ≤ C_seq k ∧
        (∀ ξ, r_seq k ξ ≤ C_seq k) ∧ ∫ ξ, r_seq k ξ ∂ν = 1) ∧
      (∀ (h : Ω → ℝ) (_ : Integrable h ν) (r : Ω → ℝ) (_ : Measurable r)
        (_ : ∀ ξ, 0 ≤ r ξ) {C : ℝ} (_ : ∀ ξ, r ξ ≤ C) (_ : ∫ ξ, r ξ ∂ν = 1)
        {ε : ℝ} (_ : 0 < ε), ∃ k, (∫ ξ, (h ξ * r ξ - lam * beta * f (r ξ)) ∂ν) - ε <
          ∫ ξ, (h ξ * r_seq k ξ - lam * beta * f (r_seq k ξ)) ∂ν) := by
  classical
  let P_part (n : ℕ) : Finset (Set Ω) := (MeasurableSpace.finite_countablePartition Ω n).toFinset
  let idx (n : ℕ) (ξ : Ω) : ↥(P_part n) := ⟨MeasurableSpace.countablePartitionSet n ξ,
    (Set.Finite.mem_toFinset _).mpr (MeasurableSpace.countablePartitionSet_mem n ξ)⟩
  let Z (n : ℕ) (w : ↥(P_part n) → ℚ) :=
    ∑ A ∈ (P_part n).attach, max 0 (w A : ℝ) * ν.real A.1
  let step (n : ℕ) (w : ↥(P_part n) → ℚ) (ξ : Ω) : ℝ :=
    if 0 < Z n w then
      ∑ A ∈ (P_part n).attach, A.1.indicator (fun _ ↦ max 0 (w A : ℝ) / Z n w) ξ
    else 1
  let C_val (n : ℕ) (w : ↥(P_part n) → ℚ) : ℝ :=
    if 0 < Z n w then ∑ A ∈ (P_part n).attach, max 0 (w A : ℝ) / Z n w else 1
  have hcell_m : ∀ n (A : ↥(P_part n)), MeasurableSet A.1 := fun n A ↦
    MeasurableSpace.measurableSet_countablePartition n ((Set.Finite.mem_toFinset _).mp A.2)
  have eval_ind : ∀ {n} (φ : ↥(P_part n) → ℝ) (ξ : Ω),
      (∑ A ∈ (P_part n).attach, A.1.indicator (fun _ ↦ φ A) ξ) = φ (idx n ξ) := by
    intro n φ ξ
    rw [Finset.sum_eq_single (idx n ξ) (fun B _ hBA ↦ Set.indicator_of_notMem (fun hB ↦
      (MeasurableSpace.disjoint_countablePartition ((Set.Finite.mem_toFinset _).mp B.2)
        (MeasurableSpace.countablePartitionSet_mem n ξ) (fun e ↦ hBA (Subtype.ext e))).le_bot
        ⟨hB, MeasurableSpace.mem_countablePartitionSet n ξ⟩) _)
      (fun hA ↦ absurd (Finset.mem_attach _ (idx n ξ)) hA)]
    exact Set.indicator_of_mem (MeasurableSpace.mem_countablePartitionSet n ξ) _
  have hsum_int : ∀ {n} (ψ : ↥(P_part n) → ℝ),
      ∫ ξ, (∑ A ∈ (P_part n).attach, A.1.indicator (fun _ ↦ ψ A) ξ) ∂ν =
        ∑ A ∈ (P_part n).attach, ψ A * ν.real A.1 := fun {n} ψ ↦ by
    rw [integral_finsetSum _ fun A _ ↦ (integrable_indicator_iff (hcell_m n A)).mpr
      (integrableOn_const (measure_ne_top ν _))]
    simp_rw [integral_indicator (hcell_m n _), setIntegral_const, smul_eq_mul, mul_comm]
  have hstep_props : ∀ n w, Measurable (step n w) ∧ (∀ ξ, 0 ≤ step n w ξ) ∧
      0 ≤ C_val n w ∧ (∀ ξ, step n w ξ ≤ C_val n w) ∧ ∫ ξ, step n w ξ ∂ν = 1 := fun n w ↦ by
    dsimp [step, C_val]
    split_ifs with hZ
    · refine ⟨Finset.measurable_sum _ fun A _ ↦ measurable_const.indicator (hcell_m n A),
        fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg
          (fun _ _ ↦ div_nonneg (le_max_left _ _) hZ.le) _,
        Finset.sum_nonneg fun _ _ ↦ div_nonneg (le_max_left _ _) hZ.le,
        fun _ ↦ Finset.sum_le_sum fun _ _ ↦ Set.indicator_le' (fun _ _ ↦ le_rfl)
          (fun _ _ ↦ div_nonneg (le_max_left _ _) hZ.le) _, ?_⟩
      rw [hsum_int]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      exact div_self hZ.ne'
    · exact ⟨measurable_const, fun _ ↦ zero_le_one, zero_le_one, fun _ ↦ le_rfl,
        by simp [probReal_univ]⟩
  have : Nonempty (Σ n : ℕ, (↥(P_part n) → ℚ)) := ⟨⟨0, fun _ ↦ 1⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ n : ℕ, (↥(P_part n) → ℚ))
  refine ⟨fun k ↦ match k with | 0 => fun _ ↦ 1 | k + 1 => step (e k).1 (e k).2,
    fun k ↦ match k with | 0 => 1 | k + 1 => C_val (e k).1 (e k).2, rfl, rfl, fun k ↦ ?_, ?_⟩
  · cases k with
    | zero => exact ⟨measurable_const, fun _ ↦ zero_le_one, zero_le_one, fun _ ↦ le_rfl,
        by simp [probReal_univ]⟩
    | succ k => exact hstep_props (e k).1 (e k).2
  intro h hh r hr_m hr_nn C hrC hr_int ε hε
  have hlb := mul_pos hlam hbeta
  have hhc := continuousOn_Ici_of_convexOn hf hf0
  set C' := max 0 C
  have hrC' : ∀ ξ, r ξ ≤ C' := fun ξ ↦ (hrC ξ).trans (le_max_right _ _)
  have hr_L1 := Integrable.of_mem_Icc (μ := ν) 0 C' hr_m.aemeasurable
    (ae_of_all _ fun ξ ↦ ⟨hr_nn ξ, hrC' ξ⟩)
  let ℱ := ProbabilityTheory.countableFiltration Ω
  let g (n : ℕ) (ξ : Ω) := max 0 (min C' ((ν[r | ℱ n]) ξ))
  have hm_top : ⨆ n, ℱ n = ‹MeasurableSpace Ω› := ProbabilityTheory.iSup_countableFiltration Ω
  have hg_ae : ∀ n, g n =ᵐ[ν] ν[r | ℱ n] := fun n ↦ by
    filter_upwards [condExp_nonneg (ae_of_all _ hr_nn),
      (condExp_mono hr_L1 (integrable_const C') (ae_of_all _ hrC')).trans
        (EventuallyEq.of_eq (condExp_const (μ := ν) (ℱ.le n) C')).le] with ξ h0 hC
    dsimp only [g, Pi.zero_apply] at h0 ⊢
    rw [min_eq_right hC, max_eq_right h0]
  have hg_m : ∀ n, Measurable[ℱ n] (g n) := fun _ ↦
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hg_bd : ∀ n ξ, 0 ≤ g n ξ ∧ g n ξ ≤ C' := fun _ _ ↦
    ⟨le_max_left _ _, max_le (le_max_left _ _) (min_le_left _ _)⟩
  have hcond_eq : ν[r | ⨆ n, ℱ n] =ᵐ[ν] r := EventuallyEq.of_eq (condExp_of_stronglyMeasurable
    hm_top.le (by rw [hm_top]; exact hr_m.stronglyMeasurable) hr_L1)
  have hobj_lim := tendsto_innerObj_of_bdd hh hhc (C := C') hlb (l := atTop)
    (Eventually.of_forall fun n ↦ ⟨(hg_m n).mono (ℱ.le n) le_rfl, hg_bd n⟩) hr_nn
    (by
      filter_upwards [tendsto_ae_condExp r, hcond_eq] with ξ hξ heq
      have hcont : Continuous fun t : ℝ ↦ max 0 (min C' t) := by fun_prop
      refine (hcont.continuousAt.tendsto.comp hξ).trans_eq ?_
      rw [heq, min_eq_right (hrC' ξ), max_eq_right (hr_nn ξ)])
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hobj_lim (ε / 2) (half_pos hε)
  have hn_close : (∫ ξ, (h ξ * r ξ - lam * beta * f (r ξ)) ∂ν) - ε / 2 <
      ∫ ξ, (h ξ * g n ξ - lam * beta * f (g n ξ)) ∂ν := by
    have h1 := hn n le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  let c_cell (A : ↥(P_part n)) := if hA : A.1.Nonempty then g n hA.some else 0
  have hc_bd : ∀ A, 0 ≤ c_cell A ∧ c_cell A ≤ C' := fun A ↦ by
    dsimp [c_cell]
    split_ifs with hA
    · exact hg_bd n hA.some
    · exact ⟨le_rfl, le_max_left _ _⟩
  have hgn_sum : ∀ ξ, g n ξ = ∑ A ∈ (P_part n).attach, A.1.indicator (fun _ ↦ c_cell A) ξ :=
    fun ξ ↦ by
      rw [eval_ind]
      dsimp [c_cell]
      split_ifs with hA
      · obtain ⟨S, hS_sub, hS_eq⟩ :=
          (MeasurableSpace.measurableSet_generateFrom_countablePartition_iff n _).mp
            ((hg_m n) (MeasurableSet.singleton (g n hA.some)))
        obtain ⟨B, hBS, haB⟩ := Set.mem_sUnion.mp
          (hS_eq ▸ Set.mem_preimage.mpr (Set.mem_singleton (g n hA.some)))
        have hAB : (idx n ξ).1 = B := by_contra fun hne ↦
          (MeasurableSpace.disjoint_countablePartition
            ((Set.Finite.mem_toFinset _).mp (idx n ξ).2) (hS_sub hBS) hne).le_bot
            ⟨hA.some_mem, haB⟩
        exact Set.mem_singleton_iff.mp (Set.mem_preimage.mp (hS_eq.symm ▸
          Set.mem_sUnion.mpr ⟨B, hBS, hAB ▸ MeasurableSpace.mem_countablePartitionSet n ξ⟩))
      · exact absurd ⟨ξ, MeasurableSpace.mem_countablePartitionSet n ξ⟩ hA
  have h_one_sum : ∑ A ∈ (P_part n).attach, ν.real A.1 = 1 := by
    have h1 : ∫ ξ, (∑ A ∈ (P_part n).attach, A.1.indicator (fun _ ↦ (1 : ℝ)) ξ) ∂ν = 1 := by
      simp_rw [eval_ind]
      simp [probReal_univ]
    rw [hsum_int] at h1
    simpa using h1
  have hc_int_eq : ∑ A ∈ (P_part n).attach, c_cell A * ν.real A.1 = 1 := by
    have h1 : ∫ ξ, g n ξ ∂ν = 1 := by
      rw [integral_congr_ae (hg_ae n), integral_condExp (ℱ.le n), hr_int]
    conv_lhs at h1 => arg 2; ext ξ; rw [hgn_sum ξ]
    rwa [hsum_int] at h1
  let w_seq (m : ℕ) (A : ↥(P_part n)) := (exists_rat_btwn
    (lt_add_of_pos_right (c_cell A) (by positivity : (0 : ℝ) < 1 / (m + 2)))).choose
  have hw_spec : ∀ m A,
      c_cell A < (w_seq m A : ℝ) ∧ (w_seq m A : ℝ) < c_cell A + 1 / (m + 2) :=
    fun m A ↦ (exists_rat_btwn (lt_add_of_pos_right (c_cell A)
      (by positivity : (0 : ℝ) < 1 / (m + 2)))).choose_spec
  have hZ_close : ∀ m, 1 ≤ Z n (w_seq m) ∧ Z n (w_seq m) ≤ 1 + 1 / (m + 2 : ℝ) := fun m ↦ by
    have hnn : ∀ A, max 0 (w_seq m A : ℝ) = (w_seq m A : ℝ) := fun A ↦
      max_eq_right ((hc_bd A).1.trans (hw_spec m A).1.le)
    refine ⟨hc_int_eq.symm.trans_le (Finset.sum_le_sum fun A _ ↦ (hnn A).symm ▸
      mul_le_mul_of_nonneg_right (hw_spec m A).1.le measureReal_nonneg), (Finset.sum_le_sum
        fun A _ ↦ (hnn A).symm ▸ mul_le_mul_of_nonneg_right (hw_spec m A).2.le
          measureReal_nonneg).trans_eq ?_⟩
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hc_int_eq, h_one_sum, mul_one]
  have hstep_eval : ∀ m ξ, step n (w_seq m) ξ = (w_seq m (idx n ξ) : ℝ) / Z n (w_seq m) :=
    fun m ξ ↦ by
      dsimp [step]
      rw [ite_eq_left_iff.mpr fun hnot ↦
        absurd (lt_of_lt_of_le zero_lt_one (hZ_close m).1) hnot,
        eval_ind, max_eq_right ((hc_bd _).1.trans (hw_spec m _).1.le)]
  have hsqueeze : ∀ {a : ℕ → ℝ} {L : ℝ}, (∀ m, L ≤ a m ∧ a m ≤ L + 1 / (m + 2 : ℝ)) →
      Tendsto a atTop (𝓝 L) := fun {a L} ha ↦ by
    have hlim : Tendsto (fun m : ℕ ↦ L + 1 / (m + 2 : ℝ)) atTop (𝓝 (L + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hlim) (fun m ↦ (ha m).1) fun m ↦ (ha m).2
  have hstep_int_lim := tendsto_innerObj_of_bdd hh hhc (C := C' + 1) hlb (l := atTop)
    (Eventually.of_forall fun m ↦ ⟨(hstep_props n (w_seq m)).1, fun ξ ↦
      ⟨(hstep_props n (w_seq m)).2.1 ξ, by
        rw [hstep_eval m ξ]
        have h2 : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) (by positivity)
        have h1 : (w_seq m (idx n ξ) : ℝ) ≤ C' + 1 := by
          linarith [(hw_spec m (idx n ξ)).2, (hc_bd (idx n ξ)).2, h2]
        exact (div_le_self ((hc_bd (idx n ξ)).1.trans (hw_spec m (idx n ξ)).1.le)
          (hZ_close m).1).trans h1⟩⟩)
    (fun ξ ↦ (hg_bd n ξ).1) (ae_of_all _ fun ξ ↦ by
      simp_rw [hstep_eval]
      conv_rhs => rw [hgn_sum ξ, eval_ind]
      simpa only [div_one, Pi.div_def] using (hsqueeze fun m ↦ ⟨(hw_spec m _).1.le,
        (hw_spec m _).2.le⟩).div (hsqueeze hZ_close) one_ne_zero)
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hstep_int_lim (ε / 2) (half_pos hε)
  obtain ⟨k, hk⟩ := he ⟨n, w_seq m⟩
  refine ⟨k + 1, ?_⟩
  have h1 := hm m le_rfl
  rw [Real.dist_eq, abs_lt] at h1
  dsimp only
  rw [hk]
  linarith

end Helpers

section OuterStrongDuality

variable {E Ω : Type*} [MeasurableSpace Ω] {P ν : Measure Ω} {lam beta : ℝ}
  {ell : E → Ω → ℝ} {c : Ω → Ω → ℝ} {f fStar : ℝ → ℝ}

/-- Outer strong duality inequality (`dualOuterObj ≤ sinkhornPrimalValue`). -/
theorem dualOuterObj_le_sinkhornPrimalValue [StandardBorelSpace Ω]
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hlam : 0 < lam) (hbeta : 0 < beta)
    {x : E} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hell_m : Measurable (ell x)) (hc_m : Measurable (Function.uncurry c))
    (hell : Integrable (fun ξ ↦ ell x ξ) ν)
    (hc_prod : Integrable (Function.uncurry c) (P.prod ν))
    (hfStar : ∀ ζ η, Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν)
    (hdualInt : Integrable (fun ζ ↦ dualPsi ν lam beta ell c fStar ζ x) P) :
    (dualOuterObj P ν lam beta ell c fStar x : EReal) ≤
      sinkhornPrimalValue P ν lam beta ell c f x := by
  have hhc := continuousOn_Ici_of_convexOn hf hf0
  obtain ⟨r_seq, C_seq, hr0, _, hr_props, hr_approx⟩ :=
    rational_density_approx ν hlam hbeta hf hf0
  let Φ (ζ : Ω) (k : ℕ) :=
    ∫ ξ, ((ell x ξ - lam * c ζ ξ) * r_seq k ξ - lam * beta * f (r_seq k ξ)) ∂ν
  have hΦ_m : ∀ k, Measurable (fun ζ ↦ Φ ζ k) := fun k ↦
    ((((hell_m.comp measurable_snd).sub (measurable_const.mul hc_m)).mul
      ((hr_props k).1.comp measurable_snd)).sub (measurable_const.mul
        ((measurable_comp_nonneg hhc (hr_props k).1 (hr_props k).2.1).comp
          measurable_snd))).stronglyMeasurable.integral_prod_right.measurable
  have hΦ_int0 : Integrable (fun ζ ↦ Φ ζ 0) P :=
    ((integrable_const (∫ ξ, ell x ξ ∂ν)).sub ((by simpa only [Function.uncurry_apply_pair]
      using hc_prod.integral_prod_left : Integrable (fun ζ ↦ ∫ ξ, c ζ ξ ∂ν) P).const_mul
        lam)).congr (hc_prod.prod_right_ae.mono fun ζ (hζc : Integrable (fun ξ ↦ c ζ ξ) ν) ↦ by
      simp only [Φ, hr0, mul_one, hf1, mul_zero, sub_zero, Pi.sub_apply]
      rw [integral_sub hell (hζc.const_mul lam), integral_const_mul])
  obtain ⟨k_sel, hk_props⟩ := measurable_runningArgmax (fun j ζ ↦ Φ ζ j) hΦ_m
  let M (n : ℕ) (ζ : Ω) := Φ ζ (k_sel n ζ)
  have hM_m : ∀ n, Measurable (M n) := fun n ↦
    measurable_choice_fin (hk_props n).1 (hk_props n).2.1 fun j ↦ hΦ_m j
  have hΦ_le : ∀ k, ∀ᵐ ζ ∂P, Φ ζ k ≤ dualPsi ν lam beta ell c fStar ζ x := fun k ↦
    hc_prod.prod_right_ae.mono fun ζ hζc ↦
      (withDensity_le_innerPrimalSup hlam hbeta hf hf1 hf0 hconj hell hζc (hfStar ζ 0)
        (hr_props k).1 (hr_props k).2.1 (hr_props k).2.2.2.1 (hr_props k).2.2.2.2).2.trans
        (innerPrimalSup_le_dualPsi hlam hbeta hf hf1 hf0 hconj hell hζc (hfStar ζ))
  have hM_le : ∀ n, ∀ᵐ ζ ∂P, M n ζ ≤ dualPsi ν lam beta ell c fStar ζ x := fun n ↦
    (ae_all_iff.mpr hΦ_le).mono fun ζ hζ ↦ hζ (k_sel n ζ)
  have hM_lim : ∀ᵐ ζ ∂P, Tendsto (fun n ↦ M n ζ) atTop
      (𝓝 (dualPsi ν lam beta ell c fStar ζ x)) := by
    filter_upwards [hc_prod.prod_right_ae, ae_all_iff.mpr hΦ_le] with ζ hζc hζ_le
    refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ Eventually.of_forall fun n ↦
      (hζ_le (k_sel n ζ)).trans_lt hb⟩
    have hsup := dualPsi_le_bounded_sup hlam hbeta hf hf1 hf0 hconj hell hζc (hfStar ζ)
    have hne : { v : ℝ | ∃ r : Ω → ℝ, Measurable r ∧ (∀ ξ, 0 ≤ r ξ) ∧ (∃ C, ∀ ξ, r ξ ≤ C) ∧
        (∫ ξ, r ξ ∂ν = 1) ∧
        v = ∫ ξ, ((ell x ξ - lam * c ζ ξ) * r ξ - lam * beta * f (r ξ)) ∂ν }.Nonempty :=
      ⟨∫ ξ, (ell x ξ - lam * c ζ ξ) ∂ν, fun _ ↦ 1, measurable_const, fun _ ↦ zero_le_one,
        ⟨1, fun _ ↦ le_rfl⟩, by simp, by simp [hf1]⟩
    obtain ⟨_, ⟨r, hr_m, hr_nn, ⟨C, hrC⟩, hr_int, rfl⟩, _⟩ := exists_lt_of_lt_csSup hne
      (lt_of_lt_of_le (show b + (dualPsi ν lam beta ell c fStar ζ x - b) / 2 <
        dualPsi ν lam beta ell c fStar ζ x by linarith) hsup)
    obtain ⟨k, hk⟩ := hr_approx (fun ξ ↦ ell x ξ - lam * c ζ ξ) (hell.sub (hζc.const_mul lam))
      r hr_m hr_nn hrC hr_int (half_pos (sub_pos.mpr hb))
    exact eventually_atTop.mpr ⟨k, fun n hn ↦
      (by linarith : b < _).trans_le (hk.le.trans ((hk_props n).2.2 ζ k hn))⟩
  have houter_tend := tendsto_integral_of_dominated_convergence
    (fun ζ ↦ max |Φ ζ 0| |dualPsi ν lam beta ell c fStar ζ x|)
    (fun n ↦ (hM_m n).aestronglyMeasurable) (hΦ_int0.abs.sup hdualInt.abs)
    (fun n ↦ (hM_le n).mono fun ζ hζ ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(neg_abs_le (Φ ζ 0)).trans' (neg_le_neg (le_max_left _ _)) |>.trans
          ((hk_props n).2.2 ζ 0 (Nat.zero_le n)),
        hζ.trans ((le_abs_self _).trans (le_max_right _ _))⟩) hM_lim
  suffices hforall : ∀ ε : ℝ, 0 < ε →
      ((dualOuterObj P ν lam beta ell c fStar x - ε : ℝ) : EReal) ≤
        sinkhornPrimalValue P ν lam beta ell c f x by
    induction hS : sinkhornPrimalValue P ν lam beta ell c f x using EReal.rec with
    | bot => exact absurd (hS ▸ hforall 1 zero_lt_one) (not_le_of_gt (EReal.bot_lt_coe _))
    | top => exact le_top
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦ by
        have h1 := EReal.coe_le_coe_iff.mp (hS ▸ hforall ε hε)
        linarith
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp houter_tend ε hε
  have hMN_gt : dualOuterObj P ν lam beta ell c fStar x - ε < ∫ ζ, M N ζ ∂P := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    rw [dualOuterObj_def]
    linarith
  let r_fn (ζ ξ : Ω) := r_seq (k_sel N ζ) ξ
  have hr_fn_m : Measurable (Function.uncurry r_fn) :=
    measurable_choice_fin ((hk_props N).1.comp measurable_fst) (fun p ↦ (hk_props N).2.1 p.1)
      fun k ↦ (hr_props k).1.comp measurable_snd
  have hρ_m : Measurable (Function.uncurry fun ζ ξ ↦ ENNReal.ofReal (r_fn ζ ξ)) :=
    ENNReal.measurable_ofReal.comp hr_fn_m
  let κ := (Kernel.const Ω ν).withDensity (fun ζ ξ ↦ ENNReal.ofReal (r_fn ζ ξ))
  have hκ_apply : ∀ ζ, κ ζ = ν.withDensity (fun ξ ↦ ENNReal.ofReal (r_fn ζ ξ)) :=
    fun ζ ↦ Kernel.withDensity_apply (Kernel.const Ω ν) hρ_m ζ
  have hpr : ∀ ζ, IsProbabilityMeasure (κ ζ) ∧ κ ζ ≪ ν ∧ fDiv f (κ ζ) ν < ⊤ ∧
      (fDiv f (κ ζ) ν).toReal = ∫ ξ, f (r_fn ζ ξ) ∂ν ∧ (∀ {g : Ω → ℝ}, Integrable g ν →
        Integrable g (κ ζ) ∧ ∫ ξ, g ξ ∂(κ ζ) = ∫ ξ, r_fn ζ ξ * g ξ ∂ν) := fun ζ ↦ by
    rw [hκ_apply ζ]
    exact withDensity_bdd_props hf hf1 hf0 (hr_props (k_sel N ζ)).1
      (hr_props (k_sel N ζ)).2.1 (hr_props (k_sel N ζ)).2.2.2.1 (hr_props (k_sel N ζ)).2.2.2.2
  have hκ_mk : IsMarkovKernel κ := ⟨fun ζ ↦ (hpr ζ).1⟩
  let Q := κ ∘ₘ P
  let γ := P ⊗ₘ κ
  let C_max := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ C_seq
  have hγ_le : γ ≤ (ENNReal.ofReal C_max) • P.prod ν := by
    rw [show γ = (P.prod ν).withDensity (fun p : Ω × Ω ↦ ENNReal.ofReal (r_fn p.1 p.2)) from
      compProd_const_withDensity_eq P ν hr_fn_m inferInstance]
    refine Measure.le_iff.mpr fun S hS ↦ ?_
    rw [withDensity_apply _ hS, smul_apply, smul_eq_mul, ← setLIntegral_const S _]
    exact setLIntegral_mono' hS fun p _ ↦ ENNReal.ofReal_le_ofReal (((hr_props
      (k_sel N p.1)).2.2.2.1 p.2).trans (Finset.le_sup' C_seq
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ((hk_props N).2.1 p.1)))))
  have hQ_le : Q ≤ (ENNReal.ofReal C_max) • ν := Measure.le_iff.mpr fun s hs ↦ by
    have h1 := hγ_le (Prod.snd ⁻¹' s)
    rwa [← Measure.snd_apply hs, Measure.snd_compProd, smul_apply, ← Measure.snd_apply hs,
      Measure.snd_prod] at h1
  have hQ_ac : Q ≪ ν := fun s hs ↦ nonpos_iff_eq_zero.mp ((hQ_le s).trans_eq (by simp [hs]))
  have hell_Q : Integrable (ell x) Q :=
    (hell.smul_measure ENNReal.ofReal_ne_top).mono_measure hQ_le
  have hc_γ : Integrable (Function.uncurry c) γ :=
    (hc_prod.smul_measure ENNReal.ofReal_ne_top).mono_measure hγ_le
  let g_div (ζ : Ω) := ∫ ξ, f (r_fn ζ ξ) ∂ν
  have hg_div_int : Integrable g_div P := (integrable_const ((Finset.range (N + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun k ↦ |∫ ξ, f (r_seq k ξ) ∂ν|)).mono'
    (measurable_choice_fin (F := fun k _ ↦ ∫ ξ, f (r_seq k ξ) ∂ν) (hk_props N).1
      (hk_props N).2.1 fun _ ↦ measurable_const).aestronglyMeasurable
    (ae_of_all _ fun ζ ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.le_sup' (fun k ↦ |∫ ξ, f (r_seq k ξ) ∂ν|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ((hk_props N).2.1 ζ))))
  obtain ⟨hfDiv_lt, hdiv_toReal⟩ := fDiv_compProd_of_ae_ofReal κ
    (hf.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)) hg_div_int
    (ae_of_all _ fun ζ ↦ by dsimp [g_div]; rw [← (hpr ζ).2.2.2.1]; exact ENNReal.toReal_nonneg)
    (ae_of_all _ fun ζ ↦ by
      dsimp [g_div]; rw [← (hpr ζ).2.2.2.1, ENNReal.ofReal_toReal (hpr ζ).2.2.1.ne])
  have hh_γ : Integrable (fun p : Ω × Ω ↦ ell x p.2 - lam * c p.1 p.2) γ :=
    ((isCoupling_compProd P κ).integrable_comp_snd hell_Q).sub
      ((hc_γ : Integrable (fun p : Ω × Ω ↦ c p.1 p.2) γ).const_mul lam)
  have hae_M :
      M N =ᵐ[P] fun ζ ↦ (∫ ξ, (ell x ξ - lam * c ζ ξ) ∂(κ ζ)) - lam * beta * g_div ζ :=
    hc_prod.prod_right_ae.mono fun ζ hζc ↦ by
      dsimp only [M, Φ, g_div]
      change ∫ ξ, (ell x ξ - lam * c ζ ξ) * r_fn ζ ξ - lam * beta * f (r_fn ζ ξ) ∂ν = _
      rw [← (hpr ζ).2.2.2.1, hκ_apply ζ]
      exact (withDensity_le_innerPrimalSup hlam hbeta hf hf1 hf0 hconj hell hζc (hfStar ζ 0)
        (hr_props (k_sel N ζ)).1 (hr_props (k_sel N ζ)).2.1
        (hr_props (k_sel N ζ)).2.2.2.1 (hr_props (k_sel N ζ)).2.2.2.2).1
  have hint_M : Integrable (fun ζ ↦ ∫ ξ, ell x ξ - lam * c ζ ξ ∂(κ ζ)) P :=
    hh_γ.integral_compProd
  have hMN_eq : ∫ ζ, M N ζ ∂P = (∫ ξ, ell x ξ ∂Q) - lam * (∫ p, c p.1 p.2 ∂γ) -
      lam * beta * (fDiv f γ (P.prod ν)).toReal := by
    rw [integral_congr_ae hae_M, integral_sub hint_M (hg_div_int.const_mul (lam * beta)),
      integral_const_mul, integral_compProd_ell_sub_cost κ lam hell_Q hc_γ, hdiv_toReal]
  obtain ⟨hdist_lt, hobj_ge⟩ := sinkhornPrimalObj_ge_of_compProd hlam κ hc_γ hfDiv_lt hMN_eq.le
  exact (EReal.coe_lt_coe_iff.mpr hMN_gt).le.trans (hobj_ge.trans (by
    rw [sinkhornPrimalValue_def]
    exact le_sSup ⟨Q, inferInstance, hQ_ac, hell_Q, hdist_lt, rfl⟩))

/-- Pointwise strong duality: `sinkhornPrimalValue = dualOuterObj`. -/
theorem sinkhornPrimalValue_eq_dualOuterObj [StandardBorelSpace Ω] [Nonempty Ω]
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hlam : 0 < lam) (hbeta : 0 < beta)
    {x : E} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hell_m : Measurable (ell x)) (hc_m : Measurable (Function.uncurry c))
    (hell : Integrable (fun ξ ↦ ell x ξ) ν)
    (hc_prod : Integrable (Function.uncurry c) (P.prod ν))
    (hfStar : ∀ ζ η, Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν)
    (hdualInt : Integrable (fun ζ ↦ dualPsi ν lam beta ell c fStar ζ x) P) :
    sinkhornPrimalValue P ν lam beta ell c f x =
      (dualOuterObj P ν lam beta ell c fStar x : EReal) :=
  le_antisymm (sinkhornPrimalValue_le_dualOuterObj hlam hbeta hf hf1 hf0 hconj hfStar hdualInt)
    (dualOuterObj_le_sinkhornPrimalValue hlam hbeta hf hf1 hf0 hconj hell_m hc_m hell hc_prod
      hfStar hdualInt)

/-- Outer minimax equivalence in `EReal` over `x : E`. -/
theorem iInf_sinkhornPrimalValue_eq_iInf_dualOuterObj [StandardBorelSpace Ω] [Nonempty Ω]
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hlam : 0 < lam) (hbeta : 0 < beta)
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hell_m : ∀ x, Measurable (ell x)) (hc_m : Measurable (Function.uncurry c))
    (hell : ∀ x, Integrable (fun ξ ↦ ell x ξ) ν)
    (hc_prod : Integrable (Function.uncurry c) (P.prod ν))
    (hfStar : ∀ x ζ η, Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν)
    (hdualInt : ∀ x, Integrable (fun ζ ↦ dualPsi ν lam beta ell c fStar ζ x) P) :
    (⨅ x : E, sinkhornPrimalValue P ν lam beta ell c f x) =
      ⨅ x : E, (dualOuterObj P ν lam beta ell c fStar x : EReal) :=
  iInf_congr fun x ↦
    sinkhornPrimalValue_eq_dualOuterObj hlam hbeta hf hf1 hf0 hconj (hell_m x) hc_m (hell x)
      hc_prod (hfStar x) (hdualInt x)

/-- Outer minimax equivalence with the coerced real infimum when `E` is nonempty and
`dualOuterObj` is bounded below. -/
theorem iInf_sinkhornPrimalValue_eq_coe_iInf_dualOuterObj [StandardBorelSpace Ω] [Nonempty Ω]
    [Nonempty E] [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hlam : 0 < lam)
    (hbeta : 0 < beta) (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hell_m : ∀ x, Measurable (ell x)) (hc_m : Measurable (Function.uncurry c))
    (hell : ∀ x, Integrable (fun ξ ↦ ell x ξ) ν)
    (hc_prod : Integrable (Function.uncurry c) (P.prod ν))
    (hfStar : ∀ x ζ η, Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν)
    (hdualInt : ∀ x, Integrable (fun ζ ↦ dualPsi ν lam beta ell c fStar ζ x) P)
    (hbdd : BddBelow (Set.range (dualOuterObj P ν lam beta ell c fStar))) :
    (⨅ x : E, sinkhornPrimalValue P ν lam beta ell c f x) =
      ((⨅ x : E, dualOuterObj P ν lam beta ell c fStar x : ℝ) : EReal) := by
  rw [iInf_sinkhornPrimalValue_eq_iInf_dualOuterObj hlam hbeta hf hf1 hf0 hconj hell_m hc_m hell
    hc_prod hfStar hdualInt]
  refine le_antisymm ?_ (le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (ciInf_le hbdd x))
  obtain ⟨b, hb⟩ := hbdd
  have hne : (⨅ x : E, (dualOuterObj P ν lam beta ell c fStar x : EReal)) ≠ ⊤ := by
    obtain ⟨x₀⟩ := ‹Nonempty E›
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le _ x₀)
  have hnb : (⨅ x : E, (dualOuterObj P ν lam beta ell c fStar x : EReal)) ≠ ⊥ := by
    refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot b) (le_iInf fun x ↦ ?_)
    exact EReal.coe_le_coe_iff.mpr (hb ⟨x, rfl⟩)
  rw [← EReal.coe_toReal hne hnb, EReal.coe_le_coe_iff]
  refine le_ciInf fun x ↦ ?_
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne hnb]
  exact iInf_le _ x

end OuterStrongDuality

end Papers.arxiv_2503_22923
