module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13554.LimitCharacterization
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Martingale Property of Weak Accumulation Points of the Hawkes iVi Scheme (Part iv)

This module proves Part (iv) of Lemma 5.8 (`main.tex` L1226)
for Abi Jaber, Attal, and Sotnikov (`arXiv:2511.13554`) under standard Lean axioms, building on
Parts (i)–(iii) in `Papers.«arxiv-2511.13554».LimitCharacterization`:

* Uniform-`L²` convergence of expectations under weak convergence on `ℝ`
  (`tendsto_integral_of_tendsto_of_bdd_L2`) and square-integrability of
  `sup_{u ∈ [0, 1]} |N_u - Λ_u|` (`memLp_supAbsFunctional_sub_limit`).
* Orthogonality of compensated increments (`setIntegral_limit_compensated_eq_zero`), raw filtration
  conditional expectation (`condExp_limit_compensated`, `martingale_limit_compensated_volterra`),
  and the martingale property of `N - Λ` under the `μ_lim`-null-augmented filtration
  (`martingale_limit_compensated`).

## Source correspondence

* Lemma 5.8 (iv) (`main.tex` L1226, L1293–1298):
  `memLp_supAbsFunctional_sub_limit`, `tendsto_integral_of_tendsto_of_bdd_L2`,
  `setIntegral_limit_compensated_eq_zero`, `condExp_limit_compensated`,
  `martingale_limit_compensated_volterra`, `martingale_limit_compensated`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2511_13554

local notation "I" => Set.Icc (0 : ℝ) 1

/-! ### Part (iv): Martingale Property of `N - Λ` (`Whitt 2007` Theorem 5.3) -/

section PartIV

private lemma tendsto_of_ge_cadlag' (f : SkorokhodD01) {r : I} {rl : ℕ → I}
    (hge : ∀ l, r ≤ rl l) (htend : Tendsto rl atTop (𝓝 r)) :
    Tendsto (fun l ↦ f (rl l)) atTop (𝓝 (f r)) := by
  rcases eq_or_lt_of_le (show r ≤ (1 : I) from r.2.2) with rfl | hr
  · exact tendsto_const_nhds.congr fun l ↦
      congrArg f (Subtype.ext (le_antisymm (rl l).2.2 (hge l)).symm)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (f.isCadlag.tendsto_nhdsGT hr) ε hε
  filter_upwards [Metric.tendsto_nhds.mp htend δ hδ_pos] with l hl
  rcases eq_or_lt_of_le (hge l) with heq | hlt
  · rw [← heq, dist_self]; exact hε
  · exact hδ hlt hl

private lemma intervalIntegrable_comp_sub_Icc' {T : ℝ} {K : ℝ → ℝ}
    (hK : IntegrableOn K (Icc 0 T)) {a b : ℝ} (t : ℝ) (hab : a ≤ b) (h0 : 0 ≤ t - b)
    (hT : t - a ≤ T) : IntervalIntegrable (fun s ↦ K (t - s)) volume a b := by
  simpa [sub_sub_cancel] using (((intervalIntegrable_iff_integrableOn_Icc_of_le
    (by linarith)).mpr (hK.mono_set (Icc_subset_Icc h0 hT))).comp_sub_left t).symm

private lemma measurable_sub_skorokhodD01 :
    Measurable (fun p : SkorokhodD01 × SkorokhodD01 ↦ p.2 - p.1) := by
  refine measurable_iff_comap_le.mpr ?_
  change MeasurableSpace.comap (fun p : SkorokhodD01 × SkorokhodD01 ↦ p.2 - p.1)
    (inferInstance : MeasurableSpace SkorokhodD01) ≤ _
  rw [SkorokhodD01.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodD01.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  exact iSup_le fun t ↦ by
    rw [MeasurableSpace.comap_comp]
    exact (((SkorokhodD01.measurable_eval t).comp measurable_snd).sub
      ((SkorokhodD01.measurable_eval t).comp measurable_fst)).comap_le

private def truncSqBcf (R : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ min (R : ℝ) (x ^ 2), continuous_const.min (continuous_id.pow 2)⟩ (R : ℝ)
    fun x y ↦ by
      rw [Real.dist_eq, abs_le]; dsimp only [ContinuousMap.coe_mk]
      constructor <;> linarith [le_min (Nat.cast_nonneg (α := ℝ) R) (sq_nonneg x),
        le_min (Nat.cast_nonneg (α := ℝ) R) (sq_nonneg y),
        min_le_left (R : ℝ) (x ^ 2), min_le_left (R : ℝ) (y ^ 2)]

private lemma memLp_id_two_and_sq_le_of_tendsto {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto μs atTop (𝓝 μ))
    (hL2 : ∀ j, MemLp id 2 (μs j : Measure ℝ))
    {B : ℝ} (hB : ∀ j, ∫ x, x ^ 2 ∂(μs j : Measure ℝ) ≤ B) :
    MemLp id 2 (μ : Measure ℝ) ∧ ∫ x, x ^ 2 ∂(μ : Measure ℝ) ≤ B := by
  have hB_nn : 0 ≤ B := (integral_nonneg fun x : ℝ ↦ sq_nonneg x).trans (hB 0)
  have hlint : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μ : Measure ℝ) ≤ ENNReal.ofReal B := by
    have hsup : (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) =
        fun x ↦ ⨆ R : ℕ, ENNReal.ofReal (min (R : ℝ) (x ^ 2)) := by
      ext x; refine le_antisymm ?_ (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))
      obtain ⟨R, hR⟩ := exists_nat_ge (x ^ 2); exact le_iSup_of_le R (by rw [min_eq_right hR])
    rw [hsup, lintegral_iSup (f := fun (R : ℕ) (x : ℝ) ↦ ENNReal.ofReal (min (R : ℝ) (x ^ 2)))
      (fun _ ↦ ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_id.pow_const 2)))
      (fun _ _ h _ ↦ ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.mpr h)))]
    refine iSup_le fun R ↦ ?_
    have hR : Integrable (fun x : ℝ ↦ min (R : ℝ) (x ^ 2)) (μ : Measure ℝ) :=
      (truncSqBcf R).integrable (μ : Measure ℝ)
    rw [← ofReal_integral_eq_lintegral_ofReal hR
      (ae_of_all _ fun x ↦ le_min (Nat.cast_nonneg R) (sq_nonneg x))]
    exact ENNReal.ofReal_le_ofReal <| le_of_tendsto
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (truncSqBcf R))
      (Eventually.of_forall fun j ↦ (integral_mono ((truncSqBcf R).integrable _)
        (hL2 j).integrable_sq fun _ ↦ min_le_right _ _).trans (hB j))
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ) :=
    ⟨(continuous_id.pow 2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg x)]
      exact hlint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨(memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr hsq, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB_nn,
    ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun x ↦ sq_nonneg x)]
  exact hlint

/-- Uniform-`L²` convergence of expectations under weak convergence on `ℝ`: if `μs → μ` weakly
and `sup_j ∫ x^2 dμs_j ≤ B`, then `id` is `μ`-integrable and `∫ x dμs_j → ∫ x dμ`. -/
theorem tendsto_integral_of_tendsto_of_bdd_L2 {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto μs atTop (𝓝 μ))
    (hL2 : ∀ j, MemLp id 2 (μs j : Measure ℝ))
    {B : ℝ} (hB : ∀ j, ∫ x, x ^ 2 ∂(μs j : Measure ℝ) ≤ B) :
    Integrable id (μ : Measure ℝ) ∧
      Tendsto (fun j ↦ ∫ x, x ∂(μs j : Measure ℝ)) atTop
        (𝓝 (∫ x, x ∂(μ : Measure ℝ))) := by
  have hB_nn : 0 ≤ B := (integral_nonneg fun x : ℝ ↦ sq_nonneg x).trans (hB 0)
  obtain ⟨hμ_L2, hμ_sq⟩ := memLp_id_two_and_sq_le_of_tendsto hlim hL2 hB
  have hμ_int : Integrable id (μ : Measure ℝ) := hμ_L2.integrable one_le_two
  refine ⟨hμ_int, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  let R : ℝ := 3 * (B + 1) / ε
  have hR_pos : 0 < R := by positivity
  have hR_neg : -R ≤ R := by linarith
  let ψ : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max (-R) (min R x), continuous_const.max (continuous_const.min continuous_id)⟩
    (2 * R) fun x y ↦ by
      rw [Real.dist_eq, abs_le]; dsimp only [ContinuousMap.coe_mk]
      constructor <;> linarith [le_max_left (-R) (min R x), max_le hR_neg (min_le_left R x),
        le_max_left (-R) (min R y), max_le hR_neg (min_le_left R y)]
  have herr (ν : ProbabilityMeasure ℝ) (h1 : Integrable id (ν : Measure ℝ))
      (h2 : Integrable (fun x : ℝ ↦ x ^ 2) (ν : Measure ℝ))
      (hle : ∫ x, x ^ 2 ∂(ν : Measure ℝ) ≤ B) :
      |∫ x, x ∂(ν : Measure ℝ) - ∫ x, ψ x ∂(ν : Measure ℝ)| ≤ B / R := by
    change |∫ x, id x ∂(ν : Measure ℝ) - ∫ x, ψ x ∂(ν : Measure ℝ)| ≤ B / R
    rw [← integral_sub h1 (ψ.integrable _)]
    refine abs_integral_le_integral_abs.trans
      ((integral_mono (h1.sub (ψ.integrable _)).abs (h2.div_const R) fun x ↦ by
        change |x - max (-R) (min R x)| ≤ x ^ 2 / R
        by_cases h1 : x ≤ R
        · by_cases h2 : -R ≤ x
          · rw [min_eq_right h1, max_eq_right h2, sub_self, abs_zero]; positivity
          · rw [min_eq_right h1, max_eq_left (le_of_not_ge h2), abs_of_nonpos (by linarith),
              neg_sub, le_div_iff₀ hR_pos]; nlinarith [not_le.mp h2]
        · rw [min_eq_left (le_of_not_ge h1), max_eq_right hR_neg, abs_of_nonneg (by linarith),
            le_div_iff₀ hR_pos]; nlinarith [not_le.mp h1]).trans ?_)
    rw [integral_div]; exact div_le_div_of_nonneg_right hle hR_pos.le
  have hBR : B / R < ε / 3 := by
    have : B / R = (B / (B + 1)) * (ε / 3) := by dsimp only [R]; field_simp [hε.ne']
    rw [this]; nlinarith [(div_lt_one (by linarith : 0 < B + 1)).mpr (by linarith : B < B + 1)]
  filter_upwards [Metric.tendsto_nhds.mp
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) ψ) (ε / 3) (by positivity)]
    with j hj
  rw [Real.dist_eq] at hj ⊢
  have h1 := herr (μs j) ((hL2 j).integrable one_le_two) (hL2 j).integrable_sq (hB j)
  have h2 := herr μ hμ_int hμ_L2.integrable_sq hμ_sq
  have h3 := abs_sub_le (∫ x, x ∂(μs j : Measure ℝ)) (∫ x, ψ x ∂(μs j : Measure ℝ))
    (∫ x, x ∂(μ : Measure ℝ))
  have h4 := abs_sub_le (∫ x, ψ x ∂(μs j : Measure ℝ)) (∫ x, ψ x ∂(μ : Measure ℝ))
    (∫ x, x ∂(μ : Measure ℝ))
  rw [abs_sub_comm (∫ x, ψ x ∂(μ : Measure ℝ))] at h4; linarith

/-- Volterra compensator functional evaluated at time `t : I` on `SkorokhodD01 × SkorokhodD01`. -/
@[nolint defsWithUnderscore]
def volterraComp (T : ℝ) (g₀ K : ℝ → ℝ) (t : I) (p : SkorokhodD01 × SkorokhodD01) : ℝ :=
  (∫ s in (0 : ℝ)..((t : ℝ) * T), g₀ s) +
    ∫ s in (0 : ℝ)..((t : ℝ) * T), K ((t : ℝ) * T - s) * p.2 (clampUnit T s)

/-- Definitional formula for `volterraComp`. -/
theorem volterraComp_def (T : ℝ) (g₀ K : ℝ → ℝ) (t : I) (p : SkorokhodD01 × SkorokhodD01) :
    volterraComp T g₀ K t p =
      (∫ s in (0 : ℝ)..((t : ℝ) * T), g₀ s) +
        ∫ s in (0 : ℝ)..((t : ℝ) * T), K ((t : ℝ) * T - s) * p.2 (clampUnit T s) := by
  rw [volterraComp]

private lemma measurable_eval_countFiltration01 {u s : I} (hus : u ≤ s) :
    Measurable[countFiltration01 s] (fun p : SkorokhodD01 × SkorokhodD01 ↦ p.2 u) := by
  rw [countFiltration01_apply]
  exact Measurable.of_comap_le (le_iSup_of_le u (le_iSup_of_le hus le_rfl))

private lemma measurable_volterraComp_countFiltration01 {T : ℝ} (hT : 0 < T)
    {g₀ K : ℝ → ℝ} (hK_int : IntegrableOn K (Icc 0 T)) (t : I) :
    Measurable[countFiltration01 t] (volterraComp T g₀ K t) := by
  rw [show volterraComp T g₀ K t = fun p ↦ (∫ s in (0 : ℝ)..((t : ℝ) * T), g₀ s) +
      ∫ s in (0 : ℝ)..((t : ℝ) * T), K ((t : ℝ) * T - s) * p.2 (clampUnit T s) from
    funext fun p ↦ volterraComp_def T g₀ K t p]
  refine measurable_const.add ?_
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2.1) with ht0 | ht_pos
  · rw [show (fun p : SkorokhodD01 × SkorokhodD01 ↦
        ∫ s in (0 : ℝ)..((t : ℝ) * T), K ((t : ℝ) * T - s) * p.2 (clampUnit T s)) = fun _ ↦ 0 from
      funext fun _ ↦ by rw [← ht0, zero_mul, intervalIntegral.integral_same]]
    exact measurable_const
  let Tt : ℝ := (t : ℝ) * T
  have hTt_pos : 0 < Tt := mul_pos ht_pos hT
  have hTt_le : Tt ≤ T := mul_le_of_le_one_left hT.le t.2.2
  let a (m k : ℕ) : ℝ := ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) * Tt
  let uPt (m k : ℕ) : I := ⟨((min k (m + 1) : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * (t : ℝ),
    ⟨by positivity, (mul_le_of_le_one_left t.2.1
      ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr (min_le_right _ _)))).trans t.2.2⟩⟩
  have huPt_le (m k : ℕ) : uPt m k ≤ t := Subtype.coe_le_coe.mp
    (mul_le_of_le_one_left t.2.1 ((div_le_one (by positivity)).mpr
      (Nat.cast_le.mpr (min_le_right _ _))))
  let approx (m : ℕ) (p : SkorokhodD01 × SkorokhodD01) : ℝ :=
    ∑ k ∈ Finset.range (m + 1),
      (∫ s in Ioc (a m k) (a m (k + 1)), K (Tt - s)) * p.2 (uPt m (k + 1))
  let : MeasurableSpace (SkorokhodD01 × SkorokhodD01) := countFiltration01 t
  refine measurable_of_tendsto_metrizable (f := approx)
    (fun m ↦ Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_eval_countFiltration01 (huPt_le m (k + 1))))
    (tendsto_pi_nhds.mpr fun p ↦ ?_)
  have hK_rev : IntegrableOn (fun s ↦ K (Tt - s)) (Ioc 0 Tt) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hTt_pos.le).mp
      (intervalIntegrable_comp_sub_Icc' hK_int Tt hTt_pos.le (by linarith) (by linarith))
  let stepFun (m : ℕ) (s : ℝ) : ℝ := ∑ k ∈ Finset.range (m + 1),
    (Ioc (a m k) (a m (k + 1))).indicator (fun _ ↦ p.2 (uPt m (k + 1))) s
  have happrox_eq (m : ℕ) : approx m p = ∫ s in (0 : ℝ)..Tt, K (Tt - s) * stepFun m s := by
    have hfun : (fun s ↦ K (Tt - s) * stepFun m s) = fun s ↦
        ∑ k ∈ Finset.range (m + 1),
          (Ioc (a m k) (a m (k + 1))).indicator
            (fun r ↦ K (Tt - r) * p.2 (uPt m (k + 1))) s := by
      ext s; dsimp only [stepFun]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        by_cases h : s ∈ Ioc (a m k) (a m (k + 1)) <;> simp [h]
    rw [intervalIntegral.integral_of_le hTt_pos.le, hfun,
      integral_finsetSum _ fun k _ ↦
        (hK_rev.mul_const (p.2 (uPt m (k + 1)))).indicator measurableSet_Ioc]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsub : Ioc (a m k) (a m (k + 1)) ⊆ Ioc 0 Tt := Ioc_subset_Ioc (by dsimp [a]; positivity)
      (mul_le_of_le_one_left hTt_pos.le
        ((div_le_one (by positivity)).mpr (by exact_mod_cast Finset.mem_range.mp hk)))
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub, integral_mul_const]
  simp_rw [happrox_eq]
  let idx (m : ℕ) (s : ℝ) : ℕ := ⌈((m + 1 : ℕ) : ℝ) * (s / Tt)⌉₊ - 1
  have hstep_val (m : ℕ) {s : ℝ} (hs : s ∈ Ioc 0 Tt) :
      idx m s < m + 1 ∧ s ∈ Ioc (a m (idx m s)) (a m (idx m s + 1)) ∧
        stepFun m s = p.2 (uPt m (idx m s + 1)) := by
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hc1 : 1 ≤ ⌈((m + 1 : ℕ) : ℝ) * (s / Tt)⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hm_pos (div_pos hs.1 hTt_pos))).ne'
    have hcm : ⌈((m + 1 : ℕ) : ℝ) * (s / Tt)⌉₊ ≤ m + 1 := Nat.ceil_le.mpr
      (by simpa using mul_le_mul_of_nonneg_left ((div_le_one hTt_pos).mpr hs.2) hm_pos.le)
    have hk_lt : idx m s < m + 1 := by dsimp [idx]; omega
    have hs_mem : s ∈ Ioc (a m (idx m s)) (a m (idx m s + 1)) := by
      have hk1 : idx m s + 1 = ⌈((m + 1 : ℕ) : ℝ) * (s / Tt)⌉₊ := by dsimp [idx]; omega
      refine ⟨?_, ?_⟩
      · dsimp only [a]; rw [div_mul_eq_mul_div, div_lt_iff₀ hm_pos]
        have hlt := Nat.lt_ceil.mp
          (by dsimp [idx]; omega : idx m s < ⌈((m + 1 : ℕ) : ℝ) * (s / Tt)⌉₊)
        rw [mul_div_assoc', lt_div_iff₀ hTt_pos] at hlt; linarith
      · dsimp only [a]; rw [hk1, div_mul_eq_mul_div, le_div_iff₀ hm_pos]
        have hle := mul_le_mul_of_nonneg_right (Nat.le_ceil (((m + 1 : ℕ) : ℝ) * (s / Tt)))
          hTt_pos.le
        rw [mul_assoc, div_mul_cancel₀ _ hTt_pos.ne'] at hle; linarith
    refine ⟨hk_lt, hs_mem, ?_⟩
    dsimp only [stepFun]
    rw [Finset.sum_eq_single (idx m s) (fun j _ hne ↦ Set.indicator_of_notMem
      (f := fun _ ↦ p.2 (uPt m (j + 1))) fun hj ↦ by
        have hmo (x y : ℕ) (hxy : x ≤ y) : a m x ≤ a m y :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) hm_pos.le)
            hTt_pos.le
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hj.2, hs_mem.1, hmo (j + 1) (idx m s) hlt]
        · linarith [hs_mem.2, hj.1, hmo (idx m s + 1) j hgt])
      (fun h ↦ absurd (Finset.mem_range.mpr hk_lt) h), Set.indicator_of_mem hs_mem]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s ↦ |K (Tt - s)| * supAbsFunctional p.2)
    (Eventually.of_forall fun m ↦ by
      rw [uIoc_of_le hTt_pos.le]
      exact hK_rev.aestronglyMeasurable.mul (Finset.measurable_sum _ fun _ _ ↦
        measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
    (Eventually.of_forall fun m ↦ ae_of_all _ fun s hs ↦ by
      rw [uIoc_of_le hTt_pos.le] at hs
      rw [(hstep_val m hs).2.2, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_supAbsFunctional p.2 _) (abs_nonneg _))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hTt_pos.le).mpr hK_rev.norm |>.mul_const _) ?_
  refine ae_of_all _ fun s hs ↦ ?_
  rw [uIoc_of_le hTt_pos.le] at hs
  have hcs : (clampUnit T s : ℝ) = (s / Tt) * (t : ℝ) := by
    rw [clampUnit_coe_of_mem_Icc hT hs.1.le (hs.2.trans hTt_le)]
    dsimp only [Tt]; field_simp [hT.ne', ht_pos.ne']
  have hge (m : ℕ) : clampUnit T s ≤ uPt m (idx m s + 1) := by
    change (clampUnit T s : ℝ) ≤ (uPt m (idx m s + 1) : ℝ)
    have hst := hstep_val m hs
    rw [hcs]; dsimp only [uPt]; rw [min_eq_left (Nat.succ_le_of_lt hst.1)]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hTt_pos).mpr hst.2.1.2) t.2.1
  refine tendsto_const_nhds.mul ((tendsto_of_ge_cadlag' p.2 hge ?_).congr fun m ↦
    (hstep_val m hs).2.2.symm)
  rw [tendsto_subtype_rng, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ε hε] with m hm
  have hst := hstep_val m hs
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hm
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (clampUnit T s : ℝ) ≤ _ from hge m))]
  have hu_eq : (uPt m (idx m s + 1) : ℝ) =
      ((idx m s + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * (t : ℝ) := by
    dsimp only [uPt]; rw [min_eq_left (Nat.succ_le_of_lt hst.1)]
  have h1 : (idx m s : ℝ) / ((m + 1 : ℕ) : ℝ) < s / Tt := (lt_div_iff₀ hTt_pos).mpr hst.2.1.1
  have h2 : ((idx m s + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) =
      (idx m s : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 / ((m : ℝ) + 1) := by push_cast; ring
  rw [hu_eq, hcs]; nlinarith [t.2.1, t.2.2]

private lemma measurable_leftLimAt (u : I) :
    Measurable (fun f : SkorokhodD01 ↦ leftLimAt f u) := by
  rcases eq_or_lt_of_le (show (0 : I) ≤ u from u.2.1) with rfl | hu
  · simpa [leftLimAt_zero] using SkorokhodD01.measurable_eval 0
  let v (m : ℕ) : I := ⟨max 0 ((u : ℝ) - (u : ℝ) / ((m + 2 : ℕ) : ℝ)),
    ⟨le_max_left _ _, max_le zero_le_one
      (by linarith [u.2.2, div_nonneg u.2.1 (Nat.cast_nonneg (α := ℝ) (m + 2))])⟩⟩
  refine measurable_of_tendsto_metrizable (f := fun m (f : SkorokhodD01) ↦ f (v m))
    (fun m ↦ SkorokhodD01.measurable_eval (v m)) (tendsto_pi_nhds.mpr fun f ↦
      (tendsto_nhdsLT_leftLimAt f hu).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun m ↦ max_lt hu (by
            linarith [div_pos hu (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ))]))))
  rw [tendsto_subtype_rng]
  have h0 : Tendsto (fun m : ℕ ↦ (u : ℝ) - (u : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 (u : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (u : ℝ))).sub
      ((tendsto_const_nhds (x := (u : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  simpa only [max_eq_right u.2.1] using (tendsto_const_nhds (x := (0 : ℝ))).max h0

private lemma measurable_eval_sub (r : I) :
    Measurable (fun p : SkorokhodD01 × SkorokhodD01 ↦ p.2 r - p.1 r) :=
  ((SkorokhodD01.measurable_eval r).comp measurable_snd).sub
    ((SkorokhodD01.measurable_eval r).comp measurable_fst)

private lemma coe_map_schemePairD01Law {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ}
    (S' : HawkesIviScheme P' T g₀ K n) {g : SkorokhodD01 × SkorokhodD01 → ℝ} (hg : Measurable g) :
    ((S'.schemePairD01Law.map g : ProbabilityMeasure ℝ) : Measure ℝ) =
      P'.map (fun ω ↦ g (S'.schemeLambdaD01 ω, S'.schemeCountD01 ω)) := by
  rw [ProbabilityMeasure.toMeasure_map, HawkesIviScheme.coe_schemePairD01Law,
    Measure.map_map hg (S'.measurable_schemeLambdaD01.prodMk S'.measurable_schemeCountD01)]
  rfl

private lemma scheme_martingale_test_eq_zero {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ}
    (S' : HawkesIviScheme P' T g₀ K n) {s t : I} (hst : s ≤ t) {m : ℕ} {u : Fin m → I}
    (hu : ∀ i, u i ≤ s) (h : BoundedContinuousFunction (Fin m → ℝ) ℝ) :
    ∫ ω, (S'.schemeZ ((t : ℝ) * T) ω - S'.schemeZ ((s : ℝ) * T) ω) *
      h (fun i ↦ S'.schemeCount ((u i : ℝ) * T) ω) ∂P' = 0 := by
  let H : Ω' → ℝ := fun ω ↦ h (fun i ↦ S'.schemeCount ((u i : ℝ) * T) ω)
  have hH_sm : StronglyMeasurable[S'.filtration ((s : ℝ) * T)] H :=
    (h.continuous.measurable.comp
      ((@measurable_pi_iff Ω' (Fin m) (fun _ ↦ ℝ) (S'.filtration ((s : ℝ) * T)) _ _).mpr fun i ↦
        ((S'.stronglyAdapted_schemeCount ((u i : ℝ) * T)).mono
          (S'.filtration.mono (mul_le_mul_of_nonneg_right (hu i) S'.hT.le))).measurable)
      ).stronglyMeasurable
  have hZt := (S'.memLp_schemeZ (mul_le_of_le_one_left S'.hT.le t.2.2)).integrable one_le_two
  have hZs := (S'.memLp_schemeZ (mul_le_of_le_one_left S'.hT.le s.2.2)).integrable one_le_two
  have hinc := hZt.sub hZs
  have hprod : Integrable
      (fun ω ↦ H ω * (S'.schemeZ ((t : ℝ) * T) ω - S'.schemeZ ((s : ℝ) * T) ω)) P' :=
    (hinc.norm.const_mul ‖h‖).mono'
      ((hH_sm.mono (S'.filtration.le _)).aestronglyMeasurable.mul hinc.aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm _) (norm_nonneg _))
  have hcond : P'[fun ω ↦ S'.schemeZ ((t : ℝ) * T) ω - S'.schemeZ ((s : ℝ) * T) ω |
      S'.filtration ((s : ℝ) * T)] =ᵐ[P'] 0 := by
    have hmg := S'.martingale_schemeZ.1.condExp_ae_eq
      (i := ⟨(s : ℝ) * T, mul_nonneg s.2.1 S'.hT.le, mul_le_of_le_one_left S'.hT.le s.2.2⟩)
      (j := ⟨(t : ℝ) * T, mul_nonneg t.2.1 S'.hT.le, mul_le_of_le_one_left S'.hT.le t.2.2⟩)
      (mul_le_mul_of_nonneg_right hst S'.hT.le)
    have hZs_eq := condExp_of_stronglyMeasurable (S'.filtration.le _)
      (S'.stronglyAdapted_schemeZ ((s : ℝ) * T)) hZs
    filter_upwards [condExp_sub hZt hZs (S'.filtration ((s : ℝ) * T)), hmg] with ω hs hm
    change P'[S'.schemeZ ((t : ℝ) * T) - S'.schemeZ ((s : ℝ) * T) |
      S'.filtration ((s : ℝ) * T)] ω = 0
    rw [hs, Pi.sub_apply, hm, hZs_eq, sub_self]
  calc ∫ ω, (S'.schemeZ ((t : ℝ) * T) ω - S'.schemeZ ((s : ℝ) * T) ω) * H ω ∂P'
      = ∫ ω, H ω * (S'.schemeZ ((t : ℝ) * T) ω - S'.schemeZ ((s : ℝ) * T) ω) ∂P' :=
        integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    _ = ∫ ω, P'[fun ω' ↦ H ω' * (S'.schemeZ ((t : ℝ) * T) ω' - S'.schemeZ ((s : ℝ) * T) ω') |
          S'.filtration ((s : ℝ) * T)] ω ∂P' := (integral_condExp (S'.filtration.le _)).symm
    _ = ∫ ω, H ω * P'[fun ω' ↦ S'.schemeZ ((t : ℝ) * T) ω' - S'.schemeZ ((s : ℝ) * T) ω' |
          S'.filtration ((s : ℝ) * T)] ω ∂P' :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hH_sm hprod hinc)
    _ = 0 := by
        rw [integral_congr_ae (hcond.mono fun _ hω ↦ show _ = (0 : ℝ) by simp [hω]), integral_zero]

private lemma exists_right_seq_le {T_cont : Set I} (hT_cnt : T_contᶜ.Countable)
    {r : I} {b : ℕ → I} (hb_mem : ∀ l, b l ∈ T_cont) (hb_ge : ∀ l, r ≤ b l) :
    ∃ rl : ℕ → I, (∀ l, rl l ∈ T_cont) ∧ (∀ l, r ≤ rl l) ∧ (∀ l, rl l ≤ b l) ∧
      Tendsto rl atTop (𝓝 r) := by
  have hex : ∀ l : ℕ, ∃ x : I, x ∈ T_cont ∧ r ≤ x ∧ x ≤ b l ∧
      (x : ℝ) ≤ (r : ℝ) + 1 / ((l : ℝ) + 1) := fun l ↦ by
    rcases eq_or_lt_of_le (hb_ge l) with heq | hlt
    · exact ⟨b l, hb_mem l, heq.le, le_rfl,
        by rw [heq]; linarith [show (0 : ℝ) ≤ 1 / ((l : ℝ) + 1) by positivity]⟩
    · let c : ℝ := min (b l : ℝ) ((r : ℝ) + 1 / ((l : ℝ) + 1))
      have hrc : (r : ℝ) < c :=
        lt_min hlt (by linarith [show (0 : ℝ) < 1 / ((l : ℝ) + 1) by positivity])
      have hne : (Ioo (r : ℝ) c \ ((Subtype.val : I → ℝ) '' T_contᶜ)).Nonempty := by
        by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
        have hvol0 := ((hT_cnt.image _).mono h).measure_zero volume
        rw [Real.volume_Ioo] at hvol0; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hrc)).ne' hvol0
      obtain ⟨y, hy, hyn⟩ := hne
      have hyI : y ∈ I := ⟨r.2.1.trans hy.1.le, hy.2.le.trans ((min_le_left _ _).trans (b l).2.2)⟩
      exact ⟨⟨y, hyI⟩, by by_contra hnc; exact hyn ⟨⟨y, hyI⟩, hnc, rfl⟩,
        hy.1.le, hy.2.le.trans (min_le_left _ _), hy.2.le.trans (min_le_right _ _)⟩
  choose rl hmem hge hle hbd using hex
  refine ⟨rl, hmem, hge, hle, tendsto_subtype_rng.mpr (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)⟩
  filter_upwards [Metric.tendsto_nhds.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ε hε] with l hl
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hl
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (r : ℝ) ≤ (rl l : ℝ) from hge l))]
  linarith [hbd l]

section LimitMartingale

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {T : ℝ} {g₀ K : ℝ → ℝ} {ν : ℕ → ℕ}
  (hν : Tendsto ν atTop atTop) (S : ∀ k, HawkesIviScheme (P k) T g₀ K (ν k))
  {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
  {μ_lim : ProbabilityMeasure (SkorokhodD01 × SkorokhodD01)}
  (hlim : Tendsto (fun j ↦ (S (φ j)).schemePairD01Law) atTop (𝓝 μ_lim))
include hν S hφ hlim

/-- Square-integrability of `p ↦ supAbsFunctional (p.2 - p.1)` under any weak accumulation point
`μ_lim` of `(Λ^{ν_k}, N^{ν_k})`. -/
theorem memLp_supAbsFunctional_sub_limit :
    MemLp (fun p : SkorokhodD01 × SkorokhodD01 ↦ supAbsFunctional (p.2 - p.1)) 2
      (μ_lim : Measure (SkorokhodD01 × SkorokhodD01)) := by
  let g : SkorokhodD01 × SkorokhodD01 → ℝ := fun p ↦ supAbsFunctional (p.2 - p.1)
  have hg : Measurable g := continuous_supAbsFunctional.measurable.comp measurable_sub_skorokhodD01
  have hlim_g := ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt hlim
    hg ((ae_limit_Lambda_props hν S hφ hlim).mono fun _ hp ↦
      continuous_supAbsFunctional.continuousAt.comp (continuousAt_sub_of_continuous_snd hp.1))
  obtain ⟨C_Z, _, hCZ⟩ := exists_uniform_bound_schemeZ_sq (g₀ := g₀) (S 0).hT (S 0).hK_nonneg
    (S 0).hK_int
  have hpair (k : ℕ) (ω : Ω k) : g ((S k).schemeLambdaD01 ω, (S k).schemeCountD01 ω) =
      supAbsFunctional ((S k).schemeZD01 ω) := congrArg supAbsFunctional <|
    SkorokhodD01.ext fun u ↦ by
      rw [SkorokhodD01.sub_apply, (S k).schemeCountD01_apply, (S k).schemeLambdaD01_apply,
        (S k).schemeZD01_apply, (S k).schemeZ_def]
  have hm (j : ℕ) :
      Measurable (fun ω ↦ g ((S (φ j)).schemeLambdaD01 ω, (S (φ j)).schemeCountD01 ω)) :=
    hg.comp ((S (φ j)).measurable_schemeLambdaD01.prodMk (S (φ j)).measurable_schemeCountD01)
  exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable hg.aemeasurable).mp
    (memLp_id_two_and_sq_le_of_tendsto hlim_g
      (fun j ↦ by
        rw [coe_map_schemePairD01Law (S (φ j)) hg,
          memLp_map_measure_iff continuous_id.aestronglyMeasurable (hm j).aemeasurable]
        simpa [Function.comp_def, hpair] using (S (φ j)).memLp_supAbsFunctional_schemeZD01)
      (fun j ↦ by
        rw [coe_map_schemePairD01Law (S (φ j)) hg, integral_map (hm j).aemeasurable (by fun_prop)]
        simpa [Function.comp_def, hpair] using (hCZ (P (φ j)) (ν (φ j)) (S (φ j))).1)).1

/-- Orthogonality of compensated increments `((N_t - Λ_t) - (N_s - Λ_s))` to all sets in
`countFiltration01 s` for any weak accumulation point `μ_lim`. -/
theorem setIntegral_limit_compensated_eq_zero {s t : I} (hst : s ≤ t)
    {A : Set (SkorokhodD01 × SkorokhodD01)} (hA : MeasurableSet[countFiltration01 s] A) :
    ∫ p in A, ((p.2 t - p.1 t) - (p.2 s - p.1 s))
      ∂(μ_lim : Measure (SkorokhodD01 × SkorokhodD01)) = 0 := by
  let μ : Measure (SkorokhodD01 × SkorokhodD01) := μ_lim
  let D (r : I) (p : SkorokhodD01 × SkorokhodD01) : ℝ := p.2 r - p.1 r
  have hD_inc (r₁ r₂ : I) (p : SkorokhodD01 × SkorokhodD01) :
      |D r₁ p - D r₂ p| ≤ 2 * supAbsFunctional (p.2 - p.1) := by
    have ha : |D r₁ p| ≤ supAbsFunctional (p.2 - p.1) := by
      simpa [D, SkorokhodD01.sub_apply] using abs_apply_le_supAbsFunctional (p.2 - p.1) r₁
    have hb : |D r₂ p| ≤ supAbsFunctional (p.2 - p.1) := by
      simpa [D, SkorokhodD01.sub_apply] using abs_apply_le_supAbsFunctional (p.2 - p.1) r₂
    linarith [abs_sub (D r₁ p) (D r₂ p)]
  have hsup_int : Integrable (fun p : SkorokhodD01 × SkorokhodD01 ↦
      supAbsFunctional (p.2 - p.1)) μ :=
    (memLp_supAbsFunctional_sub_limit hν S hφ hlim).integrable one_le_two
  let T_cont : Set I := {u : I | ∀ᵐ p ∂μ, ContinuousAt (p.2 : I → ℝ) u} ∪ {1}
  have hT_cnt : T_contᶜ.Countable := by
    let ν₂ : Measure SkorokhodD01 := μ.map Prod.snd
    have : IsProbabilityMeasure ν₂ :=
      (Measure.isProbabilityMeasure_map_iff continuous_snd.aemeasurable).mpr inferInstance
    refine (countable_not_ae_continuousAt_eval ν₂).mono fun u hu ↦ ?_
    change ¬ ∀ᵐ (f : SkorokhodD01) ∂ν₂, ContinuousAt (⇑f) u; intro hνu
    have hmeas_u : MeasurableSet {f : SkorokhodD01 | ContinuousAt (f : I → ℝ) u} := by
      rw [show {f : SkorokhodD01 | ContinuousAt (f : I → ℝ) u} = {f | leftLimAt f u = f u} from
        Set.ext fun f ↦ continuousAt_iff_leftLimAt_eq f u]
      exact measurableSet_eq_fun (measurable_leftLimAt u) (SkorokhodD01.measurable_eval u)
    exact hu (Or.inl ((ae_map_iff continuous_snd.aemeasurable hmeas_u).mp hνu))
  have h_test_cont : ∀ {s' t' : I}, s' ≤ t' → s' ∈ T_cont → t' ∈ T_cont →
      ∀ {m : ℕ} {u : Fin m → I}, (∀ i, u i ≤ s' ∧ u i ∈ T_cont) →
        ∀ h : BoundedContinuousFunction (Fin m → ℝ) ℝ,
          ∫ p, (D t' p - D s' p) * h (fun i ↦ p.2 (u i)) ∂μ = 0 := by
    intro s' t' hst' hs' ht' m u hu h
    let Φ : SkorokhodD01 × SkorokhodD01 → ℝ := fun p ↦ (D t' p - D s' p) * h (fun i ↦ p.2 (u i))
    have hΦ_meas : Measurable Φ := ((measurable_eval_sub t').sub (measurable_eval_sub s')).mul
      (h.continuous.measurable.comp
        (measurable_pi_iff.mpr fun i ↦ (SkorokhodD01.measurable_eval (u i)).comp measurable_snd))
    have hae2 : ∀ r ∈ T_cont, ∀ᵐ p ∂μ,
        ContinuousAt (fun q : SkorokhodD01 × SkorokhodD01 ↦ q.2 r) p := fun r hr ↦ by
      rcases hr with hr | rfl
      · exact hr.mono fun _ hp ↦
          (continuousAt_eval_of_continuousAt hp).comp continuous_snd.continuousAt
      · exact ae_of_all _ fun _ ↦ (continuous_eval_one.comp continuous_snd).continuousAt
    have hΦ_cont : ∀ᵐ p ∂μ, ContinuousAt Φ p := by
      filter_upwards [ae_limit_Lambda_props hν S hφ hlim, hae2 t' ht', hae2 s' hs',
        ae_all_iff.mpr fun i ↦ hae2 (u i) (hu i).2] with p hpL ht2 hs2 hu2
      exact ((ht2.sub ((continuousAt_eval_of_continuousAt hpL.1.continuousAt).comp
        continuous_fst.continuousAt)).sub (hs2.sub ((continuousAt_eval_of_continuousAt
          hpL.1.continuousAt).comp continuous_fst.continuousAt))).mul
        (h.continuous.continuousAt.comp (continuousAt_pi.mpr hu2))
    obtain ⟨C_Z, _, hCZ⟩ := exists_uniform_bound_schemeZ_sq (g₀ := g₀) (S 0).hT (S 0).hK_nonneg
      (S 0).hK_int
    have hΦ_bd : ∀ k ω, |Φ ((S k).schemeLambdaD01 ω, (S k).schemeCountD01 ω)| ≤
        2 * ‖h‖ * supAbsFunctional ((S k).schemeZD01 ω) := fun k ω ↦ by
      have hsub (r : I) : D r ((S k).schemeLambdaD01 ω, (S k).schemeCountD01 ω) =
          (S k).schemeZD01 ω r := by
        dsimp only [D]; rw [(S k).schemeCountD01_apply, (S k).schemeLambdaD01_apply,
          (S k).schemeZD01_apply, (S k).schemeZ_def]
      dsimp only [Φ]; rw [hsub t', hsub s', abs_mul]
      have h1 : |(S k).schemeZD01 ω t' - (S k).schemeZD01 ω s'| ≤
          2 * supAbsFunctional ((S k).schemeZD01 ω) := by
        linarith [abs_sub ((S k).schemeZD01 ω t') ((S k).schemeZD01 ω s'),
          abs_apply_le_supAbsFunctional ((S k).schemeZD01 ω) t',
          abs_apply_le_supAbsFunctional ((S k).schemeZD01 ω) s']
      have h2 : |h (fun i ↦ (S k).schemeCountD01 ω (u i))| ≤ ‖h‖ := by
        simpa [Real.norm_eq_abs] using h.norm_coe_le_norm _
      nlinarith [abs_nonneg ((S k).schemeZD01 ω t' - (S k).schemeZD01 ω s'),
        abs_nonneg (h (fun i ↦ (S k).schemeCountD01 ω (u i))), norm_nonneg h,
        supAbsFunctional_nonneg ((S k).schemeZD01 ω)]
    have hm (j : ℕ) :
        Measurable (fun ω ↦ Φ ((S (φ j)).schemeLambdaD01 ω, (S (φ j)).schemeCountD01 ω)) :=
      hΦ_meas.comp ((S (φ j)).measurable_schemeLambdaD01.prodMk (S (φ j)).measurable_schemeCountD01)
    have hΦ_L2 (j : ℕ) :
        MemLp (fun ω ↦ Φ ((S (φ j)).schemeLambdaD01 ω, (S (φ j)).schemeCountD01 ω)) 2 (P (φ j)) :=
      ((S (φ j)).memLp_supAbsFunctional_schemeZD01.const_mul (2 * ‖h‖)).mono'
        (hm j).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hΦ_bd (φ j) ω)
    have htend := (tendsto_integral_of_tendsto_of_bdd_L2
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt hlim
        hΦ_meas hΦ_cont)
      (fun j ↦ by
        rw [coe_map_schemePairD01Law (S (φ j)) hΦ_meas,
          memLp_map_measure_iff continuous_id.aestronglyMeasurable (hm j).aemeasurable]
        exact hΦ_L2 j)
      (B := 4 * ‖h‖ ^ 2 * C_Z) (fun j ↦ by
        rw [coe_map_schemePairD01Law (S (φ j)) hΦ_meas,
          integral_map (hm j).aemeasurable (by fun_prop)]
        have hmo := integral_mono (hΦ_L2 j).integrable_sq
          ((S (φ j)).memLp_supAbsFunctional_schemeZD01.integrable_sq.const_mul (4 * ‖h‖ ^ 2))
          fun ω ↦ by
            have hb := hΦ_bd (φ j) ω
            have hsq : (Φ ((S (φ j)).schemeLambdaD01 ω, (S (φ j)).schemeCountD01 ω)) ^ 2 ≤
                (2 * ‖h‖ * supAbsFunctional ((S (φ j)).schemeZD01 ω)) ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (Φ ((S (φ j)).schemeLambdaD01 ω,
                (S (φ j)).schemeCountD01 ω)), mul_nonneg (by positivity : 0 ≤ 2 * ‖h‖)
                  (supAbsFunctional_nonneg ((S (φ j)).schemeZD01 ω))]
            linarith [show (2 * ‖h‖ * supAbsFunctional ((S (φ j)).schemeZD01 ω)) ^ 2 =
              4 * ‖h‖ ^ 2 * (supAbsFunctional ((S (φ j)).schemeZD01 ω)) ^ 2 by ring]
        rw [integral_const_mul] at hmo
        exact hmo.trans (mul_le_mul_of_nonneg_left (hCZ (P (φ j)) (ν (φ j)) (S (φ j))).1
          (by positivity)))).2
    have hlim_zero : ∫ x, x ∂((μ_lim.map Φ : ProbabilityMeasure ℝ) : Measure ℝ) = 0 :=
      tendsto_nhds_unique htend (tendsto_const_nhds.congr fun j ↦ Eq.symm <| by
        rw [coe_map_schemePairD01Law (S (φ j)) hΦ_meas,
          integral_map (hm j).aemeasurable (by fun_prop)]
        have heq : (fun ω ↦ Φ ((S (φ j)).schemeLambdaD01 ω, (S (φ j)).schemeCountD01 ω)) =
            fun ω ↦ ((S (φ j)).schemeZ ((t' : ℝ) * T) ω - (S (φ j)).schemeZ ((s' : ℝ) * T) ω) *
              h (fun i ↦ (S (φ j)).schemeCount ((u i : ℝ) * T) ω) := by
          ext ω; simp only [Φ, D, (S (φ j)).schemeCountD01_apply, (S (φ j)).schemeLambdaD01_apply,
            (S (φ j)).schemeZ_def]
        rw [heq]; exact scheme_martingale_test_eq_zero (S (φ j)) hst' (fun i ↦ (hu i).1) h)
    rwa [ProbabilityMeasure.toMeasure_map, integral_map hΦ_meas.aemeasurable (by fun_prop)] at
      hlim_zero
  have h_test_all : ∀ {m : ℕ} {u : Fin m → I}, (∀ i, u i ≤ s) →
      ∀ h : BoundedContinuousFunction (Fin m → ℝ) ℝ,
        ∫ p, (D t p - D s p) * h (fun i ↦ p.2 (u i)) ∂μ = 0 := by
    intro m u hu h
    obtain ⟨sl, hsl_mem, hsl_ge, _, hsl_tend⟩ :=
      exists_right_seq_le hT_cnt (r := s) (b := fun _ ↦ 1) (fun _ ↦ Or.inr rfl) (fun _ ↦ s.2.2)
    obtain ⟨tl', htl'_mem, htl'_ge, _, htl'_tend⟩ :=
      exists_right_seq_le hT_cnt (r := t) (b := fun _ ↦ 1) (fun _ ↦ Or.inr rfl) (fun _ ↦ t.2.2)
    let tl (l : ℕ) : I := max (sl l) (tl' l)
    have htl_mem (l : ℕ) : tl l ∈ T_cont := by
      dsimp only [tl]; rcases le_total (sl l) (tl' l) with hle | hle
      · rw [max_eq_right hle]; exact htl'_mem l
      · rw [max_eq_left hle]; exact hsl_mem l
    have htl_tend : Tendsto tl atTop (𝓝 t) := by
      have := hsl_tend.max htl'_tend; rwa [max_eq_right hst] at this
    choose ul hul_mem hul_ge hul_le hul_tend using
      fun i : Fin m ↦ exists_right_seq_le hT_cnt hsl_mem (fun l ↦ (hu i).trans (hsl_ge l))
    have hdct := tendsto_integral_of_dominated_convergence
      (fun p : SkorokhodD01 × SkorokhodD01 ↦ (2 * ‖h‖) * supAbsFunctional (p.2 - p.1))
      (fun l ↦ (((measurable_eval_sub (tl l)).sub (measurable_eval_sub (sl l))).mul
        (h.continuous.measurable.comp (measurable_pi_iff.mpr fun i ↦
          (SkorokhodD01.measurable_eval (ul i l)).comp measurable_snd))).aestronglyMeasurable)
      (hsup_int.const_mul (2 * ‖h‖))
      (fun l ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
        rw [abs_mul]
        have h1 := hD_inc (tl l) (sl l) p
        have h2 : |h (fun i ↦ p.2 (ul i l))| ≤ ‖h‖ := by
          simpa [Real.norm_eq_abs] using h.norm_coe_le_norm _
        nlinarith [abs_nonneg (D (tl l) p - D (sl l) p), abs_nonneg (h (fun i ↦ p.2 (ul i l))),
          norm_nonneg h, supAbsFunctional_nonneg (p.2 - p.1)])
      (ae_of_all _ fun p ↦
        (((tendsto_of_ge_cadlag' p.2 (fun l ↦ (htl'_ge l).trans (le_max_right _ _)) htl_tend).sub
          (tendsto_of_ge_cadlag' p.1 (fun l ↦ (htl'_ge l).trans (le_max_right _ _)) htl_tend)).sub
          ((tendsto_of_ge_cadlag' p.2 hsl_ge hsl_tend).sub
            (tendsto_of_ge_cadlag' p.1 hsl_ge hsl_tend))).mul
          (h.continuous.continuousAt.tendsto.comp
            (tendsto_pi_nhds.mpr fun i ↦ tendsto_of_ge_cadlag' p.2 (hul_ge i) (hul_tend i))))
    exact tendsto_nhds_unique hdct (tendsto_const_nhds.congr fun l ↦
      (h_test_cont (le_max_left (sl l) (tl' l)) (hsl_mem l) (htl_mem l)
        (fun i ↦ ⟨hul_le i l, hul_mem i l⟩) h).symm)
  have hf_int : Integrable (fun p ↦ D t p - D s p) μ := (hsup_int.const_mul 2).mono'
    ((measurable_eval_sub t).sub (measurable_eval_sub s)).aestronglyMeasurable
    (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hD_inc t s p)
  let 𝒞 : Set (Set (SkorokhodD01 × SkorokhodD01)) :=
    {B | ∃ (m : ℕ) (u : Fin m → I) (a : Fin m → ℝ),
      (∀ i, u i ≤ s) ∧ B = ⋂ i : Fin m, {p | p.2 (u i) ≤ a i}}
  have h𝒞_pi : IsPiSystem 𝒞 := by
    rintro _ ⟨m₁, u₁, a₁, hu₁, rfl⟩ _ ⟨m₂, u₂, a₂, hu₂, rfl⟩ _
    refine ⟨m₁ + m₂, Fin.append u₁ u₂, Fin.append a₁ a₂,
      Fin.addCases (fun i ↦ by simpa using hu₁ i) (fun j ↦ by simpa using hu₂ j), ?_⟩
    ext p; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ Fin.addCases (fun i ↦ by simpa using h1 i) (fun j ↦ by simpa using h2 j),
      fun h ↦ ⟨fun i ↦ by simpa using h (Fin.castAdd m₂ i),
        fun j ↦ by simpa using h (Fin.natAdd m₁ j)⟩⟩
  have h𝒞_gen : countFiltration01 s = MeasurableSpace.generateFrom 𝒞 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [countFiltration01_apply]; refine iSup₂_le fun u hu ↦ ?_
      rw [show (inferInstance : MeasurableSpace ℝ) = borel ℝ from BorelSpace.measurable_eq,
        borel_eq_generateFrom_Iic, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨1, fun _ ↦ u, fun _ ↦ a, fun _ ↦ hu, by ext p; simp⟩
    · rintro _ ⟨m, u, a, hu, rfl⟩
      exact MeasurableSet.iInter fun i ↦
        measurableSet_Iic.preimage (measurable_eval_countFiltration01 (hu i))
  have h𝒞_zero : ∀ B ∈ 𝒞, ∫ p in B, (D t p - D s p) ∂μ = 0 := by
    rintro _ ⟨m, u, a, hu, rfl⟩
    let B : Set (SkorokhodD01 × SkorokhodD01) := ⋂ i : Fin m, {p | p.2 (u i) ≤ a i}
    have hB_meas : MeasurableSet B := MeasurableSet.iInter fun i ↦
      measurableSet_Iic.preimage ((SkorokhodD01.measurable_eval (u i)).comp measurable_snd)
    let ramp (l : ℕ) (x : Fin m → ℝ) : ℝ :=
      ∏ i : Fin m, max 0 (min 1 (1 - (l : ℝ) * (x i - a i)))
    have hramp_nn (l : ℕ) (x : Fin m → ℝ) : 0 ≤ ramp l x :=
      Finset.prod_nonneg fun _ _ ↦ le_max_left 0 _
    have hramp_le1 (l : ℕ) (x : Fin m → ℝ) : ramp l x ≤ 1 := by
      have h : ∀ s : Finset (Fin m), ∏ i ∈ s, max 0 (min 1 (1 - (l : ℝ) * (x i - a i))) ≤ 1 :=
        fun s ↦ Finset.induction_on s (by simp) fun i s hi ih ↦ by
          rw [Finset.prod_insert hi]
          exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ le_max_left 0 _)
            (max_le zero_le_one (min_le_left 1 _))).trans ih
      exact h Finset.univ
    let h_l (l : ℕ) : BoundedContinuousFunction (Fin m → ℝ) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨ramp l, by fun_prop⟩ 1 fun x y ↦ by
        rw [Real.dist_eq, abs_le]; dsimp only [ContinuousMap.coe_mk]
        constructor <;> linarith [hramp_nn l x, hramp_le1 l x, hramp_nn l y, hramp_le1 l y]
    have hdct := tendsto_integral_of_dominated_convergence (fun p ↦ |D t p - D s p|)
      (fun l ↦ hf_int.aestronglyMeasurable.mul (((h_l l).continuous.measurable.comp
        (measurable_pi_iff.mpr fun i ↦
          (SkorokhodD01.measurable_eval (u i)).comp measurable_snd)).aestronglyMeasurable))
      hf_int.abs
      (fun l ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Pi.mul_apply, Function.comp_apply]
        change |(D t p - D s p) * ramp l (fun i ↦ p.2 (u i))| ≤ _
        rw [abs_mul, abs_of_nonneg (hramp_nn l _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hramp_le1 l _))
      (ae_of_all _ fun p ↦ by
        change Tendsto (fun l ↦ (D t p - D s p) * ramp l (fun i ↦ p.2 (u i))) atTop
          (𝓝 ((D t p - D s p) * B.indicator 1 p))
        refine tendsto_const_nhds.mul ?_
        by_cases hp : p ∈ B
        · rw [Set.indicator_of_mem hp, Pi.one_apply]
          refine tendsto_const_nhds.congr fun l ↦ (Finset.prod_eq_one fun i _ ↦ ?_).symm
          have hi : p.2 (u i) ≤ a i := by simpa [B] using Set.mem_iInter.mp hp i
          rw [min_eq_left (by nlinarith [Nat.cast_nonneg (α := ℝ) l]), max_eq_right zero_le_one]
        · rw [Set.indicator_of_notMem hp]
          simp only [B, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_le] at hp
          obtain ⟨i₀, hi₀⟩ := hp; obtain ⟨L, hL⟩ := exists_nat_gt (1 / (p.2 (u i₀) - a i₀))
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨L, fun l hl ↦ ?_⟩)
          have hle0 : 1 - (l : ℝ) * (p.2 (u i₀) - a i₀) ≤ 0 := by
            have := hL.trans_le (Nat.cast_le.mpr hl)
            rw [div_lt_iff₀ (sub_pos.mpr hi₀)] at this; linarith
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
            (by rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0])).symm)
    rw [← integral_indicator hB_meas]
    exact (integral_congr_ae (ae_of_all _ fun p ↦ by
      by_cases hp : p ∈ B <;> simp [Set.indicator, hp])).trans
      (tendsto_nhds_unique hdct (tendsto_const_nhds.congr fun l ↦ (h_test_all hu (h_l l)).symm))
  have huniv_zero := h𝒞_zero Set.univ ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by ext p; simp⟩
  refine MeasurableSpace.induction_on_inter h𝒞_gen h𝒞_pi (by simp) h𝒞_zero
    (fun B hB hB_zero ↦ by
      have hadd := integral_add_compl (countFiltration01.le s B hB) hf_int
      rw [hB_zero, zero_add] at hadd; rw [hadd, ← setIntegral_univ, huniv_zero])
    (fun f hdisj hf_meas hf_zero ↦ by
      rw [integral_iUnion (fun n ↦ countFiltration01.le s _ (hf_meas n)) hdisj
        hf_int.integrableOn]
      rw [tsum_congr hf_zero, tsum_zero]) A hA

private lemma integrable_limit_compensated (r : I) :
    Integrable (fun p : SkorokhodD01 × SkorokhodD01 ↦ p.2 r - p.1 r) (μ_lim : Measure _) :=
  ((memLp_supAbsFunctional_sub_limit hν S hφ hlim).integrable one_le_two).mono'
    (measurable_eval_sub r).aestronglyMeasurable
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; simpa [SkorokhodD01.sub_apply] using
        abs_apply_le_supAbsFunctional (p.2 - p.1) r)

/-- Conditional expectation martingale identity for `N - Λ` with respect to the raw filtration
`countFiltration01`: `𝔼[N_t - Λ_t | ℱ^N_s] = N_s - Λ_s` a.s. for all `s ≤ t`. -/
theorem condExp_limit_compensated {s t : I} (hst : s ≤ t) :
    (μ_lim : Measure _)[fun p : SkorokhodD01 × SkorokhodD01 ↦ p.2 t - p.1 t |
      countFiltration01 s] =ᵐ[(μ_lim : Measure _)] fun p ↦ p.2 s - p.1 s := by
  let g : SkorokhodD01 × SkorokhodD01 → ℝ := fun p ↦ p.2 s - volterraComp T g₀ K s p
  have hg_ae : g =ᵐ[(μ_lim : Measure _)] fun p ↦ p.2 s - p.1 s :=
    (ae_limit_volterra hν S hφ hlim).mono fun p hp ↦ by
      dsimp only [g]; rw [volterraComp_def, ← hp s]
  have hg_sm := ((measurable_eval_countFiltration01 le_rfl).sub
    (measurable_volterraComp_countFiltration01 (S 0).hT (g₀ := g₀)
      (S 0).hK_int s)).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq (countFiltration01.le s)
    (integrable_limit_compensated hν S hφ hlim t)
    (fun _ _ _ ↦ ((integrable_limit_compensated hν S hφ hlim s).congr hg_ae.symm).integrableOn)
    (fun A hA _ ↦ ?_) hg_sm.aestronglyMeasurable).symm.trans hg_ae
  have h0 := setIntegral_limit_compensated_eq_zero hν S hφ hlim hst hA
  rw [integral_sub (integrable_limit_compensated hν S hφ hlim t).integrableOn
    (integrable_limit_compensated hν S hφ hlim s).integrableOn, sub_eq_zero] at h0
  rw [setIntegral_congr_ae (countFiltration01.le s A hA) (hg_ae.mono fun _ h _ ↦ h), ← h0]

/-- **Part (iv) of Lemma 5.8 (raw filtration)**:
the compensated process `p ↦ p.2 t - volterraComp T g₀ K t p` (which equals `p.2 t - p.1 t`
`μ_lim`-a.s. for all `t ∈ [0, 1]`) is a `Martingale` with respect to `countFiltration01`. -/
theorem martingale_limit_compensated_volterra :
    Martingale (fun t : I ↦ fun p : SkorokhodD01 × SkorokhodD01 ↦
        p.2 t - volterraComp T g₀ K t p)
      countFiltration01 (μ_lim : Measure (SkorokhodD01 × SkorokhodD01)) :=
  ⟨fun t ↦ ((measurable_eval_countFiltration01 le_rfl).sub
      (measurable_volterraComp_countFiltration01 (S 0).hT (S 0).hK_int t)).stronglyMeasurable,
    fun s t hst ↦ (condExp_congr_ae ((ae_limit_volterra hν S hφ hlim).mono fun p hp ↦ by
        dsimp only; rw [volterraComp_def, ← hp t])).trans
      ((condExp_limit_compensated hν S hφ hlim hst).trans
        ((ae_limit_volterra hν S hφ hlim).mono fun p hp ↦ by
          dsimp only; rw [volterraComp_def, ← hp s]))⟩

/-- **Part (iv) of Lemma 5.8 (`main.tex` L1226)**:
`N - Λ` is a `Martingale` with respect to the `μ_lim`-null-augmented filtration generated by `N`
(`countFiltration01.ambientNullAugmentation μ_lim`). -/
theorem martingale_limit_compensated :
    Martingale (fun t : I ↦ fun p : SkorokhodD01 × SkorokhodD01 ↦ p.2 t - p.1 t)
      (countFiltration01.ambientNullAugmentation (μ_lim : Measure _))
      (μ_lim : Measure (SkorokhodD01 × SkorokhodD01)) := by
  have hmg_v := martingale_limit_compensated_volterra hν S hφ hlim
  refine ⟨fun t ↦ (Adapted.ambientNullAugmentation_of_ae_eq
      (ℱ := countFiltration01) (P := (μ_lim : Measure _))
      (X := fun t p ↦ p.2 t - volterraComp T g₀ K t p) (Y := fun t p ↦ p.2 t - p.1 t)
      (fun t ↦ (hmg_v.stronglyAdapted t).measurable) (fun t ↦ measurable_eval_sub t)
      (fun t ↦ (ae_limit_volterra hν S hφ hlim).mono fun p hp ↦ by
        dsimp only; rw [volterraComp_def, ← hp t]) t).stronglyMeasurable,
    fun s t hst ↦ ?_⟩
  have hint_t := integrable_limit_compensated hν S hφ hlim t
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    ((countFiltration01.ambientNullAugmentation (μ_lim : Measure _)).le s) hint_t
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
    (stronglyMeasurable_condExp.mono (countFiltration01.le_ambientNullAugmentation
      (μ_lim : Measure _) s)).aestronglyMeasurable).symm.trans
    (condExp_limit_compensated hν S hφ hlim hst)
  obtain ⟨_, B, hB, hAB⟩ := (countFiltration01.measurableSet_ambientNullAugmentation_iff
    (μ_lim : Measure _) s A).mp hA
  rw [setIntegral_congr_set hAB, setIntegral_condExp (countFiltration01.le s) hint_t hB,
    ← setIntegral_congr_set hAB]

end LimitMartingale

end PartIV

end Papers.arxiv_2511_13554
