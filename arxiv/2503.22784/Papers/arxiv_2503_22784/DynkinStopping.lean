module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Lambert, Emmanuel Schertzer, Yannic
   Wenzel, "Geometry and stability of species complexes: larger species speciate less often",
   arXiv:2503.22784 (v3), https://arxiv.org/abs/2503.22784. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2503_22784.DynkinMartingale

import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Martingale.MaximalInequality.L2
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Doob $L^2$ Maximal Inequality and Bounded Optional Stopping for Dynkin Martingales

Establishes dyadic grid approximation of the running supremum of `dynkinMartingale`, the
continuous-time Doob $L^2$ maximal inequality `integral_sq_sup_dynkinMartingale_le`, and the
bounded optional stopping quadratic-variation isometry
`integral_sq_stoppedValue_dynkinMartingale_sub_eq` on `CtmcSample (Fintype.card S)`.

## Main declarations

* `Papers.«arxiv-2503.22784».stronglyMeasurable_sup_abs_dynkinMartingale`
* `Papers.«arxiv-2503.22784».integral_sq_sup_dynkinMartingale_le`
* `Papers.«arxiv-2503.22784».integral_sq_stoppedValue_dynkinMartingale_sub_eq`
* `Papers.«arxiv-2503.22784».stoppedValue_dynkinQuadVar_sub_le`
* `Papers.«arxiv-2503.22784».integrable_stoppedValue_dynkinMartingale_sub_sq`

## Source correspondence

- `main.tex` (`arXiv:2503.22784v3`):
  - Supporting martingale maximal and stopping-time estimates for Lemma `\label{ConvQuadVar}` and
    Lemma `\label{CorConvSub}` in SI Section `\label{chap:master_eq_part}`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2503_22784

section DyadicSupremumAndStopping

private lemma integrable_of_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {C : ℝ} (hsm : StronglyMeasurable f) (hb : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hsm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)

private noncomputable def dyadicGridPt (T : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  min T ((k : ℝ≥0) * T / (2 : ℝ≥0) ^ n)

private lemma monotone_dyadicGridPt (T : ℝ≥0) (n : ℕ) : Monotone (dyadicGridPt T n) :=
  fun _ _ hij ↦ min_le_min le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) zero_le)

private lemma dyadicGridPt_pow (T : ℝ≥0) (n : ℕ) : dyadicGridPt T n (2 ^ n) = T := by
  dsimp only [dyadicGridPt]
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ T (pow_ne_zero n (by norm_num)), min_self]

private lemma tendsto_partialSups_dynkinMartingale {S : Type*} [Fintype S] (q : S → S → ℝ)
    (g : S → ℝ) (T : ℝ≥0) (ω : CtmcSample (Fintype.card S)) :
    Tendsto (fun n : ℕ ↦ partialSups
        (fun k ω' ↦ |dynkinMartingale q g (dyadicGridPt T n k) ω'|) (2 ^ n) ω)
      atTop (𝓝 (⨆ t : Iic T, |dynkinMartingale q g t.1 ω|)) := by
  let M := dynkinMartingale q g; let S_sup : ℝ := ⨆ t : Iic T, |M t.1 ω|
  let S_n (n : ℕ) : ℝ := partialSups (fun k ↦ |M (dyadicGridPt T n k) ω|) (2 ^ n)
  have hbdd : BddAbove (Set.range fun t : Iic T ↦ |M t.1 ω|) :=
    ⟨2 * (∑ x : S, |g x|) + (T : ℝ) * ∑ x : S, |ProbabilityTheory.jumpGenerator q g x|, by
      rintro _ ⟨t, rfl⟩; exact (abs_dynkinMartingale_le q g t.1 ω).trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr t.2)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) _)⟩
  have hmono : Monotone S_n := monotone_nat_of_le_succ fun n ↦
    partialSups_le _ _ _ fun k _ ↦ by
      rw [show dyadicGridPt T n k = dyadicGridPt T (n + 1) (2 * k) by
        dsimp only [dyadicGridPt]; congr 1
        rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ', mul_assoc,
          mul_div_mul_left _ _ (by norm_num : (2 : ℝ≥0) ≠ 0)]]
      exact le_partialSups_of_le (fun j ↦ |M (dyadicGridPt T (n + 1) j) ω|)
        (by rw [pow_succ']; omega)
  have hle_sup (n : ℕ) : S_n n ≤ S_sup :=
    partialSups_le _ _ _ fun k _ ↦ le_ciSup hbdd ⟨dyadicGridPt T n k, min_le_left _ _⟩
  have hsup_eq : (⨆ n : ℕ, S_n n) = S_sup := by
    refine le_antisymm (ciSup_le hle_sup) (ciSup_le fun ⟨t, ht⟩ ↦ ?_)
    have hbdd_n : BddAbove (Set.range S_n) := ⟨S_sup, by rintro _ ⟨n, rfl⟩; exact hle_sup n⟩
    rcases eq_or_lt_of_le (zero_le (a := T)) with hT0 | hT_pos
    · have ht0 : t = 0 := le_antisymm (show t ≤ 0 from hT0 ▸ ht) zero_le
      refine le_trans ?_ (le_ciSup hbdd_n 0)
      simpa only [S_n, dyadicGridPt, ht0, Nat.cast_zero, zero_mul, zero_div,
        min_eq_right zero_le] using
        le_partialSups_of_le (fun j ↦ |M (dyadicGridPt T 0 j) ω|) (Nat.zero_le (2 ^ 0))
    · let k_n (n : ℕ) : ℕ := ⌈t * (2 : ℝ≥0) ^ n / T⌉₊
      have hkn_le (n : ℕ) : k_n n ≤ 2 ^ n := Nat.ceil_le.mpr (by
        rw [div_le_iff₀ hT_pos, Nat.cast_pow, Nat.cast_ofNat, mul_comm ((2 : ℝ≥0) ^ n)]
        exact mul_le_mul_of_nonneg_right ht zero_le)
      have hge (n : ℕ) : t ≤ dyadicGridPt T n (k_n n) :=
        le_min ht ((le_div_iff₀ (pow_pos (by norm_num) n)).mpr
          ((div_le_iff₀ hT_pos).mp (Nat.le_ceil _)))
      have hle_add (n : ℕ) : dyadicGridPt T n (k_n n) ≤ t + T / (2 : ℝ≥0) ^ n := by
        refine (min_le_right _ _).trans ?_
        rw [div_le_iff₀ (pow_pos (by norm_num) n), add_mul,
          div_mul_cancel₀ T (pow_ne_zero n (by norm_num))]
        have h2 := mul_le_mul_of_nonneg_right
          (Nat.ceil_lt_add_one (zero_le (a := t * (2 : ℝ≥0) ^ n / T))).le (zero_le (a := T))
        rwa [add_mul, one_mul, div_mul_cancel₀ _ hT_pos.ne'] at h2
      have hup : Tendsto (fun n : ℕ ↦ t + T / (2 : ℝ≥0) ^ n) atTop (𝓝 t) := by
        simpa [div_eq_mul_inv, inv_pow] using tendsto_const_nhds.add
          (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ≥0) ≤ 2⁻¹) (by norm_num : (2 : ℝ≥0)⁻¹ < 1)))
      have hgrid_tend : Tendsto (fun n : ℕ ↦ dyadicGridPt T n (k_n n)) atTop (𝓝[≥] t) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hge hle_add)
          (Eventually.of_forall hge)
      have hrc := continuousWithinAt_Ioi_iff_Ici.mp (isRightContinuous_dynkinMartingale q g ω t)
      exact le_of_tendsto ((continuous_abs.continuousAt.tendsto.comp hrc.tendsto).comp hgrid_tend)
        (Eventually.of_forall fun n ↦
          (le_partialSups_of_le (fun j ↦ |M (dyadicGridPt T n j) ω|) (hkn_le n)).trans
            (le_ciSup hbdd_n n))
  have hpi :
      (fun n : ℕ ↦ partialSups (fun k ω' ↦ |M (dyadicGridPt T n k) ω'|) (2 ^ n) ω) = S_n := by
    ext n; dsimp only [S_n]; rw [partialSups_apply, partialSups_apply]; simp [Finset.sup'_apply]
  change Tendsto (fun n : ℕ ↦ partialSups (fun k ω' ↦ |M (dyadicGridPt T n k) ω'|) (2 ^ n) ω)
    atTop (𝓝 S_sup)
  rw [hpi, ← hsup_eq]
  exact tendsto_atTop_ciSup hmono ⟨S_sup, by rintro _ ⟨n, rfl⟩; exact hle_sup n⟩

/-- Strong measurability of the running supremum `ω ↦ ⨆ t : Iic T, |dynkinMartingale q g t.1 ω|`. -/
theorem stronglyMeasurable_sup_abs_dynkinMartingale {S : Type*} [Fintype S]
    (q : S → S → ℝ) (g : S → ℝ) (T : ℝ≥0) :
    StronglyMeasurable[ctmcFiltration (Fintype.card S) T]
      (fun ω ↦ ⨆ t : Iic T, |dynkinMartingale q g t.1 ω|) := by
  let ℱ := ctmcFiltration (Fintype.card S); let _ : MeasurableSpace (CtmcSample _) := ℱ T
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ ?_)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_partialSups_dynkinMartingale q g T ω)
  change StronglyMeasurable (partialSups
    (fun k ω' ↦ |dynkinMartingale q g (dyadicGridPt T n k) ω'|) (2 ^ n))
  rw [partialSups_apply]; exact Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg) fun k _ ↦
    continuous_abs.comp_stronglyMeasurable
      ((stronglyAdapted_dynkinMartingale q g (dyadicGridPt T n k)).mono (ℱ.mono (min_le_left _ _)))

/-- Extraction of `ℝ≥0` bounds from `WithTop ℝ≥0` inequalities `u ≤ (T : WithTop ℝ≥0)`. -/
theorem untopA_le_of_le_coe {u : WithTop ℝ≥0} {T : ℝ≥0} (hu : u ≤ (T : WithTop ℝ≥0)) :
    u.untopA ≤ T := by
  cases u with
  | top => exact absurd hu (WithTop.not_top_le_coe T)
  | coe r => simpa only [WithTop.untopA, WithTop.untopD_coe] using WithTop.coe_le_coe.mp hu

/-- Monotonicity of `WithTop.untopA` on elements bounded by `(T : WithTop ℝ≥0)`. -/
theorem untopA_mono_of_le_coe {u v : WithTop ℝ≥0} {T : ℝ≥0}
    (huv : u ≤ v) (hv : v ≤ (T : WithTop ℝ≥0)) : u.untopA ≤ v.untopA := by
  cases v with
  | top => exact absurd hv (WithTop.not_top_le_coe T)
  | coe r =>
    cases u with
    | top => exact absurd huv (WithTop.not_top_le_coe r)
    | coe s => simpa only [WithTop.untopA, WithTop.untopD_coe] using WithTop.coe_le_coe.mp huv

/-- Increment bound `(v.untopA : ℝ) - (u.untopA : ℝ) ≤ (δ : ℝ)` when `u ≤ v ≤ u + δ` and `v ≤ T`. -/
theorem coe_untopA_sub_le_of_le_add {u v : WithTop ℝ≥0} {T δ : ℝ≥0}
    (hu_le : u ≤ v) (huv : v ≤ u + (δ : WithTop ℝ≥0)) (hv : v ≤ (T : WithTop ℝ≥0)) :
    (v.untopA : ℝ) - (u.untopA : ℝ) ≤ (δ : ℝ) := by
  cases v with
  | top => exact absurd hv (WithTop.not_top_le_coe T)
  | coe r =>
    cases u with
    | top => exact absurd hu_le (WithTop.not_top_le_coe r)
    | coe s =>
      rw [← WithTop.coe_add, WithTop.coe_le_coe] at huv
      have h1 : (r : ℝ) ≤ (s : ℝ) + (δ : ℝ) := by exact_mod_cast huv
      simpa only [WithTop.untopA, WithTop.untopD_coe] using sub_le_iff_le_add'.mpr h1

/-- Pathwise bound on `stoppedValue (dynkinQuadVar q g) σ ω - stoppedValue (dynkinQuadVar q g) τ ω`
when `τ ≤ σ ≤ τ + δ`, `σ ≤ T`, and the carré du champ integrand is bounded by `C ≥ 0`. -/
theorem stoppedValue_dynkinQuadVar_sub_le {S : Type*} [Fintype S]
    (q : S → S → ℝ) (g : S → ℝ) {C : ℝ} (hC_nn : 0 ≤ C)
    (hq : ProbabilityTheory.HasNonnegOffDiag q)
    (hV_le : ∀ x : S, ∑ y : S, q x y * (g y - g x) ^ 2 ≤ C)
    {T δ : ℝ≥0} {τ σ : CtmcSample (Fintype.card S) → WithTop ℝ≥0}
    (hτ_le : ∀ ω, τ ω ≤ σ ω) (hσ_le : ∀ ω, σ ω ≤ (T : WithTop ℝ≥0))
    (hδ : ∀ ω, σ ω ≤ τ ω + (δ : WithTop ℝ≥0)) (ω : CtmcSample (Fintype.card S)) :
    stoppedValue (dynkinQuadVar q g) σ ω - stoppedValue (dynkinQuadVar q g) τ ω ≤ (δ : ℝ) * C := by
  change dynkinQuadVar q g (σ ω).untopA ω - dynkinQuadVar q g (τ ω).untopA ω ≤ (δ : ℝ) * C
  have hle : ((τ ω).untopA : ℝ) ≤ ((σ ω).untopA : ℝ) :=
    NNReal.coe_le_coe.mpr (untopA_mono_of_le_coe (hτ_le ω) (hσ_le ω))
  have hsub := coe_untopA_sub_le_of_le_add (hτ_le ω) (hδ ω) (hσ_le ω)
  let V : S → ℝ := fun x ↦ ∑ y : S, q x y * (g y - g x) ^ 2
  have hV_nn (x : S) : 0 ≤ V x := Finset.sum_nonneg fun y _ ↦ by
    by_cases hyx : y = x
    · subst hyx; simp
    · exact mul_nonneg (hq (Ne.symm hyx)) (sq_nonneg _)
  rw [dynkinQuadVar_sub, intervalIntegral.integral_of_le hle]
  have : IsFiniteMeasure (volume.restrict (Ioc ((τ ω).untopA : ℝ) ((σ ω).untopA : ℝ))) :=
    ⟨by simp⟩
  calc ∫ u in Ioc ((τ ω).untopA : ℝ) ((σ ω).untopA : ℝ), V (ctmcPath S u.toNNReal ω)
      ≤ ‖∫ u in Ioc ((τ ω).untopA : ℝ) ((σ ω).untopA : ℝ), V (ctmcPath S u.toNNReal ω)‖ :=
        Real.le_norm_self _
    _ ≤ C * (volume.restrict (Ioc ((τ ω).untopA : ℝ) ((σ ω).untopA : ℝ))).real Set.univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hV_nn _)]; exact hV_le _)
    _ = (((σ ω).untopA : ℝ) - ((τ ω).untopA : ℝ)) * C := by
        simp [Real.volume_real_Ioc_of_le hle, mul_comm]
    _ ≤ (δ : ℝ) * C := mul_le_mul_of_nonneg_right hsub hC_nn

section DoobStoppingTheorems

variable {S : Type*} [Fintype S] [DecidableEq S]
  (ν : S → ℝ) (hν_nn : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x = 1)
  (q : S → S → ℝ) (hq : ProbabilityTheory.HasNonnegOffDiag q)
  {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ x : S, ∑ y ∈ Finset.univ.erase x, q x y ≤ Λ)

/-- **Continuous-time Doob $L^2$ maximal inequality** for Dynkin's martingale:
`𝔼[(sup_{t ≤ T} |M_t^g|)^2] ≤ 4 𝔼[⟨M^g⟩_T]`. -/
theorem integral_sq_sup_dynkinMartingale_le (g : S → ℝ) (T : ℝ≥0) :
    ∫ ω, (⨆ t : Iic T, |dynkinMartingale q g t.1 ω|) ^ 2
        ∂(ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound) ≤
      4 * ∫ ω, dynkinQuadVar q g T ω ∂(ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound) := by
  let d := Fintype.card S; let μ := ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  let ℱ := ctmcFiltration d; let M := dynkinMartingale q g
  have := isProbabilityMeasure_ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  have hM := martingale_dynkinMartingale ν hν_nn hν_sum q hq hΛ hbound g
  let S_n (n : ℕ) (ω : CtmcSample d) :=
    partialSups (fun k ω' ↦ ‖M (dyadicGridPt T n k) ω'‖) (2 ^ n) ω
  let B : ℝ := 2 * (∑ x : S, |g x|) + (T : ℝ) * ∑ x : S, |ProbabilityTheory.jumpGenerator q g x|
  have hSn_le_B (n : ℕ) (ω : CtmcSample d) : 0 ≤ S_n n ω ∧ S_n n ω ≤ B := by
    let f_ω (k : ℕ) : ℝ := ‖M (dyadicGridPt T n k) ω‖
    rw [show S_n n ω = partialSups f_ω (2 ^ n) by
      dsimp only [S_n, f_ω]; rw [partialSups_apply, partialSups_apply]; simp [Finset.sup'_apply]]
    exact ⟨(norm_nonneg _).trans (le_partialSups_of_le f_ω (Nat.zero_le _)),
      partialSups_le _ _ _ fun k _ ↦ by
        dsimp only [f_ω]; rw [Real.norm_eq_abs]
        exact (abs_dynkinMartingale_le q g (dyadicGridPt T n k) ω).trans (add_le_add_right
          (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (min_le_left _ _))
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) _)⟩
  have h_doob_n (n : ℕ) : ∫ ω, (S_n n ω) ^ 2 ∂μ ≤ 4 * ∫ ω, dynkinQuadVar q g T ω ∂μ := by
    let 𝒢 : Filtration ℕ inferInstance :=
      { seq k := ℱ (dyadicGridPt T n k), mono' _ _ hij := ℱ.mono (monotone_dyadicGridPt T n hij),
        le' k := ℱ.le (dyadicGridPt T n k) }
    have hMn : Martingale (fun k ω ↦ M (dyadicGridPt T n k) ω) 𝒢 μ :=
      ⟨fun k ↦ hM.stronglyAdapted (dyadicGridPt T n k),
        fun _ _ hij ↦ hM.condExp_ae_eq (monotone_dyadicGridPt T n hij)⟩
    have hbd := hMn.integral_sq_partialSups_norm_le (2 ^ n) (by
      rw [dyadicGridPt_pow]
      exact MemLp.of_bound ((hM.stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable B
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_dynkinMartingale_le q g T ω))
    rw [dyadicGridPt_pow] at hbd; refine hbd.trans_eq ?_; simp_rw [Real.norm_eq_abs, sq_abs]
    rw [integral_sq_dynkinMartingale_eq_integral_dynkinQuadVar ν hν_nn hν_sum q hq hΛ hbound g T]
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence (F := fun n ω ↦ (S_n n ω) ^ 2)
    (fun _ ↦ B ^ 2) (fun n ↦ (((by
      let _ : MeasurableSpace (CtmcSample d) := ℱ T
      change StronglyMeasurable (partialSups (fun k ω' ↦ ‖M (dyadicGridPt T n k) ω'‖) (2 ^ n))
      rw [partialSups_apply]; exact Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg) fun k _ ↦
        ((hM.stronglyAdapted (dyadicGridPt T n k)).mono (ℱ.mono (min_le_left _ _))).norm :
        StronglyMeasurable[ℱ T] (S_n n)).mono (ℱ.le T)).pow 2).aestronglyMeasurable)
    (integrable_const (B ^ 2)) (fun n ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hSn_le_B n ω).1]
      exact pow_le_pow_left₀ (hSn_le_B n ω).1 (hSn_le_B n ω).2 2)
    (Eventually.of_forall fun ω ↦ ((continuous_pow 2).continuousAt.tendsto).comp
      (by simpa only [S_n, Real.norm_eq_abs] using tendsto_partialSups_dynkinMartingale q g T ω)))
    (Eventually.of_forall h_doob_n)

/-- Integrability of the squared stopped martingale increment and stopped quadratic-variation
increment for bounded `ctmcFiltration`-stopping times `τ ≤ σ ≤ T`. -/
theorem integrable_stoppedValue_dynkinMartingale_sub_sq
    (g : S → ℝ) {T : ℝ≥0} {τ σ : CtmcSample (Fintype.card S) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (ctmcFiltration (Fintype.card S)) τ)
    (hσ : IsStoppingTime (ctmcFiltration (Fintype.card S)) σ)
    (hτ_le : ∀ ω, τ ω ≤ σ ω) (hσ_le : ∀ ω, σ ω ≤ (T : WithTop ℝ≥0)) :
    Integrable (fun ω ↦
        (stoppedValue (dynkinMartingale q g) σ ω - stoppedValue (dynkinMartingale q g) τ ω) ^ 2)
        (ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound) ∧
      Integrable (fun ω ↦
        stoppedValue (dynkinQuadVar q g) σ ω - stoppedValue (dynkinQuadVar q g) τ ω)
        (ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound) := by
  let d := Fintype.card S; let μ := ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  let ℱ := ctmcFiltration d; let M := dynkinMartingale q g; let A := dynkinQuadVar q g
  let V : S → ℝ := fun x ↦ ∑ y : S, q x y * (g y - g x) ^ 2
  have := isProbabilityMeasure_ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  have hM_sa := stronglyAdapted_dynkinMartingale q g
  have hA_sa := stronglyAdapted_dynkinQuadVar q g
  have hτ_leT : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0) := fun ω ↦ (hτ_le ω).trans (hσ_le ω)
  have hSM {X : ℝ≥0 → CtmcSample d → ℝ} (hX : StronglyAdapted ℱ X)
      {ρ : CtmcSample d → WithTop ℝ≥0} (hρ_st : IsStoppingTime ℱ ρ) (n : ℕ) :
      StronglyMeasurable (stoppedValue X (fun ω ↦ TauCeti.dyadicCeilTime n (ρ ω))) :=
    (hX.stronglyMeasurable_stoppedValue_of_countable_range (hρ_st.dyadicCeilTime n)
      (TauCeti.countable_range_dyadicCeilTime ρ n)).mono
      (hρ_st.dyadicCeilTime n).measurableSpace_le
  have hM_sm {ρ} (hρ_st : IsStoppingTime ℱ ρ) (hρ_le : ∀ ω, ρ ω ≤ (T : WithTop ℝ≥0)) :
      StronglyMeasurable (stoppedValue M ρ) :=
    stronglyMeasurable_of_tendsto atTop (hSM hM_sa hρ_st)
      (tendsto_pi_nhds.mpr fun ω ↦ TauCeti.tendsto_stoppedValue_dyadicCeilTime M ρ ω
        (ne_top_of_le_ne_top WithTop.coe_ne_top (hρ_le ω))
        (continuousWithinAt_Ioi_iff_Ici.mp (isRightContinuous_dynkinMartingale q g ω _)))
  have hA_sm {ρ} (hρ_st : IsStoppingTime ℱ ρ) (hρ_le : ∀ ω, ρ ω ≤ (T : WithTop ℝ≥0)) :
      StronglyMeasurable (stoppedValue A ρ) :=
    stronglyMeasurable_of_tendsto atTop (hSM hA_sa hρ_st)
      (tendsto_pi_nhds.mpr fun ω ↦ TauCeti.tendsto_stoppedValue_dyadicCeilTime A ρ ω
        (ne_top_of_le_ne_top WithTop.coe_ne_top (hρ_le ω))
        (continuous_dynkinQuadVar q g ω).continuousWithinAt)
  let BM : ℝ := 2 * (∑ x : S, |g x|) + (T : ℝ) * ∑ x : S, |ProbabilityTheory.jumpGenerator q g x|
  let BA : ℝ := (T : ℝ) * ∑ x : S, |V x|
  have hM_bdd {ρ} (hρ : ∀ ω, ρ ω ≤ (T : WithTop ℝ≥0)) (ω) : |stoppedValue M ρ ω| ≤ BM :=
    (abs_dynkinMartingale_le q g _ ω).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (untopA_le_of_le_coe (hρ ω)))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) _)
  have hA_bdd {ρ} (hρ : ∀ ω, ρ ω ≤ (T : WithTop ℝ≥0)) (ω) : |stoppedValue A ρ ω| ≤ BA := by
    have h1 := abs_integral_comp_ctmcPath_le V (NNReal.coe_nonneg (ρ ω).untopA) ω
    rw [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (untopA_le_of_le_coe (hρ ω)))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  refine ⟨integrable_of_abs_le (((hM_sm hσ hσ_le).sub (hM_sm hτ hτ_leT)).pow 2)
      (C := (2 * BM) ^ 2) (fun ω ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by
          linarith [abs_sub (stoppedValue M σ ω) (stoppedValue M τ ω),
            hM_bdd hσ_le ω, hM_bdd hτ_leT ω]) 2),
    integrable_of_abs_le ((hA_sm hσ hσ_le).sub (hA_sm hτ hτ_leT))
      (C := 2 * BA) fun ω ↦ by
        linarith [abs_sub (stoppedValue A σ ω) (stoppedValue A τ ω),
          hA_bdd hσ_le ω, hA_bdd hτ_leT ω]⟩

/-- **Bounded optional stopping quadratic-variation isometry** for `dynkinMartingale`:
for any bounded `ctmcFiltration`-stopping times `τ ≤ σ ≤ T`,
`𝔼[(M_σ - M_τ)^2] = 𝔼[⟨M⟩_σ - ⟨M⟩_τ]`. -/
theorem integral_sq_stoppedValue_dynkinMartingale_sub_eq
    (g : S → ℝ) {T : ℝ≥0} {τ σ : CtmcSample (Fintype.card S) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (ctmcFiltration (Fintype.card S)) τ)
    (hσ : IsStoppingTime (ctmcFiltration (Fintype.card S)) σ)
    (hτ_le : ∀ ω, τ ω ≤ σ ω) (hσ_le : ∀ ω, σ ω ≤ (T : WithTop ℝ≥0)) :
    ∫ ω, (stoppedValue (dynkinMartingale q g) σ ω - stoppedValue (dynkinMartingale q g) τ ω) ^ 2
        ∂(ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound) =
      ∫ ω, (stoppedValue (dynkinQuadVar q g) σ ω - stoppedValue (dynkinQuadVar q g) τ ω)
        ∂(ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound) := by
  let d := Fintype.card S; let μ := ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  let ℱ := ctmcFiltration d; let M := dynkinMartingale q g; let A := dynkinQuadVar q g
  let V : S → ℝ := fun x ↦ ∑ y : S, q x y * (g y - g x) ^ 2
  have := isProbabilityMeasure_ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  have hM := martingale_dynkinMartingale ν hν_nn hν_sum q hq hΛ hbound g
  have hN := martingale_dynkinMartingale_sq_sub_dynkinQuadVar ν hν_nn hν_sum q hq hΛ hbound g
  have hA_sa := stronglyAdapted_dynkinQuadVar q g
  have hτ_leT : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0) := fun ω ↦ (hτ_le ω).trans (hσ_le ω)
  let T1 : ℝ≥0 := T + 1; let τn (n) (ω : CtmcSample d) := TauCeti.dyadicCeilTime n (τ ω)
  let σn (n) (ω : CtmcSample d) := TauCeti.dyadicCeilTime n (σ ω)
  let Mτ (n) := stoppedValue M (τn n); let Mσ (n) := stoppedValue M (σn n)
  let Aτ (n) := stoppedValue A (τn n); let Aσ (n) := stoppedValue A (σn n)
  have hceil_leT1 (n : ℕ) (u : WithTop ℝ≥0) (hu : u ≤ (T : WithTop ℝ≥0)) :
      TauCeti.dyadicCeilTime n u ≤ (T1 : WithTop ℝ≥0) :=
    (TauCeti.monotone_dyadicCeilTime n hu).trans ((TauCeti.dyadicCeilTime_lt n T).le.trans
      (WithTop.coe_le_coe.mpr (add_le_add_right
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) T)))
  let BM : ℝ := 2 * (∑ x : S, |g x|) + (T1 : ℝ) * ∑ x : S, |ProbabilityTheory.jumpGenerator q g x|
  let BA : ℝ := (T1 : ℝ) * ∑ x : S, |V x|
  have hBM_nn : 0 ≤ BM :=
    add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (mul_nonneg T1.2 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hM_bdd {ρ} (hρ : ∀ ω, ρ ω ≤ (T1 : WithTop ℝ≥0)) (ω) : |stoppedValue M ρ ω| ≤ BM :=
    (abs_dynkinMartingale_le q g _ ω).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (untopA_le_of_le_coe (hρ ω)))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) _)
  have hA_bdd {ρ} (hρ : ∀ ω, ρ ω ≤ (T1 : WithTop ℝ≥0)) (ω) : |stoppedValue A ρ ω| ≤ BA := by
    have h1 := abs_integral_comp_ctmcPath_le V (NNReal.coe_nonneg (ρ ω).untopA) ω
    rw [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (untopA_le_of_le_coe (hρ ω)))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hSM {X : ℝ≥0 → CtmcSample d → ℝ} (hX : StronglyAdapted ℱ X)
      {ρ : CtmcSample d → WithTop ℝ≥0} (hρ_st : IsStoppingTime ℱ ρ) (n : ℕ) :
      StronglyMeasurable[(hρ_st.dyadicCeilTime n).measurableSpace]
        (stoppedValue X (fun ω ↦ TauCeti.dyadicCeilTime n (ρ ω))) :=
    hX.stronglyMeasurable_stoppedValue_of_countable_range (hρ_st.dyadicCeilTime n)
      (TauCeti.countable_range_dyadicCeilTime ρ n)
  have h_disc_eq (n : ℕ) : ∫ ω, (Mσ n ω - Mτ n ω) ^ 2 ∂μ = ∫ ω, (Aσ n ω - Aτ n ω) ∂μ := by
    have hτn_st := hτ.dyadicCeilTime n; have hσn_st := hσ.dyadicCeilTime n
    have hσn_le : ∀ ω, σn n ω ≤ (T1 : WithTop ℝ≥0) := fun ω ↦ hceil_leT1 n (σ ω) (hσ_le ω)
    have hτn_le : ∀ ω, τn n ω ≤ (T1 : WithTop ℝ≥0) := fun ω ↦ hceil_leT1 n (τ ω) (hτ_leT ω)
    have hmin_eq : (fun ω ↦ min (τn n ω) (σn n ω)) = τn n :=
      funext fun ω ↦ min_eq_left (TauCeti.monotone_dyadicCeilTime n (hτ_le ω))
    have hcondM := hmin_eq ▸ hM.stoppedValue_min_ae_eq_condExp_of_countable_range hσn_st hτn_st
      (TauCeti.countable_range_dyadicCeilTime σ n) (TauCeti.countable_range_dyadicCeilTime τ n)
      hσn_le
    have hcondN := hmin_eq ▸ hN.stoppedValue_min_ae_eq_condExp_of_countable_range hσn_st hτn_st
      (TauCeti.countable_range_dyadicCeilTime σ n) (TauCeti.countable_range_dyadicCeilTime τ n)
      hσn_le
    have hMτ_sm := hSM hM.stronglyAdapted hτ n
    have hMσ_sm := hSM hM.stronglyAdapted hσ n
    have hsq_int {ρ} (hρ_st : IsStoppingTime ℱ ρ) (hρ_le : ∀ ω, ρ ω ≤ (T : WithTop ℝ≥0)) :
        Integrable (fun ω ↦ (stoppedValue M (fun ω' ↦ TauCeti.dyadicCeilTime n (ρ ω')) ω) ^ 2) μ :=
      integrable_of_abs_le (((hSM hM.stronglyAdapted hρ_st n).mono
        (hρ_st.dyadicCeilTime n).measurableSpace_le).pow 2) (C := BM ^ 2) fun ω ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM_bdd (fun ω' ↦ hceil_leT1 n (ρ ω') (hρ_le ω')) ω) 2
    have hAi {ρ} (hρ_st : IsStoppingTime ℱ ρ) (hρ_le : ∀ ω, ρ ω ≤ (T : WithTop ℝ≥0)) :
        Integrable (stoppedValue A (fun ω' ↦ TauCeti.dyadicCeilTime n (ρ ω'))) μ :=
      integrable_of_abs_le ((hSM hA_sa hρ_st n).mono
        (hρ_st.dyadicCeilTime n).measurableSpace_le)
        (hA_bdd (fun ω' ↦ hceil_leT1 n (ρ ω') (hρ_le ω')))
    have hsqτ := hsq_int hτ hτ_leT; have hsqσ := hsq_int hσ hσ_le
    have hAτ := hAi hτ hτ_leT; have hAσ := hAi hσ hσ_le
    have hprod : Integrable (Mτ n * Mσ n) μ := integrable_of_abs_le
      ((hMτ_sm.mono hτn_st.measurableSpace_le).mul (hMσ_sm.mono hσn_st.measurableSpace_le))
      (C := BM * BM) fun ω ↦ by
        rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hM_bdd hτn_le ω) (hM_bdd hσn_le ω)
          (abs_nonneg _) hBM_nn
    have hcross : ∫ ω, Mτ n ω * Mσ n ω ∂μ = ∫ ω, (Mτ n ω) ^ 2 ∂μ := by
      have hce := (condExp_mul_of_stronglyMeasurable_left hMτ_sm hprod
        (integrable_of_abs_le (hMσ_sm.mono hσn_st.measurableSpace_le) (hM_bdd hσn_le))).trans
        ((EventuallyEq.refl _ _).mul hcondM.symm)
      calc ∫ ω, Mτ n ω * Mσ n ω ∂μ = ∫ ω, μ[Mτ n * Mσ n | hτn_st.measurableSpace] ω ∂μ :=
            (integral_condExp hτn_st.measurableSpace_le).symm
        _ = ∫ ω, (Mτ n * Mτ n) ω ∂μ := integral_congr_ae hce
        _ = ∫ ω, (Mτ n ω) ^ 2 ∂μ := by congr 1; ext ω; simp [sq]
    have hN_eq : ∫ ω, ((Mτ n ω) ^ 2 - Aτ n ω) ∂μ = ∫ ω, ((Mσ n ω) ^ 2 - Aσ n ω) ∂μ :=
      (integral_congr_ae hcondN).trans (integral_condExp hτn_st.measurableSpace_le)
    rw [integral_sub hsqτ hAτ, integral_sub hsqσ hAσ] at hN_eq
    have hexp : (fun ω ↦ (Mσ n ω - Mτ n ω) ^ 2) =
        fun ω ↦ ((Mσ n ω) ^ 2 + (Mτ n ω) ^ 2) - 2 * (Mτ n ω * Mσ n ω) := by ext ω; ring
    have hsum_int : Integrable (fun ω ↦ (Mσ n ω) ^ 2 + (Mτ n ω) ^ 2) μ := hsqσ.add hsqτ
    have h2p : Integrable (fun ω ↦ 2 * (Mτ n ω * Mσ n ω)) μ := hprod.const_mul 2
    rw [hexp, integral_sub hsum_int h2p, integral_add hsqσ hsqτ, integral_const_mul,
      hcross, integral_sub hAσ hAτ]; linarith
  have hM_tend (ρ) (hρ : ∀ ω, ρ ω ≤ (T : WithTop ℝ≥0)) (ω) :=
    TauCeti.tendsto_stoppedValue_dyadicCeilTime M ρ ω
      (ne_top_of_le_ne_top WithTop.coe_ne_top (hρ ω))
      (continuousWithinAt_Ioi_iff_Ici.mp (isRightContinuous_dynkinMartingale q g ω _))
  have hA_tend (ρ) (hρ : ∀ ω, ρ ω ≤ (T : WithTop ℝ≥0)) (ω) :=
    TauCeti.tendsto_stoppedValue_dyadicCeilTime A ρ ω
      (ne_top_of_le_ne_top WithTop.coe_ne_top (hρ ω))
      (continuous_dynkinQuadVar q g ω).continuousWithinAt
  have hlhs_tend := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n ω ↦ (Mσ n ω - Mτ n ω) ^ 2) (fun _ ↦ (2 * BM) ^ 2)
    (fun n ↦ ((((hSM hM.stronglyAdapted hσ n).mono
      (hσ.dyadicCeilTime n).measurableSpace_le).sub ((hSM hM.stronglyAdapted hτ n).mono
        (hτ.dyadicCeilTime n).measurableSpace_le)).pow 2).aestronglyMeasurable)
    (integrable_const ((2 * BM) ^ 2)) (fun n ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        linarith [abs_sub (Mσ n ω) (Mτ n ω), hM_bdd (fun ω' ↦ hceil_leT1 n (σ ω') (hσ_le ω')) ω,
          hM_bdd (fun ω' ↦ hceil_leT1 n (τ ω') (hτ_leT ω')) ω]) 2)
    (Eventually.of_forall fun ω ↦ ((continuous_pow 2).continuousAt.tendsto).comp
      ((hM_tend σ hσ_le ω).sub (hM_tend τ hτ_leT ω)))
  have hrhs_tend := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n ω ↦ Aσ n ω - Aτ n ω) (fun _ ↦ 2 * BA)
    (fun n ↦ (((hSM hA_sa hσ n).mono (hσ.dyadicCeilTime n).measurableSpace_le).sub
      ((hSM hA_sa hτ n).mono (hτ.dyadicCeilTime n).measurableSpace_le)).aestronglyMeasurable)
    (integrable_const (2 * BA)) (fun n ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      linarith [abs_sub (Aσ n ω) (Aτ n ω), hA_bdd (fun ω' ↦ hceil_leT1 n (σ ω') (hσ_le ω')) ω,
        hA_bdd (fun ω' ↦ hceil_leT1 n (τ ω') (hτ_leT ω')) ω])
    (Eventually.of_forall fun ω ↦ (hA_tend σ hσ_le ω).sub (hA_tend τ hτ_leT ω))
  simp_rw [h_disc_eq] at hlhs_tend; exact tendsto_nhds_unique hlhs_tend hrhs_tend

end DoobStoppingTheorems

end DyadicSupremumAndStopping

end Papers.arxiv_2503_22784
