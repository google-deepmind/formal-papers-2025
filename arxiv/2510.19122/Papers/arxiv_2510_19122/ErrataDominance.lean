module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyue Liu, Sheng Liu, Mingyao Qi,
   "Recommend-to-Match with Random Supply Rejections: Formulation, Approximation, and Analysis",
   arXiv:2510.19122 (v3), https://arxiv.org/abs/2510.19122v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2510_19122.DeterministicApprox
public import Papers.arxiv_2510_19122.ErrataApproximation
public import Papers.arxiv_2510_19122.ExponentialConeApprox
public import Papers.arxiv_2510_19122.Formulation
public import Papers.arxiv_2510_19122.HomogeneousGuarantees
public import Papers.arxiv_2510_19122.HomogeneousSelectors
public import Papers.arxiv_2510_19122.PerformanceBounds
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexample for Unreduced `[DIMP]` in Proposition 5

Compiling counterexample `dimp_prop5_counterexample` on canonical product uniform/Bernoulli
carriers satisfying every standing assumption of Theorem 1 and Proposition 5 (Section 3.3 of Liu,
Liu, and Qi, `arXiv:2510.19122v3`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

When `|D| = 2`, `|S| = 4`, `θ = 2`, `p₀ = 1/2`, `α = 1/2 < 3/4 = alphaMax 2 (1/2)`,
and `a = ![10, 1]`, `[DIMP]` admits an `AEMeasurable` optimal selector `xM`
(`dimp_best_selector_exists`) such that every `AEMeasurable` `[ECA-SP]` optimal selector `xA`
satisfies `∫ ωu, (objE (u ωu) ξ μξ (xA ωu) - objE (u ωu) ξ μξ (xM ωu)) ∂μu < 0` for all
sufficiently small `τ > 0` (`∀ᶠ τ in 𝓝[>] 0` and explicitly `0 < τ ≤ 1 / 10^12`). This shows
Proposition 5 requires restricting `[DIMP]` to the single-recommendation LP solution
(`IsOptimalDIMPReduced`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ProbabilityTheory unitInterval Topology

namespace Papers.arxiv_2510_19122

section Prop5Definitions

/-- Lower utility bounds `a = ![10, 1]` for the Proposition 5 counterexample. -/
def prop5A : Fin 2 → ℝ := ![10, 1]

/-- Upper utility bounds `b = (1 + 1/2) * a = ![15, 3/2]` for the Proposition 5 counterexample. -/
noncomputable def prop5B : Fin 2 → ℝ := ![15, 3 / 2]

/-- Coordinatewise lower endpoints of the positive-measure comparison box `prop5Box`. -/
noncomputable def prop5BoxLo : Fin 2 → Fin 4 → ℝ := ![![14, 10, 12, 10], ![1, 29 / 20, 7 / 5, 1]]

/-- Coordinatewise upper endpoints of the positive-measure comparison box `prop5Box`. -/
noncomputable def prop5BoxHi : Fin 2 → Fin 4 → ℝ :=
  ![![15, 11, 13, 11], ![11 / 10, 3 / 2, 36 / 25, 11 / 10]]

/-- Half-open interval `Ioc (prop5BoxLo i j) (prop5BoxHi i j)` on coordinate `(i, j)`. -/
noncomputable def prop5BoxInterval (e : Fin 2 × Fin 4) : Set ℝ :=
  Set.Ioc (prop5BoxLo e.1 e.2) (prop5BoxHi e.1 e.2)

/-- Positive-measure product box in `Fin 2 × Fin 4 → ℝ` where `[ECA-SP]` picks `prop5XBad` while
`[DIMP]` admits `prop5XGood` with strictly larger `objE`. -/
noncomputable def prop5Box : Set (Fin 2 × Fin 4 → ℝ) :=
  Set.pi Set.univ prop5BoxInterval

/-- `[DIMP]`-optimal binary recommendation assigning `0 ↦ {0, 2}` and `1 ↦ {1, 3}`. -/
def prop5XGood : Fin 2 → Fin 4 → ℝ :=
  fun i j ↦ if (i = 0 ∧ (j = 0 ∨ j = 2)) ∨ (i = 1 ∧ (j = 1 ∨ j = 3)) then 1 else 0

/-- `[ECA-SP]`-preferred binary recommendation on `prop5Box` assigning `0 ↦ {0, 3}` and
`1 ↦ {1, 2}`. -/
def prop5XBad : Fin 2 → Fin 4 → ℝ :=
  fun i j ↦ if (i = 0 ∧ (j = 0 ∨ j = 3)) ∨ (i = 1 ∧ (j = 1 ∨ j = 2)) then 1 else 0

/-- Near-tie event for a distinct pair `(p, q)` of supplier-index pairs `(j₀, j₁) ∈ Fin 4 × Fin 4`.
-/
def prop5TiePairSet (τ : ℝ) (j0' j1' j0 j1 : Fin 4) : Set (Fin 2 × Fin 4 → ℝ) :=
  {ω | |ω (0, j0') + ω (1, j1') - (ω (0, j0) + ω (1, j1))| ≤ 2 * τ * Real.log 2}

/-- Union of all distinct-pair near-tie events covering every realization where `[ECA-SP]` can
fail to be `[DIMP]`-optimal. -/
def prop5TieBand (τ : ℝ) : Set (Fin 2 × Fin 4 → ℝ) :=
  ⋃ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
    ⋃ q ∈ Finset.univ.erase p, prop5TiePairSet τ p.1 p.2 q.1 q.2

end Prop5Definitions

section Prop5MeasureLemmas

private lemma prop5_ab_lt (i : Fin 2) : prop5A i < prop5B i := by
  fin_cases i <;> norm_num [prop5A, prop5B]

private lemma prop5_box_sub (e : Fin 2 × Fin 4) :
    prop5BoxInterval e ⊆ Set.Ioc (prop5A e.1) (prop5B e.1) := by
  rcases e with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    exact Set.Ioc_subset_Ioc (by norm_num [prop5A, prop5BoxLo]) (by norm_num [prop5B, prop5BoxHi])

private lemma instProb_uniform_ed (e : Fin 2 × Fin 4) :
    IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (prop5A e.1) (prop5B e.1)) :=
  ⟨by
    rw [TauCeti.Probability.uniformMeasure_apply, Set.univ_inter, Real.volume_Ioc,
      ENNReal.inv_mul_cancel (by simp [prop5_ab_lt e.1]) ENNReal.ofReal_ne_top]⟩

lemma prop5Box_measurableSet : MeasurableSet prop5Box :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

/-- Exact product measure of `prop5Box` under uniform utilities on `[prop5A i, prop5B i]`. -/
lemma prop5Box_measure :
    let μu : Measure (Fin 2 × Fin 4 → ℝ) :=
      Measure.pi (fun e ↦ TauCeti.Probability.uniformMeasure (prop5A e.1) (prop5B e.1))
    μu prop5Box = ENNReal.ofReal (1 / 1953125) := by
  intro μu
  have : ∀ e : Fin 2 × Fin 4,
      IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (prop5A e.1) (prop5B e.1)) :=
    instProb_uniform_ed
  have hinterval : ∀ e : Fin 2 × Fin 4,
      TauCeti.Probability.uniformMeasure (prop5A e.1) (prop5B e.1) (prop5BoxInterval e) =
        ENNReal.ofReal ((prop5BoxHi e.1 e.2 - prop5BoxLo e.1 e.2) /
          (prop5B e.1 - prop5A e.1)) := fun e ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_eq_left.mpr (prop5_box_sub e),
      prop5BoxInterval, Real.volume_Ioc,
      ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr (prop5_ab_lt e.1)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr (prop5_ab_lt e.1)).le),
      mul_comm, ← div_eq_mul_inv]
  have hpi : μu prop5Box =
      ∏ e : Fin 2 × Fin 4,
        TauCeti.Probability.uniformMeasure (prop5A e.1) (prop5B e.1) (prop5BoxInterval e) := by
    rw [prop5Box]
    exact Measure.pi_pi (fun e ↦ TauCeti.Probability.uniformMeasure (prop5A e.1) (prop5B e.1))
      prop5BoxInterval
  rw [hpi]
  simp_rw [hinterval]
  rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_four, Fin.prod_univ_four]
  dsimp [prop5A, prop5B, prop5BoxLo, prop5BoxHi]
  norm_num
  repeat rw [← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma prop5TieBand_measurableSet (τ : ℝ) : MeasurableSet (prop5TieBand τ) := by
  refine Finset.measurableSet_biUnion _ fun p _ ↦ Finset.measurableSet_biUnion _ fun q _ ↦ ?_
  have hm : Measurable (fun ω : Fin 2 × Fin 4 → ℝ ↦
      |ω (0, p.1) + ω (1, p.2) - (ω (0, q.1) + ω (1, q.2))|) :=
    continuous_abs.measurable.comp
      (((measurable_pi_apply (0, p.1)).add (measurable_pi_apply (1, p.2))).sub
        ((measurable_pi_apply (0, q.1)).add (measurable_pi_apply (1, q.2))))
  exact measurableSet_le hm measurable_const

/-- Uniform slab bound for `prop5TieBand τ`:
`μu (prop5TieBand τ) ≤ ENNReal.ofReal (1920 * τ * log 2)`. -/
lemma prop5_tie_band_measure {τ : ℝ} (hτ : 0 < τ) :
    let μu : Measure (Fin 2 × Fin 4 → ℝ) :=
      Measure.pi (fun e ↦ TauCeti.Probability.uniformMeasure (prop5A e.1) (prop5B e.1))
    μu (prop5TieBand τ) ≤ ENNReal.ofReal (1920 * τ * Real.log 2) := by
  intro μu
  have hδ : 0 ≤ 2 * τ * Real.log 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hτ.le) (Real.log_nonneg (by norm_num))
  have hpair_le : ∀ p q : Fin 4 × Fin 4, p ≠ q →
      μu (prop5TiePairSet τ p.1 p.2 q.1 q.2) ≤ ENNReal.ofReal (8 * τ * Real.log 2) :=
    fun p q hpq ↦ by
      classical
      let c : Fin 2 × Fin 4 → ℝ := fun e' ↦
        (if e' = (0, p.1) then 1 else 0) + (if e' = (1, p.2) then 1 else 0) -
          (if e' = (0, q.1) then 1 else 0) - (if e' = (1, q.2) then 1 else 0)
      have hsum_c : ∀ ω : Fin 2 × Fin 4 → ℝ,
          ∑ e' : Fin 2 × Fin 4, c e' * ω e' =
            ω (0, p.1) + ω (1, p.2) - (ω (0, q.1) + ω (1, q.2)) := fun ω ↦ by
        have hpt : ∀ e' : Fin 2 × Fin 4, c e' * ω e' =
            (if e' = (0, p.1) then ω (0, p.1) else 0) +
              (if e' = (1, p.2) then ω (1, p.2) else 0) -
              (if e' = (0, q.1) then ω (0, q.1) else 0) -
              (if e' = (1, q.2) then ω (1, q.2) else 0) := fun e' ↦ by
          dsimp [c]; split_ifs with h1 h2 h3 h4 <;> simp_all
        simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring
      have hwith_e : ∀ (e : Fin 2 × Fin 4), c e = 1 →
          μu (prop5TiePairSet τ p.1 p.2 q.1 q.2) ≤
            ENNReal.ofReal (2 * (2 * τ * Real.log 2) / (prop5B e.1 - prop5A e.1)) := by
        intro e hce
        let sgn : Fin 2 × Fin 4 → ℝ := fun e' ↦ if e' = e then 0 else c e'
        have hset : prop5TiePairSet τ p.1 p.2 q.1 q.2 =
            {ω : Fin 2 × Fin 4 → ℝ |
              |ω e + ∑ e' ∈ Finset.univ.erase e, sgn e' * ω e'| ≤ 2 * τ * Real.log 2} := by
          ext ω
          have hadd := Finset.add_sum_erase Finset.univ (fun e' ↦ c e' * ω e') (Finset.mem_univ e)
          have herase : ∑ e' ∈ Finset.univ.erase e, sgn e' * ω e' =
              ∑ e' ∈ Finset.univ.erase e, c e' * ω e' :=
            Finset.sum_congr rfl fun e' he' ↦ by
              simp [sgn, (Finset.mem_erase.mp he').1]
          rw [prop5TiePairSet, Set.mem_ofPred_eq, Set.mem_ofPred_eq, herase, ← hsum_c, ← hadd,
            hce, one_mul]
        rw [hset]
        exact measure_pi_uniform_slice_le (fun e' ↦ prop5_ab_lt e'.1) e sgn hδ
      have hden_ge : ∀ e : Fin 2 × Fin 4, (1 / 2 : ℝ) ≤ prop5B e.1 - prop5A e.1 := fun e ↦ by
        rcases e with ⟨i, _⟩; fin_cases i <;> norm_num [prop5A, prop5B]
      have hmono : ∀ e : Fin 2 × Fin 4,
          ENNReal.ofReal (2 * (2 * τ * Real.log 2) / (prop5B e.1 - prop5A e.1)) ≤
            ENNReal.ofReal (8 * τ * Real.log 2) := fun e ↦ by
        apply ENNReal.ofReal_le_ofReal
        have hle1 : 2 * (2 * τ * Real.log 2) / (prop5B e.1 - prop5A e.1) ≤
            2 * (2 * τ * Real.log 2) / (1 / 2) :=
          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hδ) (by norm_num) (hden_ge e)
        linarith
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h1 h)
        have hce : c (1, p.2) = 1 := by simp [c, h2]
        exact (hwith_e (1, p.2) hce).trans (hmono (1, p.2))
      · have hce : c (0, p.1) = 1 := by simp [c, h1]
        exact (hwith_e (0, p.1) hce).trans (hmono (0, p.1))
  have h1 : μu (prop5TieBand τ) ≤
      ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        μu (⋃ q ∈ Finset.univ.erase p, prop5TiePairSet τ p.1 p.2 q.1 q.2) :=
    measure_biUnion_finset_le _ _
  have h2 : ∀ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
      μu (⋃ q ∈ Finset.univ.erase p, prop5TiePairSet τ p.1 p.2 q.1 q.2) ≤
        15 * ENNReal.ofReal (8 * τ * Real.log 2) := fun p _ ↦ by
    have hsub := measure_biUnion_finset_le (μ := μu) (Finset.univ.erase p)
      (fun q ↦ prop5TiePairSet τ p.1 p.2 q.1 q.2)
    have hsum : ∑ q ∈ Finset.univ.erase p, μu (prop5TiePairSet τ p.1 p.2 q.1 q.2) ≤
        ∑ _q ∈ Finset.univ.erase p, ENNReal.ofReal (8 * τ * Real.log 2) :=
      Finset.sum_le_sum fun q hq ↦ hpair_le p q (Finset.mem_erase.mp hq).1.symm
    have hcard : (Finset.univ.erase p).card = 15 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
    exact hsub.trans hsum
  calc μu (prop5TieBand τ)
      ≤ ∑ _p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
          15 * ENNReal.ofReal (8 * τ * Real.log 2) := h1.trans (Finset.sum_le_sum h2)
    _ = (240 : ℕ) • ENNReal.ofReal (8 * τ * Real.log 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          nsmul_eq_mul]; push_cast; ring
    _ = ENNReal.ofReal (1920 * τ * Real.log 2) := by
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg 240)]
        ring_nf

end Prop5MeasureLemmas

section Prop5PointwiseAnalysis

private lemma prop5_dimpVal_eq_p_mul {D S : Type*} [Fintype S] (u x : D → S → ℝ)
    {p₀ : unitInterval} (i : D) :
    demandDIMPVal u (fun _ _ ↦ (p₀ : ℝ)) x i = (p₀ : ℝ) * demandMaxRec u x i := by
  classical
  have hle1 : demandDIMPVal u (fun _ _ ↦ (p₀ : ℝ)) x i ≤ (p₀ : ℝ) * demandMaxRec u x i := by
    rw [demandDIMPVal_le_iff]
    refine ⟨mul_nonneg p₀.2.1 (demandMaxRec_nonneg u x i), fun j ↦ ?_⟩
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (le_demandMaxRec u x i j) p₀.2.1
  have hle2 : (p₀ : ℝ) * demandMaxRec u x i ≤ demandDIMPVal u (fun _ _ ↦ (p₀ : ℝ)) x i := by
    rcases eq_or_lt_of_le p₀.2.1 with hp0 | hp0
    · rw [← hp0, zero_mul]; exact demandDIMPVal_nonneg _ _ _ _
    · rw [← le_div_iff₀' hp0, demandMaxRec_le_iff]
      refine ⟨div_nonneg (demandDIMPVal_nonneg _ _ _ _) hp0.le, fun j ↦ ?_⟩
      rw [le_div_iff₀' hp0]
      simpa [mul_assoc] using le_demandDIMPVal u (fun _ _ ↦ (p₀ : ℝ)) x i j
  exact le_antisymm hle1 hle2

private lemma prop5_outside_tie_band {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ)) {τ : ℝ}
    (hτ : 0 < τ) {ω : Fin 2 × Fin 4 → ℝ} (hpos : ∀ i j, 0 < ω (i, j))
    (hnot_tie : ω ∉ prop5TieBand τ) {xA : Fin 2 → Fin 4 → ℝ} {Y Z : Fin 2 → ℝ}
    (hxA : IsOptimalECASP τ 2 (fun i j ↦ ω (i, j)) (fun _ _ ↦ (p₀ : ℝ)) xA Y Z) :
    IsOptimalDIMP 2 (fun i j ↦ ω (i, j)) (fun _ _ ↦ (p₀ : ℝ)) xA := by
  classical
  let u' : Fin 2 → Fin 4 → ℝ := fun i j ↦ ω (i, j)
  have hxA_rec : IsFeasibleRec 2 xA := hxA.1.1
  have hxA_asp : IsOptimalASP τ 2 u' (fun _ _ ↦ (p₀ : ℝ)) xA :=
    ((isOptimalECASP_iff_isOptimalASP hτ).mp hxA).1
  have hxA_card : ∀ i : Fin 2, (activeSupSet xA i).card = 2 := fun i ↦
    card_activeSupSet_eq_theta_of_isOptimalECASP (by decide : Fintype.card (Fin 4) =
      2 * Fintype.card (Fin 2)) hτ (fun _ _ ↦ hp₀) hxA i
  have hTi_ne : ∀ i : Fin 2, (activeSupSet xA i).Nonempty := fun i ↦
    Finset.card_pos.mp (by rw [hxA_card i]; omega)
  have hrep_ex : ∀ i : Fin 2, ∃ j ∈ activeSupSet xA i, u' i j = demandMaxRec u' xA i :=
    fun i ↦ exists_max_activeSupSet_of_nonneg (hxA_rec.1 i) (hTi_ne i)
      (fun j _ ↦ (hpos i j).le)
  choose r hr_mem hr_eq using hrep_ex
  refine ⟨hxA_rec, fun x' hx' ↦ ?_⟩
  rw [objDIMP_def, objDIMP_def, Fin.sum_univ_two (f := fun i : Fin 2 ↦ demandDIMPVal u' _ x' i),
    Fin.sum_univ_two (f := fun i : Fin 2 ↦ demandDIMPVal u' _ xA i)]
  simp_rw [prop5_dimpVal_eq_p_mul]
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ p₀.2.1
  obtain ⟨x_t, hx_t1, hx_t_asp, hx_t_card, hx_t_le⟩ :=
    exists_isFeasibleASPEps_zero_rep_of_isFeasibleRec
      (by decide : Fintype.card (Fin 2) ≤ Fintype.card (Fin 4)) (by omega : 1 ≤ 2) τ
      (fun i j ↦ (hpos i j).le) (fun _ _ ↦ hp₀) hx'
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (hx_t_card 0)
  obtain ⟨j₁, hj₁⟩ := Finset.card_eq_one.mp (hx_t_card 1)
  have hmax_xt0 : demandMaxRec u' x_t 0 = u' 0 j₀ := by
    obtain ⟨j', hj', hju'⟩ := exists_max_activeSupSet_of_nonneg (u := u') (hx_t1.1 0)
      ⟨j₀, by rw [hj₀]; exact Finset.mem_singleton_self j₀⟩ (fun j _ ↦ (hpos 0 j).le)
    rw [hj₀, Finset.mem_singleton] at hj'
    rw [← hju', hj']
  have hmax_xt1 : demandMaxRec u' x_t 1 = u' 1 j₁ := by
    obtain ⟨j', hj', hju'⟩ := exists_max_activeSupSet_of_nonneg (u := u') (hx_t1.1 1)
      ⟨j₁, by rw [hj₁]; exact Finset.mem_singleton_self j₁⟩ (fun j _ ↦ (hpos 1 j).le)
    rw [hj₁, Finset.mem_singleton] at hj'
    rw [← hju', hj']
  have hsum_le_xt : demandMaxRec u' x' 0 + demandMaxRec u' x' 1 ≤ u' 0 j₀ + u' 1 j₁ := by
    calc demandMaxRec u' x' 0 + demandMaxRec u' x' 1
        ≤ demandMaxRec u' x_t 0 + demandMaxRec u' x_t 1 := add_le_add (hx_t_le 0) (hx_t_le 1)
      _ = u' 0 j₀ + u' 1 j₁ := by rw [hmax_xt0, hmax_xt1]
  have hsum_r_eq : demandMaxRec u' xA 0 + demandMaxRec u' xA 1 = u' 0 (r 0) + u' 1 (r 1) := by
    rw [hr_eq 0, hr_eq 1]
  rw [hsum_r_eq]
  refine hsum_le_xt.trans ?_
  by_contra hlt
  push Not at hlt
  have hne_pair : (j₀, j₁) ≠ (r 0, r 1) := by
    intro heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact lt_irrefl _ hlt
  have hnot_pair : ω ∉ prop5TiePairSet τ j₀ j₁ (r 0) (r 1) := by
    intro hmem
    apply hnot_tie
    rw [prop5TieBand, Set.mem_iUnion]
    refine ⟨(j₀, j₁), Set.mem_iUnion.mpr ⟨Finset.mem_univ _, Set.mem_iUnion.mpr
      ⟨(r 0, r 1), Set.mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_univ _⟩,
        hmem⟩⟩⟩⟩
  rw [prop5TiePairSet, Set.mem_ofPred_eq, not_le] at hnot_pair
  have hdiff_gt : 2 * τ * Real.log 2 < u' 0 j₀ + u' 1 j₁ - (u' 0 (r 0) + u' 1 (r 1)) := by
    have hsub_pos : 0 < ω (0, j₀) + ω (1, j₁) - (ω (0, r 0) + ω (1, r 1)) :=
      sub_pos.mpr hlt
    rwa [abs_of_pos hsub_pos] at hnot_pair
  have hA_le : objA τ u' (fun _ _ ↦ (p₀ : ℝ)) x_t ≤ objA τ u' (fun _ _ ↦ (p₀ : ℝ)) xA :=
    hxA_asp.2 x_t hx_t_asp
  have hxt_lb0 := tau_log_add_demandMaxRec_le_valA (u := u') (p := fun _ _ ↦ p₀) hτ hp₀
    ⟨j₀, by rw [hj₀]; exact Finset.mem_singleton_self j₀⟩ (fun j _ ↦ (hpos 0 j).le)
    (hx_t1.1 0) (fun _ _ ↦ le_rfl)
  have hxt_lb1 := tau_log_add_demandMaxRec_le_valA (u := u') (p := fun _ _ ↦ p₀) hτ hp₀
    ⟨j₁, by rw [hj₁]; exact Finset.mem_singleton_self j₁⟩ (fun j _ ↦ (hpos 1 j).le)
    (hx_t1.1 1) (fun _ _ ↦ le_rfl)
  have hxA_ub0 := valA_le_tau_log_add_demandMaxRec_add_tau_log_theta (u := u')
    (p := fun _ _ ↦ p₀) hτ hp₀ (hTi_ne 0) (by rw [hxA_card 0])
    (fun j _ ↦ (hpos 0 j).le) (hxA_rec.1 0) (fun _ _ ↦ ⟨hp₀, le_rfl⟩)
  have hxA_ub1 := valA_le_tau_log_add_demandMaxRec_add_tau_log_theta (u := u')
    (p := fun _ _ ↦ p₀) hτ hp₀ (hTi_ne 1) (by rw [hxA_card 1])
    (fun j _ ↦ (hpos 1 j).le) (hxA_rec.1 1) (fun _ _ ↦ ⟨hp₀, le_rfl⟩)
  rw [objA_def, objA_def, Fin.sum_univ_two (f := fun i : Fin 2 ↦ valA τ u' _ x_t i),
    Fin.sum_univ_two (f := fun i : Fin 2 ↦ valA τ u' _ xA i)] at hA_le
  rw [hmax_xt0] at hxt_lb0
  rw [hmax_xt1] at hxt_lb1
  rw [← hr_eq 0] at hxA_ub0
  rw [← hr_eq 1] at hxA_ub1
  norm_num at hxA_ub0 hxA_ub1
  linarith

private lemma prop5XGood_feas : IsFeasibleRec 2 prop5XGood := by
  refine ⟨fun i j ↦ by dsimp [prop5XGood]; split_ifs <;> simp, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [Fin.sum_univ_four (f := fun j : Fin 4 ↦ prop5XGood i j)]
    fin_cases i <;> norm_num [prop5XGood]
  · rw [Fin.sum_univ_two (f := fun i : Fin 2 ↦ prop5XGood i j)]
    fin_cases j <;> norm_num [prop5XGood]

private lemma prop5XBad_feas : IsFeasibleRec 2 prop5XBad := by
  refine ⟨fun i j ↦ by dsimp [prop5XBad]; split_ifs <;> simp, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [Fin.sum_univ_four (f := fun j : Fin 4 ↦ prop5XBad i j)]
    fin_cases i <;> norm_num [prop5XBad]
  · rw [Fin.sum_univ_two (f := fun i : Fin 2 ↦ prop5XBad i j)]
    fin_cases j <;> norm_num [prop5XBad]

private lemma prop5_on_box {τ : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ 1 / 1000)
    {ω : Fin 2 × Fin 4 → ℝ} (hω : ω ∈ prop5Box)
    {ξ : Fin 2 → Fin 4 → (Fin 2 × Fin 4 → ℝ) → ℝ} {μξ : Measure (Fin 2 × Fin 4 → ℝ)}
    [IsProbabilityMeasure μξ]
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num, by norm_num⟩) μξ)
    (hIndep : ∀ i, iIndepFun (fun j ωξ ↦ ξ i j ωξ) μξ)
    {xA xM : Fin 2 → Fin 4 → ℝ} {Y Z : Fin 2 → ℝ}
    (hxA : IsOptimalECASP τ 2 (fun i j ↦ ω (i, j)) (fun _ _ ↦ (1 / 2 : ℝ)) xA Y Z)
    (hxM_best : ∀ x', IsOptimalDIMP 2 (fun i j ↦ ω (i, j)) (fun _ _ ↦ (1 / 2 : ℝ)) x' →
      objE (fun i j ↦ ω (i, j)) ξ μξ x' ≤ objE (fun i j ↦ ω (i, j)) ξ μξ xM) :
    objE (fun i j ↦ ω (i, j)) ξ μξ xA - objE (fun i j ↦ ω (i, j)) ξ μξ xM < -7 / 50 := by
  classical
  let u' : Fin 2 → Fin 4 → ℝ := fun i j ↦ ω (i, j)
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmem : ∀ i j, ω (i, j) ∈ prop5BoxInterval (i, j) := fun i j ↦
    hω (i, j) (Set.mem_univ (i, j))
  have h00_lo : (14 : ℝ) < u' 0 0 := (hmem 0 0).1
  have h00_hi : u' 0 0 ≤ (15 : ℝ) := (hmem 0 0).2
  have h01_lo : (10 : ℝ) < u' 0 1 := (hmem 0 1).1
  have h01_hi : u' 0 1 ≤ (11 : ℝ) := (hmem 0 1).2
  have h02_lo : (12 : ℝ) < u' 0 2 := (hmem 0 2).1
  have h02_hi : u' 0 2 ≤ (13 : ℝ) := (hmem 0 2).2
  have h03_lo : (10 : ℝ) < u' 0 3 := (hmem 0 3).1
  have h03_hi : u' 0 3 ≤ (11 : ℝ) := (hmem 0 3).2
  have h10_lo : (1 : ℝ) < u' 1 0 := (hmem 1 0).1
  have h10_hi : u' 1 0 ≤ (11 / 10 : ℝ) := (hmem 1 0).2
  have h11_lo : (29 / 20 : ℝ) < u' 1 1 := (hmem 1 1).1
  have h11_hi : u' 1 1 ≤ (3 / 2 : ℝ) := (hmem 1 1).2
  have h12_lo : (7 / 5 : ℝ) < u' 1 2 := (hmem 1 2).1
  have h12_hi : u' 1 2 ≤ (36 / 25 : ℝ) := (hmem 1 2).2
  have h13_lo : (1 : ℝ) < u' 1 3 := (hmem 1 3).1
  have h13_hi : u' 1 3 ≤ (11 / 10 : ℝ) := (hmem 1 3).2
  have hu'_nn : ∀ i j, 0 ≤ u' i j := fun i j ↦ match i, j with
    | 0, 0 => by linarith | 0, 1 => by linarith | 0, 2 => by linarith | 0, 3 => by linarith
    | 1, 0 => by linarith | 1, 1 => by linarith | 1, 2 => by linarith | 1, 3 => by linarith
  have hp0_pos : (0 : ℝ) < (p₀ : ℝ) := by norm_num [p₀]
  have hgood_opt : IsOptimalDIMP 2 u' (fun _ _ ↦ (p₀ : ℝ)) prop5XGood := by
    refine ⟨prop5XGood_feas, fun x' hx' ↦ ?_⟩
    rw [objDIMP_def, objDIMP_def,
      Fin.sum_univ_two (f := fun i : Fin 2 ↦ demandDIMPVal u' _ x' i),
      Fin.sum_univ_two (f := fun i : Fin 2 ↦ demandDIMPVal u' _ prop5XGood i)]
    simp_rw [prop5_dimpVal_eq_p_mul]
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ p₀.2.1
    have hx'0 : demandMaxRec u' x' 0 ≤ u' 0 0 := by
      rw [demandMaxRec_le_iff]
      refine ⟨(hu'_nn 0 0), fun j ↦ ?_⟩
      have hj : u' 0 j ≤ u' 0 0 := match j with
        | 0 => le_rfl | 1 => by linarith | 2 => by linarith | 3 => by linarith
      exact (mul_le_of_le_one_right (hu'_nn 0 j) (hx'.le_one 0 j)).trans hj
    have hx'1 : demandMaxRec u' x' 1 ≤ u' 1 1 := by
      rw [demandMaxRec_le_iff]
      refine ⟨(hu'_nn 1 1), fun j ↦ ?_⟩
      have hj : u' 1 j ≤ u' 1 1 := match j with
        | 0 => by linarith | 1 => le_rfl | 2 => by linarith | 3 => by linarith
      exact (mul_le_of_le_one_right (hu'_nn 1 j) (hx'.le_one 1 j)).trans hj
    have hg0 : u' 0 0 ≤ demandMaxRec u' prop5XGood 0 := by
      simpa [prop5XGood] using le_demandMaxRec u' prop5XGood 0 0
    have hg1 : u' 1 1 ≤ demandMaxRec u' prop5XGood 1 := by
      simpa [prop5XGood] using le_demandMaxRec u' prop5XGood 1 1
    linarith
  have hxA_asp : IsOptimalASP τ 2 u' (fun _ _ ↦ (p₀ : ℝ)) xA :=
    ((isOptimalECASP_iff_isOptimalASP hτ).mp hxA).1
  have hxA_card : ∀ i : Fin 2, (activeSupSet xA i).card = 2 := fun i ↦
    card_activeSupSet_eq_theta_of_isOptimalECASP (by decide : Fintype.card (Fin 4) =
      2 * Fintype.card (Fin 2)) hτ (fun _ _ ↦ hp0_pos) hxA i
  have hbad_act0 : activeSupSet prop5XBad 0 = {0, 3} := by
    ext j; fin_cases j <;> simp [mem_activeSupSet_iff, prop5XBad]
  have hbad_act1 : activeSupSet prop5XBad 1 = {1, 2} := by
    ext j; fin_cases j <;> simp [mem_activeSupSet_iff, prop5XBad]
  have hbad_asp : IsFeasibleASPEps 0 2 u' (fun _ _ ↦ (p₀ : ℝ)) prop5XBad τ := by
    refine ⟨prop5XBad_feas, fun i ↦ ?_⟩
    rw [add_zero]
    have hsum_pos : ∀ j₀ : Fin 4, prop5XBad i j₀ = 1 →
        0 < ∑ j : Fin 4, Real.exp (u' i j / τ) * (p₀ : ℝ) * prop5XBad i j := fun j₀ hj0 ↦ by
      have hterm_pos : 0 < Real.exp (u' i j₀ / τ) * (p₀ : ℝ) * prop5XBad i j₀ := by
        rw [hj0, mul_one]; exact mul_pos (Real.exp_pos _) hp0_pos
      exact hterm_pos.trans_le (Finset.single_le_sum
        (f := fun j : Fin 4 ↦ Real.exp (u' i j / τ) * (p₀ : ℝ) * prop5XBad i j)
        (fun j _ ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _) p₀.2.1)
          (prop5XBad_feas.nonneg i j)) (Finset.mem_univ j₀))
    fin_cases i
    · exact hsum_pos 0 (by simp [prop5XBad])
    · exact hsum_pos 1 (by simp [prop5XBad])
  have hobjA_le := hxA_asp.2 prop5XBad hbad_asp
  let w : Fin 2 → Fin 4 → ℝ := fun i j ↦
    Real.exp ((u' i j - (if i = 0 then u' 0 0 else u' 1 1)) / τ)
  have hw_pos : ∀ i j, 0 < w i j := fun i j ↦ Real.exp_pos _
  have hw_eq0 : ∀ j : Fin 4,
      Real.exp (u' 0 j / τ) * (p₀ : ℝ) = ((p₀ : ℝ) * Real.exp (u' 0 0 / τ)) * w 0 j :=
    fun j ↦ by
      dsimp [w]
      rw [mul_assoc, ← Real.exp_add, mul_comm (p₀ : ℝ)]
      congr 2; ring_nf
  have hw_eq1 : ∀ j : Fin 4,
      Real.exp (u' 1 j / τ) * (p₀ : ℝ) = ((p₀ : ℝ) * Real.exp (u' 1 1 / τ)) * w 1 j :=
    fun j ↦ by
      dsimp [w]
      rw [mul_assoc, ← Real.exp_add, mul_comm (p₀ : ℝ)]
      congr 2; ring_nf
  have hw00 : w 0 0 = 1 := by simp [w]
  have hw11 : w 1 1 = 1 := by simp [w]
  let B0 : Finset (Fin 4) := activeSupSet xA 0
  let B1 : Finset (Fin 4) := activeSupSet xA 1
  have hprod_le : (∑ j ∈ ({0, 3} : Finset (Fin 4)), w 0 j) *
      (∑ j ∈ ({1, 2} : Finset (Fin 4)), w 1 j) ≤
      (∑ j ∈ B0, w 0 j) * (∑ j ∈ B1, w 1 j) := by
    rw [objA_def, objA_def, Fin.sum_univ_two (f := fun i : Fin 2 ↦ valA τ u' _ prop5XBad i),
      Fin.sum_univ_two (f := fun i : Fin 2 ↦ valA τ u' _ xA i)] at hobjA_le
    rw [valA_eq_tau_mul_log_sum_activeSupSet (prop5XBad_feas.1 0),
      valA_eq_tau_mul_log_sum_activeSupSet (prop5XBad_feas.1 1),
      valA_eq_tau_mul_log_sum_activeSupSet (hxA.1.1.1 0),
      valA_eq_tau_mul_log_sum_activeSupSet (hxA.1.1.1 1),
      hbad_act0, hbad_act1] at hobjA_le
    rw [← mul_add, ← mul_add, mul_le_mul_iff_right₀ hτ] at hobjA_le
    change Real.log (∑ j ∈ ({0, 3} : Finset (Fin 4)), Real.exp (u' 0 j / τ) * (p₀ : ℝ)) +
        Real.log (∑ j ∈ ({1, 2} : Finset (Fin 4)), Real.exp (u' 1 j / τ) * (p₀ : ℝ)) ≤
      Real.log (∑ j ∈ B0, Real.exp (u' 0 j / τ) * (p₀ : ℝ)) +
        Real.log (∑ j ∈ B1, Real.exp (u' 1 j / τ) * (p₀ : ℝ)) at hobjA_le
    simp_rw [hw_eq0, hw_eq1, ← Finset.mul_sum] at hobjA_le
    let C0 : ℝ := (p₀ : ℝ) * Real.exp (u' 0 0 / τ)
    let C1 : ℝ := (p₀ : ℝ) * Real.exp (u' 1 1 / τ)
    have hC0 : 0 < C0 := mul_pos hp0_pos (Real.exp_pos _)
    have hC1 : 0 < C1 := mul_pos hp0_pos (Real.exp_pos _)
    have hS0_b : 0 < ∑ j ∈ ({0, 3} : Finset (Fin 4)), w 0 j :=
      Finset.sum_pos (fun j _ ↦ hw_pos 0 j) ⟨0, by simp⟩
    have hS1_b : 0 < ∑ j ∈ ({1, 2} : Finset (Fin 4)), w 1 j :=
      Finset.sum_pos (fun j _ ↦ hw_pos 1 j) ⟨1, by simp⟩
    have hB0_ne : B0.Nonempty := Finset.card_pos.mp
      (by change 0 < (activeSupSet xA 0).card; rw [hxA_card 0]; decide)
    have hB1_ne : B1.Nonempty := Finset.card_pos.mp
      (by change 0 < (activeSupSet xA 1).card; rw [hxA_card 1]; decide)
    have hS0_A : 0 < ∑ j ∈ B0, w 0 j := Finset.sum_pos (fun j _ ↦ hw_pos 0 j) hB0_ne
    have hS1_A : 0 < ∑ j ∈ B1, w 1 j := Finset.sum_pos (fun j _ ↦ hw_pos 1 j) hB1_ne
    rw [← Real.log_mul (mul_pos hC0 hS0_b).ne' (mul_pos hC1 hS1_b).ne',
      ← Real.log_mul (mul_pos hC0 hS0_A).ne' (mul_pos hC1 hS1_A).ne',
      Real.log_le_log_iff (mul_pos (mul_pos hC0 hS0_b) (mul_pos hC1 hS1_b))
        (mul_pos (mul_pos hC0 hS0_A) (mul_pos hC1 hS1_A))] at hobjA_le
    have hre : ∀ a b : ℝ, (C0 * a) * (C1 * b) = (C0 * C1) * (a * b) := fun _ _ ↦ by ring
    rw [hre, hre] at hobjA_le
    exact le_of_mul_le_mul_left hobjA_le (mul_pos hC0 hC1)
  let z : ℝ := Real.exp (-((1 / 20 : ℝ) / τ))
  have hz_pos : 0 < z := Real.exp_pos _
  have hz_le_half : z ≤ 1 / 2 := by
    have hinv : (2 : ℝ) ≤ (1 / 20 : ℝ) / τ := by
      have : (1 / 20 : ℝ) ≥ 2 * τ := by linarith
      exact (le_div_iff₀ hτ).mpr this
    have hexp_ge : (3 : ℝ) ≤ Real.exp ((1 / 20 : ℝ) / τ) := by
      have h1 := Real.add_one_le_exp ((1 / 20 : ℝ) / τ)
      linarith
    have heq : z = (Real.exp ((1 / 20 : ℝ) / τ))⁻¹ := by
      dsimp [z]; rw [Real.exp_neg]
    rw [heq]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hbad_lb : 1 + z ^ 2 <
      (∑ j ∈ ({0, 3} : Finset (Fin 4)), w 0 j) * (∑ j ∈ ({1, 2} : Finset (Fin 4)), w 1 j) := by
    have hsum0 : 1 ≤ ∑ j ∈ ({0, 3} : Finset (Fin 4)), w 0 j := by
      rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3), hw00]
      linarith [hw_pos 0 3]
    have hsum1 : 1 + z ^ 2 < ∑ j ∈ ({1, 2} : Finset (Fin 4)), w 1 j := by
      rw [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), hw11]
      have hz2 : z ^ 2 = Real.exp (-((1 / 10 : ℝ) / τ)) := by
        dsimp [z]; rw [sq, ← Real.exp_add]; congr 1; ring
      have hw12 : z ^ 2 < w 1 2 := by
        rw [hz2]
        dsimp [w]
        apply Real.exp_lt_exp.mpr
        rw [← neg_div]
        exact (div_lt_div_iff_of_pos_right hτ).mpr (by linarith)
      linarith
    calc 1 + z ^ 2 = 1 * (1 + z ^ 2) := (one_mul _).symm
      _ < 1 * ∑ j ∈ ({1, 2} : Finset (Fin 4)), w 1 j := by gcongr
      _ ≤ (∑ j ∈ ({0, 3} : Finset (Fin 4)), w 0 j) *
          ∑ j ∈ ({1, 2} : Finset (Fin 4)), w 1 j := by gcongr
  have h_one_plus_z2_gt_one : 1 < 1 + z ^ 2 := lt_add_of_pos_right 1 (sq_pos_of_pos hz_pos)
  have hexp_100 : 4 * Real.exp (-((1 / 100 : ℝ) / τ)) < 1 := by
    have h10 : (10 : ℝ) ≤ (1 / 100 : ℝ) / τ := (le_div_iff₀ hτ).mpr (by linarith)
    have h11 : (11 : ℝ) ≤ Real.exp ((1 / 100 : ℝ) / τ) := by
      linarith [Real.add_one_le_exp ((1 / 100 : ℝ) / τ)]
    have hinv : Real.exp (-((1 / 100 : ℝ) / τ)) ≤ 1 / 11 := by
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith [h11])
    linarith
  have hdisj : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]
    intro j hj0 hj1
    have hx0 : xA 0 j = 1 := mem_activeSupSet_iff.mp hj0
    have hx1 : xA 1 j = 1 := mem_activeSupSet_iff.mp hj1
    have hcol := hxA.1.1.2.2 j
    rw [Fin.sum_univ_two (f := fun i : Fin 2 ↦ xA i j)] at hcol
    linarith
  have hw0 : ∀ j, w 0 j = Real.exp ((u' 0 j - u' 0 0) / τ) := fun _ ↦ rfl
  have hw1 : ∀ j, w 1 j = Real.exp ((u' 1 j - u' 1 1) / τ) := fun _ ↦ by simp [w]
  have h0_mem : (0 : Fin 4) ∈ B0 := by
    by_contra h0
    have hrow0 : ∑ j ∈ B0, w 0 j ≤ 2 * Real.exp (-((1 / 100 : ℝ) / τ)) := by
      have hsub : ∀ j ∈ B0, w 0 j ≤ Real.exp (-((1 / 100 : ℝ) / τ)) := fun j hj ↦ by
        have hj0 : j ≠ 0 := fun h ↦ h0 (h ▸ hj)
        have hdiff : u' 0 j - u' 0 0 ≤ -(1 / 100 : ℝ) := match j with
          | 0 => absurd rfl hj0 | 1 => by linarith | 2 => by linarith | 3 => by linarith
        rw [hw0, ← neg_div]
        exact Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hτ).mpr hdiff)
      calc ∑ j ∈ B0, w 0 j ≤ ∑ _j ∈ B0, Real.exp (-((1 / 100 : ℝ) / τ)) :=
            Finset.sum_le_sum hsub
        _ = 2 * Real.exp (-((1 / 100 : ℝ) / τ)) := by
            rw [Finset.sum_const, hxA_card 0, nsmul_eq_mul]; norm_num
    have hrow1 : ∑ j ∈ B1, w 1 j ≤ 2 := by
      have hsub : ∀ j ∈ B1, w 1 j ≤ 1 := fun j _ ↦ by
        have hdiff : u' 1 j - u' 1 1 ≤ 0 := match j with
          | 0 => by linarith | 1 => by linarith | 2 => by linarith | 3 => by linarith
        rw [hw1]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hdiff hτ.le)
      calc ∑ j ∈ B1, w 1 j ≤ ∑ _j ∈ B1, (1 : ℝ) := Finset.sum_le_sum hsub
        _ = 2 := by rw [Finset.sum_const, hxA_card 1, nsmul_eq_mul]; norm_num
    have hmul : (∑ j ∈ B0, w 0 j) * (∑ j ∈ B1, w 1 j) ≤
        (2 * Real.exp (-((1 / 100 : ℝ) / τ))) * 2 :=
      mul_le_mul hrow0 hrow1 (Finset.sum_nonneg fun j _ ↦ (hw_pos 1 j).le) (by positivity)
    linarith
  have h1_mem : (1 : Fin 4) ∈ B1 := by
    by_contra h1
    have hrow0 : ∑ j ∈ B0, w 0 j ≤ 2 := by
      have hsub : ∀ j ∈ B0, w 0 j ≤ 1 := fun j _ ↦ by
        have hdiff : u' 0 j - u' 0 0 ≤ 0 := match j with
          | 0 => by linarith | 1 => by linarith | 2 => by linarith | 3 => by linarith
        rw [hw0]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hdiff hτ.le)
      calc ∑ j ∈ B0, w 0 j ≤ ∑ _j ∈ B0, (1 : ℝ) := Finset.sum_le_sum hsub
        _ = 2 := by rw [Finset.sum_const, hxA_card 0, nsmul_eq_mul]; norm_num
    have hrow1 : ∑ j ∈ B1, w 1 j ≤ 2 * Real.exp (-((1 / 100 : ℝ) / τ)) := by
      have hsub : ∀ j ∈ B1, w 1 j ≤ Real.exp (-((1 / 100 : ℝ) / τ)) := fun j hj ↦ by
        have hj1 : j ≠ 1 := fun h ↦ h1 (h ▸ hj)
        have hdiff : u' 1 j - u' 1 1 ≤ -(1 / 100 : ℝ) := match j with
          | 0 => by linarith | 1 => absurd rfl hj1 | 2 => by linarith | 3 => by linarith
        rw [hw1, ← neg_div]
        exact Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hτ).mpr hdiff)
      calc ∑ j ∈ B1, w 1 j ≤ ∑ _j ∈ B1, Real.exp (-((1 / 100 : ℝ) / τ)) :=
            Finset.sum_le_sum hsub
        _ = 2 * Real.exp (-((1 / 100 : ℝ) / τ)) := by
            rw [Finset.sum_const, hxA_card 1, nsmul_eq_mul]; norm_num
    have hmul : (∑ j ∈ B0, w 0 j) * (∑ j ∈ B1, w 1 j) ≤
        2 * (2 * Real.exp (-((1 / 100 : ℝ) / τ))) :=
      mul_le_mul hrow0 hrow1 (Finset.sum_nonneg fun j _ ↦ (hw_pos 1 j).le) (by positivity)
    linarith
  have h1_not_B0 : (1 : Fin 4) ∉ B0 := Finset.disjoint_right.mp hdisj h1_mem
  have h0_not_B1 : (0 : Fin 4) ∉ B1 := Finset.disjoint_left.mp hdisj h0_mem
  have h2_not_B0 : (2 : Fin 4) ∉ B0 := by
    intro h2_mem
    have hB0_eq : B0 = {0, 2} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨h0_mem, Finset.singleton_subset_iff.mpr h2_mem⟩)
      (by rw [hxA_card 0, Finset.card_pair (by decide : (0 : Fin 4) ≠ 2)])).symm
    have hB1_sub : B1 ⊆ {1, 3} := fun j hj ↦ match j with
      | 0 => absurd hj h0_not_B1 | 1 => by simp | 2 => absurd hj
        (Finset.disjoint_left.mp hdisj h2_mem) | 3 => by simp
    have hB1_eq : B1 = {1, 3} := Finset.eq_of_subset_of_card_le hB1_sub
      (by rw [hxA_card 1, Finset.card_pair (by decide : (1 : Fin 4) ≠ 3)])
    have hw02 : w 0 2 ≤ z ^ 7 := by
      have hz7 : z ^ 7 = Real.exp (-((7 / 20 : ℝ) / τ)) := by
        dsimp [z]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hz7, hw0]
      refine Real.exp_le_exp.mpr ?_
      rw [← neg_div]
      exact (div_le_div_iff_of_pos_right hτ).mpr (by linarith)
    have hw13 : w 1 3 ≤ z ^ 7 := by
      have hz7 : z ^ 7 = Real.exp (-((7 / 20 : ℝ) / τ)) := by
        dsimp [z]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hz7, hw1]
      refine Real.exp_le_exp.mpr ?_
      rw [← neg_div]
      exact (div_le_div_iff_of_pos_right hτ).mpr (by linarith)
    have hrow0 : ∑ j ∈ B0, w 0 j ≤ 1 + z ^ 7 := by
      rw [hB0_eq, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2), hw00]; linarith
    have hrow1 : ∑ j ∈ B1, w 1 j ≤ 1 + z ^ 7 := by
      rw [hB1_eq, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), hw11]; linarith
    have hprod_z : (1 + z ^ 7) ^ 2 < 1 + z ^ 2 := by
      have hz5 : z ^ 5 ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_left₀ hz_pos.le hz_le_half 5
      have hz12 : z ^ 12 ≤ (1 / 2 : ℝ) ^ 12 := pow_le_pow_left₀ hz_pos.le hz_le_half 12
      have hfactor : 0 < 1 - 2 * z ^ 5 - z ^ 12 := by norm_num at hz5 hz12 ⊢; linarith
      have hdiff : (1 + z ^ 2) - (1 + z ^ 7) ^ 2 = z ^ 2 * (1 - 2 * z ^ 5 - z ^ 12) := by ring
      have hpos_diff : 0 < (1 + z ^ 2) - (1 + z ^ 7) ^ 2 := by
        rw [hdiff]; exact mul_pos (pow_pos hz_pos 2) hfactor
      linarith
    have hmul := mul_le_mul hrow0 hrow1 (Finset.sum_nonneg fun j _ ↦ (hw_pos 1 j).le)
      (by positivity)
    rw [← sq] at hmul
    linarith
  have hB0_sub : B0 ⊆ {0, 3} := fun j hj ↦ match j with
    | 0 => by simp | 1 => absurd hj h1_not_B0 | 2 => absurd hj h2_not_B0 | 3 => by simp
  have hB0_eq : B0 = {0, 3} := Finset.eq_of_subset_of_card_le hB0_sub
    (by rw [hxA_card 0, Finset.card_pair (by decide : (0 : Fin 4) ≠ 3)])
  have h3_not_B1 : (3 : Fin 4) ∉ B1 := Finset.disjoint_left.mp hdisj (hB0_eq ▸ by simp)
  have hB1_sub : B1 ⊆ {1, 2} := fun j hj ↦ match j with
    | 0 => absurd hj h0_not_B1 | 1 => by simp | 2 => by simp | 3 => absurd hj h3_not_B1
  have hB1_eq : B1 = {1, 2} := Finset.eq_of_subset_of_card_le hB1_sub
    (by rw [hxA_card 1, Finset.card_pair (by decide : (1 : Fin 4) ≠ 2)])
  have hxA_eq : xA = prop5XBad := by
    have hmem0 : ∀ j : Fin 4, xA 0 j = 1 ↔ j = 0 ∨ j = 3 := fun j ↦ by
      rw [← mem_activeSupSet_iff]; change j ∈ B0 ↔ _; rw [hB0_eq]; simp
    have hmem1 : ∀ j : Fin 4, xA 1 j = 1 ↔ j = 1 ∨ j = 2 := fun j ↦ by
      rw [← mem_activeSupSet_iff]; change j ∈ B1 ↔ _; rw [hB1_eq]; simp
    ext i j
    match i with
    | 0 =>
      rcases hxA.1.1.1 0 j with h0 | h1
      · have hnot : ¬ (j = 0 ∨ j = 3) := fun h ↦ by linarith [(hmem0 j).mpr h]
        rw [h0]; dsimp [prop5XBad]; simp [hnot]
      · have hmem' : j = 0 ∨ j = 3 := (hmem0 j).mp h1
        rw [h1]; dsimp [prop5XBad]; simp [hmem']
    | 1 =>
      rcases hxA.1.1.1 1 j with h0 | h1
      · have hnot : ¬ (j = 1 ∨ j = 2) := fun h ↦ by linarith [(hmem1 j).mpr h]
        rw [h0]; dsimp [prop5XBad]; simp [hnot]
      · have hmem' : j = 1 ∨ j = 2 := (hmem1 j).mp h1
        rw [h1]; dsimp [prop5XBad]; simp [hmem']
  have hbad_val : objE u' ξ μξ prop5XBad =
      (1 / 2 : ℝ) * u' 0 0 + (1 / 4 : ℝ) * u' 0 3 +
        (1 / 2 : ℝ) * u' 1 1 + (1 / 4 : ℝ) * u' 1 2 := by
    rw [objE_def, Fin.sum_univ_two (f := fun i : Fin 2 ↦ valE u' ξ μξ prop5XBad i)]
    have hv0 := valE_pair_eq (by decide : (0 : Fin 4) ≠ 3) (hu'_nn 0 3) (by linarith)
      (hLaw 0) (hIndep 0) hbad_act0
    have hv1 := valE_pair_eq (by decide : (1 : Fin 4) ≠ 2) (hu'_nn 1 2) (by linarith)
      (hLaw 1) (hIndep 1) hbad_act1
    rw [hv0, hv1]; dsimp [p₀]; ring
  have hgood_act0 : activeSupSet prop5XGood 0 = {0, 2} := by
    ext j; fin_cases j <;> simp [mem_activeSupSet_iff, prop5XGood]
  have hgood_act1 : activeSupSet prop5XGood 1 = {1, 3} := by
    ext j; fin_cases j <;> simp [mem_activeSupSet_iff, prop5XGood]
  have hgood_val : objE u' ξ μξ prop5XGood =
      (1 / 2 : ℝ) * u' 0 0 + (1 / 4 : ℝ) * u' 0 2 +
        (1 / 2 : ℝ) * u' 1 1 + (1 / 4 : ℝ) * u' 1 3 := by
    rw [objE_def, Fin.sum_univ_two (f := fun i : Fin 2 ↦ valE u' ξ μξ prop5XGood i)]
    have hv0 := valE_pair_eq (by decide : (0 : Fin 4) ≠ 2) (hu'_nn 0 2) (by linarith)
      (hLaw 0) (hIndep 0) hgood_act0
    have hv1 := valE_pair_eq (by decide : (1 : Fin 4) ≠ 3) (hu'_nn 1 3) (by linarith)
      (hLaw 1) (hIndep 1) hgood_act1
    rw [hv0, hv1]; dsimp [p₀]; ring
  have hxM_ge := hxM_best prop5XGood hgood_opt
  rw [hxA_eq, hbad_val]
  linarith

end Prop5PointwiseAnalysis

section Prop5Counterexample

/-- **Proposition 5 counterexample (`[DIMP]` vs `[DIMP-LP]`)**: on `|D| = 2`, `|S| = 4`, `θ = 2`,
`p₀ = 1/2`, `α = 1/2 < 3/4 = alphaMax 2 (1/2)`, and `a = ![10, 1]`, all standing hypotheses of
Theorem 1 and Proposition 5 hold on the canonical product uniform and Bernoulli measure spaces,
yet `[DIMP]` admits an `AEMeasurable` optimal selector `xM` that outperforms every `AEMeasurable`
`[ECA-SP]` optimal selector `xA` in expected utility for all sufficiently small `τ > 0`. -/
theorem dimp_prop5_counterexample :
    let D := Fin 2
    let S := Fin 4
    let θ := 2
    let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let α : ℝ := 1 / 2
    let a : D → ℝ := prop5A
    let Ωu := (D × S → ℝ)
    let Ωξ := (D × S → ℝ)
    let μu : Measure Ωu :=
      Measure.pi (fun e : D × S ↦ TauCeti.Probability.uniformMeasure (a e.1) ((1 + α) * a e.1))
    let μξ : Measure Ωξ := Measure.pi (fun _ : D × S ↦ Ber((1 : ℝ), 0, p₀))
    let u : Ωu → D → S → ℝ := fun ω i j ↦ ω (i, j)
    let ξ : D → S → Ωξ → ℝ := fun i j ω ↦ ω (i, j)
    2 ≤ θ ∧ Fintype.card S = θ * Fintype.card D ∧
      0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1 ∧
      (∀ i, 0 < a i) ∧ 0 < α ∧ α < alphaMax θ p₀ ∧
      IsProbabilityMeasure μu ∧ IsProbabilityMeasure μξ ∧
      (∀ i j, HasLaw (fun ωu ↦ u ωu i j)
        (TauCeti.Probability.uniformMeasure (a i) ((1 + α) * a i)) μu) ∧
      (∀ i, iIndepFun (fun j ωu ↦ u ωu i j) μu) ∧
      (∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μξ) ∧
      (∀ i, iIndepFun (fun j ωξ ↦ ξ i j ωξ) μξ) ∧
      ∃ xM : Ωu → D → S → ℝ,
        (∀ ωu, IsOptimalDIMP θ (u ωu) (fun _ _ ↦ (p₀ : ℝ)) (xM ωu)) ∧
        (∀ i j, AEMeasurable (fun ωu ↦ xM ωu i j) μu) ∧
        (∀ {τ : ℝ}, 0 < τ → τ ≤ 1 / (10 : ℝ) ^ 12 →
          ∀ {xA : Ωu → D → S → ℝ} {Y Z : Ωu → D → ℝ},
            (∀ ωu, IsOptimalECASP τ θ (u ωu) (fun _ _ ↦ (p₀ : ℝ)) (xA ωu) (Y ωu) (Z ωu)) →
            (∀ i j, AEMeasurable (fun ωu ↦ xA ωu i j) μu) →
            ∫ ωu, (objE (u ωu) ξ μξ (xA ωu) - objE (u ωu) ξ μξ (xM ωu)) ∂μu < 0) ∧
        (∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          ∀ {xA : Ωu → D → S → ℝ} {Y Z : Ωu → D → ℝ},
            (∀ ωu, IsOptimalECASP τ θ (u ωu) (fun _ _ ↦ (p₀ : ℝ)) (xA ωu) (Y ωu) (Z ωu)) →
            (∀ i j, AEMeasurable (fun ωu ↦ xA ωu i j) μu) →
            ∫ ωu, (objE (u ωu) ξ μξ (xA ωu) - objE (u ωu) ξ μξ (xM ωu)) ∂μu < 0) := by
  intro D S θ p₀ α a Ωu Ωξ μu μξ u ξ
  have hb_eq : ∀ i : D, (1 + α) * a i = prop5B i := fun i ↦ by
    fin_cases i <;> norm_num [α, a, prop5A, prop5B]
  have hab : ∀ i : D, a i < (1 + α) * a i := fun i ↦ by
    rw [hb_eq i]; exact prop5_ab_lt i
  have _ : ∀ e : D × S,
      IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a e.1) ((1 + α) * a e.1)) :=
    fun e ↦ ⟨by
      rw [TauCeti.Probability.uniformMeasure_apply, Set.univ_inter, Real.volume_Ioc,
        ENNReal.inv_mul_cancel (by simp [hab e.1]) ENNReal.ofReal_ne_top]⟩
  have hProbU : IsProbabilityMeasure μu := inferInstance
  have hProbXi : IsProbabilityMeasure μξ := inferInstance
  have hLaw_u : ∀ i j, HasLaw (fun ωu ↦ u ωu i j)
      (TauCeti.Probability.uniformMeasure (a i) ((1 + α) * a i)) μu :=
    fun i j ↦ piUniform_hasLaw hab i j
  have hIndep_u : ∀ i, iIndepFun (fun j ωu ↦ u ωu i j) μu := fun i ↦ piUniform_iIndepRow hab i
  have hLaw_ξ : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μξ := fun i j ↦ piBer_hasLaw p₀ i j
  have hIndep_ξ : ∀ i, iIndepFun (fun j ωξ ↦ ξ i j ωξ) μξ := fun i ↦ piBer_iIndepRow p₀ i
  have hu_meas : ∀ i j, AEMeasurable (fun ωu ↦ u ωu i j) μu :=
    fun i j ↦ (hLaw_u i j).aemeasurable
  have hu_bnd : ∀ i j, ∀ᵐ ωu ∂μu, 0 ≤ u ωu i j ∧ u ωu i j ≤ prop5B i := fun i j ↦ by
    filter_upwards [ae_mem_Ioc_of_hasLaw_uniformMeasure (hLaw_u i j)] with ωu hωu
    have ha_pos : 0 < a i := by fin_cases i <;> norm_num [a, prop5A]
    refine ⟨ha_pos.le.trans hωu.1.le, hωu.2.trans_eq (hb_eq i)⟩
  have hu_nn : ∀ i j, ∀ᵐ ωu ∂μu, 0 ≤ u ωu i j := fun i j ↦ (hu_bnd i j).mono fun _ h ↦ h.1
  have hu_pos_ae : ∀ᵐ ωu ∂μu, ∀ i j, 0 < u ωu i j ∧ u ωu i j ≤ prop5B i := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    filter_upwards [ae_mem_Ioc_of_hasLaw_uniformMeasure (hLaw_u i j)] with ωu hωu
    have ha_pos : 0 < a i := by fin_cases i <;> norm_num [a, prop5A]
    exact ⟨ha_pos.trans hωu.1, hωu.2.trans_eq (hb_eq i)⟩
  obtain ⟨xM, hxM_opt, hxM_best, hxM_meas⟩ :=
    dimp_best_selector_exists θ hu_meas hu_nn hLaw_ξ hIndep_ξ
  have hxM_int : Integrable (fun ωu ↦ objE (u ωu) ξ μξ (xM ωu)) μu :=
    integrable_objE_of_bdd hu_bnd hLaw_ξ
      (aemeasurable_objE_selector hu_meas hu_nn hLaw_ξ hIndep_ξ
        (fun ωu ↦ (hxM_opt ωu).1) hxM_meas)
  have hmain : ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 / (10 : ℝ) ^ 12 →
      ∀ {xA : Ωu → D → S → ℝ} {Y Z : Ωu → D → ℝ},
        (∀ ωu, IsOptimalECASP τ θ (u ωu) (fun _ _ ↦ (p₀ : ℝ)) (xA ωu) (Y ωu) (Z ωu)) →
        (∀ i j, AEMeasurable (fun ωu ↦ xA ωu i j) μu) →
        ∫ ωu, (objE (u ωu) ξ μξ (xA ωu) - objE (u ωu) ξ μξ (xM ωu)) ∂μu < 0 := by
    intro τ hτ hτ_le xA Y Z hxA hxA_meas
    have hτ_1000 : τ ≤ 1 / 1000 := hτ_le.trans (by norm_num)
    have hxA_int : Integrable (fun ωu ↦ objE (u ωu) ξ μξ (xA ωu)) μu :=
      integrable_objE_of_bdd hu_bnd hLaw_ξ
        (aemeasurable_objE_selector hu_meas hu_nn hLaw_ξ hIndep_ξ
          (fun ωu ↦ (hxA ωu).1.1) hxA_meas)
    let g1 : Ωu → ℝ := prop5Box.indicator (fun _ ↦ (-7 / 50 : ℝ))
    let g2 : Ωu → ℝ := (prop5TieBand τ).indicator (fun _ ↦ (17 : ℝ))
    have hg1_int : Integrable g1 μu := (integrable_const _).indicator prop5Box_measurableSet
    have hg2_int : Integrable g2 μu := (integrable_const _).indicator (prop5TieBand_measurableSet τ)
    have hae_le : ∀ᵐ ωu ∂μu,
        objE (u ωu) ξ μξ (xA ωu) - objE (u ωu) ξ μξ (xM ωu) ≤ g1 ωu + g2 ωu := by
      filter_upwards [hu_pos_ae] with ωu hωu
      by_cases htie : ωu ∈ prop5TieBand τ
      · have hg2 : g2 ωu = 17 := Set.indicator_of_mem htie _
        have hg1 : (-7 / 50 : ℝ) ≤ g1 ωu := by
          dsimp [g1, Set.indicator]
          split_ifs <;> norm_num
        have hxA_ub : objE (u ωu) ξ μξ (xA ωu) ≤ 33 / 2 := by
          rw [objE_def, Fin.sum_univ_two (f := fun i : D ↦ valE (u ωu) ξ μξ (xA ωu) i)]
          have hv0 : valE (u ωu) ξ μξ (xA ωu) 0 ≤ 15 := by
            have h1 := valE_le_demandMaxRec (u := u ωu) (p := fun _ _ ↦ p₀)
              (x := xA ωu) (i := 0) (hLaw_ξ 0)
            have h2 : demandMaxRec (u ωu) (xA ωu) 0 ≤ 15 := by
              rw [demandMaxRec_le_iff]
              refine ⟨by norm_num, fun j ↦ ?_⟩
              have hB0 : prop5B 0 = 15 := by norm_num [prop5B]
              exact (mul_le_of_le_one_right (hωu 0 j).1.le ((hxA ωu).1.1.le_one 0 j)).trans
                ((hωu 0 j).2.trans_eq hB0)
            linarith
          have hv1 : valE (u ωu) ξ μξ (xA ωu) 1 ≤ 3 / 2 := by
            have h1 := valE_le_demandMaxRec (u := u ωu) (p := fun _ _ ↦ p₀)
              (x := xA ωu) (i := 1) (hLaw_ξ 1)
            have h2 : demandMaxRec (u ωu) (xA ωu) 1 ≤ 3 / 2 := by
              rw [demandMaxRec_le_iff]
              refine ⟨by norm_num, fun j ↦ ?_⟩
              have hB1 : prop5B 1 = 3 / 2 := by norm_num [prop5B]
              exact (mul_le_of_le_one_right (hωu 1 j).1.le ((hxA ωu).1.1.le_one 1 j)).trans
                ((hωu 1 j).2.trans_eq hB1)
            linarith
          linarith
        have hxM_nn : 0 ≤ objE (u ωu) ξ μξ (xM ωu) := by
          rw [objE_def]
          refine Finset.sum_nonneg fun i _ ↦ ?_
          have h1 := p_mul_demandMaxRec_le_valE (u := u ωu) (p := fun _ _ ↦ p₀)
            (fun j _ ↦ (hωu i j).1.le) ((hxM_opt ωu).1.1 i) (fun _ _ ↦ le_rfl) (hLaw_ξ i)
          exact le_trans (mul_nonneg p₀.2.1 (demandMaxRec_nonneg _ _ _)) h1
        linarith
      · have hg2 : g2 ωu = 0 := Set.indicator_of_notMem htie _
        by_cases hbox : ωu ∈ prop5Box
        · have hg1 : g1 ωu = -7 / 50 := Set.indicator_of_mem hbox _
          have hlt := prop5_on_box hτ hτ_1000 hbox hLaw_ξ hIndep_ξ (hxA ωu) (hxM_best ωu)
          linarith
        · have hg1 : g1 ωu = 0 := Set.indicator_of_notMem hbox _
          have hdimp := prop5_outside_tie_band (by norm_num [p₀]) hτ (fun i j ↦ (hωu i j).1)
            htie (hxA ωu)
          have hle := hxM_best ωu (xA ωu) hdimp
          linarith
    have hint_le : ∫ ωu, (objE (u ωu) ξ μξ (xA ωu) - objE (u ωu) ξ μξ (xM ωu)) ∂μu ≤
        ∫ ωu, (g1 ωu + g2 ωu) ∂μu :=
      integral_mono_ae (hxA_int.sub hxM_int) (hg1_int.add hg2_int) hae_le
    have hmu_eq : μu = Measure.pi (fun e : Fin 2 × Fin 4 ↦
        TauCeti.Probability.uniformMeasure (prop5A e.1) (prop5B e.1)) := by
      dsimp [μu]
      congr 1
      ext e
      rw [hb_eq e.1]
    have hg1_val : ∫ ωu, g1 ωu ∂μu = (-7 / 50 : ℝ) * (1 / 1953125 : ℝ) := by
      dsimp [g1]
      rw [integral_indicator prop5Box_measurableSet, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_comm, show μu.real prop5Box = (μu prop5Box).toReal from rfl]
      have hmu : μu prop5Box = ENNReal.ofReal (1 / 1953125) := by
        rw [hmu_eq]; exact prop5Box_measure
      rw [hmu, ENNReal.toReal_ofReal (by norm_num)]
    have hg2_ub : ∫ ωu, g2 ωu ∂μu ≤ 17 * (1920 * τ * Real.log 2) := by
      dsimp [g2]
      rw [integral_indicator (prop5TieBand_measurableSet τ), MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_comm,
        show μu.real (prop5TieBand τ) = (μu (prop5TieBand τ)).toReal from rfl]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hmu_le : μu (prop5TieBand τ) ≤ ENNReal.ofReal (1920 * τ * Real.log 2) := by
        rw [hmu_eq]; exact prop5_tie_band_measure hτ
      have hto : (μu (prop5TieBand τ)).toReal ≤ (ENNReal.ofReal (1920 * τ * Real.log 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmu_le
      rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) hτ.le)
        (Real.log_nonneg (by norm_num)))] at hto
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hg2_num : 17 * (1920 * τ * Real.log 2) ≤ 32640 / (10 : ℝ) ^ 12 := by
      calc 17 * (1920 * τ * Real.log 2)
          ≤ 17 * (1920 * (1 / (10 : ℝ) ^ 12) * 1) := by gcongr
        _ = 32640 / (10 : ℝ) ^ 12 := by ring
    rw [integral_add hg1_int hg2_int] at hint_le
    linarith
  have halpha_lt : α < alphaMax θ p₀ := by norm_num [α, θ, p₀, alphaMax_def]
  have hfilt : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ {xA : Ωu → D → S → ℝ} {Y Z : Ωu → D → ℝ},
        (∀ ωu, IsOptimalECASP τ θ (u ωu) (fun _ _ ↦ (p₀ : ℝ)) (xA ωu) (Y ωu) (Z ωu)) →
        (∀ i j, AEMeasurable (fun ωu ↦ xA ωu i j) μu) →
        ∫ ωu, (objE (u ωu) ξ μξ (xA ωu) - objE (u ωu) ξ μξ (xM ωu)) ∂μu < 0 := by
    filter_upwards [Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (10 : ℝ) ^ 12)] with τ hτ
    exact hmain hτ.1 hτ.2
  refine ⟨le_rfl, rfl, by norm_num [p₀], by norm_num [p₀], fun i ↦ by fin_cases i <;>
    norm_num [a, prop5A], by norm_num [α], halpha_lt, hProbU, hProbXi, hLaw_u,
    hIndep_u, hLaw_ξ, hIndep_ξ, xM, hxM_opt, hxM_meas, @hmain, hfilt⟩

end Prop5Counterexample

end Papers.arxiv_2510_19122
