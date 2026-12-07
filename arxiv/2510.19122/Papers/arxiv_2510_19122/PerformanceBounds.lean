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

public import Papers.arxiv_2510_19122.Formulation
public import Papers.arxiv_2510_19122.ExponentialConeApprox

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Performance Bounds for `[SP]` and `[ECA-SP]` (Lemma 3 and Representative Injections)

Formalization of Lemma 3 and structural optimality and representative-injection lemmas for
`[ECA-SP]` and Remark 2's `ε`-shifted model `[ECA-SP]_ε` in Liu, Liu, and Qi
(`arXiv:2510.19122v3`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `demandMaxRec`: maximum recommended utility `U_i(x) = max_{j ∈ A^S} u_{ij} x_{ij}` (truncated
  at `0` on empty sets, matching `demandMaxUtil`).
- `p_mul_demandMaxRec_le_valE`, `valE_le_demandMaxRec`, `valE_le_one_sub_pow_mul_demandMaxRec`:
  stochastic bounds of Lemma 3 with and without supplier independence.
- `tau_log_add_demandMaxRec_le_valA`, `valA_le_tau_log_add_demandMaxRec_add_tau_log_theta`,
  `valA_le_valAShift`, `valAShift_le_valA_add`, `lemma_bounds`: log-sum-exp approximation bounds
  of Lemma 3.
- `exists_isFeasibleASPEps_zero_rep_of_isFeasibleRec`: representative-injection repair constructing
  a single-supplier `[A-SP]`-feasible extension preserving `demandMaxRec` whenever `|D| ≤ |S|`.
- `exists_unused_supply_of_sum_card_lt`, `addEdge_isFeasibleRec`,
  `card_activeSupSet_eq_theta_of_isOptimalASP`, `card_activeSupSet_eq_theta_of_isOptimalECASP`:
  edge-augmentation feasibility helpers and saturation at `θ` supplies per demand when
  `|S| = θ * |D|`.

## Source correspondence

- Section 3.3: Lemma 3 and Remark 2.
- Section EC.1.8: Proof of Lemma 3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ProbabilityTheory unitInterval

namespace Papers.arxiv_2510_19122

/-! ### Maximum recommended utility `U_i(x)` -/

section DemandMaxRec

variable {D S : Type*}

private lemma fold_max_nonneg_pb {α : Type*} (T : Finset α) (f : α → ℝ) :
    0 ≤ T.fold max 0 f := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih

private lemma le_fold_max_of_mem_pb {α : Type*} (T : Finset α) (f : α → ℝ) {a : α}
    (ha : a ∈ T) : f a ≤ T.fold max 0 f := by
  classical
  induction T using Finset.induction with
  | empty => cases ha
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih has)

private lemma fold_max_le_iff_pb {α : Type*} (T : Finset α) (f : α → ℝ) (c : ℝ) :
    T.fold max 0 f ≤ c ↔ 0 ≤ c ∧ ∀ a ∈ T, f a ≤ c := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, max_le_iff, ih]
    exact ⟨fun ⟨hfa, hc0, hs⟩ ↦ ⟨hc0, fun b hb ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hbs; exacts [hfa, hs b hbs]⟩,
      fun ⟨hc0, hb⟩ ↦ ⟨hb a (Finset.mem_insert_self a s), hc0,
        fun b hb' ↦ hb b (Finset.mem_insert_of_mem hb')⟩⟩

/-- Maximum recommended utility `U_i(x) = max_{j ∈ A^S} u_{ij} x_{ij}` (nonnegative fold over
`A^S`, matching `demandMaxUtil` when `ξ ≡ 1`). -/
noncomputable def demandMaxRec [Fintype S] (u : D → S → ℝ) (x : D → S → ℝ) (i : D) : ℝ :=
  Finset.univ.fold max 0 (fun j ↦ u i j * x i j)

lemma demandMaxRec_def [Fintype S] (u : D → S → ℝ) (x : D → S → ℝ) (i : D) :
    demandMaxRec u x i = Finset.univ.fold max 0 (fun j ↦ u i j * x i j) := rfl

lemma demandMaxRec_nonneg [Fintype S] (u : D → S → ℝ) (x : D → S → ℝ) (i : D) :
    0 ≤ demandMaxRec u x i :=
  fold_max_nonneg_pb Finset.univ _

lemma le_demandMaxRec [Fintype S] (u : D → S → ℝ) (x : D → S → ℝ) (i : D) (j : S) :
    u i j * x i j ≤ demandMaxRec u x i :=
  le_fold_max_of_mem_pb Finset.univ (fun k ↦ u i k * x i k) (Finset.mem_univ j)

lemma demandMaxRec_le_iff [Fintype S] (u : D → S → ℝ) (x : D → S → ℝ) (i : D) (c : ℝ) :
    demandMaxRec u x i ≤ c ↔ 0 ≤ c ∧ ∀ j : S, u i j * x i j ≤ c := by
  rw [demandMaxRec_def, fold_max_le_iff_pb]
  exact ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun j ↦ h j (Finset.mem_univ j)⟩, fun ⟨h0, h⟩ ↦ ⟨h0, fun j _ ↦ h j⟩⟩

theorem demandMaxRec_eq_zero_of_empty [Fintype S] {u : D → S → ℝ} {x : D → S → ℝ} {i : D}
    (hx : ∀ j, x i j = 0 ∨ x i j = 1) (hemp : activeSupSet x i = ∅) :
    demandMaxRec u x i = 0 := by
  refine le_antisymm ?_ (demandMaxRec_nonneg u x i)
  rw [demandMaxRec_le_iff]
  refine ⟨le_rfl, fun j ↦ ?_⟩
  have hxj : x i j = 0 := (hx j).resolve_right fun h1 ↦ by
    have hm : j ∈ activeSupSet x i := mem_activeSupSet_iff.mpr h1
    rw [hemp] at hm
    exact Finset.notMem_empty j hm
  simp [hxj]

theorem demandMaxRec_eq_sup' [Fintype S] {u : D → S → ℝ} {x : D → S → ℝ} {i : D}
    (hx : ∀ j, x i j = 0 ∨ x i j = 1) (hT : (activeSupSet x i).Nonempty)
    (hu : ∀ j ∈ activeSupSet x i, 0 ≤ u i j) :
    demandMaxRec u x i = (activeSupSet x i).sup' hT (u i) := by
  have ⟨j₀, hj₀⟩ := hT
  refine le_antisymm ?_ ?_
  · rw [demandMaxRec_le_iff]
    refine ⟨(hu j₀ hj₀).trans (Finset.le_sup' (u i) hj₀), fun j ↦ ?_⟩
    rcases hx j with h0 | h1
    · simp only [h0, mul_zero]
      exact (hu j₀ hj₀).trans (Finset.le_sup' (u i) hj₀)
    · rw [h1, mul_one]
      exact Finset.le_sup' (u i) (mem_activeSupSet_iff.mpr h1)
  · refine Finset.sup'_le hT (u i) fun j hj ↦ ?_
    have hxj : x i j = 1 := mem_activeSupSet_iff.mp hj
    simpa [hxj] using le_demandMaxRec u x i j

theorem exists_max_activeSupSet_of_nonneg [Fintype S] {u : D → S → ℝ} {x : D → S → ℝ} {i : D}
    (hx : ∀ j, x i j = 0 ∨ x i j = 1) (hT : (activeSupSet x i).Nonempty)
    (hu : ∀ j ∈ activeSupSet x i, 0 ≤ u i j) :
    ∃ j ∈ activeSupSet x i, u i j = demandMaxRec u x i := by
  obtain ⟨jstar, hjstar, hjmax⟩ := (activeSupSet x i).exists_max_image (u i) hT
  refine ⟨jstar, hjstar, le_antisymm ?_ ?_⟩
  · have hxj : x i jstar = 1 := mem_activeSupSet_iff.mp hjstar
    simpa [hxj] using le_demandMaxRec u x i jstar
  · rw [demandMaxRec_eq_sup' hx hT hu]
    exact Finset.sup'_le hT (u i) hjmax

end DemandMaxRec

/-! ### Lemma 3 (Section 3.3): `V_i^E` and `V_i^A` upper and lower bounds -/

section Lemma3Bounds

variable {D S Ω : Type*}

/-- Lemma 3(i): `pLo * U_i(x) ≤ V_i^E(x)` for any binary vector `x` (holds without assuming
independence across suppliers). -/
theorem p_mul_demandMaxRec_le_valE [Fintype S] [MeasurableSpace Ω] {u : D → S → ℝ}
    {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : D → S → ℝ} {i : D} {pLo : ℝ}
    (hu : ∀ j ∈ activeSupSet x i, 0 ≤ u i j) (hx : ∀ j, x i j = 0 ∨ x i j = 1)
    (hp : ∀ j ∈ activeSupSet x i, pLo ≤ (p i j : ℝ))
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ) :
    pLo * demandMaxRec u x i ≤ valE u ξ μ x i := by
  classical
  by_cases hT : (activeSupSet x i).Nonempty
  · obtain ⟨jstar, hjstar, hj_eq⟩ := exists_max_activeSupSet_of_nonneg hx hT hu
    have hpt : ∀ ω, u i jstar * ξ i jstar ω ≤ demandMaxUtil u ξ x i ω := fun ω ↦ by
      rw [demandMaxUtil_def]
      exact le_subsetMaxUtil_of_mem u ξ hjstar i ω
    have hInt1 : Integrable (fun ω ↦ u i jstar * ξ i jstar ω) μ := by
      have hB := integrable_subsetMaxUtil (u := u) (p := p) (i := i) hLaw ({jstar} : Finset S)
      have hae : (fun ω ↦ u i jstar * ξ i jstar ω) =ᵐ[μ]
          fun ω ↦ subsetMaxUtil u ξ ({jstar} : Finset S) i ω := by
        filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli (hLaw jstar)] with ω hω
        refine le_antisymm (le_subsetMaxUtil_of_mem u ξ (Finset.mem_singleton_self jstar) i ω) ?_
        rw [subsetMaxUtil_le_iff]
        refine ⟨?_, fun k hk ↦ ?_⟩
        · rcases hω with h0 | h1
          · simp [h0]
          · simpa [h1] using hu jstar hjstar
        · rw [Finset.mem_singleton.mp hk]
      exact hB.congr hae.symm
    have hInt2 : Integrable (fun ω ↦ demandMaxUtil u ξ x i ω) μ :=
      integrable_subsetMaxUtil (i := i) hLaw (activeSupSet x i)
    have hint_le : (p i jstar : ℝ) * u i jstar ≤ valE u ξ μ x i := by
      calc
        (p i jstar : ℝ) * u i jstar = u i jstar * (p i jstar : ℝ) := mul_comm _ _
        _ = u i jstar * ∫ ω, ξ i jstar ω ∂μ := by
          rw [TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw jstar)]
        _ = ∫ ω, u i jstar * ξ i jstar ω ∂μ := (integral_const_mul _ _).symm
        _ ≤ ∫ ω, demandMaxUtil u ξ x i ω ∂μ := integral_mono hInt1 hInt2 hpt
        _ = valE u ξ μ x i := rfl
    have hmul : pLo * demandMaxRec u x i ≤ (p i jstar : ℝ) * u i jstar := by
      rw [← hj_eq]
      exact mul_le_mul_of_nonneg_right (hp jstar hjstar) (hu jstar hjstar)
    exact hmul.trans hint_le
  · have hemp : activeSupSet x i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    rw [demandMaxRec_eq_zero_of_empty hx hemp, mul_zero, valE_eq_subsetValE, hemp, subsetValE_def]
    simp

/-- Lemma 3(ii) without supplier independence: `V_i^E(x) ≤ U_i(x)` for arbitrarily correlated
Bernoulli acceptances. -/
theorem valE_le_demandMaxRec [Fintype S] [MeasurableSpace Ω] {u : D → S → ℝ}
    {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : D → S → ℝ} {i : D}
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ) :
    valE u ξ μ x i ≤ demandMaxRec u x i := by
  have hae : ∀ᵐ ω ∂μ, demandMaxUtil u ξ x i ω ≤ demandMaxRec u x i := by
    have hall : ∀ᵐ ω ∂μ, ∀ j ∈ activeSupSet x i, ξ i j ω = 0 ∨ ξ i j ω = 1 :=
      (ae_ball_iff (activeSupSet x i).countable_toSet).mpr
        fun j _ ↦ ae_zero_or_one_of_hasLaw_bernoulli (hLaw j)
    filter_upwards [hall] with ω hω
    rw [demandMaxUtil_def, subsetMaxUtil_le_iff]
    refine ⟨demandMaxRec_nonneg u x i, fun j hj ↦ ?_⟩
    have hxj : x i j = 1 := mem_activeSupSet_iff.mp hj
    rcases hω j hj with h0 | h1
    · simp only [h0, mul_zero]
      exact demandMaxRec_nonneg u x i
    · simpa [h1, hxj] using le_demandMaxRec u x i j
  have hInt : Integrable (fun ω ↦ demandMaxUtil u ξ x i ω) μ :=
    integrable_subsetMaxUtil (i := i) hLaw (activeSupSet x i)
  rw [valE_def]
  simpa using integral_mono_ae hInt (integrable_const _) hae

/-- Exact closed form for `subsetValE` when utilities along `T` are constant `c ≥ 0` and
acceptances are independent across `S`. -/
theorem subsetValE_const_eq [MeasurableSpace Ω] {ξ : D → S → Ω → ℝ}
    {p : D → S → unitInterval} {μ : Measure Ω} [IsProbabilityMeasure μ] {i : D} {c : ℝ}
    (hc : 0 ≤ c) (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    (hIndep : iIndepFun (fun j ω ↦ ξ i j ω) μ) (T : Finset S) :
    subsetValE (fun _ _ ↦ c) ξ μ T i = (1 - ∏ j ∈ T, (1 - (p i j : ℝ))) * c := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨j₀, hj₀⟩ := hT
      have hpeel := subsetValE_eq_peel (u := fun _ _ ↦ c) (fun _ ↦ hc) hLaw hIndep hj₀
        (fun _ _ ↦ le_rfl)
      have hT'_ssub : T.erase j₀ ⊂ T := Finset.erase_ssubset hj₀
      rw [hpeel, ih (T.erase j₀) hT'_ssub]
      have hprod : ∏ j ∈ T, (1 - (p i j : ℝ)) =
          (1 - (p i j₀ : ℝ)) * ∏ j ∈ T.erase j₀, (1 - (p i j : ℝ)) := by
        rw [← Finset.mul_prod_erase T (fun j ↦ 1 - (p i j : ℝ)) hj₀]
      rw [hprod]
      ring
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hT
      simp [subsetValE_def]

/-- Lemma 3(ii) with supplier independence for demand `i`:
`V_i^E(x) ≤ (1 - (1 - pHi)^θ) * U_i(x)`. -/
theorem valE_le_one_sub_pow_mul_demandMaxRec [Fintype S] [MeasurableSpace Ω] {θ : ℕ}
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {x : D → S → ℝ} {i : D} {pHi : ℝ}
    (hx : ∀ j, x i j = 0 ∨ x i j = 1) (hcard : (activeSupSet x i).card ≤ θ)
    (hp : ∀ j ∈ activeSupSet x i, (p i j : ℝ) ≤ pHi) (hpHi : pHi ≤ 1)
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    (hIndep : iIndepFun (fun j ω ↦ ξ i j ω) μ) :
    valE u ξ μ x i ≤ (1 - (1 - pHi) ^ θ) * demandMaxRec u x i := by
  classical
  let T : Finset S := activeSupSet x i
  let U : ℝ := demandMaxRec u x i
  by_cases hT : T.Nonempty
  · have hU_nn : 0 ≤ U := demandMaxRec_nonneg u x i
    have hae : ∀ᵐ ω ∂μ, demandMaxUtil u ξ x i ω ≤ subsetMaxUtil (fun _ _ ↦ U) ξ T i ω := by
      have hall : ∀ᵐ ω ∂μ, ∀ j ∈ T, ξ i j ω = 0 ∨ ξ i j ω = 1 :=
        (ae_ball_iff T.countable_toSet).mpr fun j _ ↦ ae_zero_or_one_of_hasLaw_bernoulli (hLaw j)
      filter_upwards [hall] with ω hω
      rw [demandMaxUtil_def, subsetMaxUtil_le_iff]
      refine ⟨subsetMaxUtil_nonneg _ _ _ _ _, fun j hj ↦ ?_⟩
      have hxj : x i j = 1 := mem_activeSupSet_iff.mp hj
      have hu_le : u i j ≤ U := by simpa [U, hxj] using le_demandMaxRec u x i j
      have hmul : u i j * ξ i j ω ≤ U * ξ i j ω := by
        rcases hω j hj with h0 | h1
        · simp [h0]
        · simpa [h1] using hu_le
      exact hmul.trans (le_subsetMaxUtil_of_mem (fun _ _ ↦ U) ξ hj i ω)
    have hInt1 : Integrable (fun ω ↦ demandMaxUtil u ξ x i ω) μ :=
      integrable_subsetMaxUtil (i := i) hLaw T
    have hInt2 : Integrable (fun ω ↦ subsetMaxUtil (fun _ _ ↦ U) ξ T i ω) μ :=
      integrable_subsetMaxUtil (i := i) hLaw T
    have hle_const : valE u ξ μ x i ≤ subsetValE (fun _ _ ↦ U) ξ μ T i := by
      rw [valE_def, subsetValE_def]
      exact integral_mono_ae hInt1 hInt2 hae
    obtain ⟨j₀, hj₀⟩ := hT
    have hpHi_nn : 0 ≤ pHi := (p i j₀).2.1.trans (hp j₀ hj₀)
    have hpow_le : (1 - pHi) ^ θ ≤ (1 - pHi) ^ T.card :=
      pow_le_pow_of_le_one (sub_nonneg.mpr hpHi) (sub_le_self 1 hpHi_nn) hcard
    have hprod_le : (1 - pHi) ^ θ ≤ ∏ j ∈ T, (1 - (p i j : ℝ)) := by
      calc
        (1 - pHi) ^ θ ≤ (1 - pHi) ^ T.card := hpow_le
        _ = ∏ _j ∈ T, (1 - pHi) := by rw [Finset.prod_const]
        _ ≤ ∏ j ∈ T, (1 - (p i j : ℝ)) := by
          gcongr with j hj
          exact hp j hj
    rw [subsetValE_const_eq hU_nn hLaw hIndep T] at hle_const
    exact hle_const.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hprod_le 1) hU_nn)
  · have hemp : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    rw [valE_eq_subsetValE, show activeSupSet x i = ∅ from hemp, subsetValE_def,
      demandMaxRec_eq_zero_of_empty hx hemp]
    simp

/-- Rewrites `valA` as `τ * log (∑ j ∈ activeSupSet x i, exp (u i j / τ) * p i j)` when `x` is
binary on row `i`. -/
theorem valA_eq_tau_mul_log_sum_activeSupSet [Fintype S] {τ : ℝ} {u : D → S → ℝ}
    {p : D → S → unitInterval} {x : D → S → ℝ} {i : D}
    (hx : ∀ j, x i j = 0 ∨ x i j = 1) :
    valA τ u (fun k l ↦ (p k l : ℝ)) x i =
      τ * Real.log (∑ j ∈ activeSupSet x i, Real.exp (u i j / τ) * (p i j : ℝ)) := by
  classical
  rw [valA_def]
  congr 2
  have hzero :
      ∑ j ∈ Finset.univ \ activeSupSet x i,
        Real.exp (u i j / τ) * (p i j : ℝ) * x i j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_not : j ∉ activeSupSet x i := (Finset.mem_sdiff.mp hj).2
    have hxj : x i j = 0 := (hx j).resolve_right fun h1 ↦ hj_not (mem_activeSupSet_iff.mpr h1)
    simp [hxj]
  rw [← Finset.sum_sdiff (Finset.subset_univ (activeSupSet x i)), hzero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mem_activeSupSet_iff.mp hj, mul_one]

/-- Lemma 3(iii): `τ * log pLo + U_i(x) ≤ V_i^A(x)` whenever `activeSupSet x i` is nonempty. -/
theorem tau_log_add_demandMaxRec_le_valA [Fintype S] {τ : ℝ} {u : D → S → ℝ}
    {p : D → S → unitInterval} {x : D → S → ℝ} {i : D} {pLo : ℝ}
    (hτ : 0 < τ) (hpLo : 0 < pLo) (hT : (activeSupSet x i).Nonempty)
    (hu : ∀ j ∈ activeSupSet x i, 0 ≤ u i j) (hx : ∀ j, x i j = 0 ∨ x i j = 1)
    (hp : ∀ j ∈ activeSupSet x i, pLo ≤ (p i j : ℝ)) :
    τ * Real.log pLo + demandMaxRec u x i ≤ valA τ u (fun k l ↦ (p k l : ℝ)) x i := by
  rw [valA_eq_tau_mul_log_sum_activeSupSet hx]
  let T : Finset S := activeSupSet x i
  have hsum_pos : 0 < ∑ j ∈ T, Real.exp (u i j / τ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hT
  have hsum_le : pLo * ∑ j ∈ T, Real.exp (u i j / τ) ≤
      ∑ j ∈ T, Real.exp (u i j / τ) * (p i j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [mul_comm pLo]
    exact mul_le_mul_of_nonneg_left (hp j hj) (Real.exp_nonneg _)
  have hlog : Real.log pLo + Real.log (∑ j ∈ T, Real.exp (u i j / τ)) ≤
      Real.log (∑ j ∈ T, Real.exp (u i j / τ) * (p i j : ℝ)) := by
    rw [← Real.log_mul hpLo.ne' hsum_pos.ne']
    exact Real.log_le_log (mul_pos hpLo hsum_pos) hsum_le
  have hsup := (logSumExp_temp_bounds T hT (u i) hτ).1
  rw [← demandMaxRec_eq_sup' hx hT hu] at hsup
  calc
    τ * Real.log pLo + demandMaxRec u x i
        ≤ τ * Real.log pLo + τ * Real.log (∑ j ∈ T, Real.exp (u i j / τ)) :=
          add_le_add_right hsup _
    _ = τ * (Real.log pLo + Real.log (∑ j ∈ T, Real.exp (u i j / τ))) := by ring
    _ ≤ τ * Real.log (∑ j ∈ T, Real.exp (u i j / τ) * (p i j : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog hτ.le

/-- Lemma 3(iv): `V_i^A(x) ≤ τ * log pHi + U_i(x) + τ * log θ` whenever `activeSupSet x i` is
nonempty, has cardinality at most `θ`, and has positive acceptance probabilities bounded by
`pHi`. -/
theorem valA_le_tau_log_add_demandMaxRec_add_tau_log_theta [Fintype S] {θ : ℕ} {τ : ℝ}
    {u : D → S → ℝ} {p : D → S → unitInterval} {x : D → S → ℝ} {i : D} {pHi : ℝ}
    (hτ : 0 < τ) (hpHi : 0 < pHi) (hT : (activeSupSet x i).Nonempty)
    (hcard : (activeSupSet x i).card ≤ θ) (hu : ∀ j ∈ activeSupSet x i, 0 ≤ u i j)
    (hx : ∀ j, x i j = 0 ∨ x i j = 1)
    (hp : ∀ j ∈ activeSupSet x i, 0 < (p i j : ℝ) ∧ (p i j : ℝ) ≤ pHi) :
    valA τ u (fun k l ↦ (p k l : ℝ)) x i ≤
      τ * Real.log pHi + demandMaxRec u x i + τ * Real.log (θ : ℝ) := by
  rw [valA_eq_tau_mul_log_sum_activeSupSet hx]
  let T : Finset S := activeSupSet x i
  have hsum_pos : 0 < ∑ j ∈ T, Real.exp (u i j / τ) * (p i j : ℝ) :=
    Finset.sum_pos (fun j hj ↦ mul_pos (Real.exp_pos _) (hp j hj).1) hT
  have hsum_exp_pos : 0 < ∑ j ∈ T, Real.exp (u i j / τ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hT
  have hsum_le : ∑ j ∈ T, Real.exp (u i j / τ) * (p i j : ℝ) ≤
      pHi * ∑ j ∈ T, Real.exp (u i j / τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [mul_comm pHi]
    exact mul_le_mul_of_nonneg_left (hp j hj).2 (Real.exp_nonneg _)
  have hlog : Real.log (∑ j ∈ T, Real.exp (u i j / τ) * (p i j : ℝ)) ≤
      Real.log pHi + Real.log (∑ j ∈ T, Real.exp (u i j / τ)) := by
    rw [← Real.log_mul hpHi.ne' hsum_exp_pos.ne']
    exact Real.log_le_log hsum_pos hsum_le
  have hsup := (logSumExp_temp_bounds T hT (u i) hτ).2
  rw [← demandMaxRec_eq_sup' hx hT hu] at hsup
  have hcard_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  have hcard_le : (T.card : ℝ) ≤ (θ : ℝ) := by exact_mod_cast hcard
  have hlog_card : Real.log (T.card : ℝ) ≤ Real.log (θ : ℝ) := Real.log_le_log hcard_pos hcard_le
  calc
    τ * Real.log (∑ j ∈ T, Real.exp (u i j / τ) * (p i j : ℝ))
        ≤ τ * (Real.log pHi + Real.log (∑ j ∈ T, Real.exp (u i j / τ))) :=
          mul_le_mul_of_nonneg_left hlog hτ.le
    _ = τ * Real.log pHi + τ * Real.log (∑ j ∈ T, Real.exp (u i j / τ)) := by ring
    _ ≤ τ * Real.log pHi + (demandMaxRec u x i + τ * Real.log (T.card : ℝ)) :=
          add_le_add_right hsup _
    _ ≤ τ * Real.log pHi + (demandMaxRec u x i + τ * Real.log (θ : ℝ)) := by
          gcongr
    _ = τ * Real.log pHi + demandMaxRec u x i + τ * Real.log (θ : ℝ) := by ring

/-- **Lemma 3 (Section 3.3)**: bundled statement of the four per-demand inequalities linking
`V_i^E(x)`, `V_i^A(x)`, and `U_i(x)` on a binary feasible recommendation `x` with nonempty
recommended set for demand `i`. -/
theorem lemma_bounds [Fintype D] [Fintype S] [MeasurableSpace Ω] {θ : ℕ} {τ : ℝ}
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {x : D → S → ℝ} {i : D} {pLo pHi : ℝ}
    (hτ : 0 < τ) (hpLo : 0 < pLo) (hpHi : pHi ≤ 1)
    (hx : IsFeasibleRec θ x) (hT : (activeSupSet x i).Nonempty)
    (hu : ∀ j ∈ activeSupSet x i, 0 ≤ u i j)
    (hp : ∀ j ∈ activeSupSet x i, pLo ≤ (p i j : ℝ) ∧ (p i j : ℝ) ≤ pHi)
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    (hIndep : iIndepFun (fun j ω ↦ ξ i j ω) μ) :
    pLo * demandMaxRec u x i ≤ valE u ξ μ x i ∧
      valE u ξ μ x i ≤ (1 - (1 - pHi) ^ θ) * demandMaxRec u x i ∧
      τ * Real.log pLo + demandMaxRec u x i ≤ valA τ u (fun k l ↦ (p k l : ℝ)) x i ∧
      valA τ u (fun k l ↦ (p k l : ℝ)) x i ≤
        τ * Real.log pHi + demandMaxRec u x i + τ * Real.log (θ : ℝ) := by
  have hT' : (activeSupSet x i).Nonempty := hT
  obtain ⟨j₀, hj₀⟩ := hT'
  have hpHi_pos : 0 < pHi := hpLo.trans_le ((hp j₀ hj₀).1.trans (hp j₀ hj₀).2)
  refine ⟨p_mul_demandMaxRec_le_valE hu (hx.1 i) (fun j hj ↦ (hp j hj).1) hLaw,
    valE_le_one_sub_pow_mul_demandMaxRec (hx.1 i) (card_activeSupSet_le hx i)
      (fun j hj ↦ (hp j hj).2) hpHi hLaw hIndep,
    tau_log_add_demandMaxRec_le_valA hτ hpLo hT hu (hx.1 i) (fun j hj ↦ (hp j hj).1),
    valA_le_tau_log_add_demandMaxRec_add_tau_log_theta hτ hpHi_pos hT (card_activeSupSet_le hx i)
      hu (hx.1 i) fun j hj ↦ ⟨hpLo.trans_le (hp j hj).1, (hp j hj).2⟩⟩

/-- For `ε ≥ 0` and nonempty `activeSupSet x i`, `valA ≤ valAShift ε`. -/
theorem valA_le_valAShift [Fintype S] {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 < τ)
    {u : D → S → ℝ} {p : D → S → unitInterval} {x : D → S → ℝ} {i : D}
    (hT : (activeSupSet x i).Nonempty) (hx : ∀ j, x i j = 0 ∨ x i j = 1)
    (hp : ∀ j ∈ activeSupSet x i, 0 < (p i j : ℝ)) :
    valA τ u (fun k l ↦ (p k l : ℝ)) x i ≤ valAShift ε τ u (fun k l ↦ (p k l : ℝ)) x i := by
  rw [valAShift_def, valA_def]
  have hsum_pos : 0 < ∑ j : S, Real.exp (u i j / τ) * (p i j : ℝ) * x i j := by
    obtain ⟨j₀, hj₀⟩ := hT
    have hxj0 : x i j₀ = 1 := mem_activeSupSet_iff.mp hj₀
    have hterm_pos : 0 < Real.exp (u i j₀ / τ) * (p i j₀ : ℝ) * x i j₀ := by
      rw [hxj0, mul_one]
      exact mul_pos (Real.exp_pos _) (hp j₀ hj₀)
    have hterm_nn : ∀ j : S, 0 ≤ Real.exp (u i j / τ) * (p i j : ℝ) * x i j := fun j ↦ by
      rcases hx j with h0 | h1
      · simp [h0]
      · simp only [h1, mul_one]
        exact mul_nonneg (Real.exp_nonneg _) (p i j).2.1
    exact hterm_pos.trans_le (Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ j₀))
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hsum_pos (by linarith)) hτ.le

/-- Upper bound comparing Remark 2's shifted `valAShift ε` against unshifted `valA` when
`activeSupSet x i` is nonempty, `u ≥ 0`, and `pLo ≤ p i j`. -/
theorem valAShift_le_valA_add [Fintype S] {ε τ pLo : ℝ} (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hpLo : 0 < pLo) {u : D → S → ℝ} {p : D → S → unitInterval} {x : D → S → ℝ} {i : D}
    (hT : (activeSupSet x i).Nonempty) (hx : ∀ j, x i j = 0 ∨ x i j = 1)
    (hu : ∀ j ∈ activeSupSet x i, 0 ≤ u i j) (hp : ∀ j ∈ activeSupSet x i, pLo ≤ (p i j : ℝ)) :
    valAShift ε τ u (fun k l ↦ (p k l : ℝ)) x i ≤
      valA τ u (fun k l ↦ (p k l : ℝ)) x i + τ * Real.log (1 + ε / pLo) := by
  classical
  have hsum_eq : ∑ j : S, Real.exp (u i j / τ) * (p i j : ℝ) * x i j =
      ∑ j ∈ activeSupSet x i, Real.exp (u i j / τ) * (p i j : ℝ) := by
    have hzero :
        ∑ j ∈ Finset.univ \ activeSupSet x i,
          Real.exp (u i j / τ) * (p i j : ℝ) * x i j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_not : j ∉ activeSupSet x i := (Finset.mem_sdiff.mp hj).2
      have hxj : x i j = 0 := (hx j).resolve_right fun h1 ↦ hj_not (mem_activeSupSet_iff.mpr h1)
      simp [hxj]
    rw [← Finset.sum_sdiff (Finset.subset_univ (activeSupSet x i)), hzero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_activeSupSet_iff.mp hj, mul_one]
  obtain ⟨j₀, hj₀⟩ := hT
  have hpLo_le : pLo ≤ ∑ j ∈ activeSupSet x i, Real.exp (u i j / τ) * (p i j : ℝ) := by
    have hexp1 : 1 ≤ Real.exp (u i j₀ / τ) :=
      Real.one_le_exp (div_nonneg (hu j₀ hj₀) hτ.le)
    have hterm_le : pLo ≤ Real.exp (u i j₀ / τ) * (p i j₀ : ℝ) := by
      calc
        pLo = 1 * pLo := (one_mul pLo).symm
        _ ≤ Real.exp (u i j₀ / τ) * (p i j₀ : ℝ) :=
          mul_le_mul hexp1 (hp j₀ hj₀) hpLo.le (Real.exp_nonneg _)
    exact hterm_le.trans (Finset.single_le_sum
      (f := fun j ↦ Real.exp (u i j / τ) * (p i j : ℝ))
      (fun j _ ↦ mul_nonneg (Real.exp_nonneg _) (p i j).2.1) hj₀)
  set S_sum := ∑ j : S, Real.exp (u i j / τ) * (p i j : ℝ) * x i j
  have hS_ge : pLo ≤ S_sum := by simpa [S_sum, hsum_eq] using hpLo_le
  have hS_pos : 0 < S_sum := hpLo.trans_le hS_ge
  have h1eps_pos : 0 < 1 + ε / pLo := add_pos_of_pos_of_nonneg one_pos (div_nonneg hε hpLo.le)
  have hprod : S_sum + ε ≤ S_sum * (1 + ε / pLo) := by
    have hε_le : ε ≤ S_sum * (ε / pLo) := by
      calc
        ε = pLo * (ε / pLo) := by field_simp [hpLo.ne']
        _ ≤ S_sum * (ε / pLo) := mul_le_mul_of_nonneg_right hS_ge (div_nonneg hε hpLo.le)
    linarith
  have hlog : Real.log (S_sum + ε) ≤ Real.log S_sum + Real.log (1 + ε / pLo) := by
    rw [← Real.log_mul hS_pos.ne' h1eps_pos.ne']
    exact Real.log_le_log (add_pos_of_pos_of_nonneg hS_pos hε) hprod
  rw [valAShift_def, valA_def]
  calc
    τ * Real.log (S_sum + ε) ≤ τ * (Real.log S_sum + Real.log (1 + ε / pLo)) :=
      mul_le_mul_of_nonneg_left hlog hτ.le
    _ = τ * Real.log S_sum + τ * Real.log (1 + ε / pLo) := by ring

end Lemma3Bounds

/-! ### Representative-injection repair (`|D| ≤ |S|`) and edge-saturation helpers -/

section StructuralOptimality

variable {D S : Type*}

/-- **Representative-injection repair (`|D| ≤ |S|`)**: given any binary feasible `x : D → S → ℝ`
and `1 ≤ θ`, `0 ≤ u`, `0 < p`, there exists a single-recommendation feasible matrix
`x_tilde` (`IsFeasibleASPEps 0 θ u p x_tilde τ` and `IsFeasibleRec 1 x_tilde`) with
`(activeSupSet x_tilde i).card = 1` and `demandMaxRec u x i ≤ demandMaxRec u x_tilde i` for all
demands `i` (with equality whenever `activeSupSet x i` is nonempty). -/
theorem exists_isFeasibleASPEps_zero_rep_of_isFeasibleRec [Fintype D] [Fintype S]
    (hcard : Fintype.card D ≤ Fintype.card S) {θ : ℕ} (hθ : 1 ≤ θ) (τ : ℝ)
    {u : D → S → ℝ} {p : D → S → unitInterval} (hu : ∀ i j, 0 ≤ u i j)
    (hp : ∀ i j, 0 < (p i j : ℝ)) {x : D → S → ℝ} (hx : IsFeasibleRec θ x) :
    ∃ x_tilde : D → S → ℝ,
      IsFeasibleRec 1 x_tilde ∧
      IsFeasibleASPEps 0 θ u (fun i j ↦ (p i j : ℝ)) x_tilde τ ∧
      (∀ i : D, (activeSupSet x_tilde i).card = 1) ∧
      (∀ i : D, demandMaxRec u x i ≤ demandMaxRec u x_tilde i) := by
  classical
  let D₁ : Finset D := Finset.univ.filter (fun i ↦ (activeSupSet x i).Nonempty)
  have hrep_ex : ∀ i : D, ∃ j : S, i ∈ D₁ →
      j ∈ activeSupSet x i ∧ u i j = demandMaxRec u x i := by
    intro i
    by_cases hi : i ∈ D₁
    · have hne : (activeSupSet x i).Nonempty := (Finset.mem_filter.mp hi).2
      obtain ⟨j, hj, hju⟩ := exists_max_activeSupSet_of_nonneg (hx.1 i) hne (fun j _ ↦ hu i j)
      exact ⟨j, fun _ ↦ ⟨hj, hju⟩⟩
    · by_cases hDe : Nonempty D
      · have hSpos : 0 < Fintype.card S := lt_of_lt_of_le Fintype.card_pos hcard
        obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hSpos
        exact ⟨j₀, fun hmem ↦ False.elim (hi hmem)⟩
      · exact False.elim (hDe ⟨i⟩)
  choose rep hrep using hrep_ex
  have hrep_inj : Set.InjOn rep (D₁ : Set D) := by
    intro i₁ hi₁ i₂ hi₂ heq
    by_contra hne
    have hdisj := activeSupSet_disjoint hx hne
    have hm₁ := (hrep i₁ hi₁).1
    have hm₂ := (hrep i₂ hi₂).1
    rw [heq] at hm₁
    exact Finset.disjoint_left.mp hdisj hm₁ hm₂
  let usedS : Finset S := D₁.image rep
  have hused_card : usedS.card = D₁.card := Finset.card_image_of_injOn hrep_inj
  let D₀ : Finset D := Finset.univ \ D₁
  let S₀ : Finset S := Finset.univ \ usedS
  have hD_split : D₁.card + D₀.card = Fintype.card D := by
    simpa [D₀, Finset.card_univ, Nat.add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D₁)
  have hS_split : usedS.card + S₀.card = Fintype.card S := by
    simpa [S₀, Finset.card_univ, Nat.add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedS)
  have hrem_le : D₀.card ≤ S₀.card := by omega
  let eD₀ : D₀ ≃ Fin D₀.card := Fintype.equivFinOfCardEq (Fintype.card_coe D₀)
  let eS₀ : Fin S₀.card ≃ S₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm
  let g : D → S := fun i ↦
    if hi : i ∈ D₁ then rep i else (eS₀ (Fin.castLE hrem_le (eD₀ ⟨i, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ i, hi⟩⟩))).1
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ heq
    by_cases h1 : i₁ ∈ D₁ <;> by_cases h2 : i₂ ∈ D₁
    · simp only [g, h1, h2, ↓reduceDIte] at heq
      exact hrep_inj h1 h2 heq
    · exfalso
      simp only [g, h1, h2, ↓reduceDIte] at heq
      have hm1 : rep i₁ ∈ usedS := Finset.mem_image_of_mem rep h1
      have hm2 : (eS₀ (Fin.castLE hrem_le (eD₀ ⟨i₂, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ i₂, h2⟩⟩))).1 ∈ S₀ := (eS₀ _).2
      rw [heq] at hm1
      exact (Finset.mem_sdiff.mp hm2).2 hm1
    · exfalso
      simp only [g, h1, h2, ↓reduceDIte] at heq
      have hm1 : (eS₀ (Fin.castLE hrem_le (eD₀ ⟨i₁, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ i₁, h1⟩⟩))).1 ∈ S₀ := (eS₀ _).2
      have hm2 : rep i₂ ∈ usedS := Finset.mem_image_of_mem rep h2
      rw [← heq] at hm2
      exact (Finset.mem_sdiff.mp hm1).2 hm2
    · simp only [g, h1, h2, ↓reduceDIte] at heq
      have hsub : eS₀ (Fin.castLE hrem_le (eD₀ ⟨i₁, _⟩)) =
          eS₀ (Fin.castLE hrem_le (eD₀ ⟨i₂, _⟩)) := Subtype.ext heq
      have hfin := Fin.castLE_injective hrem_le (eS₀.injective hsub)
      exact congrArg Subtype.val (eD₀.injective hfin)
  let x_tilde : D → S → ℝ := fun i j ↦ if j = g i then 1 else 0
  have hact_eq : ∀ i : D, activeSupSet x_tilde i = {g i} := fun i ↦ by
    ext j
    simp [x_tilde, eq_comm]
  have hx1 : IsFeasibleRec 1 x_tilde := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [x_tilde]; split_ifs <;> simp
    · simp [x_tilde]
    · have hle : ∑ i : D, x_tilde i j ≤ ∑ i : D, (if g i = j then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        dsimp only [x_tilde]
        by_cases h : j = g i <;> simp [h, eq_comm]
      have hcard1 : (Finset.univ.filter fun i : D ↦ g i = j).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i₁ hi₁ i₂ hi₂
        exact hg_inj ((Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂).2.symm)
      calc
        ∑ i : D, x_tilde i j ≤ ∑ i : D, (if g i = j then (1 : ℝ) else 0) := hle
        _ = ((Finset.univ.filter fun i : D ↦ g i = j).card : ℝ) := by rw [Finset.sum_boole]
        _ ≤ 1 := by exact_mod_cast hcard1
  have hxθ : IsFeasibleRec θ x_tilde :=
    ⟨hx1.1, fun i ↦ (hx1.2.1 i).trans (by exact_mod_cast hθ), hx1.2.2⟩
  have hasp : IsFeasibleASPEps 0 θ u (fun i j ↦ (p i j : ℝ)) x_tilde τ := by
    refine ⟨hxθ, fun i ↦ ?_⟩
    rw [add_zero]
    have hsum : ∑ j : S, Real.exp (u i j / τ) * (p i j : ℝ) * x_tilde i j =
        Real.exp (u i (g i) / τ) * (p i (g i) : ℝ) := by
      have hterm : ∀ j : S, Real.exp (u i j / τ) * (p i j : ℝ) * x_tilde i j =
          if j = g i then Real.exp (u i (g i) / τ) * (p i (g i) : ℝ) else 0 := fun j ↦ by
        dsimp only [x_tilde]
        split_ifs with h
        · rw [h]
          ring
        · ring
      simp_rw [hterm]
      simp
    rw [hsum]
    exact mul_pos (Real.exp_pos _) (hp i (g i))
  refine ⟨x_tilde, hx1, hasp, fun i ↦ by rw [hact_eq i, Finset.card_singleton], fun i ↦ ?_⟩
  by_cases hi : i ∈ D₁
  · have hgi : g i = rep i := by simp [g, hi]
    have hxj : x_tilde i (g i) = 1 := by simp [x_tilde]
    have hle := le_demandMaxRec u x_tilde i (g i)
    rw [hxj, mul_one, hgi, (hrep i hi).2] at hle
    exact hle
  · have hemp : activeSupSet x i = ∅ := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.nonempty_iff_ne_empty.mpr hne⟩)
    rw [demandMaxRec_eq_zero_of_empty (hx.1 i) hemp]
    exact demandMaxRec_nonneg u x_tilde i

/-- Pigeonhole helper: whenever total active edges `∑ i, (activeSupSet x i).card < |S|`, there
exists an unassigned supplier `j₀` (`∀ i, x i j₀ = 0`). -/
theorem exists_unused_supply_of_sum_card_lt [Fintype D] [Fintype S] {θ : ℕ} {x : D → S → ℝ}
    (hx : IsFeasibleRec θ x) (hsum_lt : ∑ i : D, (activeSupSet x i).card < Fintype.card S) :
    ∃ j₀ : S, ∀ i : D, x i j₀ = 0 := by
  by_contra hnone
  push Not at hnone
  have hcol1 : ∀ j : S, 1 ≤ ∑ i : D, x i j := fun j ↦ by
    obtain ⟨i, hi⟩ := hnone j
    have hi1 : x i j = 1 := (hx.1 i j).resolve_left hi
    calc
      (1 : ℝ) = x i j := hi1.symm
      _ ≤ ∑ i' : D, x i' j :=
        Finset.single_le_sum (fun i' _ ↦ hx.nonneg i' j) (Finset.mem_univ i)
  have hge : (Fintype.card S : ℝ) ≤ ∑ i : D, ((activeSupSet x i).card : ℝ) := by
    calc
      (Fintype.card S : ℝ) = ∑ _j : S, (1 : ℝ) := by simp
      _ ≤ ∑ j : S, ∑ i : D, x i j := Finset.sum_le_sum fun j _ ↦ hcol1 j
      _ = ∑ i : D, ∑ j : S, x i j := Finset.sum_comm
      _ = ∑ i : D, ((activeSupSet x i).card : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ sum_eq_card_activeSupSet hx i
  have hlt_real : (∑ i : D, ((activeSupSet x i).card : ℝ)) < (Fintype.card S : ℝ) := by
    exact_mod_cast hsum_lt
  linarith

/-- Adding one edge `(i₀, j₀)` to `x` yields a binary feasible matrix `x'` (`IsFeasibleRec θ x'`)
whenever `j₀` is unassigned (`∀ i, x i j₀ = 0`) and `(activeSupSet x i₀).card < θ`. -/
theorem addEdge_isFeasibleRec [Fintype D] [Fintype S] {θ : ℕ} {x x' : D → S → ℝ}
    (hx : IsFeasibleRec θ x) {i₀ : D} {j₀ : S} (hlt : (activeSupSet x i₀).card < θ)
    (hj₀ : ∀ i : D, x i j₀ = 0) (hx'_1 : x' i₀ j₀ = 1)
    (hx'_other : ∀ i j, ¬(i = i₀ ∧ j = j₀) → x' i j = x i j) :
    IsFeasibleRec θ x' := by
  classical
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · by_cases hij : i = i₀ ∧ j = j₀
    · rw [hij.1, hij.2, hx'_1]; exact Or.inr rfl
    · rw [hx'_other i j hij]; exact hx.1 i j
  · by_cases hi : i = i₀
    · have hsum : ∑ j : S, x' i j = (∑ j : S, x i₀ j) + 1 := by
        have hterm : ∀ j : S, x' i j = x i₀ j + (if j = j₀ then 1 else 0) := fun j ↦ by
          by_cases hj : j = j₀
          · simp [hi, hj, hx'_1, hj₀ i₀]
          · have hneq : ¬(i = i₀ ∧ j = j₀) := fun h ↦ hj h.2
            rw [hx'_other i j hneq, hi, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), add_zero]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp
      rw [hsum, sum_eq_card_activeSupSet hx i₀]
      exact_mod_cast Nat.succ_le_of_lt hlt
    · have hsum : ∑ j : S, x' i j = ∑ j : S, x i j :=
        Finset.sum_congr rfl fun j _ ↦ hx'_other i j (fun h ↦ hi h.1)
      rw [hsum]
      exact hx.2.1 i
  · by_cases hj : j = j₀
    · have hsum : ∑ i : D, x' i j = 1 := by
        have hterm : ∀ i : D, x' i j = if i = i₀ then 1 else 0 := fun i ↦ by
          by_cases hi : i = i₀
          · simp [hi, hj, hx'_1]
          · have hneq : ¬(i = i₀ ∧ j = j₀) := fun h ↦ hi h.1
            rw [hx'_other i j hneq, hj, hj₀ i, ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
        simp_rw [hterm]
        simp
      rw [hsum]
    · have hsum : ∑ i : D, x' i j = ∑ i : D, x i j :=
        Finset.sum_congr rfl fun i _ ↦ hx'_other i j (fun h ↦ hj h.2)
      rw [hsum]
      exact hx.2.2 j

/-- **Saturation under `|S| = θ * |D|`**: every `[A-SP]` optimal solution recommends exactly `θ`
suppliers to every demand when `0 < τ` and all `p i j > 0`. -/
theorem card_activeSupSet_eq_theta_of_isOptimalASP [Fintype D] [Fintype S] {θ : ℕ}
    (hS : Fintype.card S = θ * Fintype.card D) {τ : ℝ} (hτ : 0 < τ)
    {u : D → S → ℝ} {p : D → S → unitInterval} (hp : ∀ i j, 0 < (p i j : ℝ))
    {xA : D → S → ℝ} (hxA : IsOptimalASP τ θ u (fun i j ↦ (p i j : ℝ)) xA) (i₀ : D) :
    (activeSupSet xA i₀).card = θ := by
  classical
  refine le_antisymm (card_activeSupSet_le hxA.1.1 i₀) ?_
  by_contra hlt
  push Not at hlt
  have hsum_lt : ∑ i : D, (activeSupSet xA i).card < Fintype.card S := by
    have hle_sum : ∑ i ∈ Finset.univ.erase i₀, (activeSupSet xA i).card ≤
        ∑ _i ∈ Finset.univ.erase i₀, θ :=
      Finset.sum_le_sum fun i _ ↦ card_activeSupSet_le hxA.1.1 i
    have hsplit : ∑ i : D, (activeSupSet xA i).card =
        (activeSupSet xA i₀).card + ∑ i ∈ Finset.univ.erase i₀, (activeSupSet xA i).card :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ (activeSupSet xA i).card)
        (Finset.mem_univ i₀)).symm
    have hcard_er : (Finset.univ.erase i₀ : Finset D).card + 1 = Fintype.card D :=
      Finset.card_erase_add_one (Finset.mem_univ i₀)
    have hmul_eq : (∑ _i ∈ Finset.univ.erase i₀, θ) + θ = θ * Fintype.card D := by
      simp only [Finset.sum_const, smul_eq_mul]
      calc
        (Finset.univ.erase i₀).card * θ + θ = ((Finset.univ.erase i₀).card + 1) * θ := by ring
        _ = Fintype.card D * θ := by rw [hcard_er]
        _ = θ * Fintype.card D := Nat.mul_comm _ _
    omega
  obtain ⟨j₀, hj₀⟩ := exists_unused_supply_of_sum_card_lt hxA.1.1 hsum_lt
  let x' : D → S → ℝ := fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else xA i j
  have hx'_rec : IsFeasibleRec θ x' :=
    addEdge_isFeasibleRec hxA.1.1 hlt hj₀ (by simp [x']) fun i j hij ↦ by simp [x', hij]
  have hsum_i₀ : ∑ j : S, Real.exp (u i₀ j / τ) * (p i₀ j : ℝ) * x' i₀ j =
      (∑ j : S, Real.exp (u i₀ j / τ) * (p i₀ j : ℝ) * xA i₀ j) +
        Real.exp (u i₀ j₀ / τ) * (p i₀ j₀ : ℝ) := by
    have hterm : ∀ j : S,
        Real.exp (u i₀ j / τ) * (p i₀ j : ℝ) * x' i₀ j =
          Real.exp (u i₀ j / τ) * (p i₀ j : ℝ) * xA i₀ j +
            (if j = j₀ then Real.exp (u i₀ j₀ / τ) * (p i₀ j₀ : ℝ) else 0) := fun j ↦ by
      dsimp only [x']
      by_cases hj : j = j₀
      · simp [hj, hj₀ i₀]
      · simp [hj]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
  have hY'_pos : ∀ i : D, 0 < ∑ j : S, Real.exp (u i j / τ) * (p i j : ℝ) * x' i j := by
    intro i
    by_cases hi : i = i₀
    · rw [hi, hsum_i₀]
      have hAi0 : 0 < ∑ j : S, Real.exp (u i₀ j / τ) * (p i₀ j : ℝ) * xA i₀ j := by
        simpa only [add_zero] using hxA.1.2 i₀
      linarith [mul_pos (Real.exp_pos (u i₀ j₀ / τ)) (hp i₀ j₀)]
    · have hsum : ∑ j : S, Real.exp (u i j / τ) * (p i j : ℝ) * x' i j =
          ∑ j : S, Real.exp (u i j / τ) * (p i j : ℝ) * xA i j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [x', hi]
      rw [hsum]
      simpa only [add_zero] using hxA.1.2 i
  have hobj_lt : objA τ u (fun k l ↦ (p k l : ℝ)) xA < objA τ u (fun k l ↦ (p k l : ℝ)) x' := by
    rw [objA_def, objA_def]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hi : i = i₀
      · rw [hi, valA_def, valA_def, hsum_i₀]
        have hAi0 : 0 < ∑ j : S, Real.exp (u i₀ j / τ) * (p i₀ j : ℝ) * xA i₀ j := by
          simpa only [add_zero] using hxA.1.2 i₀
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log hAi0 (by linarith [mul_pos (Real.exp_pos (u i₀ j₀ / τ)) (hp i₀ j₀)]))
          hτ.le
      · have hsum : ∑ j : S, Real.exp (u i j / τ) * (p i j : ℝ) * x' i j =
            ∑ j : S, Real.exp (u i j / τ) * (p i j : ℝ) * xA i j :=
          Finset.sum_congr rfl fun j _ ↦ by simp [x', hi]
        rw [valA_def, valA_def, hsum]
    · rw [valA_def, valA_def, hsum_i₀]
      have hAi0 : 0 < ∑ j : S, Real.exp (u i₀ j / τ) * (p i₀ j : ℝ) * xA i₀ j := by
        simpa only [add_zero] using hxA.1.2 i₀
      exact mul_lt_mul_of_pos_left
        (Real.log_lt_log hAi0 (by linarith [mul_pos (Real.exp_pos (u i₀ j₀ / τ)) (hp i₀ j₀)])) hτ
  have hle_opt := hxA.2 x' ⟨hx'_rec, fun i ↦ by simpa only [add_zero] using hY'_pos i⟩
  linarith

theorem card_activeSupSet_eq_theta_of_isOptimalECASP [Fintype D] [Fintype S] {θ : ℕ}
    (hS : Fintype.card S = θ * Fintype.card D) {τ : ℝ} (hτ : 0 < τ)
    {u : D → S → ℝ} {p : D → S → unitInterval} (hp : ∀ i j, 0 < (p i j : ℝ))
    {xA : D → S → ℝ} {Y Z : D → ℝ}
    (hxA : IsOptimalECASP τ θ u (fun i j ↦ (p i j : ℝ)) xA Y Z) (i₀ : D) :
    (activeSupSet xA i₀).card = θ :=
  card_activeSupSet_eq_theta_of_isOptimalASP hS hτ hp
    ((isOptimalECASP_iff_isOptimalASP hτ).mp hxA).1 i₀

end StructuralOptimality

end Papers.arxiv_2510_19122
