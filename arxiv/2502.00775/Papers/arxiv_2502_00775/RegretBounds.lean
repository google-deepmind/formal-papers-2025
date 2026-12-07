module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, El Mehdi Saad, Peter
   Richtárik, Francesco Orabona, "ATA: Adaptive Task Allocation for Efficient Resource
   Management in Distributed Machine Learning", arXiv:2502.00775 (v2),
   https://arxiv.org/abs/2502.00775. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00775.ATAProtocol

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.Moments.OrliczCondExp

/-!
# Proxy-Time Equivalence (`eq:enc`), Bad-Round Counting, and `ATA` Regret Bound (`thm:main`)

Formalization of the proxy-loss vs expected actual computation time equivalence (`eq:enc`),
finite-partition round-tower expectation bounds, generic bad-round counting, and the repaired
regret bound for `ATA` (`thm:main`) in `arXiv:2502.00775v2`.

## Main declarations

* `Papers.arxiv_2502_00775.expected_actualTime_bounds`: two-sided equivalence (`eq:enc`)
  `ℓ(a, μ) ≤ E[C(a)] ≤ (1 + 4 η log B) ℓ(a, μ)`.
* `Papers.arxiv_2502_00775.integral_actualTime_protocolAlloc_le`: round-tower computation time
  bound for `pastBlock`-adapted protocols.
* `Papers.arxiv_2502_00775.proxyLoss_ras_le_minExpectedRoundTime`: lower bound
  `K ℓ(\bar a, μ) ≤ C_K^*`.
* `Papers.arxiv_2502_00775.ataRegretBound`, `thm_main_repaired`: repaired `ATA` regret bound
  with `max (α^2) (α Δ_i)`.
* `Papers.arxiv_2502_00775.thm_main_of_psiOrliczNorm_le`: exact `α^2` `ATA` bound under
  uncentered `ψ_1` norm upper bound `‖X_i‖_{ψ_1} ≤ α`.

## Source correspondence

* `Sections/algorithm.tex`: `\label{eq:enc}`.
* `Sections/theoretical.tex`: `\label{thm:main}`.
* `Sections/appendix_Mehdi.tex`: `\label{proof:thm:main}`, `\label{sec:proof_2}`.

## Formalization Notes

* `Sections/theoretical.tex`, `thm:main` / `Sections/appendix_Mehdi.tex`, `proof:thm:main`: the
  un-repaired `α^2` regret coefficient fails in the large-gap regime `α ≪ Δ_i` because
  controlling the linear `4 α ln(2 k^2) / K_{i,k}` term in `conf(i,k)` requires
  `Ω(α ln K / Δ_i)` pulls (repaired with `max (α^2) (α Δ_i)` in `thm_main_repaired`; refuted
  in `Papers.arxiv_2502_00775.Counterexamples`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2502_00775

/-! ### Proxy-loss vs expected computation time (`eq:enc`) and tower bounds -/

section ProxyTimeEquivalence

private lemma memOrliczPsi_one_finset_sum {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {Z : ι → Ω → ℝ} (hZ_meas : ∀ i ∈ s, AEStronglyMeasurable (Z i) P)
    (hZ_mem : ∀ i ∈ s, MemOrliczPsi 1 (Z i) P) :
    MemOrliczPsi 1 (fun ω ↦ ∑ i ∈ s, Z i ω) P ∧
      psiOrliczNorm 1 (fun ω ↦ ∑ i ∈ s, Z i ω) P ≤ ∑ i ∈ s, psiOrliczNorm 1 (Z i) P := by
  classical
  induction s using Finset.induction with
  | empty =>
      refine ⟨?_, ?_⟩
      · change MemOrliczPsi 1 (0 : Ω → ℝ) P
        rw [memOrliczPsi_iff, eOrliczPsiNorm_zero zero_lt_one]
        exact ENNReal.zero_ne_top
      · simp only [Finset.sum_empty]
        change psiOrliczNorm 1 (0 : Ω → ℝ) P ≤ 0
        rw [psiOrliczNorm_zero zero_lt_one]
  | @insert a s ha ih =>
      have ha_m := hZ_meas a (Finset.mem_insert_self a s)
      have ha_mem := hZ_mem a (Finset.mem_insert_self a s)
      obtain ⟨hs_mem, hs_le⟩ := ih (fun i hi ↦ hZ_meas i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hZ_mem i (Finset.mem_insert_of_mem hi))
      have hs_m : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) P :=
        Finset.aestronglyMeasurable_fun_sum s fun i hi ↦ hZ_meas i (Finset.mem_insert_of_mem hi)
      have heq : (fun ω ↦ ∑ i ∈ insert a s, Z i ω) =
          Z a + fun ω ↦ ∑ i ∈ s, Z i ω := by
        ext ω
        exact Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha]
      refine ⟨ha_mem.add_of_one_le le_rfl ha_m hs_m hs_mem, ?_⟩
      exact (psiOrliczNorm_add_le_of_one_le le_rfl ha_m hs_m ha_mem hs_mem).trans
        (add_le_add le_rfl hs_le)

private lemma measurable_actualTime_fixed {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (a : Fin n → ℕ) {Y : Fin n → Fin B → Ω → ℝ} (hY_meas : ∀ i u, Measurable (Y i u)) :
    Measurable (fun ω ↦ actualTime a (fun i u ↦ Y i u ω)) := by
  by_cases h : (suppFinset a).Nonempty
  · simp_rw [actualTime_def]
    simp only [h, ↓reduceDIte]
    have heq : (fun ω ↦ (suppFinset a).sup' h
          fun i ↦ ∑ u : Fin B, if (u : ℕ) < a i then Y i u ω else 0) =
        (suppFinset a).sup' h
          (fun i ω ↦ ∑ u : Fin B, if (u : ℕ) < a i then Y i u ω else 0) :=
      funext fun ω ↦ by simp
    rw [heq]
    refine Finset.measurable_sup' h fun i _ ↦ Finset.measurable_sum _ fun u _ ↦ ?_
    split_ifs
    · exact hY_meas i u
    · exact measurable_const
  · simp_rw [actualTime_def]
    simp only [h, ↓reduceDIte]
    exact measurable_const

private lemma integrable_actualTime_fixed {n B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (a : Fin n → ℕ)
    {Y : Fin n → Fin B → Ω → ℝ} (hY_meas : ∀ i u, Measurable (Y i u))
    (hY_mem : ∀ i u, MemOrliczPsi 1 (Y i u) P) :
    Integrable (fun ω ↦ actualTime a (fun i u ↦ Y i u ω)) P := by
  have hint_sum : Integrable (fun ω ↦ ∑ i : Fin n, ∑ u : Fin B, |Y i u ω|) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun u _ ↦
      ((hY_mem i u).integrable zero_lt_one (hY_meas i u).aestronglyMeasurable).abs
  refine hint_sum.mono' (measurable_actualTime_fixed a hY_meas).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_actualTime_le_sum a (fun i u ↦ Y i u ω)

/-- **Two-sided proxy-loss / expected-time equivalence (`eq:enc`)**: for any feasible allocation
`a ∈ ActionSet n B` (`B > 0`), `ℓ(a, μ) ≤ E[C(a)] ≤ (1 + 4 η log B) ℓ(a, μ)`. -/
theorem expected_actualTime_bounds {n B : ℕ} (hB : 0 < B) {a : Fin n → ℕ}
    (ha : a ∈ ActionSet n B) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Fin n → Fin B → Ω → ℝ} (hY_meas : ∀ i u, Measurable (Y i u))
    (hY_mem : ∀ i u, MemOrliczPsi 1 (Y i u) P) {μ_vec : Fin n → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ_vec i) (hY_mean : ∀ i u, ∫ ω, Y i u ω ∂P = μ_vec i) {η : ℝ}
    (hY_η : ∀ i u, psiOrliczNorm 1 (fun ω ↦ Y i u ω - μ_vec i) P ≤ η * μ_vec i) :
    proxyLoss a μ_vec ≤ ∫ ω, actualTime a (fun i u ↦ Y i u ω) ∂P ∧
      ∫ ω, actualTime a (fun i u ↦ Y i u ω) ∂P ≤
        (1 + 4 * η * Real.log (B : ℝ)) * proxyLoss a μ_vec := by
  have hsupp : (suppFinset a).Nonempty := suppFinset_nonempty_of_actionSet hB ha
  have hn : 0 < n := hsupp.choose.pos
  have hint_C : Integrable (fun ω ↦ actualTime a (fun i u ↦ Y i u ω)) P :=
    integrable_actualTime_fixed a hY_meas hY_mem
  have hY_int : ∀ i u, Integrable (Y i u) P :=
    fun i u ↦ (hY_mem i u).integrable zero_lt_one (hY_meas i u).aestronglyMeasurable
  let S : Fin n → Ω → ℝ := fun i ω ↦ ∑ u : Fin B, if (u : ℕ) < a i then Y i u ω else 0
  have hS_meas : ∀ i, Measurable (S i) := fun i ↦ Finset.measurable_sum _ fun u _ ↦ by
    split_ifs
    · exact hY_meas i u
    · exact measurable_const
  have hS_mem : ∀ i, MemOrliczPsi 1 (S i) P := fun i ↦ by
    have hZ_meas : ∀ u ∈ (Finset.univ : Finset (Fin B)),
        AEStronglyMeasurable (fun ω ↦ if (u : ℕ) < a i then Y i u ω else 0) P := fun u _ ↦ by
      split_ifs
      · exact (hY_meas i u).aestronglyMeasurable
      · exact aestronglyMeasurable_const
    have hZ_mem : ∀ u ∈ (Finset.univ : Finset (Fin B)),
        MemOrliczPsi 1 (fun ω ↦ if (u : ℕ) < a i then Y i u ω else 0) P := fun u _ ↦ by
      split_ifs
      · exact hY_mem i u
      · change MemOrliczPsi 1 (0 : Ω → ℝ) P
        rw [memOrliczPsi_iff, eOrliczPsiNorm_zero zero_lt_one]
        exact ENNReal.zero_ne_top
    exact (memOrliczPsi_one_finset_sum Finset.univ hZ_meas hZ_mem).1
  have hS_int : ∀ i, Integrable (S i) P := fun i ↦ integrable_finsetSum _ fun u _ ↦ by
    split_ifs
    · exact hY_int i u
    · exact integrable_zero Ω ℝ P
  have hS_card : ∀ i : Fin n,
      (Finset.univ.filter fun u : Fin B ↦ (u : ℕ) < a i).card = a i := fun i ↦ by
    have hle : a i ≤ B := by
      calc a i ≤ ∑ j : Fin n, a j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        _ = B := mem_actionSet_iff.mp ha
    conv_rhs => rw [← Finset.card_range (a i)]
    refine Finset.card_bij (fun u _ ↦ (u : ℕ)) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hu ⊢
      exact hu
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, hk.trans_le hle⟩, by simpa using hk, rfl⟩
  have hS_mean : ∀ i, ∫ ω, S i ω ∂P = (a i : ℝ) * μ_vec i := fun i ↦ by
    dsimp only [S]
    rw [integral_finsetSum _ fun u _ ↦ by
      split_ifs <;> [exact hY_int i u; exact integrable_zero Ω ℝ P]]
    calc ∑ u : Fin B, ∫ ω, (if (u : ℕ) < a i then Y i u ω else 0) ∂P
        = ∑ u : Fin B, (if (u : ℕ) < a i then μ_vec i else 0) :=
          Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> [exact hY_mean i u; simp]
      _ = ∑ _u ∈ Finset.univ.filter (fun u : Fin B ↦ (u : ℕ) < a i), μ_vec i := by
          rw [Finset.sum_filter]
      _ = (a i : ℝ) * μ_vec i := by simp [hS_card i]
  have hC_eq : (fun ω ↦ actualTime a (fun i u ↦ Y i u ω)) =
      fun ω ↦ (suppFinset a).sup' hsupp (fun i ↦ S i ω) := by
    ext ω
    simp [actualTime_def, hsupp, S]
  have hsupp_le_C : ∀ i ∈ suppFinset a, (a i : ℝ) * μ_vec i ≤
      ∫ ω, actualTime a (fun i u ↦ Y i u ω) ∂P := fun i hi ↦ by
    rw [← hS_mean i, hC_eq]
    exact integral_mono (hS_int i) (hC_eq ▸ hint_C) fun ω ↦
      Finset.le_sup' (fun j ↦ S j ω) hi
  have hlow : proxyLoss a μ_vec ≤ ∫ ω, actualTime a (fun i u ↦ Y i u ω) ∂P := by
    obtain ⟨i₀, hi₀⟩ := exists_eq_proxyLoss hn a μ_vec
    rw [← hi₀]
    by_cases hai : 0 < a i₀
    · exact hsupp_le_C i₀ (mem_suppFinset_iff.mpr hai)
    · have hai0 : a i₀ = 0 := by omega
      rw [hai0, Nat.cast_zero, zero_mul]
      obtain ⟨j, hj⟩ := hsupp
      have hj_nn : 0 ≤ (a j : ℝ) * μ_vec j := mul_nonneg (Nat.cast_nonneg _) (hμ_nn j)
      exact hj_nn.trans (hsupp_le_C j hj)
  refine ⟨hlow, ?_⟩
  by_cases hμ0 : ∀ i : Fin n, μ_vec i = 0
  · have hY_ae0 : ∀ i u, Y i u =ᵐ[P] 0 := fun i u ↦ by
      have h0 : psiOrliczNorm 1 (Y i u) P = 0 := by
        have hsub : (fun ω ↦ Y i u ω - μ_vec i) = Y i u := by ext ω; simp [hμ0 i]
        have hle := hY_η i u
        rw [hsub, hμ0 i, mul_zero] at hle
        exact le_antisymm hle (psiOrliczNorm_nonneg 1 _ P)
      exact ae_eq_zero_of_psiOrliczNorm_one_eq_zero (hY_meas i u).aestronglyMeasurable
        (hY_mem i u) h0
    have hall0 : ∀ᵐ ω ∂P, ∀ i : Fin n, ∀ u : Fin B, Y i u ω = 0 :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun u ↦ hY_ae0 i u
    have hC0 : (fun ω ↦ actualTime a (fun i u ↦ Y i u ω)) =ᵐ[P] 0 := by
      filter_upwards [hall0] with ω hω
      simp only [Pi.zero_apply, actualTime_def, hsupp, ↓reduceDIte]
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le hsupp _ fun i _ ↦ le_of_eq (Finset.sum_eq_zero fun u _ ↦ by
          split_ifs <;> simp [hω i u])
      · obtain ⟨j, hj⟩ := hsupp
        exact le_trans (le_of_eq (Finset.sum_eq_zero fun u _ ↦ by
          split_ifs <;> simp [hω j u]).symm)
          (Finset.le_sup' (fun i ↦ ∑ u : Fin B, if (u : ℕ) < a i then Y i u ω else 0) hj)
    rw [integral_congr_ae hC0]
    simp only [Pi.zero_apply, integral_zero]
    have hpl0 : proxyLoss a μ_vec = 0 := by
      obtain ⟨i₀, hi₀⟩ := exists_eq_proxyLoss hn a μ_vec
      rw [← hi₀, hμ0 i₀, mul_zero]
    rw [hpl0, mul_zero]
  · push Not at hμ0
    obtain ⟨i_pos, hi_pos_ne⟩ := hμ0
    have hi_pos : 0 < μ_vec i_pos := lt_of_le_of_ne (hμ_nn i_pos) (Ne.symm hi_pos_ne)
    have hη_nn : 0 ≤ η := by
      let u0 : Fin B := ⟨0, hB⟩
      have hle := (psiOrliczNorm_nonneg 1 _ P).trans (hY_η i_pos u0)
      nlinarith
    have hS_norm : ∀ i ∈ suppFinset a,
        psiOrliczNorm 1 (fun ω ↦ S i ω - ∫ ω', S i ω' ∂P) P ≤ η * proxyLoss a μ_vec := by
      intro i _
      let f_u : Fin B → Ω → ℝ := fun u ω ↦ if (u : ℕ) < a i then Y i u ω - μ_vec i else 0
      have hdiff : (fun ω ↦ S i ω - ∫ ω', S i ω' ∂P) = fun ω ↦ ∑ u : Fin B, f_u u ω := by
        ext ω
        rw [hS_mean i]
        dsimp only [S, f_u]
        have hmul : (a i : ℝ) * μ_vec i =
            ∑ u : Fin B, if (u : ℕ) < a i then μ_vec i else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, hS_card i, nsmul_eq_mul]
        rw [hmul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        split_ifs <;> ring
      rw [hdiff]
      have hf_meas : ∀ u ∈ (Finset.univ : Finset (Fin B)),
          AEStronglyMeasurable (f_u u) P := fun u _ ↦ by
        dsimp only [f_u]; split_ifs
        · exact ((hY_meas i u).sub_const _).aestronglyMeasurable
        · exact aestronglyMeasurable_const
      have hf_mem : ∀ u ∈ (Finset.univ : Finset (Fin B)), MemOrliczPsi 1 (f_u u) P := fun u _ ↦ by
        dsimp only [f_u]; split_ifs
        · have hconst : MemOrliczPsi 1 (fun _ : Ω ↦ μ_vec i) P := by
            rw [memOrliczPsi_iff, eOrliczPsiNorm_const zero_lt_one]
            exact ENNReal.ofReal_ne_top
          exact (hY_mem i u).sub_of_one_le le_rfl (hY_meas i u).aestronglyMeasurable
            aestronglyMeasurable_const hconst
        · change MemOrliczPsi 1 (0 : Ω → ℝ) P
          rw [memOrliczPsi_iff, eOrliczPsiNorm_zero zero_lt_one]
          exact ENNReal.zero_ne_top
      have hsum_le := (memOrliczPsi_one_finset_sum Finset.univ hf_meas hf_mem).2
      refine hsum_le.trans ?_
      calc ∑ u : Fin B, psiOrliczNorm 1 (f_u u) P
          ≤ ∑ u : Fin B, (if (u : ℕ) < a i then η * μ_vec i else 0) :=
            Finset.sum_le_sum fun u _ ↦ by
              dsimp only [f_u]; split_ifs
              · exact hY_η i u
              · change psiOrliczNorm 1 (0 : Ω → ℝ) P ≤ 0
                rw [psiOrliczNorm_zero zero_lt_one]
        _ = (a i : ℝ) * (η * μ_vec i) := by
            rw [← Finset.sum_filter, Finset.sum_const, hS_card i, nsmul_eq_mul]
        _ = η * ((a i : ℝ) * μ_vec i) := by ring
        _ ≤ η * proxyLoss a μ_vec :=
            mul_le_mul_of_nonneg_left (mul_le_proxyLoss a μ_vec i) hη_nn
    have hmax := (integral_sup'_le_of_memOrliczPsi_one (suppFinset a) hsupp
      (fun i _ ↦ (hS_meas i).aestronglyMeasurable) (fun i _ ↦ hS_mem i) hS_norm).2
    rw [← hC_eq] at hmax
    have hsup_mean_le : (suppFinset a).sup' hsupp (fun i ↦ ∫ ω', S i ω' ∂P) ≤
        proxyLoss a μ_vec := by
      refine Finset.sup'_le hsupp _ fun i _ ↦ ?_
      rw [hS_mean i]
      exact mul_le_proxyLoss a μ_vec i
    have hlog_le : Real.log ((suppFinset a).card : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hsupp.card_pos)
        (Nat.cast_le.mpr (suppFinset_card_le_budget ha))
    have hpl_nn : 0 ≤ proxyLoss a μ_vec := proxyLoss_nonneg hμ_nn
    have h4η_nn : 0 ≤ 4 * η * proxyLoss a μ_vec := by positivity
    calc ∫ ω, actualTime a (fun i u ↦ Y i u ω) ∂P
        ≤ (suppFinset a).sup' hsupp (fun i ↦ ∫ ω', S i ω' ∂P) +
            4 * (η * proxyLoss a μ_vec) * Real.log ((suppFinset a).card : ℝ) := hmax
      _ ≤ proxyLoss a μ_vec + 4 * η * proxyLoss a μ_vec * Real.log (B : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left hlog_le h4η_nn]
      _ = (1 + 4 * η * Real.log (B : ℝ)) * proxyLoss a μ_vec := by ring

/-- Round-`r` tower bound for any `pastBlock n B r`-measurable allocation rule `a`:
`E[C(a_r)] ≤ (1 + 4 η log B) E[ℓ(a_r, μ)]`. -/
lemma integral_actualTime_protocolAlloc_le {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {lcb : ℕ → ℕ → ℝ → ℝ} (hlcb_meas : ∀ q m, Measurable (lcb q m))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (hX_indep : iIndepFun X P) {μ_vec : Fin n → ℝ} (hμ_nn : ∀ i, 0 ≤ μ_vec i)
    (hX_mem : ∀ p, MemOrliczPsi 1 (X p) P) (hX_mean : ∀ p, ∫ ω, X p ω ∂P = μ_vec p.1)
    {η : ℝ} (hX_η : ∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ η * μ_vec p.1)
    (r : ℕ) :
    ∫ ω, actualTime (protocolAlloc n B lcb (fun p ↦ X p ω) r)
        (fun i u ↦ X (i, r, u) ω) ∂P ≤
      (1 + 4 * η * Real.log (B : ℝ)) *
        ∫ ω, proxyLoss (protocolAlloc n B lcb (fun p ↦ X p ω) r) μ_vec ∂P := by
  let a_r : Ω → Fin n → ℕ := fun ω ↦ protocolAlloc n B lcb (fun p ↦ X p ω) r
  have ha_past : Measurable[TauCeti.Probability.blockSigma X (pastBlock n B r)] a_r :=
    measurable_protocolAlloc_past hlcb_meas X r
  have ha_meas : Measurable a_r :=
    ha_past.mono (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hX_meas p) le_rfl
  have hmem_act : ∀ ω, a_r ω ∈ ActionFinset n B := fun ω ↦
    mem_actionFinset_iff.mpr (protocolAlloc_mem_actionSet hn lcb (fun p ↦ X p ω) r)
  have hC_decomp : (fun ω ↦ actualTime (a_r ω) (fun i u ↦ X (i, r, u) ω)) =
      fun ω ↦ ∑ b ∈ ActionFinset n B,
        (if a_r ω = b then (1 : ℝ) else 0) * actualTime b (fun i u ↦ X (i, r, u) ω) := by
    ext ω
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [hmem_act ω]
  have hL_decomp : (fun ω ↦ proxyLoss (a_r ω) μ_vec) =
      fun ω ↦ ∑ b ∈ ActionFinset n B,
        (if a_r ω = b then (1 : ℝ) else 0) * proxyLoss b μ_vec := by
    ext ω
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [hmem_act ω]
  let ind_b : (Fin n → ℕ) → Ω → ℝ := fun b ω ↦ if a_r ω = b then 1 else 0
  have hind_past : ∀ b, Measurable[TauCeti.Probability.blockSigma X (pastBlock n B r)]
      (ind_b b) := fun b ↦ by
    classical
    exact Measurable.ite (measurableSet_eq_fun ha_past measurable_const)
      measurable_const measurable_const
  have hind_meas : ∀ b, Measurable (ind_b b) := fun b ↦
    (hind_past b).mono (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hX_meas p) le_rfl
  have hind_int : ∀ b, Integrable (ind_b b) P := fun b ↦
    Integrable.of_bound (hind_meas b).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      dsimp only [ind_b]; split_ifs <;> norm_num)
  have hCb_round : ∀ b, Measurable[TauCeti.Probability.blockSigma X (roundBlock n B r)]
      (fun ω ↦ actualTime b (fun i u ↦ X (i, r, u) ω)) := fun b ↦
    measurable_actualTime_roundBlock X b r
  have hCb_int : ∀ b, Integrable (fun ω ↦ actualTime b (fun i u ↦ X (i, r, u) ω)) P := fun b ↦
    integrable_actualTime_fixed b (fun i u ↦ hX_meas (i, r, u)) (fun i u ↦ hX_mem (i, r, u))
  have h_indep : ∀ b, IndepFun (ind_b b) (fun ω ↦ actualTime b (fun i u ↦ X (i, r, u) ω)) P :=
    fun b ↦ by
      have hX_sub : iIndepFun
          (fun p : ↥(pastBlock n B r ∪ roundBlock n B r) ↦ X p) P :=
        hX_indep.precomp Subtype.val_injective
      exact TauCeti.Probability.indepFun_of_measurable_blockSigma hX_sub
        (fun p _ ↦ hX_meas p) (disjoint_pastBlock_roundBlock n B r) (hind_past b) (hCb_round b)
  have hterm_int : ∀ b ∈ ActionFinset n B,
      Integrable (fun ω ↦ ind_b b ω * actualTime b (fun i u ↦ X (i, r, u) ω)) P :=
    fun b _ ↦ (h_indep b).integrable_mul (hind_int b) (hCb_int b)
  have hterm_le : ∀ b ∈ ActionFinset n B,
      ∫ ω, ind_b b ω * actualTime b (fun i u ↦ X (i, r, u) ω) ∂P ≤
        (1 + 4 * η * Real.log (B : ℝ)) * (∫ ω, ind_b b ω * proxyLoss b μ_vec ∂P) := by
    intro b hb
    rw [(h_indep b).integral_fun_mul_eq_mul_integral
      (hind_int b).aestronglyMeasurable (hCb_int b).aestronglyMeasurable,
      integral_mul_const]
    have hind_nn : 0 ≤ ∫ ω, ind_b b ω ∂P := integral_nonneg fun ω ↦ by
      dsimp only [ind_b]; split_ifs <;> norm_num
    have henc := (expected_actualTime_bounds hB (mem_actionFinset_iff.mp hb)
      (fun i u ↦ hX_meas (i, r, u)) (fun i u ↦ hX_mem (i, r, u)) hμ_nn
      (fun i u ↦ hX_mean (i, r, u)) (fun i u ↦ hX_η (i, r, u))).2
    calc (∫ ω, ind_b b ω ∂P) * ∫ ω, actualTime b (fun i u ↦ X (i, r, u) ω) ∂P
        ≤ (∫ ω, ind_b b ω ∂P) * ((1 + 4 * η * Real.log (B : ℝ)) * proxyLoss b μ_vec) :=
          mul_le_mul_of_nonneg_left henc hind_nn
      _ = (1 + 4 * η * Real.log (B : ℝ)) * ((∫ ω, ind_b b ω ∂P) * proxyLoss b μ_vec) := by
          ring
  have hC_int : ∫ ω, actualTime (a_r ω) (fun i u ↦ X (i, r, u) ω) ∂P =
      ∑ b ∈ ActionFinset n B, ∫ ω, ind_b b ω * actualTime b (fun i u ↦ X (i, r, u) ω) ∂P := by
    have hfun : (fun ω ↦ actualTime (a_r ω) (fun i u ↦ X (i, r, u) ω)) =
        fun ω ↦ ∑ b ∈ ActionFinset n B, ind_b b ω * actualTime b (fun i u ↦ X (i, r, u) ω) :=
      hC_decomp
    rw [hfun, integral_finsetSum _ hterm_int]
  have hL_int : ∫ ω, proxyLoss (a_r ω) μ_vec ∂P =
      ∑ b ∈ ActionFinset n B, ∫ ω, ind_b b ω * proxyLoss b μ_vec ∂P := by
    have hfun : (fun ω ↦ proxyLoss (a_r ω) μ_vec) =
        fun ω ↦ ∑ b ∈ ActionFinset n B, ind_b b ω * proxyLoss b μ_vec := hL_decomp
    rw [hfun, integral_finsetSum _ fun b _ ↦ (hind_int b).mul_const _]
  rw [hC_int, hL_int, Finset.mul_sum]
  exact Finset.sum_le_sum hterm_le

/-- Lower bound `K * ℓ(RAS μ B, μ) ≤ C_K^*` comparing the optimal proxy loss to the optimal
expected round computation time. -/
lemma proxyLoss_ras_le_minExpectedRoundTime {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (hX_mem : ∀ p, MemOrliczPsi 1 (X p) P) {μ_vec : Fin n → ℝ} (hμ_nn : ∀ i, 0 ≤ μ_vec i)
    (hX_mean : ∀ p, ∫ ω, X p ω ∂P = μ_vec p.1)
    {η : ℝ} (hX_η : ∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ η * μ_vec p.1)
    (K : ℕ) :
    (K : ℝ) * proxyLoss (RAS μ_vec B) μ_vec ≤ minExpectedRoundTime hn X P K := by
  rw [minExpectedRoundTime_def]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine Finset.le_inf' _ _ fun a ha ↦ ?_
  have ha_set := mem_actionFinset_iff.mp ha
  exact (ras_optimality hμ_nn ha_set).trans
    (expected_actualTime_bounds hB ha_set (fun i u ↦ hX_meas (i, 0, u))
      (fun i u ↦ hX_mem (i, 0, u)) hμ_nn (fun i u ↦ hX_mean (i, 0, u))
      (fun i u ↦ hX_η (i, 0, u))).1

end ProxyTimeEquivalence

/-! ### Generic bad-round counting and telescoping bound -/

section BadRoundCounting

/-- Canonical bad-round trigger: smallest worker index achieving the suboptimal proxy loss
`ℓ(a_r, μ) > ℓ(RAS μ B, μ)`. -/
def badTrigger (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ) (μ_vec : Fin n → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) : Prop :=
  let a := protocolAlloc n B lcb x r
  proxyLoss (RAS μ_vec B) μ_vec < (a i : ℝ) * μ_vec i ∧
    (a i : ℝ) * μ_vec i = proxyLoss a μ_vec ∧
    ∀ j : Fin n, j < i → (a j : ℝ) * μ_vec j < (a i : ℝ) * μ_vec i

/-- Definitional expansion of `badTrigger`. -/
lemma badTrigger_def (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ) (μ_vec : Fin n → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    badTrigger n B lcb μ_vec x r i ↔
      let a := protocolAlloc n B lcb x r
      proxyLoss (RAS μ_vec B) μ_vec < (a i : ℝ) * μ_vec i ∧
        (a i : ℝ) * μ_vec i = proxyLoss a μ_vec ∧
        ∀ j : Fin n, j < i → (a j : ℝ) * μ_vec j < (a i : ℝ) * μ_vec i := by rfl

/-- Cumulative count `N_i(r)` of bad rounds `< r` triggered by worker `i`. -/
def badTriggerCount (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ) (μ_vec : Fin n → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) : ℕ :=
  let _ := Classical.decPred (fun q ↦ badTrigger n B lcb μ_vec x q i)
  ((Finset.range r).filter fun q ↦ badTrigger n B lcb μ_vec x q i).card

/-- Definitional expansion of `badTriggerCount`. -/
lemma badTriggerCount_def (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ) (μ_vec : Fin n → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    badTriggerCount n B lcb μ_vec x r i =
      let _ := Classical.decPred (fun q ↦ badTrigger n B lcb μ_vec x q i)
      ((Finset.range r).filter fun q ↦ badTrigger n B lcb μ_vec x q i).card := by rfl

/-- Base-case count `badTriggerCount ... 0 i = 0`. -/
@[simp]
lemma badTriggerCount_zero (n B : ℕ) (lcb : ℕ → ℕ → ℝ → ℝ) (μ_vec : Fin n → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (i : Fin n) :
    badTriggerCount n B lcb μ_vec x 0 i = 0 := by
  rw [badTriggerCount_def]
  simp

private lemma badTrigger_unique {n B : ℕ} {lcb : ℕ → ℕ → ℝ → ℝ} {μ_vec : Fin n → ℝ}
    {x : (Fin n × ℕ × Fin B) → ℝ} {r : ℕ} {i₁ i₂ : Fin n}
    (h1 : badTrigger n B lcb μ_vec x r i₁) (h2 : badTrigger n B lcb μ_vec x r i₂) :
    i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := h2.2.2 i₁ hlt
    linarith [h1.2.1, h2.2.1]
  · rfl
  · have := h1.2.2 i₂ hgt
    linarith [h1.2.1, h2.2.1]

private lemma exists_badTrigger_of_proxyLoss_lt {n B : ℕ} (hn : 0 < n) {lcb : ℕ → ℕ → ℝ → ℝ}
    {μ_vec : Fin n → ℝ} {x : (Fin n × ℕ × Fin B) → ℝ} {r : ℕ}
    (hlt : proxyLoss (RAS μ_vec B) μ_vec < proxyLoss (protocolAlloc n B lcb x r) μ_vec) :
    ∃ i : Fin n, badTrigger n B lcb μ_vec x r i := by
  classical
  let a := protocolAlloc n B lcb x r
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ (a i : ℝ) * μ_vec i = proxyLoss a μ_vec
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := exists_eq_proxyLoss hn a μ_vec
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i := S.min' hSne
  have hi_mem := Finset.mem_filter.mp (S.min'_mem hSne)
  refine ⟨i, hi_mem.2.symm ▸ hlt, hi_mem.2, fun j hji ↦ ?_⟩
  have hle : (a j : ℝ) * μ_vec j ≤ (a i : ℝ) * μ_vec i := by
    rw [hi_mem.2]
    exact mul_le_proxyLoss a μ_vec j
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.trans hi_mem.2⟩
  exact absurd (S.min'_le j hjS) (not_le_of_gt hji)

/-- A bad round triggered by `i` forces `μ_i > 0`, over-allocation on `i`, and a shortfall on
some other worker `j ≠ i`. -/
lemma badTrigger_overAlloc_and_shortfall {n B : ℕ} {lcb : ℕ → ℕ → ℝ → ℝ}
    {μ_vec : Fin n → ℝ} (hμ_nn : ∀ i, 0 ≤ μ_vec i) {x : (Fin n × ℕ × Fin B) → ℝ}
    {r : ℕ} {i : Fin n} (htrig : badTrigger n B lcb μ_vec x r i) :
    0 < μ_vec i ∧
      RAS μ_vec B i + overAllocStep μ_vec B i ≤ protocolAlloc n B lcb x r i ∧
      ∃ j : Fin n, j ≠ i ∧ protocolAlloc n B lcb x r j + 1 ≤ RAS μ_vec B j := by
  let a := protocolAlloc n B lcb x r
  have hpl_nn : 0 ≤ proxyLoss (RAS μ_vec B) μ_vec := proxyLoss_nonneg hμ_nn
  have hμi_pos : 0 < μ_vec i := by
    by_contra! hle
    have h0 : μ_vec i = 0 := le_antisymm hle (hμ_nn i)
    have hlt := htrig.1
    rw [h0, mul_zero] at hlt
    linarith
  have hover : RAS μ_vec B i + overAllocStep μ_vec B i ≤ a i :=
    add_overAllocStep_le_of_proxyLoss_lt hμi_pos htrig.1
  have h1_le_k : 1 ≤ overAllocStep μ_vec B i := one_le_overAllocStep hμi_pos
  have hai_gt : RAS μ_vec B i < a i := by omega
  have hsum_a : ∑ u : Fin n, a u = B :=
    mem_actionSet_iff.mp (protocolAlloc_mem_actionSet i.pos lcb x r)
  have hsum_bar : ∑ u : Fin n, RAS μ_vec B u = B :=
    mem_actionSet_iff.mp (ras_mem_actionSet i.pos μ_vec)
  have hex : ∃ j ∈ Finset.univ.erase i, a j < RAS μ_vec B j := by
    by_contra! hall
    have hle_erase : ∑ u ∈ Finset.univ.erase i, RAS μ_vec B u ≤
        ∑ u ∈ Finset.univ.erase i, a u :=
      Finset.sum_le_sum fun u hu ↦ hall u hu
    have hsum1 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
    have hsum2 := Finset.add_sum_erase Finset.univ (RAS μ_vec B) (Finset.mem_univ i)
    omega
  obtain ⟨j, hj_mem, hj_lt⟩ := hex
  exact ⟨hμi_pos, hover, j, (Finset.mem_erase.mp hj_mem).1, by dsimp only [a] at hj_lt; omega⟩

/-- Cumulative sample count lower bound `N_i(r) * (\bar a_i + k_i) ≤ K_{i,r}`. -/
lemma overAllocStep_mul_le_protocolCount_of_badTrigger {n B : ℕ}
    {lcb : ℕ → ℕ → ℝ → ℝ} {μ_vec : Fin n → ℝ} (hμ_nn : ∀ i, 0 ≤ μ_vec i)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) :
    badTriggerCount n B lcb μ_vec x r i * (RAS μ_vec B i + overAllocStep μ_vec B i) ≤
      protocolCount n B lcb x r i := by
  classical
  rw [protocolCount_eq_sum, badTriggerCount]
  let S := (Finset.range r).filter fun q ↦ badTrigger n B lcb μ_vec x q i
  calc S.card * (RAS μ_vec B i + overAllocStep μ_vec B i)
      = ∑ _q ∈ S, (RAS μ_vec B i + overAllocStep μ_vec B i) := by simp
    _ ≤ ∑ q ∈ S, protocolAlloc n B lcb x q i := Finset.sum_le_sum fun q hq ↦
          (badTrigger_overAlloc_and_shortfall hμ_nn (Finset.mem_filter.mp hq).2).2.1
    _ ≤ ∑ q ∈ Finset.range r, protocolAlloc n B lcb x q i :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private lemma sum_inv_sq_drop_zero_le_one (K : ℕ) :
    ∑ r ∈ Finset.range K, (if r = 0 then (0 : ℝ) else 1 / ((r + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
  have hle : ∀ r : ℕ, (if r = 0 then (0 : ℝ) else 1 / ((r + 1 : ℕ) : ℝ) ^ 2) ≤
      (if r = 0 then (0 : ℝ) else 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) := by
    intro r
    split_ifs with hr
    · exact le_rfl
    · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
      have h1 : (r : ℝ) * ((r + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      have h2 : 1 / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) h1
      refine h2.trans_eq ?_
      field_simp [hr_pos.ne']
      push_cast; ring
  refine (Finset.sum_le_sum fun r _ ↦ hle r).trans ?_
  clear hle
  cases K with
  | zero => simp
  | succ K =>
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero]
      have hsub : ∀ k : ℕ, ∑ r ∈ Finset.range k,
          (if r + 1 = 0 then (0 : ℝ) else 1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 1 + 1 : ℕ) : ℝ)) =
          1 - 1 / ((k + 1 : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            ring
      rw [hsub K]
      have hpos : (0 : ℝ) ≤ 1 / ((K + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma measurableSet_badTrigger {n B : ℕ} {lcb : ℕ → ℕ → ℝ → ℝ}
    (hlcb_meas : ∀ q m, Measurable (lcb q m)) (μ_vec : Fin n → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {X : (Fin n × ℕ × Fin B) → Ω → ℝ}
    (hX_meas : ∀ p, Measurable (X p)) (r : ℕ) (i : Fin n) :
    MeasurableSet {ω | badTrigger n B lcb μ_vec (fun p ↦ X p ω) r i} := by
  have ha : Measurable (fun ω ↦ protocolAlloc n B lcb (fun p ↦ X p ω) r) :=
    measurable_protocolAlloc hlcb_meas hX_meas r
  have hai : ∀ u : Fin n, Measurable fun ω ↦
      ((protocolAlloc n B lcb (fun p ↦ X p ω) r u : ℕ) : ℝ) * μ_vec u := fun u ↦
    (measurable_from_top.comp ((measurable_pi_apply u).comp ha)).mul_const _
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hpl : Measurable fun ω ↦ proxyLoss (protocolAlloc n B lcb (fun p ↦ X p ω) r) μ_vec := by
    have heq : (fun ω ↦ proxyLoss (protocolAlloc n B lcb (fun p ↦ X p ω) r) μ_vec) =
        Finset.univ.sup' hne (fun u ω ↦
          ((protocolAlloc n B lcb (fun p ↦ X p ω) r u : ℕ) : ℝ) * μ_vec u) := by
      ext ω
      rw [proxyLoss_eq_sup' hne]
      simp
    rw [heq]
    exact Finset.measurable_sup' hne fun u _ ↦ hai u
  have hset : {ω | badTrigger n B lcb μ_vec (fun p ↦ X p ω) r i} =
      {ω | proxyLoss (RAS μ_vec B) μ_vec <
        ((protocolAlloc n B lcb (fun p ↦ X p ω) r i : ℕ) : ℝ) * μ_vec i} ∩
      ({ω | ((protocolAlloc n B lcb (fun p ↦ X p ω) r i : ℕ) : ℝ) * μ_vec i =
        proxyLoss (protocolAlloc n B lcb (fun p ↦ X p ω) r) μ_vec} ∩
      ⋂ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
        {ω | ((protocolAlloc n B lcb (fun p ↦ X p ω) r j : ℕ) : ℝ) * μ_vec j <
          ((protocolAlloc n B lcb (fun p ↦ X p ω) r i : ℕ) : ℝ) * μ_vec i}) := by
    ext ω
    simp [badTrigger]
  rw [hset]
  exact (measurableSet_lt measurable_const (hai i)).inter
    ((measurableSet_eq_fun (hai i) hpl).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt (hai j) (hai i)))

private lemma card_filter_badTrigger_good_le {n B : ℕ} {lcb : ℕ → ℕ → ℝ → ℝ}
    {μ_vec : Fin n → ℝ} {x : (Fin n × ℕ × Fin B) → ℝ} (K : ℕ) (i : Fin n)
    (good : ℕ → Prop) [DecidablePred good]
    [DecidablePred fun r ↦ badTrigger n B lcb μ_vec x r i] {H : ℝ} (hH : 0 ≤ H)
    (hstep : ∀ r < K, good r → badTrigger n B lcb μ_vec x r i →
      (badTriggerCount n B lcb μ_vec x r i : ℝ) ≤ H) :
    (((Finset.range K).filter fun r ↦ good r ∧ badTrigger n B lcb μ_vec x r i).card : ℝ) ≤
      1 + H := by
  let T := (Finset.range K).filter fun r ↦ good r ∧ badTrigger n B lcb μ_vec x r i
  by_cases hne : T.Nonempty
  · let rmax := T.max' hne
    have hrmax_mem := Finset.mem_filter.mp (T.max'_mem hne)
    have hle_cnt : T.card - 1 ≤ badTriggerCount n B lcb μ_vec x rmax i := by
      have hsub : T.erase rmax ⊆ (Finset.range rmax).filter
          (fun q ↦ badTrigger n B lcb μ_vec x q i) := by
        intro q hq
        obtain ⟨hq_ne, hq_T⟩ := Finset.mem_erase.mp hq
        have hq_mem := Finset.mem_filter.mp hq_T
        have hq_le := T.le_max' q hq_T
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hq_mem.2.2⟩
        exact lt_of_le_of_ne hq_le hq_ne
      have hcard_er : (T.erase rmax).card = T.card - 1 :=
        Finset.card_erase_of_mem (T.max'_mem hne)
      rw [← hcard_er, badTriggerCount]
      convert Finset.card_le_card hsub
    have hcnt_le := hstep rmax (Finset.mem_range.mp hrmax_mem.1) hrmax_mem.2.1 hrmax_mem.2.2
    have h1 : (T.card : ℝ) - 1 ≤ H := by
      have : (T.card : ℝ) - 1 ≤ (badTriggerCount n B lcb μ_vec x rmax i : ℝ) := by
        have hpos : 1 ≤ T.card := Finset.card_pos.mpr hne
        have := Nat.cast_le (α := ℝ).mpr hle_cnt
        rwa [Nat.cast_sub hpos, Nat.cast_one] at this
      exact this.trans hcnt_le
    linarith
  · have hTeq : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change (T.card : ℝ) ≤ 1 + H
    rw [hTeq, Finset.card_empty, Nat.cast_zero]
    linarith

/-- Generic bad-round counting upper bound on cumulative proxy regret. -/
lemma proxyRegret_le_of_badRound_threshold {n B : ℕ} (hn : 0 < n)
    {lcb : ℕ → ℕ → ℝ → ℝ} (hlcb_meas : ∀ q m, Measurable (lcb q m))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    {μ_vec : Fin n → ℝ} (hμ_nn : ∀ i, 0 ≤ μ_vec i) (K : ℕ)
    (E : ℕ → Set Ω) (hE_meas : ∀ r, MeasurableSet (E r))
    (hE0 : P.real (E 0) = 0)
    (hEr : ∀ r, P.real (E r) ≤ (n : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2)
    (N_null : Set Ω) (hN_null : P N_null = 0)
    (H : Fin n → ℝ) (hH_nn : ∀ i, 0 ≤ H i)
    (hstep : ∀ r < K, ∀ ω ∉ N_null, ω ∉ E r → ∀ i : Fin n,
      badTrigger n B lcb μ_vec (fun p ↦ X p ω) r i →
      (badTriggerCount n B lcb μ_vec (fun p ↦ X p ω) r i : ℝ) ≤ H i) :
    let L_star := proxyLoss (RAS μ_vec B) μ_vec
    let M_max := (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      fun i ↦ (B : ℝ) * μ_vec i - L_star
    proxyRegret (B := B) (fun r ω ↦ protocolAlloc n B lcb (fun p ↦ X p ω) r) μ_vec P K ≤
      2 * (n : ℝ) * M_max + ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star) * H i := by
  classical
  intro L_star M_max
  let a : ℕ → Ω → Fin n → ℕ := fun r ω ↦ protocolAlloc n B lcb (fun p ↦ X p ω) r
  have ha_meas : ∀ r, Measurable (a r) := fun r ↦ measurable_protocolAlloc hlcb_meas hX_meas r
  have hM_nn : ∀ i : Fin n, 0 ≤ (B : ℝ) * μ_vec i - L_star := fun i ↦
    sub_nonneg.mpr (proxyLoss_ras_le_mul hμ_nn i)
  have hMmax_nn : 0 ≤ M_max :=
    (hM_nn ⟨0, hn⟩).trans (Finset.le_sup' (fun i ↦ (B : ℝ) * μ_vec i - L_star) (Finset.mem_univ _))
  have hpl_le_max : ∀ r ω, proxyLoss (a r ω) μ_vec - L_star ≤ M_max := fun r ω ↦ by
    obtain ⟨i, hi⟩ := proxyLoss_le_mul_max hn (protocolAlloc_mem_actionSet hn lcb _ r) hμ_nn
    exact (sub_le_sub_right hi L_star).trans
      (Finset.le_sup' (fun j ↦ (B : ℝ) * μ_vec j - L_star) (Finset.mem_univ i))
  have hpt_round : ∀ r < K, ∀ ω ∉ N_null,
      proxyLoss (a r ω) μ_vec - L_star ≤
        (if ω ∈ E r then M_max else 0) +
          ∑ i : Fin n, (if ω ∉ E r ∧ badTrigger n B lcb μ_vec (fun p ↦ X p ω) r i
            then (B : ℝ) * μ_vec i - L_star else 0) := by
    intro r _ ω _
    by_cases hE : ω ∈ E r
    · simp only [hE, ↓reduceIte, not_true_eq_false, false_and, Finset.sum_const_zero, add_zero]
      exact hpl_le_max r ω
    · simp only [hE, ↓reduceIte, not_false_eq_true, true_and, zero_add]
      by_cases hbad : L_star < proxyLoss (a r ω) μ_vec
      · obtain ⟨i₀, hi₀⟩ := exists_badTrigger_of_proxyLoss_lt hn hbad
        have hsum_single :
            ((B : ℝ) * μ_vec i₀ - L_star) ≤
              ∑ i : Fin n, (if badTrigger n B lcb μ_vec (fun p ↦ X p ω) r i
                then (B : ℝ) * μ_vec i - L_star else 0) :=
          Finset.single_le_sum (fun i _ ↦ by split_ifs <;> [exact hM_nn i; exact le_rfl])
            (Finset.mem_univ i₀) |>.trans_eq' (by simp [hi₀])
        have hle_i₀ : proxyLoss (a r ω) μ_vec - L_star ≤ (B : ℝ) * μ_vec i₀ - L_star := by
          have hai₀ : a r ω i₀ ≤ B := by
            calc a r ω i₀ ≤ ∑ j : Fin n, a r ω j :=
                  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
              _ = B := mem_actionSet_iff.mp (protocolAlloc_mem_actionSet hn lcb _ r)
          have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hai₀) (hμ_nn i₀)
          linarith [hi₀.2.1]
        exact hle_i₀.trans hsum_single
      · have hle0 : proxyLoss (a r ω) μ_vec - L_star ≤ 0 := by linarith
        exact hle0.trans (Finset.sum_nonneg fun i _ ↦ by
          split_ifs <;> [exact hM_nn i; exact le_rfl])
  have hae_sum : (fun ω ↦ ∑ r ∈ Finset.range K, (proxyLoss (a r ω) μ_vec - L_star)) ≤ᵐ[P]
      fun ω ↦ (∑ r ∈ Finset.range K, (if ω ∈ E r then M_max else 0)) +
        ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star) * (1 + H i) := by
    have hae_N : ∀ᵐ ω ∂P, ω ∉ N_null := ae_iff.mpr (by simpa using hN_null)
    filter_upwards [hae_N] with ω hω
    calc ∑ r ∈ Finset.range K, (proxyLoss (a r ω) μ_vec - L_star)
        ≤ ∑ r ∈ Finset.range K, ((if ω ∈ E r then M_max else 0) +
            ∑ i : Fin n, (if ω ∉ E r ∧ badTrigger n B lcb μ_vec (fun p ↦ X p ω) r i
              then (B : ℝ) * μ_vec i - L_star else 0)) :=
          Finset.sum_le_sum fun r hr ↦ hpt_round r (Finset.mem_range.mp hr) ω hω
      _ = (∑ r ∈ Finset.range K, if ω ∈ E r then M_max else 0) +
            ∑ i : Fin n, ∑ r ∈ Finset.range K,
              (if ω ∉ E r ∧ badTrigger n B lcb μ_vec (fun p ↦ X p ω) r i
                then (B : ℝ) * μ_vec i - L_star else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ ≤ (∑ r ∈ Finset.range K, if ω ∈ E r then M_max else 0) +
            ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star) * (1 + H i) := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (hM_nn i)
            exact card_filter_badTrigger_good_le K i (fun r ↦ ω ∉ E r) (hH_nn i)
              fun r hr hE htrig ↦ hstep r hr ω hω hE i htrig
  have hL_bound : ∃ C : ℝ, ∀ r ω, ‖proxyLoss (a r ω) μ_vec - L_star‖ ≤ C := by
    refine ⟨|L_star| + M_max, fun r ω ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    have hnn : 0 ≤ proxyLoss (a r ω) μ_vec := proxyLoss_nonneg hμ_nn
    have hpl := hpl_le_max r ω
    constructor <;> linarith [abs_nonneg L_star, le_abs_self L_star, hMmax_nn]
  obtain ⟨C_bd, hC_bd⟩ := hL_bound
  have hpl_meas : ∀ r, Measurable fun ω ↦ proxyLoss (a r ω) μ_vec - L_star := fun r ↦ by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have heq : (fun ω ↦ proxyLoss (a r ω) μ_vec - L_star) =
        fun ω ↦ (Finset.univ.sup' hne (fun i ω' ↦ (a r ω' i : ℝ) * μ_vec i)) ω - L_star := by
      ext ω; rw [proxyLoss_eq_sup' hne]; simp
    rw [heq]
    exact (Finset.measurable_sup' hne fun i _ ↦
      (measurable_from_top.comp ((measurable_pi_apply i).comp (ha_meas r))).mul_const _).sub_const
      _
  have hint_lhs_r : ∀ r, Integrable (fun ω ↦ proxyLoss (a r ω) μ_vec - L_star) P := fun r ↦
    Integrable.of_bound (hpl_meas r).aestronglyMeasurable C_bd (ae_of_all _ fun ω ↦ hC_bd r ω)
  have hint_E_r : ∀ r, Integrable (fun ω ↦ if ω ∈ E r then M_max else 0) P := fun r ↦
    Integrable.of_bound
      ((Measurable.ite (hE_meas r) measurable_const measurable_const).aestronglyMeasurable)
      M_max (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; split_ifs <;> simp [abs_of_nonneg, hMmax_nn])
  have hint_rhs : Integrable (fun ω ↦ (∑ r ∈ Finset.range K, if ω ∈ E r then M_max else 0) +
      ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star) * (1 + H i)) P :=
    (integrable_finsetSum _ fun r _ ↦ hint_E_r r).add (integrable_const _)
  have hint_mono :=
    integral_mono_ae (integrable_finsetSum _ fun r _ ↦ hint_lhs_r r) hint_rhs hae_sum
  rw [integral_finsetSum _ fun r _ ↦ hint_lhs_r r] at hint_mono
  have hlhs_eq : proxyRegret (B := B) a μ_vec P K =
      ∑ r ∈ Finset.range K, ∫ ω, (proxyLoss (a r ω) μ_vec - L_star) ∂P := by
    rw [proxyRegret_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpl_int : Integrable (fun ω ↦ proxyLoss (a r ω) μ_vec) P := by
      have heq : (fun ω ↦ proxyLoss (a r ω) μ_vec) =
          fun ω ↦ (proxyLoss (a r ω) μ_vec - L_star) + L_star := by ext ω; ring
      rw [heq]
      exact (hint_lhs_r r).add (integrable_const L_star)
    rw [integral_sub hpl_int (integrable_const L_star), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [← hlhs_eq] at hint_mono
  rw [show proxyRegret (B := B) (fun r ω ↦ protocolAlloc n B lcb (fun p ↦ X p ω) r) μ_vec P K =
    proxyRegret (B := B) a μ_vec P K from rfl]
  have hrhs_eq : ∫ ω, ((∑ r ∈ Finset.range K, if ω ∈ E r then M_max else 0) +
        ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star) * (1 + H i)) ∂P =
      (∑ r ∈ Finset.range K, P.real (E r) * M_max) +
        ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star) * (1 + H i) := by
    rw [integral_add (integrable_finsetSum _ fun r _ ↦ hint_E_r r) (integrable_const _),
      integral_finsetSum _ fun r _ ↦ hint_E_r r, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hE_ind : (fun ω ↦ if ω ∈ E r then M_max else 0) = (E r).indicator (fun _ ↦ M_max) := by
      ext ω; simp [Set.indicator]
    rw [hE_ind, integral_indicator (hE_meas r), setIntegral_const, smul_eq_mul]
  rw [hrhs_eq] at hint_mono
  have hE_sum : ∑ r ∈ Finset.range K, P.real (E r) * M_max ≤ (n : ℝ) * M_max := by
    have hterm : ∀ r ∈ Finset.range K,
        P.real (E r) * M_max ≤
          (n : ℝ) * (if r = 0 then (0 : ℝ) else 1 / ((r + 1 : ℕ) : ℝ) ^ 2) * M_max := by
      intro r _
      refine mul_le_mul_of_nonneg_right ?_ hMmax_nn
      by_cases hr0 : r = 0
      · subst hr0; simp [hE0]
      · simp only [hr0, ↓reduceIte]
        simpa [one_div, div_eq_mul_inv] using hEr r
    calc ∑ r ∈ Finset.range K, P.real (E r) * M_max
        ≤ ∑ r ∈ Finset.range K,
            (n : ℝ) * (if r = 0 then (0 : ℝ) else 1 / ((r + 1 : ℕ) : ℝ) ^ 2) * M_max :=
          Finset.sum_le_sum hterm
      _ = (n : ℝ) * (∑ r ∈ Finset.range K,
            if r = 0 then (0 : ℝ) else 1 / ((r + 1 : ℕ) : ℝ) ^ 2) * M_max := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (n : ℝ) * 1 * M_max :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_inv_sq_drop_zero_le_one K) (Nat.cast_nonneg _))
            hMmax_nn
      _ = (n : ℝ) * M_max := by ring
  have h1_sum : ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star) * (1 + H i) ≤
      (n : ℝ) * M_max + ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star) * H i := by
    have hsplit : ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star) * (1 + H i) =
        (∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star)) +
          ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star) * H i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    refine add_le_add ?_ le_rfl
    calc ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star)
        ≤ ∑ _i : Fin n, M_max := Finset.sum_le_sum fun i _ ↦
            Finset.le_sup' (fun j ↦ (B : ℝ) * μ_vec j - L_star) (Finset.mem_univ i)
      _ = (n : ℝ) * M_max := by simp [Finset.sum_const, nsmul_eq_mul]
  linarith

end BadRoundCounting

/-! ### Repaired regret bound for `ATA` (`thm:main`) -/

section RepairedThmMain

/-- Elementary logarithm bound `log(2 K^2) ≤ 3 log K` for `K ≥ 2`. -/
lemma log_two_mul_sq_le_three_log {K : ℕ} (hK : 2 ≤ K) :
    Real.log (2 * (K : ℝ) ^ 2) ≤ 3 * Real.log (K : ℝ) := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hle : 2 * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := by nlinarith
  have hlog := Real.log_le_log (by positivity) hle
  simpa [Real.log_pow] using hlog

/-- Monotonicity of `r ↦ log(2 (r + 1)^2)` for `r < K`. -/
lemma log_two_mul_round_le {r K : ℕ} (hr : r < K) :
    Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) ≤ Real.log (2 * (K : ℝ) ^ 2) := by
  have hrK : ((r + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hr
  exact Real.log_le_log (by positivity) (by nlinarith)

/-- Nonnegativity of `log(2 (r + 1)^2)`. -/
lemma log_two_mul_round_nonneg (r : ℕ) :
    0 ≤ Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) := by
  have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
  exact Real.log_nonneg (by nlinarith)

/-- Worker-`i` logarithmic coefficient in the repaired `ATA` regret bound (`thm:main`). -/
def ataRegretLogCoeff {n : ℕ} (B : ℕ) (μ_vec : Fin n → ℝ) (α : ℝ) (i : Fin n) : ℝ :=
  let L_star := proxyLoss (RAS μ_vec B) μ_vec
  let m : ℝ := ((RAS μ_vec B i + overAllocStep μ_vec B i : ℕ) : ℝ)
  let delta := μ_vec i - L_star / m
  max (α ^ 2) (α * delta) * (m * ((B : ℝ) * μ_vec i - L_star)) /
    (m * μ_vec i - L_star) ^ 2

/-- Definitional expansion of `ataRegretLogCoeff`. -/
lemma ataRegretLogCoeff_def {n : ℕ} (B : ℕ) (μ_vec : Fin n → ℝ) (α : ℝ) (i : Fin n) :
    ataRegretLogCoeff B μ_vec α i =
      let L_star := proxyLoss (RAS μ_vec B) μ_vec
      let m : ℝ := ((RAS μ_vec B i + overAllocStep μ_vec B i : ℕ) : ℝ)
      let delta := μ_vec i - L_star / m
      max (α ^ 2) (α * delta) * (m * ((B : ℝ) * μ_vec i - L_star)) /
        (m * μ_vec i - L_star) ^ 2 := by rfl

lemma ataRegretLogCoeff_nonneg {n : ℕ} (B : ℕ) {μ_vec : Fin n → ℝ} (hμ : ∀ i, 0 ≤ μ_vec i)
    (α : ℝ) (i : Fin n) : 0 ≤ ataRegretLogCoeff B μ_vec α i := by
  rw [ataRegretLogCoeff_def]
  have h1 : 0 ≤ max (α ^ 2) (α * (μ_vec i - proxyLoss (RAS μ_vec B) μ_vec /
      ((RAS μ_vec B i + overAllocStep μ_vec B i : ℕ) : ℝ))) :=
    (sq_nonneg α).trans (le_max_left _ _)
  have h2 : 0 ≤ (B : ℝ) * μ_vec i - proxyLoss (RAS μ_vec B) μ_vec :=
    sub_nonneg.mpr (proxyLoss_ras_le_mul hμ i)
  positivity

/-- Repaired `ATA` cumulative proxy-regret upper bound (`thm:main`) using
`max (α^2) (α Δ_i)` and numerical constant `72`. -/
def ataRegretBound {n : ℕ} (B : ℕ) (μ_vec : Fin n → ℝ) (α : ℝ) (K : ℕ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    let L_star := proxyLoss (RAS μ_vec B) μ_vec
    let M_max := Finset.univ.sup' h fun i ↦ (B : ℝ) * μ_vec i - L_star
    2 * (n : ℝ) * M_max + 72 * (∑ i : Fin n, ataRegretLogCoeff B μ_vec α i) * Real.log (K : ℝ)
  else 0

/-- Definitional expansion of `ataRegretBound` when `0 < n`. -/
lemma ataRegretBound_eq {n : ℕ} (hn : 0 < n) (B : ℕ) (μ_vec : Fin n → ℝ) (α : ℝ) (K : ℕ) :
    ataRegretBound B μ_vec α K =
      let L_star := proxyLoss (RAS μ_vec B) μ_vec
      let M_max := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        fun i ↦ (B : ℝ) * μ_vec i - L_star
      2 * (n : ℝ) * M_max +
        72 * (∑ i : Fin n, ataRegretLogCoeff B μ_vec α i) * Real.log (K : ℝ) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simp [ataRegretBound, hne]

private lemma ata_badRound_count_le {n B : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {Ω : Type*} {X : (Fin n × ℕ × Fin B) → Ω → ℝ} {μ_vec : Fin n → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ_vec i) {K : ℕ} (hK : 2 ≤ K) {r : ℕ} (hr : r < K) {ω : Ω}
    (hgood : ω ∉ ataBadEventAll n B α X μ_vec r) {i : Fin n}
    (htrig : badTrigger n B (ataLCB α) μ_vec (fun p ↦ X p ω) r i) :
    let L_star := proxyLoss (RAS μ_vec B) μ_vec
    let m : ℝ := ((RAS μ_vec B i + overAllocStep μ_vec B i : ℕ) : ℝ)
    let delta := μ_vec i - L_star / m
    (badTriggerCount n B (ataLCB α) μ_vec (fun p ↦ X p ω) r i : ℝ) ≤
      24 * max (α ^ 2) (α * delta) * m * Real.log (2 * (K : ℝ) ^ 2) /
        (m * μ_vec i - L_star) ^ 2 := by
  intro L_star m delta
  set x : (Fin n × ℕ × Fin B) → ℝ := fun p ↦ X p ω
  set a : Fin n → ℕ := ataAlloc n B α x r
  set H : ℝ := 24 * max (α ^ 2) (α * delta) * m * Real.log (2 * (K : ℝ) ^ 2) /
    (m * μ_vec i - L_star) ^ 2
  by_contra! hgt
  obtain ⟨hμi_pos, h_over_i, j, hji_ne, hj_short⟩ :=
    badTrigger_overAlloc_and_shortfall hμ_nn htrig
  have h1_le_k : 1 ≤ overAllocStep μ_vec B i := one_le_overAllocStep hμi_pos
  have hm_ge1 : (1 : ℝ) ≤ m := by
    dsimp only [m]; exact_mod_cast (by omega : 1 ≤ RAS μ_vec B i + overAllocStep μ_vec B i)
  have hm_pos : 0 < m := by linarith
  have hL_star_nn : 0 ≤ L_star := proxyLoss_nonneg hμ_nn
  have hstrict : L_star < m * μ_vec i := by
    simpa [m, Nat.cast_add] using proxyLoss_lt_add_overAllocStep hμ_nn B hμi_pos
  have hden_eq : m * μ_vec i - L_star = m * delta := by
    dsimp only [delta]; field_simp [hm_pos.ne']
  have hdelta_pos : 0 < delta := by
    have : 0 < m * delta := by rw [← hden_eq]; linarith
    exact pos_of_mul_pos_right this hm_pos.le
  have hH_nn : 0 ≤ H := by
    have h1 : 0 ≤ max (α ^ 2) (α * delta) := (sq_nonneg α).trans (le_max_left _ _)
    have hKpos : (1 : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      nlinarith
    have hlogK : 0 ≤ Real.log (2 * (K : ℝ) ^ 2) := Real.log_nonneg hKpos
    positivity
  have hN_pos : 1 ≤ badTriggerCount n B (ataLCB α) μ_vec x r i := by
    have h0 : (0 : ℝ) < (badTriggerCount n B (ataLCB α) μ_vec x r i : ℝ) :=
      hH_nn.trans_lt hgt
    exact Nat.cast_pos.mp h0
  have hKmul := overAllocStep_mul_le_protocolCount_of_badTrigger hμ_nn (lcb := ataLCB α) x r i
  rw [← ataCount_def] at hKmul
  set Kir : ℕ := ataCount n B α x r i
  have hKir_pos : 0 < Kir := by
    calc 0 < 1 * 1 := one_pos
      _ ≤ badTriggerCount n B (ataLCB α) μ_vec x r i *
            (RAS μ_vec B i + overAllocStep μ_vec B i) :=
          Nat.mul_le_mul hN_pos (by omega)
      _ ≤ Kir := hKmul
  have hKir_r : (0 : ℝ) < (Kir : ℝ) := Nat.cast_pos.mpr hKir_pos
  have hKir_gt : H * m < (Kir : ℝ) := by
    have hKmul_r : (badTriggerCount n B (ataLCB α) μ_vec x r i : ℝ) * m ≤ (Kir : ℝ) := by
      dsimp only [m]
      exact_mod_cast hKmul
    exact (mul_lt_mul_of_pos_right hgt hm_pos).trans_le hKmul_r
  have hHm_eq : H * m = 24 * max (α ^ 2) (α * delta) * Real.log (2 * (K : ℝ) ^ 2) / delta ^ 2 := by
    dsimp only [H]
    rw [hden_eq]
    field_simp [hm_pos.ne', hdelta_pos.ne']
  rw [hHm_eq] at hKir_gt
  have hconf_lt : 2 * ataConf α r Kir < delta := by
    rcases hα.eq_or_lt with rfl | hα_pos
    · simpa [ataConf_def] using hdelta_pos
    · set LK : ℝ := Real.log (2 * (K : ℝ) ^ 2)
      set Lr : ℝ := Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2)
      have hLr_nn : 0 ≤ Lr := log_two_mul_round_nonneg r
      have hLr_le : Lr ≤ LK := log_two_mul_round_le hr
      have hratio1 : Lr / (Kir : ℝ) < delta ^ 2 / (24 * α ^ 2) := by
        have h1 : 24 * α ^ 2 * LK / delta ^ 2 < (Kir : ℝ) := by
          refine lt_of_le_of_lt ?_ hKir_gt
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
            (hLr_nn.trans hLr_le)) (sq_nonneg _)
        have h2 : LK / (Kir : ℝ) < delta ^ 2 / (24 * α ^ 2) := by
          rw [div_lt_div_iff₀ hKir_r (by positivity)]
          have h3 := (div_lt_iff₀ (sq_pos_of_pos hdelta_pos)).mp h1
          linarith
        exact (div_le_div_of_nonneg_right hLr_le hKir_r.le).trans_lt h2
      have hratio2 : Lr / (Kir : ℝ) < delta / (24 * α) := by
        have h1 : 24 * (α * delta) * LK / delta ^ 2 < (Kir : ℝ) := by
          refine lt_of_le_of_lt ?_ hKir_gt
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
            (hLr_nn.trans hLr_le)) (sq_nonneg _)
        have h2 : LK / (Kir : ℝ) < delta / (24 * α) := by
          rw [div_lt_div_iff₀ hKir_r (by positivity)]
          have h3 := (div_lt_iff₀ (sq_pos_of_pos hdelta_pos)).mp h1
          nlinarith
        exact (div_le_div_of_nonneg_right hLr_le hKir_r.le).trans_lt h2
      have hsqrt_le : 4 * α * √(Lr / (Kir : ℝ)) < 5 / 6 * delta := by
        have hsq : (4 * α * √(Lr / (Kir : ℝ))) ^ 2 < (5 / 6 * delta) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hLr_nn hKir_r.le)]
          have h1 := mul_lt_mul_of_pos_left hratio1 (by positivity : 0 < (4 * α) ^ 2)
          have h2 : (4 * α) ^ 2 * (delta ^ 2 / (24 * α ^ 2)) = 2 / 3 * delta ^ 2 := by
            field_simp [hα_pos.ne']
            norm_num
          nlinarith [sq_pos_of_pos hdelta_pos]
        nlinarith [mul_nonneg hα_pos.le (Real.sqrt_nonneg (Lr / (Kir : ℝ))), hdelta_pos]
      have hlin_lt : 4 * α * (Lr / (Kir : ℝ)) < 1 / 6 * delta := by
        have h1 := mul_lt_mul_of_pos_left hratio2 (by positivity : 0 < 4 * α)
        have h2 : 4 * α * (delta / (24 * α)) = 1 / 6 * delta := by
          field_simp [hα_pos.ne']; norm_num
        linarith
      rw [ataConf_def]
      change 2 * (2 * α * (√(Lr / (Kir : ℝ)) + Lr / (Kir : ℝ))) < delta
      linarith
  have hai_ge : m ≤ (a i : ℝ) := by
    rw [← ataAlloc_def] at h_over_i
    dsimp only [m, a]
    exact_mod_cast h_over_i
  have hdiv_le : L_star / (a i : ℝ) ≤ L_star / m :=
    div_le_div_of_nonneg_left hL_star_nn hm_pos hai_ge
  have hai_pos : (0 : ℝ) < (a i : ℝ) := hm_pos.trans_le hai_ge
  have hgap : L_star < (a i : ℝ) * (μ_vec i - 2 * ataConf α r Kir) := by
    have hlt1 : 2 * ataConf α r Kir < μ_vec i - L_star / (a i : ℝ) := by
      dsimp only [delta] at hconf_lt; linarith
    have hlt2 : L_star / (a i : ℝ) < μ_vec i - 2 * ataConf α r Kir := by linarith
    calc L_star = (a i : ℝ) * (L_star / (a i : ℝ)) := by field_simp [hai_pos.ne']
      _ < (a i : ℝ) * (μ_vec i - 2 * ataConf α r Kir) := mul_lt_mul_of_pos_left hlt2 hai_pos
  have hnot_i : ¬ (0 < Kir ∧ ataConf α r Kir < |ataEmpMean n B α x r i - μ_vec i|) := by
    intro hbad
    apply hgood
    rw [ataBadEventAll_def, Set.mem_iUnion]
    refine ⟨i, ?_⟩
    rw [ataBadEvent_def, Set.mem_ofPred_eq]
    exact hbad
  have hdev_i : |ataEmpMean n B α x r i - μ_vec i| ≤ ataConf α r Kir := by
    by_contra! hlt
    exact hnot_i ⟨hKir_pos, hlt⟩
  have hsi_ge : μ_vec i - 2 * ataConf α r Kir ≤ ataScores n B α x r i := by
    have h1 : μ_vec i - 2 * ataConf α r Kir ≤ ataEmpMean n B α x r i - ataConf α r Kir := by
      linarith [(abs_le.mp hdev_i).1]
    rw [ataScores_def, protocolScores_def, ataLCB_def, ← ataCount_def, ← ataEmpMean_def]
    change μ_vec i - 2 * ataConf α r Kir ≤
      if Kir = 0 then 0 else max 0 (ataEmpMean n B α x r i - ataConf α r Kir)
    simp only [hKir_pos.ne', ↓reduceIte]
    exact h1.trans (le_max_right _ _)
  have hsj_le : ataScores n B α x r j ≤ μ_vec j := by
    rw [ataScores_def, protocolScores_def, ataLCB_def, ← ataCount_def, ← ataEmpMean_def]
    by_cases hKj : ataCount n B α x r j = 0
    · simp only [hKj, ↓reduceIte]
      exact hμ_nn j
    · simp only [hKj, ↓reduceIte]
      have hKj_pos : 0 < ataCount n B α x r j := Nat.pos_of_ne_zero hKj
      have hnot_j : ¬ (0 < ataCount n B α x r j ∧
          ataConf α r (ataCount n B α x r j) < |ataEmpMean n B α x r j - μ_vec j|) := by
        intro hbad
        apply hgood
        rw [ataBadEventAll_def, Set.mem_iUnion]
        refine ⟨j, ?_⟩
        rw [ataBadEvent_def, Set.mem_ofPred_eq]
        exact hbad
      have hdev_j : |ataEmpMean n B α x r j - μ_vec j| ≤ ataConf α r (ataCount n B α x r j) := by
        by_contra! hlt
        exact hnot_j ⟨hKj_pos, hlt⟩
      have h1 : ataEmpMean n B α x r j - ataConf α r (ataCount n B α x r j) ≤ μ_vec j := by
        linarith [(abs_le.mp hdev_j).2]
      exact max_le (hμ_nn j) h1
  have h_aj_le : ((a j + 1 : ℕ) : ℝ) ≤ (RAS μ_vec B j : ℝ) := by
    rw [← ataAlloc_def] at hj_short
    exact_mod_cast hj_short
  have h_bal := ras_balanced (B := B) (x := ataScores n B α x r)
    (fun u ↦ by rw [ataScores_def, protocolScores_def]; exact ataLCB_nonneg α r _ _) j i
  have h_contra : ((a j : ℝ) + 1) * ataScores n B α x r j < (a i : ℝ) * ataScores n B α x r i :=
    calc ((a j : ℝ) + 1) * ataScores n B α x r j
        ≤ ((a j : ℝ) + 1) * μ_vec j :=
          mul_le_mul_of_nonneg_left hsj_le (by positivity)
      _ ≤ (RAS μ_vec B j : ℝ) * μ_vec j :=
          mul_le_mul_of_nonneg_right (by simpa [Nat.cast_add, Nat.cast_one] using h_aj_le)
            (hμ_nn j)
      _ ≤ L_star := mul_le_proxyLoss (RAS μ_vec B) μ_vec j
      _ < (a i : ℝ) * (μ_vec i - 2 * ataConf α r Kir) := hgap
      _ ≤ (a i : ℝ) * ataScores n B α x r i :=
          mul_le_mul_of_nonneg_left hsi_ge hai_pos.le
  have ha_eq : a = RAS (ataScores n B α x r) B := by
    dsimp only [a]
    rw [ataAlloc_def, protocolAlloc_def]
    congr 1; ext u; rw [ataScores_def]
  rw [← ha_eq] at h_bal
  linarith

/-- **Repaired `ATA` cumulative proxy regret bound (`thm:main`)**: for all `K : ℕ`, under
sub-exponential centered norms `≤ α`,
`R_K ≤ 2 n max_i (B μ_i - ℓ(\bar a, μ)) + 72 ∑_i (max (α^2) (α Δ_i) (\bar a_i + k_i)
(B μ_i - ℓ(\bar a, μ)) / ((\bar a_i + k_i) μ_i - ℓ(\bar a, μ))^2) ln K`. -/
theorem thm_main_repaired {n B : ℕ} (hn : 0 < n) (hB : 0 < B) {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (hX_indep : iIndepFun X P) {μ_vec : Fin n → ℝ} (hμ_nn : ∀ i, 0 ≤ μ_vec i)
    (hX_mem : ∀ p, MemOrliczPsi 1 (X p) P) (hX_mean : ∀ p, ∫ ω, X p ω ∂P = μ_vec p.1)
    (hX_α : ∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ α) (K : ℕ) :
    proxyRegret (B := B) (fun r ω ↦ ataAlloc n B α (fun p ↦ X p ω) r) μ_vec P K ≤
      ataRegretBound B μ_vec α K := by
  have hα : 0 ≤ α := (psiOrliczNorm_nonneg 1
    (fun ω ↦ X (⟨0, hn⟩, 0, ⟨0, hB⟩) ω - μ_vec ⟨0, hn⟩) P).trans
    (hX_α (⟨0, hn⟩, 0, ⟨0, hB⟩))
  rw [ataRegretBound_eq hn]
  simp only [ataAlloc_def]
  by_cases hK : K ≤ 1
  · have hbase := proxyRegret_le_of_badRound_threshold hn (P := P) (measurable_ataLCB α) hX_meas
      hμ_nn K (fun _ ↦ ∅) (fun _ ↦ MeasurableSet.empty) (by simp)
      (fun r ↦ by simp only [measureReal_empty]; positivity) ∅ measure_empty (fun _ ↦ 0)
      (fun _ ↦ le_rfl) fun r hr ω _ _ i _ ↦ by
        have hr0 : r = 0 := by omega
        subst hr0
        simp [badTriggerCount]
    have hlogK : Real.log (K : ℝ) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hK with rfl | rfl <;> simp
    simpa [hlogK] using hbase
  · have hK2 : 2 ≤ K := by omega
    set L_star := proxyLoss (RAS μ_vec B) μ_vec
    let m : Fin n → ℝ := fun i ↦ ((RAS μ_vec B i + overAllocStep μ_vec B i : ℕ) : ℝ)
    let delta : Fin n → ℝ := fun i ↦ μ_vec i - L_star / m i
    let H : Fin n → ℝ := fun i ↦
      24 * max (α ^ 2) (α * delta i) * m i * Real.log (2 * (K : ℝ) ^ 2) /
        (m i * μ_vec i - L_star) ^ 2
    have hKpos : (1 : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      nlinarith
    have hlogK_nn : 0 ≤ Real.log (2 * (K : ℝ) ^ 2) := Real.log_nonneg hKpos
    have hH_nn : ∀ i : Fin n, 0 ≤ H i := fun i ↦ by
      have h1 : 0 ≤ max (α ^ 2) (α * delta i) := (sq_nonneg α).trans (le_max_left _ _)
      positivity
    have hE0 : P.real (ataBadEventAll n B α X μ_vec 0) = 0 := by
      rw [ataBadEventAll_zero, measureReal_empty]
    have hbase := proxyRegret_le_of_badRound_threshold hn (P := P) (measurable_ataLCB α) hX_meas
      hμ_nn K (ataBadEventAll n B α X μ_vec) (measurableSet_ataBadEventAll α hX_meas μ_vec) hE0
      (measureReal_ataBadEventAll_le hB hX_meas hX_indep hX_mem hX_mean hX_α)
      ∅ measure_empty H hH_nn fun r hr ω _ hgood i htrig ↦
        ata_badRound_count_le hα hμ_nn hK2 hr hgood htrig
    have hsum_le : ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star) * H i ≤
        72 * (∑ i : Fin n, ataRegretLogCoeff B μ_vec α i) * Real.log (K : ℝ) := by
      calc ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star) * H i
          ≤ ∑ i : Fin n, 72 * ataRegretLogCoeff B μ_vec α i * Real.log (K : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have heq : ((B : ℝ) * μ_vec i - L_star) * H i =
                24 * ataRegretLogCoeff B μ_vec α i * Real.log (2 * (K : ℝ) ^ 2) := by
              dsimp only [H]
              rw [ataRegretLogCoeff_def]
              dsimp only [L_star, m, delta]
              ring
            rw [heq]
            have hcoeff_nn : 0 ≤ 24 * ataRegretLogCoeff B μ_vec α i :=
              mul_nonneg (by norm_num) (ataRegretLogCoeff_nonneg B hμ_nn α i)
            calc 24 * ataRegretLogCoeff B μ_vec α i * Real.log (2 * (K : ℝ) ^ 2)
                ≤ 24 * ataRegretLogCoeff B μ_vec α i * (3 * Real.log (K : ℝ)) :=
                  mul_le_mul_of_nonneg_left (log_two_mul_sq_le_three_log hK2) hcoeff_nn
              _ = 72 * ataRegretLogCoeff B μ_vec α i * Real.log (K : ℝ) := by ring
        _ = 72 * (∑ i : Fin n, ataRegretLogCoeff B μ_vec α i) * Real.log (K : ℝ) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact hbase.trans (add_le_add le_rfl hsum_le)

/-- Exact `α^2` regret bound (`thm:main`) under the additional uncentered Orlicz hypothesis
`‖X_p‖_{ψ_1} ≤ α` (using `μ_i ≤ (log 2) α ≤ α`). -/
theorem thm_main_of_psiOrliczNorm_le {n B : ℕ} (hn : 0 < n) (hB : 0 < B) {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (hX_indep : iIndepFun X P) {μ_vec : Fin n → ℝ} (hμ_nn : ∀ i, 0 ≤ μ_vec i)
    (hX_mem : ∀ p, MemOrliczPsi 1 (X p) P) (hX_mean : ∀ p, ∫ ω, X p ω ∂P = μ_vec p.1)
    (hX_α : ∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ α)
    (hX_uncent : ∀ p, psiOrliczNorm 1 (X p) P ≤ α) (K : ℕ) :
    let L_star := proxyLoss (RAS μ_vec B) μ_vec
    let M_max := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      fun i ↦ (B : ℝ) * μ_vec i - L_star
    let m : Fin n → ℝ := fun i ↦ ((RAS μ_vec B i + overAllocStep μ_vec B i : ℕ) : ℝ)
    proxyRegret (B := B) (fun r ω ↦ ataAlloc n B α (fun p ↦ X p ω) r) μ_vec P K ≤
      2 * (n : ℝ) * M_max +
        72 * (∑ i : Fin n, α ^ 2 * (m i * ((B : ℝ) * μ_vec i - L_star)) /
          (m i * μ_vec i - L_star) ^ 2) * Real.log (K : ℝ) := by
  intro L_star M_max m
  have hα : 0 ≤ α := (psiOrliczNorm_nonneg 1
    (fun ω ↦ X (⟨0, hn⟩, 0, ⟨0, hB⟩) ω - μ_vec ⟨0, hn⟩) P).trans
    (hX_α (⟨0, hn⟩, 0, ⟨0, hB⟩))
  have hμ_le : ∀ i : Fin n, μ_vec i ≤ α := fun i ↦ by
    let p0 : Fin n × ℕ × Fin B := (i, 0, ⟨0, hB⟩)
    rw [← hX_mean p0]
    exact (integral_le_log_two_mul_psiOrliczNorm (hX_meas p0).aestronglyMeasurable
      (hX_mem p0) (hX_uncent p0)).2
  have hmain := thm_main_repaired hn hB hX_meas hX_indep hμ_nn hX_mem hX_mean hX_α K
  rw [ataRegretBound_eq hn] at hmain
  refine hmain.trans_eq ?_
  have hsum_eq : ∑ i : Fin n, ataRegretLogCoeff B μ_vec α i =
      ∑ i : Fin n, α ^ 2 * (m i * ((B : ℝ) * μ_vec i - L_star)) /
        (m i * μ_vec i - L_star) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ataRegretLogCoeff_def]
    dsimp only [L_star, m]
    have hL_nn : 0 ≤ L_star := proxyLoss_nonneg hμ_nn
    have hm_nn : 0 ≤ m i := Nat.cast_nonneg _
    have hdelta_le : μ_vec i - L_star / m i ≤ α := by
      have : 0 ≤ L_star / m i := div_nonneg hL_nn hm_nn
      linarith [hμ_le i]
    have hmax_eq : max (α ^ 2) (α * (μ_vec i - L_star / m i)) = α ^ 2 :=
      max_eq_left (by nlinarith [hα, hdelta_le])
    rw [hmax_eq]
  rw [hsum_eq]

end RepairedThmMain

end Papers.arxiv_2502_00775

end
