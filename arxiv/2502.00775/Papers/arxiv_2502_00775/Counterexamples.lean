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

public import Papers.arxiv_2502_00775.EmpiricalAndRuntimeBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples to Un-Repaired `thm:main` and `thm:main2` (`arXiv:2502.00775v2`)

Explicit two-arm (`n = 2`, `B = 1`) bounded positive product-measure Rademacher counterexamples
refuting the un-repaired `α^2` coefficient in `thm:main` (when `α ≪ Δ_i`) and the un-repaired
`η^2 μ_i^2` coefficient in `thm:main2` (when `η μ_i ≪ Δ_i`) for every claimed universal
constant `c : ℝ`.

## Main declarations

* `Papers.arxiv_2502_00775.thm_main_original_counterexample`: refutation of the `α^2` regret
  bound in `thm:main` for arbitrary `c : ℝ`.
* `Papers.arxiv_2502_00775.thm_main2_original_counterexample`: refutation of the `η^2 μ_i^2`
  regret bound in `thm:main2` for arbitrary `c : ℝ`.

## Source correspondence

* `Sections/theoretical.tex`: `\label{thm:main}`, `\label{thm:main2}`.
* `Sections/appendix_Mehdi.tex`: `\label{proof:thm:main}`, `\label{proof:thm:main2}`.

## Formalization Notes

* Both theorems omit the `O(α ln K / Δ_i)` and `O(η μ_i ln K / Δ_i)` exploration terms forced by
  the linear `4 α ln(2 k^2) / K_{i,k}` and `2 η ln(2 k^2) / K_{i,k}` terms in `conf` and
  `C_{i,k}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2502_00775

/-! ### Helper lemmas for two-arm `B = 1` instances -/

section TwoArmHelpers

private lemma ras_two_one_eq_one_zero {s : Fin 2 → ℝ} (hs0 : 0 ≤ s 0) (hs1 : 0 ≤ s 1)
    (hlt : s 0 < s 1) : RAS s 1 = ![1, 0] := by
  have hs_nn : ∀ i : Fin 2, 0 ≤ s i := fun i ↦ by fin_cases i <;> assumption
  have hsum : RAS s 1 0 + RAS s 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using mem_actionSet_iff.mp (ras_mem_actionSet (by omega : 0 < 2) s)
  have h0 : RAS s 1 0 = 1 ∧ RAS s 1 1 = 0 := by
    rcases (by omega : (RAS s 1 0 = 1 ∧ RAS s 1 1 = 0) ∨ (RAS s 1 0 = 0 ∧ RAS s 1 1 = 1)) with
      h | ⟨ha0, ha1⟩
    · exact h
    · exfalso
      have hmem : (![1, 0] : Fin 2 → ℕ) ∈ ActionSet 2 1 := by
        rw [mem_actionSet_iff, Fin.sum_univ_two]; norm_num
      have hopt := ras_optimality hs_nn hmem
      have hL_ras : proxyLoss (RAS s 1) s = s 1 := by
        have h1 : (RAS s 1 1 : ℝ) * s 1 = s 1 := by simp [ha1]
        have hle : proxyLoss (RAS s 1) s ≤ s 1 := by
          rw [proxyLoss_le_iff (by omega : 0 < 2)]
          intro i; fin_cases i
          · simp [ha0, hs1]
          · exact h1.le
        exact le_antisymm hle (h1 ▸ mul_le_proxyLoss (RAS s 1) s 1)
      have hL_alt : proxyLoss (![1, 0] : Fin 2 → ℕ) s = s 0 := by
        have hle : proxyLoss (![1, 0] : Fin 2 → ℕ) s ≤ s 0 := by
          rw [proxyLoss_le_iff (by omega : 0 < 2)]
          intro i; fin_cases i <;> [simp; simpa using hs0]
        exact le_antisymm hle (by simpa using mul_le_proxyLoss (![1, 0] : Fin 2 → ℕ) s 0)
      linarith
  ext i
  fin_cases i <;> simp [h0.1, h0.2]

private lemma ras_two_one_eq_zero_one {s : Fin 2 → ℝ} (hs0 : 0 ≤ s 0) (hs1 : 0 ≤ s 1)
    (hlt : s 1 < s 0) : RAS s 1 = ![0, 1] := by
  have hs_nn : ∀ i : Fin 2, 0 ≤ s i := fun i ↦ by fin_cases i <;> assumption
  have hsum : RAS s 1 0 + RAS s 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using mem_actionSet_iff.mp (ras_mem_actionSet (by omega : 0 < 2) s)
  have h0 : RAS s 1 0 = 0 ∧ RAS s 1 1 = 1 := by
    rcases (by omega : (RAS s 1 0 = 0 ∧ RAS s 1 1 = 1) ∨ (RAS s 1 0 = 1 ∧ RAS s 1 1 = 0)) with
      h | ⟨ha0, ha1⟩
    · exact h
    · exfalso
      have hmem : (![0, 1] : Fin 2 → ℕ) ∈ ActionSet 2 1 := by
        rw [mem_actionSet_iff, Fin.sum_univ_two]; norm_num
      have hopt := ras_optimality hs_nn hmem
      have hL_ras : proxyLoss (RAS s 1) s = s 0 := by
        have h1 : (RAS s 1 0 : ℝ) * s 0 = s 0 := by simp [ha0]
        have hle : proxyLoss (RAS s 1) s ≤ s 0 := by
          rw [proxyLoss_le_iff (by omega : 0 < 2)]
          intro i; fin_cases i
          · exact h1.le
          · simp [ha1, hs0]
        exact le_antisymm hle (h1 ▸ mul_le_proxyLoss (RAS s 1) s 0)
      have hL_alt : proxyLoss (![0, 1] : Fin 2 → ℕ) s = s 1 := by
        have hle : proxyLoss (![0, 1] : Fin 2 → ℕ) s ≤ s 1 := by
          rw [proxyLoss_le_iff (by omega : 0 < 2)]
          intro i; fin_cases i <;> [simpa using hs1; simp]
        exact le_antisymm hle (by simpa using mul_le_proxyLoss (![0, 1] : Fin 2 → ℕ) s 1)
      linarith
  ext i
  fin_cases i <;> simp [h0.1, h0.2]

private lemma sum_protocolCount_eq {n B : ℕ} (hn : 0 < n) (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) :
    ∑ i : Fin n, protocolCount n B lcb x r i = B * r := by
  simp_rw [protocolCount_eq_sum]
  rw [Finset.sum_comm]
  calc ∑ q ∈ Finset.range r, ∑ i : Fin n, protocolAlloc n B lcb x q i
      = ∑ _q ∈ Finset.range r, B := Finset.sum_congr rfl fun q _ ↦
          mem_actionSet_iff.mp (protocolAlloc_mem_actionSet hn lcb x q)
    _ = B * r := by simp [Finset.sum_const, mul_comm]

private lemma protocolCount_mono_round {n B : ℕ} (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) {q r : ℕ} (hq : q ≤ r) (i : Fin n) :
    protocolCount n B lcb x q i ≤ protocolCount n B lcb x r i := by
  rw [protocolCount_eq_sum, protocolCount_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hq)

private lemma protocolEmpMean_bounds {n B : ℕ} (lcb : ℕ → ℕ → ℝ → ℝ)
    (x : (Fin n × ℕ × Fin B) → ℝ) (r : ℕ) (i : Fin n) {lo hi : ℝ}
    (hx : ∀ q u, lo ≤ x (i, q, u) ∧ x (i, q, u) ≤ hi)
    (hpos : 0 < protocolCount n B lcb x r i) :
    lo ≤ protocolEmpMean n B lcb x r i ∧ protocolEmpMean n B lcb x r i ≤ hi := by
  have hk_r : (0 : ℝ) < (protocolCount n B lcb x r i : ℝ) := Nat.cast_pos.mpr hpos
  have hlow_sum : 0 ≤ protocolTimeSum n B lcb x r i -
      (protocolCount n B lcb x r i : ℝ) * lo := by
    rw [protocolTimeSum_sub_mul_eq_sum]
    refine Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun u _ ↦ ?_
    split_ifs
    · linarith [(hx q u).1]
    · exact le_rfl
  have hhigh_sum : protocolTimeSum n B lcb x r i -
      (protocolCount n B lcb x r i : ℝ) * hi ≤ 0 := by
    rw [protocolTimeSum_sub_mul_eq_sum]
    refine Finset.sum_nonpos fun q _ ↦ Finset.sum_nonpos fun u _ ↦ ?_
    split_ifs
    · linarith [(hx q u).2]
    · exact le_rfl
  rw [protocolEmpMean_def]
  simp only [hpos.ne', ↓reduceIte]
  constructor
  · rw [le_div_iff₀ hk_r]
    linarith
  · rw [div_le_iff₀ hk_r]
    linarith

private lemma real_log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · have hs : 0 < √x := Real.sqrt_pos.mpr hx_pos
    have hxsq : (√x) ^ 2 = x := Real.sq_sqrt hx
    calc Real.log x = Real.log ((√x) ^ 2) := by rw [hxsq]
      _ = 2 * Real.log (√x) := by simp [Real.log_pow]
      _ ≤ 2 * (√x - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs) (by norm_num)
      _ ≤ 2 * √x := by linarith

private lemma real_log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp zero_lt_two]
  linarith [Real.add_one_lt_exp one_ne_zero]

private lemma exists_nat_ge_10000_log_ge (t : ℝ) :
    ∃ K : ℕ, 10000 ≤ K ∧ t ≤ Real.log (K : ℝ) := by
  refine ⟨Nat.ceil (max (10000 : ℝ) (Real.exp t)) + 1, ?_, ?_⟩
  · have h1 : (10000 : ℝ) ≤ (Nat.ceil (max (10000 : ℝ) (Real.exp t)) + 1 : ℕ) := by
      have hceil : max (10000 : ℝ) (Real.exp t) ≤
          (Nat.ceil (max (10000 : ℝ) (Real.exp t)) : ℝ) := Nat.le_ceil _
      push_cast
      linarith [le_max_left (10000 : ℝ) (Real.exp t)]
    exact_mod_cast h1
  · have hexp : Real.exp t ≤ (Nat.ceil (max (10000 : ℝ) (Real.exp t)) + 1 : ℕ) := by
      have hceil : max (10000 : ℝ) (Real.exp t) ≤
          (Nat.ceil (max (10000 : ℝ) (Real.exp t)) : ℝ) := Nat.le_ceil _
      push_cast
      linarith [le_max_right (10000 : ℝ) (Real.exp t)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos t) hexp

private lemma real_log_le_div_fifty {K : ℕ} (hK : 10000 ≤ K) :
    Real.log (K : ℝ) ≤ (K : ℝ) / 50 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hs100 : (100 : ℝ) ≤ √(K : ℝ) := by
    have h1 : (100 : ℝ) ^ 2 ≤ (K : ℝ) := by exact_mod_cast (by omega : 10000 ≤ K)
    nlinarith [Real.sqrt_nonneg (K : ℝ), Real.sq_sqrt hK_pos.le]
  have hsqrt_le : √(K : ℝ) ≤ (K : ℝ) / 100 := by
    have hsq : 100 * √(K : ℝ) ≤ (K : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hs100 (Real.sqrt_nonneg (K : ℝ))
      simpa [Real.mul_self_sqrt hK_pos.le] using hmul
    linarith
  linarith [real_log_le_two_sqrt hK_pos.le]

private lemma ten_five_ras_and_steps :
    let μ_vec : Fin 2 → ℝ := ![10, 5]
    RAS μ_vec 1 = ![0, 1] ∧ proxyLoss (RAS μ_vec 1) μ_vec = 5 ∧
      overAllocStep μ_vec 1 0 = 1 ∧ overAllocStep μ_vec 1 1 = 1 := by
  intro μ_vec
  have hras : RAS μ_vec 1 = ![0, 1] :=
    ras_two_one_eq_zero_one (by norm_num [μ_vec]) (by norm_num [μ_vec]) (by norm_num [μ_vec])
  have hL : proxyLoss (RAS μ_vec 1) μ_vec = 5 := by
    rw [hras]
    have hle : proxyLoss (![0, 1] : Fin 2 → ℕ) μ_vec ≤ 5 := by
      rw [proxyLoss_le_iff (by omega : 0 < 2)]
      intro i; fin_cases i <;> simp [μ_vec]
    exact le_antisymm hle (by simpa [μ_vec] using mul_le_proxyLoss (![0, 1] : Fin 2 → ℕ) μ_vec 1)
  have hk0 : overAllocStep μ_vec 1 0 = 1 := by
    rw [overAllocStep_def, hL, hras]
    dsimp only [μ_vec]
    norm_num
  have hk1 : overAllocStep μ_vec 1 1 = 1 := by
    rw [overAllocStep_def, hL, hras]
    dsimp only [μ_vec]
    norm_num
  exact ⟨hras, hL, hk0, hk1⟩

private lemma proxyRegret_two_one_ge_of_count {lcb : ℕ → ℕ → ℝ → ℝ}
    (hlcb_meas : ∀ q m, Measurable (lcb q m)) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin 2 × ℕ × Fin 1) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    {K : ℕ} {c_lb : ℝ}
    (hcnt : ∀ ω, c_lb ≤ (protocolCount 2 1 lcb (fun p ↦ X p ω) K 0 : ℝ)) :
    5 * c_lb ≤ proxyRegret (B := 1) (fun r ω ↦ protocolAlloc 2 1 lcb (fun p ↦ X p ω) r)
      ![10, 5] P K := by
  let μ_vec : Fin 2 → ℝ := ![10, 5]
  have hμ_nn : ∀ i : Fin 2, 0 ≤ μ_vec i := fun i ↦ by fin_cases i <;> norm_num [μ_vec]
  have hL_star : proxyLoss (RAS μ_vec 1) μ_vec = 5 := ten_five_ras_and_steps.2.1
  have hstep_pt : ∀ (a : Fin 2 → ℕ), a ∈ ActionSet 2 1 →
      proxyLoss a μ_vec - 5 = 5 * (a 0 : ℝ) := fun a ha ↦ by
    have hsum : a 0 + a 1 = 1 := by simpa [Fin.sum_univ_two] using mem_actionSet_iff.mp ha
    rcases (by omega : (a 0 = 1 ∧ a 1 = 0) ∨ (a 0 = 0 ∧ a 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hle : proxyLoss a μ_vec ≤ 10 := by
        rw [proxyLoss_le_iff (by omega : 0 < 2)]
        intro i; fin_cases i <;> simp [μ_vec, h0, h1]
      have heq : proxyLoss a μ_vec = 10 := le_antisymm hle
        (by simpa [μ_vec, h0] using mul_le_proxyLoss a μ_vec 0)
      rw [heq, h0]; norm_num
    · have hle : proxyLoss a μ_vec ≤ 5 := by
        rw [proxyLoss_le_iff (by omega : 0 < 2)]
        intro i; fin_cases i <;> simp [μ_vec, h0, h1]
      have heq : proxyLoss a μ_vec = 5 := le_antisymm hle
        (by simpa [μ_vec, h1] using mul_le_proxyLoss a μ_vec 1)
      rw [heq, h0]; norm_num
  let a : ℕ → Ω → Fin 2 → ℕ := fun r ω ↦ protocolAlloc 2 1 lcb (fun p ↦ X p ω) r
  have ha_meas : ∀ r, Measurable (a r) := fun r ↦ measurable_protocolAlloc hlcb_meas hX_meas r
  have hpl_int : ∀ r, Integrable (fun ω ↦ proxyLoss (a r ω) μ_vec) P := fun r ↦ by
    have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
    have hm : Measurable fun ω ↦ proxyLoss (a r ω) μ_vec := by
      have heq : (fun ω ↦ proxyLoss (a r ω) μ_vec) =
          Finset.univ.sup' hne (fun i ω ↦ (a r ω i : ℝ) * μ_vec i) := by
        ext ω; rw [proxyLoss_eq_sup' hne]; simp
      rw [heq]
      exact Finset.measurable_sup' hne fun i _ ↦
        (measurable_from_top.comp ((measurable_pi_apply i).comp (ha_meas r))).mul_const _
    refine Integrable.of_bound hm.aestronglyMeasurable 10 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (proxyLoss_nonneg hμ_nn)]
    obtain ⟨i, hi⟩ := proxyLoss_le_mul_max (by omega : 0 < 2)
      (protocolAlloc_mem_actionSet (by omega : 0 < 2) lcb _ r) hμ_nn
    refine hi.trans ?_
    fin_cases i <;> norm_num [μ_vec]
  have hreg_eq : proxyRegret (B := 1) a μ_vec P K =
      ∫ ω, (5 * (protocolCount 2 1 lcb (fun p ↦ X p ω) K 0 : ℝ)) ∂P := by
    rw [proxyRegret_def, hL_star]
    have hsub : ∑ r ∈ Finset.range K, (∫ ω, proxyLoss (a r ω) μ_vec ∂P - 5) =
        ∫ ω, ∑ r ∈ Finset.range K, (proxyLoss (a r ω) μ_vec - 5) ∂P := by
      calc ∑ r ∈ Finset.range K, (∫ ω, proxyLoss (a r ω) μ_vec ∂P - 5)
          = ∑ r ∈ Finset.range K, ∫ ω, (proxyLoss (a r ω) μ_vec - 5) ∂P :=
            Finset.sum_congr rfl fun r _ ↦ by
              rw [integral_sub (hpl_int r) (integrable_const 5), integral_const,
                probReal_univ, smul_eq_mul, one_mul]
        _ = ∫ ω, ∑ r ∈ Finset.range K, (proxyLoss (a r ω) μ_vec - 5) ∂P :=
            (integral_finsetSum _ fun r _ ↦ (hpl_int r).sub (integrable_const 5)).symm
    rw [hsub]
    congr 1; ext ω
    rw [protocolCount_eq_sum]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact hstep_pt (a r ω) (protocolAlloc_mem_actionSet (by omega : 0 < 2) lcb _ r)
  rw [show proxyRegret (B := 1) (fun r ω ↦ protocolAlloc 2 1 lcb (fun p ↦ X p ω) r)
      ![10, 5] P K = proxyRegret (B := 1) a μ_vec P K from rfl, hreg_eq]
  have hint_cnt : Integrable (fun ω ↦ 5 * (protocolCount 2 1 lcb (fun p ↦ X p ω) K 0 : ℝ)) P := by
    have hm : Measurable fun ω ↦ 5 * (protocolCount 2 1 lcb (fun p ↦ X p ω) K 0 : ℝ) :=
      measurable_const.mul (measurable_from_top.comp
        (measurable_protocolCount hlcb_meas hX_meas K 0))
    refine Integrable.of_bound hm.aestronglyMeasurable (5 * (K : ℝ)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))]
    have hle : protocolCount 2 1 lcb (fun p ↦ X p ω) K 0 ≤ K := by
      calc protocolCount 2 1 lcb (fun p ↦ X p ω) K 0
          ≤ ∑ i : Fin 2, protocolCount 2 1 lcb (fun p ↦ X p ω) K i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
        _ = 1 * K := sum_protocolCount_eq (by omega) lcb _ K
        _ = K := one_mul K
    have hle_r : (protocolCount 2 1 lcb (fun p ↦ X p ω) K 0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hle
    linarith
  calc 5 * c_lb = ∫ _ω, (5 * c_lb) ∂P := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ ∫ ω, 5 * (protocolCount 2 1 lcb (fun p ↦ X p ω) K 0 : ℝ) ∂P :=
        integral_mono (integrable_const _) hint_cnt fun ω ↦ by linarith [hcnt ω]

private lemma log_two_mul_round_ge_log {r K : ℕ} (hK : 2 ≤ K) (hr : K / 2 ≤ r) :
    Real.log (K : ℝ) ≤ Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have h1 : K ≤ 2 * (r + 1) := by omega
  have h2 : K ≤ 2 * (r + 1) ^ 2 := by nlinarith
  have h3 : (K : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h2
  exact Real.log_le_log hK_pos h3

private lemma log_ratio_arm1_le_quarter {r K : ℕ} (hK : 10000 ≤ K) (hr : r < K)
    {k1 : ℕ} (hk1 : (K : ℝ) / 4 ≤ (k1 : ℝ)) :
    Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) / (k1 : ℝ) ≤ 1 / 4 := by
  have hk1_pos : (0 : ℝ) < (k1 : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    linarith
  have hlogK_le : Real.log (K : ℝ) ≤ (K : ℝ) / 50 := real_log_le_div_fifty hK
  have hLr_le : Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) ≤ 3 * (K : ℝ) / 50 := by
    have h1 : Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) ≤ 3 * Real.log (K : ℝ) :=
      (log_two_mul_round_le hr).trans (log_two_mul_sq_le_three_log (by omega : 2 ≤ K))
    linarith
  rw [div_le_iff₀ hk1_pos]
  linarith

end TwoArmHelpers

/-! ### Explicit counterexamples refuting the un-repaired bounds -/

section Counterexamples

/-- **Counterexample to un-repaired `thm:main`**: for every claimed universal constant `c : ℝ`,
there exist `α > 0`, `K ≥ 2`, and a strictly positive, bounded, i.i.d. two-arm product-measure
instance (`n = 2`, `B = 1`, `μ = ![10, 5]`, `‖X_p - μ_{p.1}‖_{ψ_1} = α`) whose cumulative
expected proxy regret exceeds `2 n M_max + c ∑_i α^2 (a_i + k_i)(B μ_i - ℓ^*) / ((a_i + k_i) μ_i -
ℓ^*)^2 ln K`. -/
theorem thm_main_original_counterexample :
    ∀ c : ℝ, ∃ (α : ℝ) (K : ℕ) (μ_vec : Fin 2 → ℝ)
      (X : (Fin 2 × ℕ × Fin 1) → ((Fin 2 × ℕ × Fin 1) → ℝ) → ℝ),
      let P := rademacherProductMeasure 2 1
      0 < α ∧ 2 ≤ K ∧ (∀ i, 0 < μ_vec i) ∧
        (∀ p, Measurable (X p)) ∧ iIndepFun X P ∧
        (∀ p, IdentDistrib (X p) (X (p.1, 0, 0)) P P) ∧
        (∀ p ω, 0 < X p ω) ∧ (∀ p, MemOrliczPsi 1 (X p) P) ∧
        (∀ p, ∫ ω, X p ω ∂P = μ_vec p.1) ∧
        (∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P = α) ∧
        (let L_star := proxyLoss (RAS μ_vec 1) μ_vec
         let M_max := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
           fun i ↦ (1 : ℝ) * μ_vec i - L_star
         let m : Fin 2 → ℝ := fun i ↦ ((RAS μ_vec 1 i + overAllocStep μ_vec 1 i : ℕ) : ℝ)
         2 * (2 : ℝ) * M_max +
             c * (∑ i : Fin 2, α ^ 2 * (m i * ((1 : ℝ) * μ_vec i - L_star)) /
               (m i * μ_vec i - L_star) ^ 2) * Real.log (K : ℝ) <
           proxyRegret (B := 1) (fun r ω ↦ ataAlloc 2 1 α (fun p ↦ X p ω) r) μ_vec P K) := by
  intro c
  let α : ℝ := min 1 (1 / (|c| + 1))
  have hα_pos : 0 < α := lt_min zero_lt_one (by positivity)
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hα_c : c * α ≤ 1 := by
    have h1 : α ≤ 1 / (|c| + 1) := min_le_right _ _
    have h2 : |c| * α ≤ |c| * (1 / (|c| + 1)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    have h3 : |c| * (1 / (|c| + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    exact (le_abs_self (c * α)).trans (by rw [abs_mul, abs_of_pos hα_pos]; linarith)
  obtain ⟨K, hK_10000, hlogK_ge⟩ := exists_nat_ge_10000_log_ge (40 / α)
  have hK2 : 2 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hαlogK : 40 ≤ α * Real.log (K : ℝ) := (div_le_iff₀' hα_pos).mp hlogK_ge
  let μ_vec : Fin 2 → ℝ := ![10, 5]
  let ε_vec : Fin 2 → ℝ := fun _ ↦ α * Real.log 2
  let P := rademacherProductMeasure 2 1
  let X := rademacherTaskTime (B := 1) μ_vec ε_vec
  have hε_pos : ∀ i, 0 < ε_vec i := fun _ ↦ mul_pos hα_pos (Real.log_pos one_lt_two)
  have hε_le1 : ∀ i, ε_vec i ≤ 1 := fun i ↦ by
    dsimp [ε_vec]
    have hl2 := real_log_two_lt_one
    have hmul : α * Real.log 2 ≤ 1 * 1 :=
      mul_le_mul hα_le1 hl2.le (Real.log_nonneg (by norm_num)) zero_le_one
    linarith
  have hX_bounds0 : ∀ ω q u, 9 ≤ X (0, q, u) ω ∧ X (0, q, u) ω ≤ 11 := fun ω q u ↦ by
    have hb := rademacherTaskTime_bounds (B := 1) μ_vec ε_vec (0, q, u) ω
    have habs : |ε_vec 0| ≤ 1 := by rw [abs_of_pos (hε_pos 0)]; exact hε_le1 0
    have hμ0 : μ_vec 0 = 10 := rfl
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hX_bounds1 : ∀ ω q u, 4 ≤ X (1, q, u) ω ∧ X (1, q, u) ω ≤ 6 := fun ω q u ↦ by
    have hb := rademacherTaskTime_bounds (B := 1) μ_vec ε_vec (1, q, u) ω
    have habs : |ε_vec 1| ≤ 1 := by rw [abs_of_pos (hε_pos 1)]; exact hε_le1 1
    have hμ1 : μ_vec 1 = 5 := rfl
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  refine ⟨α, K, μ_vec, X, hα_pos, hK2, fun i ↦ by fin_cases i <;> norm_num [μ_vec],
    measurable_rademacherTaskTime μ_vec ε_vec, iIndepFun_rademacherTaskTime μ_vec ε_vec,
    fun p ↦ identDistrib_rademacherTaskTime μ_vec ε_vec p (p.1, 0, 0) rfl,
    fun p ω ↦ ?_, memOrliczPsi_one_rademacherTaskTime μ_vec ε_vec,
    integral_rademacherTaskTime μ_vec ε_vec, fun p ↦ ?_, ?_⟩
  · rcases p with ⟨i, q, u⟩
    fin_cases i
    · exact (by norm_num : (0 : ℝ) < 9).trans_le (by simpa using (hX_bounds0 ω q u).1)
    · exact (by norm_num : (0 : ℝ) < 4).trans_le (by simpa using (hX_bounds1 ω q u).1)
  · rw [psiOrliczNorm_one_rademacherTaskTime_sub]
    dsimp [ε_vec]
    rw [abs_of_pos (mul_pos hα_pos (Real.log_pos one_lt_two)),
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  · dsimp only
    obtain ⟨hras, hL, hk0, hk1⟩ := ten_five_ras_and_steps
    have hM : Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
        (fun i ↦ (1 : ℝ) * μ_vec i - proxyLoss (RAS μ_vec 1) μ_vec) = 5 := by
      rw [hL]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        fin_cases i <;> norm_num [μ_vec]
      · refine le_trans (by norm_num [μ_vec])
          (Finset.le_sup' (fun i ↦ (1 : ℝ) * μ_vec i - 5) (Finset.mem_univ 0))
    have hsum_coeff : ∑ i : Fin 2, α ^ 2 *
        (((RAS μ_vec 1 i + overAllocStep μ_vec 1 i : ℕ) : ℝ) *
          ((1 : ℝ) * μ_vec i - proxyLoss (RAS μ_vec 1) μ_vec)) /
        (((RAS μ_vec 1 i + overAllocStep μ_vec 1 i : ℕ) : ℝ) * μ_vec i -
          proxyLoss (RAS μ_vec 1) μ_vec) ^ 2 = α ^ 2 / 5 := by
      rw [Fin.sum_univ_two, hL, hras, hk0, hk1]
      norm_num [μ_vec]
      ring
    rw [hM, hsum_coeff]
    have hcnt_lb : ∀ ω, (1 / 6 : ℝ) * α * Real.log (K : ℝ) ≤
        (protocolCount 2 1 (ataLCB α) (fun p ↦ X p ω) K 0 : ℝ) := by
      intro ω
      set x : (Fin 2 × ℕ × Fin 1) → ℝ := fun p ↦ X p ω
      by_contra! hlt
      have hall_r : ∀ r, K / 2 ≤ r → r < K → ataAlloc 2 1 α x r 0 = 1 := by
        intro r hr_lo hr_hi
        have hK0_lt : (ataCount 2 1 α x r 0 : ℝ) < (1 / 6 : ℝ) * α * Real.log (K : ℝ) := by
          have hle_nat := protocolCount_mono_round (ataLCB α) x hr_hi.le 0
          have hle_r : (protocolCount 2 1 (ataLCB α) x r 0 : ℝ) ≤
              (protocolCount 2 1 (ataLCB α) x K 0 : ℝ) := by exact_mod_cast hle_nat
          rw [← ataCount_def] at hle_r
          exact hle_r.trans_lt hlt
        have hs0 : ataScores 2 1 α x r 0 = 0 := by
          rw [ataScores_def, protocolScores_def, ataLCB_def, ← ataCount_def, ← ataEmpMean_def]
          by_cases h0 : ataCount 2 1 α x r 0 = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            have h0_pos : 0 < protocolCount 2 1 (ataLCB α) x r 0 := by
              rw [← ataCount_def]; exact Nat.pos_of_ne_zero h0
            have hk0_r : (0 : ℝ) < (ataCount 2 1 α x r 0 : ℝ) :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
            have hmean0_le : ataEmpMean 2 1 α x r 0 ≤ 11 := by
              rw [ataEmpMean_def]
              exact (protocolEmpMean_bounds (ataLCB α) x r 0 (fun q u ↦ hX_bounds0 ω q u) h0_pos).2
            have hLr_ge : Real.log (K : ℝ) ≤ Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) :=
              log_two_mul_round_ge_log hK2 hr_lo
            have hconf0_gt : 12 < ataConf α r (ataCount 2 1 α x r 0) := by
              rw [ataConf_def]
              set Lr := Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2)
              set k0 : ℝ := (ataCount 2 1 α x r 0 : ℝ)
              have hsqrt_nn : 0 ≤ √(Lr / k0) := Real.sqrt_nonneg _
              have hlin_gt : 6 < α * (Lr / k0) := by
                have hnum : 6 * k0 < α * Real.log (K : ℝ) := by linarith
                have hnum2 : 6 * k0 < α * Lr :=
                  hnum.trans_le (mul_le_mul_of_nonneg_left hLr_ge hα_pos.le)
                rw [← mul_div_assoc, lt_div_iff₀ hk0_r]
                linarith
              have hmul2 : 12 < 2 * α * (Lr / k0) := by linarith
              linarith [mul_nonneg (by positivity : 0 ≤ 2 * α) hsqrt_nn]
            exact max_eq_left (by linarith)
        have hk1_ge : (K : ℝ) / 4 ≤ (ataCount 2 1 α x r 1 : ℝ) := by
          have hsum_r : ataCount 2 1 α x r 0 + ataCount 2 1 α x r 1 = r := by
            simpa [Fin.sum_univ_two, ataCount_def] using
              sum_protocolCount_eq (by omega : 0 < 2) (ataLCB α) x r
          have hlogK_le : Real.log (K : ℝ) ≤ (K : ℝ) / 50 := real_log_le_div_fifty hK_10000
          have hK0_ub : (ataCount 2 1 α x r 0 : ℝ) ≤ (K : ℝ) / 100 := by
            have h1 : (1 / 6 : ℝ) * α * Real.log (K : ℝ) ≤ (1 / 6 : ℝ) * 1 * Real.log (K : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_le1 (by norm_num))
                (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K)))
            linarith
          have hr_ge : (K : ℝ) / 2 - 1 / 2 ≤ (r : ℝ) := by
            have h1 : K ≤ 2 * r + 1 := by omega
            have h2 : (K : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast h1
            linarith
          have hsum_rr : (ataCount 2 1 α x r 0 : ℝ) + (ataCount 2 1 α x r 1 : ℝ) = (r : ℝ) := by
            exact_mod_cast hsum_r
          have hK_ge : (10000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_10000
          linarith
        have hk1_pos_r : (0 : ℝ) < (ataCount 2 1 α x r 1 : ℝ) := by linarith
        have h1_pos : 0 < protocolCount 2 1 (ataLCB α) x r 1 := by
          rw [← ataCount_def]; exact Nat.cast_pos.mp hk1_pos_r
        have hs1_gt : 0 < ataScores 2 1 α x r 1 := by
          rw [ataScores_def, protocolScores_def, ataLCB_def, ← ataCount_def, ← ataEmpMean_def]
          have h1_ne : ataCount 2 1 α x r 1 ≠ 0 := by rw [ataCount_def]; exact h1_pos.ne'
          simp only [h1_ne, ↓reduceIte]
          have hmean1_ge : 4 ≤ ataEmpMean 2 1 α x r 1 := by
            rw [ataEmpMean_def]
            exact (protocolEmpMean_bounds (ataLCB α) x r 1 (fun q u ↦ hX_bounds1 ω q u) h1_pos).1
          have hrat : Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) /
              (ataCount 2 1 α x r 1 : ℝ) ≤ 1 / 4 :=
            log_ratio_arm1_le_quarter hK_10000 hr_hi hk1_ge
          have hsqrt : √(Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) /
              (ataCount 2 1 α x r 1 : ℝ)) ≤ 1 / 2 := by
            rw [← show √(1 / 4 : ℝ) = 1 / 2 by
              rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt hrat
          have hconf1_le : ataConf α r (ataCount 2 1 α x r 1) ≤ 3 / 2 := by
            rw [ataConf_def]
            have hLr_nn := log_two_mul_round_nonneg r
            have hsum_nn : 0 ≤ √(Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) /
                  (ataCount 2 1 α x r 1 : ℝ)) +
                Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) / (ataCount 2 1 α x r 1 : ℝ) :=
              add_nonneg (Real.sqrt_nonneg _) (div_nonneg hLr_nn (Nat.cast_nonneg _))
            have hsum_le : √(Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) /
                  (ataCount 2 1 α x r 1 : ℝ)) +
                Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) / (ataCount 2 1 α x r 1 : ℝ) ≤ 3 / 4 := by
              linarith
            have hmul := mul_le_mul hα_le1 hsum_le hsum_nn (by norm_num)
            linarith
          have : 5 / 2 ≤ ataEmpMean 2 1 α x r 1 - ataConf α r (ataCount 2 1 α x r 1) := by
            linarith
          linarith [le_max_right (0 : ℝ)
            (ataEmpMean 2 1 α x r 1 - ataConf α r (ataCount 2 1 α x r 1))]
        have hs_nn : ∀ i : Fin 2, 0 ≤ protocolScores 2 1 (ataLCB α) x r i := fun i ↦ by
          rw [protocolScores_def]; exact ataLCB_nonneg α r _ _
        have ha_eq : ataAlloc 2 1 α x r = ![1, 0] := by
          rw [ataAlloc_def, protocolAlloc_def]
          refine ras_two_one_eq_one_zero (hs_nn 0) (hs_nn 1) ?_
          rw [← ataScores_def, ← ataScores_def, hs0]
          exact hs1_gt
        simp [ha_eq]
      have hcnt_ge : K - K / 2 ≤ protocolCount 2 1 (ataLCB α) x K 0 := by
        rw [protocolCount_eq_sum]
        calc K - K / 2 = ∑ _r ∈ Finset.Ico (K / 2) K, 1 := by simp [Nat.card_Ico]
          _ ≤ ∑ r ∈ Finset.Ico (K / 2) K, ataAlloc 2 1 α x r 0 := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              rw [Finset.mem_Ico] at hr
              rw [hall_r r hr.1 hr.2]
          _ ≤ ∑ r ∈ Finset.range K, protocolAlloc 2 1 (ataLCB α) x r 0 := by
              simp only [ataAlloc_def]
              exact Finset.sum_le_sum_of_subset fun _ hr ↦
                Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
      have hcnt_ge_r : (K : ℝ) / 2 - 1 ≤ (protocolCount 2 1 (ataLCB α) x K 0 : ℝ) := by
        have h1 : K ≤ 2 * (K - K / 2) + 1 := by omega
        have h1r : (K : ℝ) ≤ 2 * ((K - K / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        have h2r : ((K - K / 2 : ℕ) : ℝ) ≤ (protocolCount 2 1 (ataLCB α) x K 0 : ℝ) := by
          exact_mod_cast hcnt_ge
        linarith
      have hlogK_le : Real.log (K : ℝ) ≤ (K : ℝ) / 50 := real_log_le_div_fifty hK_10000
      have hK_ge : (10000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_10000
      have hupper : (1 / 6 : ℝ) * α * Real.log (K : ℝ) ≤ (K : ℝ) / 300 := by
        have h1 : (1 / 6 : ℝ) * α * Real.log (K : ℝ) ≤ (1 / 6 : ℝ) * 1 * Real.log (K : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_le1 (by norm_num))
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K)))
        linarith
      linarith
    have hreg_lb := proxyRegret_two_one_ge_of_count (P := P) (measurable_ataLCB α)
      (measurable_rademacherTaskTime μ_vec ε_vec) hcnt_lb
    have hrhs_le : 2 * (2 : ℝ) * 5 + c * (α ^ 2 / 5) * Real.log (K : ℝ) ≤
        20 + (1 / 5 : ℝ) * α * Real.log (K : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (K : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
      have hterm : c * (α ^ 2 / 5) * Real.log (K : ℝ) =
          (c * α) * (1 / 5 * α * Real.log (K : ℝ)) := by ring
      rw [hterm]
      have hfac := mul_le_mul_of_nonneg_right hα_c
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5) hα_pos.le) hlog_nn)
      linarith
    simpa [ataAlloc_def] using lt_of_le_of_lt hrhs_le (by linarith)

/-- **Counterexample to un-repaired `thm:main2`**: for every claimed universal constant `c : ℝ`,
there exist `η > 0`, `K ≥ 2`, and a strictly positive, bounded, i.i.d. two-arm product-measure
instance (`n = 2`, `B = 1`, `μ = ![10, 5]`, `‖X_p - μ_{p.1}‖_{ψ_1} = η μ_{p.1}`) whose
cumulative expected proxy regret under `ATA-Empirical` exceeds
`2 n M_max + c η^2 ∑_i μ_i^2 (a_i + k_i)(B μ_i - ℓ^*) / ((a_i + k_i) μ_i - ℓ^*)^2 ln K`. -/
theorem thm_main2_original_counterexample :
    ∀ c : ℝ, ∃ (η : ℝ) (K : ℕ) (μ_vec : Fin 2 → ℝ)
      (X : (Fin 2 × ℕ × Fin 1) → ((Fin 2 × ℕ × Fin 1) → ℝ) → ℝ),
      let P := rademacherProductMeasure 2 1
      0 < η ∧ 2 ≤ K ∧ (∀ i, 0 < μ_vec i) ∧
        (∀ p, Measurable (X p)) ∧ iIndepFun X P ∧
        (∀ p, IdentDistrib (X p) (X (p.1, 0, 0)) P P) ∧
        (∀ p ω, 0 < X p ω) ∧ (∀ p, MemOrliczPsi 1 (X p) P) ∧
        (∀ p, ∫ ω, X p ω ∂P = μ_vec p.1) ∧
        (∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P = η * μ_vec p.1) ∧
        (let L_star := proxyLoss (RAS μ_vec 1) μ_vec
         let M_max := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
           fun i ↦ (1 : ℝ) * μ_vec i - L_star
         let m : Fin 2 → ℝ := fun i ↦ ((RAS μ_vec 1 i + overAllocStep μ_vec 1 i : ℕ) : ℝ)
         2 * (2 : ℝ) * M_max +
             c * η ^ 2 * (∑ i : Fin 2, μ_vec i ^ 2 * (m i * ((1 : ℝ) * μ_vec i - L_star)) /
               (m i * μ_vec i - L_star) ^ 2) * Real.log (K : ℝ) <
           proxyRegret (B := 1) (fun r ω ↦ ataEmpAlloc 2 1 η (fun p ↦ X p ω) r) μ_vec P K) := by
  intro c
  let η : ℝ := min (1 / 2) (1 / (40 * |c| + 1))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_c : 20 * c * η ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (40 * |c| + 1) := min_le_right _ _
    have h2 : 40 * |c| * η ≤ 40 * |c| * (1 / (40 * |c| + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 40 * |c| * (1 / (40 * |c| + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    have h4 : 20 * |c| * η ≤ 1 / 2 := by linarith
    exact (le_abs_self (20 * c * η)).trans (by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_of_pos hη_pos]
      exact h4)
  obtain ⟨K, hK_10000, hlogK_ge⟩ := exists_nat_ge_10000_log_ge (20 / η)
  have hK2 : 2 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hηlogK : 20 ≤ η * Real.log (K : ℝ) := (div_le_iff₀' hη_pos).mp hlogK_ge
  let μ_vec : Fin 2 → ℝ := ![10, 5]
  let ε_vec : Fin 2 → ℝ := fun i ↦ η * μ_vec i * Real.log 2
  let P := rademacherProductMeasure 2 1
  let X := rademacherTaskTime (B := 1) μ_vec ε_vec
  have hε_pos : ∀ i, 0 < ε_vec i := fun i ↦
    mul_pos (mul_pos hη_pos (by fin_cases i <;> norm_num [μ_vec])) (Real.log_pos one_lt_two)
  have hε_half : ∀ i, ε_vec i ≤ μ_vec i / 2 := fun i ↦ by
    dsimp [ε_vec]
    have hl2 := real_log_two_lt_one
    have hμi : 0 ≤ μ_vec i := by fin_cases i <;> norm_num [μ_vec]
    have h1 : η * Real.log 2 ≤ 1 / 2 := by
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    nlinarith
  have hX_bounds0 : ∀ ω q u, 5 ≤ X (0, q, u) ω ∧ X (0, q, u) ω ≤ 15 := fun ω q u ↦ by
    have hb := rademacherTaskTime_bounds (B := 1) μ_vec ε_vec (0, q, u) ω
    have hμ0 : μ_vec 0 = 10 := rfl
    have habs : |ε_vec 0| ≤ 5 := by
      rw [abs_of_pos (hε_pos 0)]
      have : μ_vec 0 / 2 = 5 := by rw [hμ0]; norm_num
      linarith [hε_half 0]
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hX_bounds1 : ∀ ω q u, 5 / 2 ≤ X (1, q, u) ω ∧ X (1, q, u) ω ≤ 15 / 2 := fun ω q u ↦ by
    have hb := rademacherTaskTime_bounds (B := 1) μ_vec ε_vec (1, q, u) ω
    have hμ1 : μ_vec 1 = 5 := rfl
    have habs : |ε_vec 1| ≤ 5 / 2 := by
      rw [abs_of_pos (hε_pos 1)]
      have : μ_vec 1 / 2 = 5 / 2 := by rw [hμ1]
      linarith [hε_half 1]
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  refine ⟨η, K, μ_vec, X, hη_pos, hK2, fun i ↦ by fin_cases i <;> norm_num [μ_vec],
    measurable_rademacherTaskTime μ_vec ε_vec, iIndepFun_rademacherTaskTime μ_vec ε_vec,
    fun p ↦ identDistrib_rademacherTaskTime μ_vec ε_vec p (p.1, 0, 0) rfl,
    fun p ω ↦ ?_, memOrliczPsi_one_rademacherTaskTime μ_vec ε_vec,
    integral_rademacherTaskTime μ_vec ε_vec, fun p ↦ ?_, ?_⟩
  · rcases p with ⟨i, q, u⟩
    fin_cases i
    · exact (by norm_num : (0 : ℝ) < 5).trans_le (by simpa using (hX_bounds0 ω q u).1)
    · exact (by norm_num : (0 : ℝ) < 5 / 2).trans_le (by simpa using (hX_bounds1 ω q u).1)
  · rw [psiOrliczNorm_one_rademacherTaskTime_sub]
    dsimp [ε_vec]
    rw [abs_of_pos (hε_pos p.1), mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  · dsimp only
    obtain ⟨hras, hL, hk0, hk1⟩ := ten_five_ras_and_steps
    have hM : Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
        (fun i ↦ (1 : ℝ) * μ_vec i - proxyLoss (RAS μ_vec 1) μ_vec) = 5 := by
      rw [hL]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        fin_cases i <;> norm_num [μ_vec]
      · refine le_trans (by norm_num [μ_vec])
          (Finset.le_sup' (fun i ↦ (1 : ℝ) * μ_vec i - 5) (Finset.mem_univ 0))
    have hsum_coeff : ∑ i : Fin 2, μ_vec i ^ 2 *
        (((RAS μ_vec 1 i + overAllocStep μ_vec 1 i : ℕ) : ℝ) *
          ((1 : ℝ) * μ_vec i - proxyLoss (RAS μ_vec 1) μ_vec)) /
        (((RAS μ_vec 1 i + overAllocStep μ_vec 1 i : ℕ) : ℝ) * μ_vec i -
          proxyLoss (RAS μ_vec 1) μ_vec) ^ 2 = 20 := by
      rw [Fin.sum_univ_two, hL, hras, hk0, hk1]
      norm_num [μ_vec]
    rw [hM, hsum_coeff]
    have hcnt_lb : ∀ ω, (1 / 2 : ℝ) * η * Real.log (K : ℝ) ≤
        (protocolCount 2 1 (ataEmpLCB η) (fun p ↦ X p ω) K 0 : ℝ) := by
      intro ω
      set x : (Fin 2 × ℕ × Fin 1) → ℝ := fun p ↦ X p ω
      by_contra! hlt
      have hall_r : ∀ r, K / 2 ≤ r → r < K → ataEmpAlloc 2 1 η x r 0 = 1 := by
        intro r hr_lo hr_hi
        have hK0_lt : (ataEmpCount 2 1 η x r 0 : ℝ) < (1 / 2 : ℝ) * η * Real.log (K : ℝ) := by
          have hle_nat := protocolCount_mono_round (ataEmpLCB η) x hr_hi.le 0
          have hle_r : (protocolCount 2 1 (ataEmpLCB η) x r 0 : ℝ) ≤
              (protocolCount 2 1 (ataEmpLCB η) x K 0 : ℝ) := by exact_mod_cast hle_nat
          rw [← ataEmpCount_def] at hle_r
          exact hle_r.trans_lt hlt
        have hs0 : ataEmpScores 2 1 η x r 0 = 0 := by
          rw [ataEmpScores_def, protocolScores_def, ataEmpLCB_def, ← ataEmpCount_def,
            ← ataEmpEmpMean_def]
          by_cases h0 : ataEmpCount 2 1 η x r 0 = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            have h0_pos : 0 < protocolCount 2 1 (ataEmpLCB η) x r 0 := by
              rw [← ataEmpCount_def]; exact Nat.pos_of_ne_zero h0
            have hk0_r : (0 : ℝ) < (ataEmpCount 2 1 η x r 0 : ℝ) :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
            have hmean0_ge : 5 ≤ ataEmpEmpMean 2 1 η x r 0 := by
              rw [ataEmpEmpMean_def]
              exact (protocolEmpMean_bounds (ataEmpLCB η) x r 0 (fun q u ↦ hX_bounds0 ω q u)
                h0_pos).1
            have hLr_ge : Real.log (K : ℝ) ≤ Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) :=
              log_two_mul_round_ge_log hK2 hr_lo
            have hrad_gt : 4 < η * ataEmpRad r (ataEmpCount 2 1 η x r 0) := by
              rw [ataEmpRad_def]
              set Lr := Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2)
              set k0 : ℝ := (ataEmpCount 2 1 η x r 0 : ℝ)
              have hsqrt_nn : 0 ≤ √(Lr / k0) := Real.sqrt_nonneg _
              have hlin_gt : 4 < 2 * η * (Lr / k0) := by
                have hnum : 2 * k0 < η * Real.log (K : ℝ) := by linarith
                have hnum2 : 2 * k0 < η * Lr :=
                  hnum.trans_le (mul_le_mul_of_nonneg_left hLr_ge hη_pos.le)
                rw [← mul_div_assoc, lt_div_iff₀ hk0_r]
                linarith
              nlinarith [mul_nonneg hη_pos.le hsqrt_nn]
            have hnonpos : ataEmpEmpMean 2 1 η x r 0 *
                (1 - η * ataEmpRad r (ataEmpCount 2 1 η x r 0)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
            exact max_eq_left hnonpos
        have hk1_ge : (K : ℝ) / 4 ≤ (ataEmpCount 2 1 η x r 1 : ℝ) := by
          have hsum_r : ataEmpCount 2 1 η x r 0 + ataEmpCount 2 1 η x r 1 = r := by
            simpa [Fin.sum_univ_two, ataEmpCount_def] using
              sum_protocolCount_eq (by omega : 0 < 2) (ataEmpLCB η) x r
          have hlogK_le : Real.log (K : ℝ) ≤ (K : ℝ) / 50 := real_log_le_div_fifty hK_10000
          have hK0_ub : (ataEmpCount 2 1 η x r 0 : ℝ) ≤ (K : ℝ) / 200 := by
            have h1 : (1 / 2 : ℝ) * η * Real.log (K : ℝ) ≤
                (1 / 2 : ℝ) * (1 / 2) * Real.log (K : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_half (by norm_num))
                (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K)))
            linarith
          have hr_ge : (K : ℝ) / 2 - 1 / 2 ≤ (r : ℝ) := by
            have h1 : K ≤ 2 * r + 1 := by omega
            have h2 : (K : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast h1
            linarith
          have hsum_rr :
              (ataEmpCount 2 1 η x r 0 : ℝ) + (ataEmpCount 2 1 η x r 1 : ℝ) = (r : ℝ) := by
            exact_mod_cast hsum_r
          have hK_ge : (10000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_10000
          linarith
        have hk1_pos_r : (0 : ℝ) < (ataEmpCount 2 1 η x r 1 : ℝ) := by linarith
        have h1_pos : 0 < protocolCount 2 1 (ataEmpLCB η) x r 1 := by
          rw [← ataEmpCount_def]; exact Nat.cast_pos.mp hk1_pos_r
        have hs1_gt : 0 < ataEmpScores 2 1 η x r 1 := by
          rw [ataEmpScores_def, protocolScores_def, ataEmpLCB_def, ← ataEmpCount_def,
            ← ataEmpEmpMean_def]
          have h1_ne : ataEmpCount 2 1 η x r 1 ≠ 0 := by rw [ataEmpCount_def]; exact h1_pos.ne'
          simp only [h1_ne, ↓reduceIte]
          have hmean1_ge : 5 / 2 ≤ ataEmpEmpMean 2 1 η x r 1 := by
            rw [ataEmpEmpMean_def]
            exact (protocolEmpMean_bounds (ataEmpLCB η) x r 1 (fun q u ↦ hX_bounds1 ω q u)
              h1_pos).1
          have hrat : Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) /
              (ataEmpCount 2 1 η x r 1 : ℝ) ≤ 1 / 4 :=
            log_ratio_arm1_le_quarter hK_10000 hr_hi hk1_ge
          have hsqrt : √(Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) /
              (ataEmpCount 2 1 η x r 1 : ℝ)) ≤ 1 / 2 := by
            rw [← show √(1 / 4 : ℝ) = 1 / 2 by
              rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt hrat
          have hrad1_le : ataEmpRad r (ataEmpCount 2 1 η x r 1) ≤ 3 / 2 := by
            rw [ataEmpRad_def]
            linarith
          have hηrad_le : η * ataEmpRad r (ataEmpCount 2 1 η x r 1) ≤ 3 / 4 := by
            have := mul_le_mul hη_half hrad1_le (ataEmpRad_nonneg r _) (by norm_num)
            linarith
          have : 5 / 8 ≤ ataEmpEmpMean 2 1 η x r 1 *
              (1 - η * ataEmpRad r (ataEmpCount 2 1 η x r 1)) := by
            nlinarith
          linarith [le_max_right (0 : ℝ)
            (ataEmpEmpMean 2 1 η x r 1 * (1 - η * ataEmpRad r (ataEmpCount 2 1 η x r 1)))]
        have hs_nn : ∀ i : Fin 2, 0 ≤ protocolScores 2 1 (ataEmpLCB η) x r i := fun i ↦ by
          rw [protocolScores_def]; exact ataEmpLCB_nonneg η r _ _
        have ha_eq : ataEmpAlloc 2 1 η x r = ![1, 0] := by
          rw [ataEmpAlloc_def, protocolAlloc_def]
          refine ras_two_one_eq_one_zero (hs_nn 0) (hs_nn 1) ?_
          rw [← ataEmpScores_def, ← ataEmpScores_def, hs0]
          exact hs1_gt
        simp [ha_eq]
      have hcnt_ge : K - K / 2 ≤ protocolCount 2 1 (ataEmpLCB η) x K 0 := by
        rw [protocolCount_eq_sum]
        calc K - K / 2 = ∑ _r ∈ Finset.Ico (K / 2) K, 1 := by simp [Nat.card_Ico]
          _ ≤ ∑ r ∈ Finset.Ico (K / 2) K, ataEmpAlloc 2 1 η x r 0 := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              rw [Finset.mem_Ico] at hr
              rw [hall_r r hr.1 hr.2]
          _ ≤ ∑ r ∈ Finset.range K, protocolAlloc 2 1 (ataEmpLCB η) x r 0 := by
              simp only [ataEmpAlloc_def]
              exact Finset.sum_le_sum_of_subset fun _ hr ↦
                Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
      have hcnt_ge_r : (K : ℝ) / 2 - 1 ≤ (protocolCount 2 1 (ataEmpLCB η) x K 0 : ℝ) := by
        have h1 : K ≤ 2 * (K - K / 2) + 1 := by omega
        have h1r : (K : ℝ) ≤ 2 * ((K - K / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        have h2r : ((K - K / 2 : ℕ) : ℝ) ≤ (protocolCount 2 1 (ataEmpLCB η) x K 0 : ℝ) := by
          exact_mod_cast hcnt_ge
        linarith
      have hlogK_le : Real.log (K : ℝ) ≤ (K : ℝ) / 50 := real_log_le_div_fifty hK_10000
      have hK_ge : (10000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_10000
      have hupper : (1 / 2 : ℝ) * η * Real.log (K : ℝ) ≤ (K : ℝ) / 200 := by
        have h1 : (1 / 2 : ℝ) * η * Real.log (K : ℝ) ≤
            (1 / 2 : ℝ) * (1 / 2) * Real.log (K : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_half (by norm_num))
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K)))
        linarith
      linarith
    have hreg_lb := proxyRegret_two_one_ge_of_count (P := P) (measurable_ataEmpLCB η)
      (measurable_rademacherTaskTime μ_vec ε_vec) hcnt_lb
    have hrhs_le : 2 * (2 : ℝ) * 5 + c * η ^ 2 * 20 * Real.log (K : ℝ) ≤
        20 + (1 / 2 : ℝ) * η * Real.log (K : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (K : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
      have hterm : c * η ^ 2 * 20 * Real.log (K : ℝ) =
          (20 * c * η) * (η * Real.log (K : ℝ)) := by ring
      rw [hterm]
      have hfac := mul_le_mul_of_nonneg_right hη_c (mul_nonneg hη_pos.le hlog_nn)
      linarith
    simpa [ataEmpAlloc_def] using lt_of_le_of_lt hrhs_le (by linarith)

end Counterexamples

end Papers.arxiv_2502_00775

end
