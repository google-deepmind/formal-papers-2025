module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya, "Random
   Restrictions of Bounded Low Degree Polynomials Are Juntas", lipics-itcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Papers.lipics_itcs_2025_17.Defs
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2025_17.Anticoncentration
import Papers.lipics_itcs_2025_17.PartitionBlockSensitivity
import Papers.lipics_itcs_2025_17.Restrictions

/-!
# Remark 25 and Theorems 26 and 28: Distance and Fourier-Tail Lower Bounds

Formalizes Section 6.1 and the beginning of Section 6.2 of `lipics-itcs-2025-17`:

* `remark25_junta_equiv`: Remark 25 characterization of `L²` junta approximation.
* `expect_expect_piecewise`: averaging over `J.piecewise x y` equals averaging over `z`.
* `theorem26_distance_to_bounded_low_degree`: Theorem 26 lower bound on `𝔼[(f - g)²]` for
  `[0, 1]`-valued degree-`d` functions `g` when `f` has degree `≤ k` and is far from juntas.
* `theorem28_fourier_tail_lower_bound`: repaired Theorem 28 (`θ = μ² / (d^C C^k)`) improving
  the DFKO Fourier tail bound for `[0, 1]`-valued degree-`d` functions.
* `theorem9_low_degree_dfko_junta`: Theorem 9 (`(ε, ε⁻² d^C C^k)`-junta approximation for
  `[0, 1]`-valued degree-`d` functions with small Fourier tail above level `k`).
-/

namespace Papers.lipics_itcs_2025_17

open Cslib.BitString Finset
open scoped BigOperators

public section

universe u

/-! ### Remark 25: Junta approximation equivalence -/

/-- **Remark 25**: `f` is `ε`-approximated in `L²` by a function depending only on `J` if and only
if `∑_{S ⊄ J} f̂(S)² ≤ ε`. -/
public theorem remark25_junta_equiv {ι : Type u} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (J : Finset ι) (ε : ℝ) :
    (∃ u : (ι → Bool) → ℝ, DependsOn u (J : Set ι) ∧ 𝔼 x, (f x - u x) ^ 2 ≤ ε) ↔
      ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2 ≤ ε :=
  remark25_junta_approx_iff f J ε

/-! ### Core Bernstein–Cauchy–Schwarz distance lower bound -/

/-- Averaging `h (J.piecewise x y)` over `(y, x)` equals the uniform average of `h`. -/
public theorem expect_expect_piecewise {ι : Type u} [Fintype ι] [DecidableEq ι]
    (h : (ι → Bool) → ℝ) (J : Finset ι) :
    𝔼 y : ι → Bool, 𝔼 x : ι → Bool, h (J.piecewise x y) = 𝔼 z : ι → Bool, h z := by
  let sw : (ι → Bool) × (ι → Bool) → (ι → Bool) × (ι → Bool) :=
    fun ⟨x, y⟩ => (J.piecewise x y, J.piecewise y x)
  have hsw_inv : Function.Involutive sw := by
    intro ⟨x, y⟩
    ext i <;> by_cases hi : i ∈ J <;> simp [sw, Finset.piecewise, hi]
  let e : (ι → Bool) × (ι → Bool) ≃ (ι → Bool) × (ι → Bool) := hsw_inv.toPerm
  have hprod :
      (𝔼 p : (ι → Bool) × (ι → Bool), h p.1) = 𝔼 z : ι → Bool, h z := by
    rw [Fintype.expect_prod_type]
    simp
  calc 𝔼 y : ι → Bool, 𝔼 x : ι → Bool, h (J.piecewise x y)
      = 𝔼 x : ι → Bool, 𝔼 y : ι → Bool, h (J.piecewise x y) := by rw [Finset.expect_comm]
    _ = 𝔼 p : (ι → Bool) × (ι → Bool), h (e p).1 := by
        symm
        rw [Fintype.expect_prod_type]
        rfl
    _ = 𝔼 p : (ι → Bool) × (ι → Bool), h p.1 :=
        Fintype.expect_equiv e (fun p => h (e p).1) (fun p => h p.1) fun _ => rfl
    _ = 𝔼 z : ι → Bool, h z := hprod

section TailCore

private theorem fourierCoeff_restrictFun_mem_lowDegree {ι : Type u} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι k) (U : Finset ι) (j : ι) :
    (fun y : ι → Bool => fourierCoeff (restrictFun f U y) {j}) ∈ lowDegree ℝ ι k := by
  have hEq :
      (fun y : ι → Bool => fourierCoeff (restrictFun f U y) {j}) =
        ∑ T with T ∩ U = {j} ∧ #T ≤ k, fourierCoeff f T • chi ℝ (T \ U) := by
    funext y
    rw [fourierCoeff_restrictFun]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hTU : T ∩ U = {j}
    · by_cases hTk : #T ≤ k
      · simp [hTU, hTk]
      · simp [hTU, hTk, fourierCoeff_eq_zero_of_mem_lowDegree hf (not_le.1 hTk)]
    · simp [hTU]
  rw [hEq]
  refine Submodule.sum_mem _ fun T hT => ?_
  have hTk : #T ≤ k := (Finset.mem_filter.1 hT).2.2
  exact Submodule.smul_mem _ _
    (lowDegree_mono ((Finset.card_le_card Finset.sdiff_subset).trans hTk)
      (chi_mem_lowDegree (T \ U)))

private theorem exists_dyadic_bucket {k m : ℕ} (hm0 : 1 ≤ m) (hmk : m ≤ k) :
    ∃ t ∈ Finset.range k, 2 ^ t ≤ m ∧ m < 2 ^ (t + 1) := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
      by_cases hlt : m ≤ k
      · obtain ⟨t, ht, h1, h2⟩ := ih hm0 hlt
        exact ⟨t, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 ht)), h1, h2⟩
      · have hm_eq : m = k + 1 := by omega
        subst hm_eq
        by_cases hpow : k + 1 < 2 ^ k
        · obtain ⟨t, ht, h1, h2⟩ :=
            exists_dyadic_bucket_of_lt (k := k) hm0 hpow
          exact ⟨t, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 ht)), h1, h2⟩
        · have hk1 : 2 ^ k ≤ k + 1 := Nat.not_lt.1 hpow
          exact ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k), hk1, Nat.lt_two_pow_self⟩
where
  exists_dyadic_bucket_of_lt : ∀ {k m : ℕ}, 1 ≤ m → m < 2 ^ k →
      ∃ t ∈ Finset.range k, 2 ^ t ≤ m ∧ m < 2 ^ (t + 1)
  | 0, _, _, h => by simp at h; omega
  | k + 1, m, hm0, hmk => by
      by_cases hlt : m < 2 ^ k
      · obtain ⟨t, ht, h1, h2⟩ := exists_dyadic_bucket_of_lt hm0 hlt
        exact ⟨t, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 ht)), h1, h2⟩
      · exact ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k), by omega, hmk⟩

private theorem low_degree_linear_junta_tail_bound {ι : Type u} [Fintype ι] [DecidableEq ι]
    {k d : ℕ} (_hd : 1 ≤ d) {f g : (ι → Bool) → ℝ}
    (hf_deg : f ∈ lowDegree ℝ ι k) (hg_deg : g ∈ lowDegree ℝ ι d)
    (hg_rng : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) (J : Finset ι) {θ μ : ℝ}
    (hθ : 0 < θ) (hμ_pos : 0 < μ)
    (hJ : ∀ j ∉ J, influence j f < θ)
    (hμ : μ ≤ ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2)
    (hsmall : 6 ^ k * √θ * ((d : ℝ) / 2) ≤ μ / (80 * (k : ℝ))) :
    1 ≤ k ∧ μ / (160 * (k : ℝ)) ≤ 𝔼 x, (f x - g x) ^ 2 := by
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hke : k = 0 := by omega
    subst hke
    have hzero : ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSne : S ≠ ∅ := fun h => (Finset.mem_filter.1 hS).2 (h ▸ Finset.empty_subset J)
      have hScard : 0 < #S := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hSne)
      rw [fourierCoeff_eq_zero_of_mem_lowDegree hf_deg hScard, zero_pow two_ne_zero]
    linarith
  have hcover :
      ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2 ≤
        ∑ t ∈ Finset.range k,
          ∑ S with 2 ^ t ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t + 1), fourierCoeff f S ^ 2 := by
    have hswap :
        (∑ t ∈ Finset.range k,
          ∑ S with 2 ^ t ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t + 1), fourierCoeff f S ^ 2) =
          ∑ S : Finset ι, ∑ t ∈ Finset.range k,
            if 2 ^ t ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t + 1) then fourierCoeff f S ^ 2 else 0 := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [Finset.sum_filter, hswap]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hSJ : ¬S ⊆ J
    · simp only [hSJ]
      by_cases hSk : #S ≤ k
      · have hm0 : 1 ≤ #(S \ J) :=
          Finset.card_pos.2 (Finset.sdiff_nonempty.2 hSJ)
        have hmk : #(S \ J) ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hSk
        obtain ⟨t, ht_mem, ht1, ht2⟩ := exists_dyadic_bucket hm0 hmk
        calc fourierCoeff f S ^ 2
            = ∑ t' ∈ Finset.range k, if t' = t then fourierCoeff f S ^ 2 else 0 := by
                rw [Finset.sum_eq_single_of_mem t ht_mem]
                · simp
                · intro t' _ hne; simp [hne]
          _ ≤ ∑ t' ∈ Finset.range k,
                if 2 ^ t' ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t' + 1) then fourierCoeff f S ^ 2 else 0 :=
              Finset.sum_le_sum fun t' _ => by
                split_ifs with h1 h2 h2
                · exact le_rfl
                · subst h1; exact absurd ⟨ht1, ht2⟩ h2
                · exact sq_nonneg _
                · exact le_rfl
      · rw [fourierCoeff_eq_zero_of_mem_lowDegree hf_deg (not_le.1 hSk), zero_pow two_ne_zero]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · simp only [hSJ, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hexists_t :
      ∃ t ∈ Finset.range k,
        μ / (k : ℝ) ≤
          ∑ S with 2 ^ t ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t + 1), fourierCoeff f S ^ 2 := by
    by_contra hnone
    push Not at hnone
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk_pos
    have hsum_lt :
        (∑ t ∈ Finset.range k,
          ∑ S with 2 ^ t ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t + 1), fourierCoeff f S ^ 2) < μ := by
      calc ∑ t ∈ Finset.range k,
              ∑ S with 2 ^ t ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t + 1), fourierCoeff f S ^ 2
          < ∑ _t ∈ Finset.range k, μ / (k : ℝ) :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega)) hnone
        _ = μ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hkR.ne']
    linarith
  obtain ⟨t, _, ht_ge⟩ := hexists_t
  have h17 := lemma17_linear_level_restriction f J t ht_ge
  let p : ℝ := (1 / 2 : ℝ) ^ t
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hexists_s :
      ∃ s₀ : ι → Bool,
        μ / (20 * (k : ℝ)) ≤
          𝔼 y, ∑ j ∈ liveSet s₀ \ J, fourierCoeff (restrictFun f (liveSet s₀ \ J) y) {j} ^ 2 := by
    by_contra hnone
    push Not at hnone
    have hlt_avg :
        bernoulliAverage p (fun s =>
            𝔼 y, ∑ j ∈ liveSet s \ J, fourierCoeff (restrictFun f (liveSet s \ J) y) {j} ^ 2) <
          μ / (20 * (k : ℝ)) := by
      have hmax :
          ∃ s_max ∈ (Finset.univ : Finset (ι → Bool)),
            ∀ s, (𝔼 y, ∑ j ∈ liveSet s \ J,
              fourierCoeff (restrictFun f (liveSet s \ J) y) {j} ^ 2) ≤
                (𝔼 y, ∑ j ∈ liveSet s_max \ J,
                  fourierCoeff (restrictFun f (liveSet s_max \ J) y) {j} ^ 2) :=
        ⟨_, Finset.exists_max_image Finset.univ (fun s =>
          𝔼 y, ∑ j ∈ liveSet s \ J, fourierCoeff (restrictFun f (liveSet s \ J) y) {j} ^ 2)
          Finset.univ_nonempty |>.choose_spec.1,
          fun s => Finset.exists_max_image Finset.univ (fun s =>
            𝔼 y, ∑ j ∈ liveSet s \ J, fourierCoeff (restrictFun f (liveSet s \ J) y) {j} ^ 2)
            Finset.univ_nonempty |>.choose_spec.2 s (Finset.mem_univ s)⟩
      obtain ⟨s_max, _, hs_max⟩ := hmax
      calc bernoulliAverage p (fun s =>
              𝔼 y, ∑ j ∈ liveSet s \ J, fourierCoeff (restrictFun f (liveSet s \ J) y) {j} ^ 2)
          ≤ bernoulliAverage p (fun _ =>
              𝔼 y, ∑ j ∈ liveSet s_max \ J,
                fourierCoeff (restrictFun f (liveSet s_max \ J) y) {j} ^ 2) :=
            bernoulliAverage_mono hp0 hp1 hs_max
        _ = 𝔼 y, ∑ j ∈ liveSet s_max \ J,
              fourierCoeff (restrictFun f (liveSet s_max \ J) y) {j} ^ 2 :=
            bernoulliAverage_const p _
        _ < μ / (20 * (k : ℝ)) := hnone s_max
    linarith [show μ / (k : ℝ) / 20 = μ / (20 * (k : ℝ)) by ring]
  obtain ⟨s₀, hs₀⟩ := hexists_s
  set U : Finset ι := liveSet s₀ \ J
  have hU_disj : ∀ j ∈ U, j ∉ J := fun j hj => (Finset.mem_sdiff.1 hj).2
  have hvar_j (j : ι) (hj : j ∈ U) :
      𝔼 y, fourierCoeff (restrictFun f U y) {j} ^ 2 ≤ θ := by
    rw [expect_fourierCoeff_restrictFun_sq]
    have hsub :
        (Finset.univ.filter fun T => T ∩ U = {j}) ⊆ Finset.univ.filter fun T => j ∈ T := by
      intro T hT
      have hjT : j ∈ T ∩ U := (Finset.mem_filter.1 hT).2 ▸ Finset.mem_singleton_self j
      exact Finset.mem_filter.2 ⟨Finset.mem_univ T, (Finset.mem_inter.1 hjT).1⟩
    calc ∑ T with T ∩ U = {j}, fourierCoeff f T ^ 2
        ≤ ∑ T with j ∈ T, fourierCoeff f T ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = influence j f := (influence_eq_sum_fourierCoeff_sq j f).symm
      _ ≤ θ := (hJ j (hU_disj j hj)).le
  let SMALL (y : ι → Bool) : Finset ι :=
    U.filter fun j => fourierCoeff (restrictFun f U y) {j} ^ 2 ≤ 36 ^ k * θ
  have hsmall_exp :
      μ / (40 * (k : ℝ)) ≤
        𝔼 y : ι → Bool, ∑ j ∈ SMALL y, fourierCoeff (restrictFun f U y) {j} ^ 2 := by
    have htrunc (j : ι) (hj : j ∈ U) :
        (1 / 2 : ℝ) * 𝔼 y, fourierCoeff (restrictFun f U y) {j} ^ 2 ≤
          𝔼 y, if fourierCoeff (restrictFun f U y) {j} ^ 2 ≤ 36 ^ k * θ then
            fourierCoeff (restrictFun f U y) {j} ^ 2 else 0 := by
      have h18 := lemma18_truncation (fourierCoeff_restrictFun_mem_lowDegree hf_deg U j)
      refine h18.trans (Finset.expect_le_expect fun y _ => ?_)
      have hvar := hvar_j j hj
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso
        exact h2 (h1.trans (mul_le_mul_of_nonneg_left hvar (by positivity)))
      · positivity
      · exact le_rfl
    have hsum_trunc := Finset.sum_le_sum fun j hj => htrunc j hj
    have hLHS :
        μ / (40 * (k : ℝ)) ≤
          ∑ j ∈ U, (1 / 2 : ℝ) * 𝔼 y, fourierCoeff (restrictFun f U y) {j} ^ 2 := by
      rw [← Finset.mul_sum, ← expect_sum_comm]
      have h40 : μ / (40 * (k : ℝ)) = (1 / 2 : ℝ) * (μ / (20 * (k : ℝ))) := by ring
      linarith [hs₀, h40]
    have hRHS :
        (∑ j ∈ U, 𝔼 y : ι → Bool,
            if fourierCoeff (restrictFun f U y) {j} ^ 2 ≤ 36 ^ k * θ then
              fourierCoeff (restrictFun f U y) {j} ^ 2 else 0) =
          𝔼 y : ι → Bool, ∑ j ∈ SMALL y, fourierCoeff (restrictFun f U y) {j} ^ 2 := by
      rw [← expect_sum_comm]
      refine Finset.expect_congr rfl fun y _ => ?_
      simp [SMALL, Finset.sum_filter]
    exact hLHS.trans (hsum_trunc.trans_eq hRHS)
  set M : ℝ := 𝔼 y : ι → Bool, ∑ j ∈ SMALL y, fourierCoeff (restrictFun f U y) {j} ^ 2
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hsmall_exp
  set Δ : ℝ := 𝔼 x : ι → Bool, (f x - g x) ^ 2
  have hΔ_nn : 0 ≤ Δ := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hdiff_exp :
      (𝔼 y : ι → Bool, ∑ j ∈ U,
          (fourierCoeff (restrictFun f U y) {j} - fourierCoeff (restrictFun g U y) {j}) ^ 2) ≤
        Δ := by
    have hpt (y : ι → Bool) :
        (∑ j ∈ U,
            (fourierCoeff (restrictFun f U y) {j} - fourierCoeff (restrictFun g U y) {j}) ^ 2) ≤
          𝔼 z : ι → Bool, (restrictFun (fun x => f x - g x) U y z) ^ 2 := by
      have heq :
          (∑ j ∈ U,
              (fourierCoeff (restrictFun f U y) {j} -
                fourierCoeff (restrictFun g U y) {j}) ^ 2) =
            ∑ S ∈ U.image (fun j => ({j} : Finset ι)),
              fourierCoeff (restrictFun (fun x => f x - g x) U y) S ^ 2 := by
        symm
        rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub_fn :
            restrictFun (fun x => f x - g x) U y =
              fun z => restrictFun f U y z - restrictFun g U y z := rfl
        rw [hsub_fn, fourierCoeff_sub]
      rw [heq, expect_sq_eq_sum_fourierCoeff_sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    calc (𝔼 y : ι → Bool, ∑ j ∈ U,
            (fourierCoeff (restrictFun f U y) {j} - fourierCoeff (restrictFun g U y) {j}) ^ 2)
        ≤ 𝔼 y : ι → Bool, 𝔼 z : ι → Bool, (restrictFun (fun x => f x - g x) U y z) ^ 2 :=
          Finset.expect_le_expect fun y _ => hpt y
      _ = Δ := expect_expect_piecewise (fun x => (f x - g x) ^ 2) U
  have hterm1 :
      (𝔼 y : ι → Bool, ∑ j ∈ SMALL y,
          fourierCoeff (restrictFun f U y) {j} *
            (fourierCoeff (restrictFun f U y) {j} - fourierCoeff (restrictFun g U y) {j})) ≤
        √M * √Δ := by
    have hpt (y : ι → Bool) :
        (∑ j ∈ SMALL y,
            fourierCoeff (restrictFun f U y) {j} *
              (fourierCoeff (restrictFun f U y) {j} - fourierCoeff (restrictFun g U y) {j})) ≤
          √(∑ j ∈ SMALL y, fourierCoeff (restrictFun f U y) {j} ^ 2) *
            √(∑ j ∈ U,
              (fourierCoeff (restrictFun f U y) {j} -
                fourierCoeff (restrictFun g U y) {j}) ^ 2) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (SMALL y)
        (fun j => fourierCoeff (restrictFun f U y) {j})
        (fun j => fourierCoeff (restrictFun f U y) {j} - fourierCoeff (restrictFun g U y) {j})
      have hsub_sq :
          (∑ j ∈ SMALL y,
              (fourierCoeff (restrictFun f U y) {j} -
                fourierCoeff (restrictFun g U y) {j}) ^ 2) ≤
            ∑ j ∈ U,
              (fourierCoeff (restrictFun f U y) {j} -
                fourierCoeff (restrictFun g U y) {j}) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have hsq_le :
          (∑ j ∈ SMALL y,
              fourierCoeff (restrictFun f U y) {j} *
                (fourierCoeff (restrictFun f U y) {j} -
                  fourierCoeff (restrictFun g U y) {j})) ^ 2 ≤
            (√(∑ j ∈ SMALL y, fourierCoeff (restrictFun f U y) {j} ^ 2) *
              √(∑ j ∈ U,
                (fourierCoeff (restrictFun f U y) {j} -
                  fourierCoeff (restrictFun g U y) {j}) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact hcs.trans (mul_le_mul_of_nonneg_left hsub_sq
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
    have hcs_y := Real.expect_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι → Bool))
      (fun y => √(∑ j ∈ SMALL y, fourierCoeff (restrictFun f U y) {j} ^ 2))
      (fun y => √(∑ j ∈ U,
        (fourierCoeff (restrictFun f U y) {j} - fourierCoeff (restrictFun g U y) {j}) ^ 2))
    have hl_eq :
        (𝔼 y : ι → Bool, (√(∑ j ∈ SMALL y, fourierCoeff (restrictFun f U y) {j} ^ 2)) ^ 2) = M :=
      Finset.expect_congr rfl fun y _ =>
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hr_eq :
        (𝔼 y : ι → Bool,
            (√(∑ j ∈ U,
              (fourierCoeff (restrictFun f U y) {j} -
                fourierCoeff (restrictFun g U y) {j}) ^ 2)) ^ 2) ≤
          Δ := by
      have heq :
          (𝔼 y : ι → Bool,
              (√(∑ j ∈ U,
                (fourierCoeff (restrictFun f U y) {j} -
                  fourierCoeff (restrictFun g U y) {j}) ^ 2)) ^ 2) =
            𝔼 y : ι → Bool, ∑ j ∈ U,
              (fourierCoeff (restrictFun f U y) {j} - fourierCoeff (restrictFun g U y) {j}) ^ 2 :=
        Finset.expect_congr rfl fun y _ =>
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [heq]
      exact hdiff_exp
    calc (𝔼 y : ι → Bool, ∑ j ∈ SMALL y,
            fourierCoeff (restrictFun f U y) {j} *
              (fourierCoeff (restrictFun f U y) {j} - fourierCoeff (restrictFun g U y) {j}))
        ≤ 𝔼 y : ι → Bool,
            √(∑ j ∈ SMALL y, fourierCoeff (restrictFun f U y) {j} ^ 2) *
              √(∑ j ∈ U,
                (fourierCoeff (restrictFun f U y) {j} -
                  fourierCoeff (restrictFun g U y) {j}) ^ 2) :=
          Finset.expect_le_expect fun y _ => hpt y
      _ ≤ √M * √Δ := by
          rw [hl_eq] at hcs_y
          exact hcs_y.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr_eq)
            (Real.sqrt_nonneg _))
  have hterm2 :
      (𝔼 y : ι → Bool, ∑ j ∈ SMALL y,
          fourierCoeff (restrictFun f U y) {j} * fourierCoeff (restrictFun g U y) {j}) ≤
        M / 2 := by
    have hpt (y : ι → Bool) :
        (∑ j ∈ SMALL y,
            fourierCoeff (restrictFun f U y) {j} * fourierCoeff (restrictFun g U y) {j}) ≤
          M / 2 := by
      have habs_le (j : ι) (hj : j ∈ SMALL y) :
          |fourierCoeff (restrictFun f U y) {j}| ≤ 6 ^ k * √θ := by
        have hsq : fourierCoeff (restrictFun f U y) {j} ^ 2 ≤ (6 ^ k * √θ) ^ 2 := by
          have h1 : fourierCoeff (restrictFun f U y) {j} ^ 2 ≤ 36 ^ k * θ :=
            (Finset.mem_filter.1 hj).2
          have h2 : (6 ^ k * √θ) ^ 2 = 36 ^ k * θ := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hθ.le]
            norm_num
          linarith
        exact abs_le.2 (abs_le_of_sq_le_sq' hsq (by positivity))
      calc (∑ j ∈ SMALL y,
              fourierCoeff (restrictFun f U y) {j} * fourierCoeff (restrictFun g U y) {j})
          ≤ ∑ j ∈ SMALL y,
              |fourierCoeff (restrictFun f U y) {j}| * |fourierCoeff (restrictFun g U y) {j}| :=
            Finset.sum_le_sum fun j _ => (le_abs_self _).trans (by rw [abs_mul])
        _ ≤ ∑ j ∈ SMALL y, (6 ^ k * √θ) * |fourierCoeff (restrictFun g U y) {j}| :=
            Finset.sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_right (habs_le j hj) (abs_nonneg _)
        _ ≤ ∑ j ∈ U, (6 ^ k * √θ) * |fourierCoeff (restrictFun g U y) {j}| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              by positivity
        _ = (6 ^ k * √θ) * ∑ j ∈ U, |fourierCoeff (restrictFun g U y) {j}| := by
            rw [Finset.mul_sum]
        _ ≤ (6 ^ k * √θ) * ((d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left
              (sum_abs_fourierCoeff_singleton_le_half_deg hg_deg hg_rng U y) (by positivity)
        _ ≤ μ / (80 * (k : ℝ)) := hsmall
        _ ≤ M / 2 := by
            have h80 : μ / (80 * (k : ℝ)) = (μ / (40 * (k : ℝ))) / 2 := by ring
            linarith [hsmall_exp, h80]
    calc (𝔼 y : ι → Bool, ∑ j ∈ SMALL y,
            fourierCoeff (restrictFun f U y) {j} * fourierCoeff (restrictFun g U y) {j})
        ≤ 𝔼 _y : ι → Bool, M / 2 := Finset.expect_le_expect fun y _ => hpt y
      _ = M / 2 := Fintype.expect_const _
  have hM_split :
      M = (𝔼 y : ι → Bool, ∑ j ∈ SMALL y,
            fourierCoeff (restrictFun f U y) {j} *
              (fourierCoeff (restrictFun f U y) {j} - fourierCoeff (restrictFun g U y) {j})) +
          (𝔼 y : ι → Bool, ∑ j ∈ SMALL y,
            fourierCoeff (restrictFun f U y) {j} * fourierCoeff (restrictFun g U y) {j}) := by
    dsimp only [M]
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsqrt_le : M / 2 ≤ √M * √Δ := by linarith
  have hM4_le : M / 4 ≤ Δ := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ M / 2) hsqrt_le 2
    rw [mul_pow, Real.sq_sqrt hM_pos.le, Real.sq_sqrt hΔ_nn] at hsq
    have hdiff : M ^ 2 / 4 ≤ M * Δ := by linarith
    have : M * (M / 4) ≤ M * Δ := by linarith
    exact le_of_mul_le_mul_left this hM_pos
  have h160 : μ / (160 * (k : ℝ)) = (μ / (40 * (k : ℝ))) / 4 := by ring
  exact ⟨hk_pos, by linarith [hsmall_exp, hM4_le, h160]⟩

end TailCore

/-! ### Theorem 26 & Theorem 28: Distance and Fourier-tail lower bounds -/

/-- **Theorem 26**: there exists a universal constant `C ≥ 1` such that for any degree-`k`
function `f` with `𝔼[f²] ≤ 1`, if `J = {j | Inf_j[f] ≥ μ² / (C^k d^C)}` (`d ≥ 1`, `μ > 0`) leaves
Fourier weight `∑_{S ⊄ J} f̂(S)² ≥ μ`, then every `[0, 1]`-valued degree-`d` function `g`
satisfies `𝔼[(f - g)²] ≥ μ / (C^k d^C)`. -/
public theorem theorem26_distance_to_bounded_low_degree :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {k d : ℕ},
      1 ≤ d → ∀ {f g : (ι → Bool) → ℝ}, f ∈ lowDegree ℝ ι k → 𝔼 x, f x ^ 2 ≤ 1 →
      ∀ {μ : ℝ}, 0 < μ → g ∈ lowDegree ℝ ι d →
      (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) →
      let θ : ℝ := μ ^ 2 / ((C : ℝ) ^ k * (d : ℝ) ^ C)
      let J : Finset ι := Finset.univ.filter fun j => θ ≤ influence j f
      μ ≤ (∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2) →
        μ / ((C : ℝ) ^ k * (d : ℝ) ^ C) ≤ 𝔼 x, (f x - g x) ^ 2 := by
  refine ⟨60000, by omega, fun {ι} _ _ {k d} hd {f g} hf_deg _ {μ} hμ hg_deg hg_rng => ?_⟩
  intro θ J hμ_ge
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hke : k = 0 := by omega
    subst hke
    have hzero : ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2 = 0 :=
      Finset.sum_eq_zero fun S hS => by
        have hSne : S ≠ ∅ := fun h => (Finset.mem_filter.1 hS).2 (h ▸ Finset.empty_subset J)
        rw [fourierCoeff_eq_zero_of_mem_lowDegree hf_deg
          (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hSne)), zero_pow two_ne_zero]
    linarith
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hJ_lt : ∀ j ∉ J, influence j f < θ := fun j hj => by
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
    exact hj
  have hpow_k : (1600 : ℝ) * (k : ℝ) ^ 2 * 36 ^ k ≤ (60000 : ℝ) ^ k := by
    have hk2 : (k : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
      have hNat : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
      have hR : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hNat
      calc (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hR 2
        _ = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rcases eq_or_lt_of_le hk_pos with rfl | hk2_ge
    · norm_num
    · have h1600 : (1600 : ℝ) * (144 : ℝ) ^ k ≤ (60000 : ℝ) ^ k := by
        have hk_sub : 2 ≤ k := hk2_ge
        calc (1600 : ℝ) * (144 : ℝ) ^ k
            = (1600 * 144 ^ 2) * (144 : ℝ) ^ (k - 2) := by
              rw [mul_assoc, ← pow_add, show 2 + (k - 2) = k by omega]
          _ ≤ (60000 : ℝ) ^ 2 * (60000 : ℝ) ^ (k - 2) :=
              mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
                (by positivity) (by positivity)
          _ = (60000 : ℝ) ^ k := by rw [← pow_add, show 2 + (k - 2) = k by omega]
      calc (1600 : ℝ) * (k : ℝ) ^ 2 * 36 ^ k
          ≤ (1600 : ℝ) * (4 : ℝ) ^ k * 36 ^ k := by gcongr
        _ = (1600 : ℝ) * (144 : ℝ) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ (60000 : ℝ) ^ k := h1600
  have hd_le : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 60000 :=
    pow_le_pow_right₀ (by exact_mod_cast hd) (by omega)
  have hsmall_sq :
      (6 ^ k * √θ * ((d : ℝ) / 2)) ^ 2 ≤ (μ / (80 * (k : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, show ((6 : ℝ) ^ 2) ^ k = 36 ^ k by
      norm_num, Real.sq_sqrt hθ_pos.le]
    dsimp only [θ]
    have hden_pos : (0 : ℝ) < (60000 : ℝ) ^ k * (d : ℝ) ^ 60000 := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    calc 36 ^ k * (μ ^ 2 / ((60000 : ℝ) ^ k * (d : ℝ) ^ 60000)) * ((d : ℝ) / 2) ^ 2
        = μ ^ 2 * (36 ^ k * (d : ℝ) ^ 2) / (4 * ((60000 : ℝ) ^ k * (d : ℝ) ^ 60000)) := by ring
      _ ≤ μ ^ 2 * (36 ^ k * (d : ℝ) ^ 2) /
            (4 * ((1600 * (k : ℝ) ^ 2 * 36 ^ k) * (d : ℝ) ^ 2)) := by
          gcongr
      _ = (μ / (80 * (k : ℝ))) ^ 2 := by
          have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          field_simp [hkR, hdR]
          ring
  have hsmall : 6 ^ k * √θ * ((d : ℝ) / 2) ≤ μ / (80 * (k : ℝ)) :=
    (abs_le_of_sq_le_sq' hsmall_sq (by positivity)).2
  have hdist := (low_degree_linear_junta_tail_bound hd hf_deg hg_deg hg_rng J hθ_pos hμ hJ_lt
    hμ_ge hsmall).2
  have h160 : (160 : ℝ) * (k : ℝ) ≤ (60000 : ℝ) ^ k * (d : ℝ) ^ 60000 := by
    have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have h1d : (1 : ℝ) ≤ (d : ℝ) ^ 60000 := one_le_pow₀ (by exact_mod_cast hd)
    calc (160 : ℝ) * (k : ℝ)
        ≤ 160 * (2 : ℝ) ^ k := by gcongr
      _ ≤ (60000 : ℝ) ^ k * 1 := by
          rw [mul_one]
          rcases eq_or_lt_of_le hk_pos with rfl | hk2_ge
          · norm_num
          · calc (160 : ℝ) * (2 : ℝ) ^ k
                = (160 * 2 ^ 2) * (2 : ℝ) ^ (k - 2) := by
                  rw [mul_assoc, ← pow_add, show 2 + (k - 2) = k by omega]
              _ ≤ (60000 : ℝ) ^ 2 * (60000 : ℝ) ^ (k - 2) :=
                  mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
                    (by positivity) (by positivity)
              _ = (60000 : ℝ) ^ k := by rw [← pow_add, show 2 + (k - 2) = k by omega]
      _ ≤ (60000 : ℝ) ^ k * (d : ℝ) ^ 60000 :=
          mul_le_mul_of_nonneg_left h1d (by positivity)
  have hcomp : μ / ((60000 : ℝ) ^ k * (d : ℝ) ^ 60000) ≤ μ / (160 * (k : ℝ)) := by
    gcongr
  exact hcomp.trans hdist

/-- **Theorem 28 (repaired parameter `θ = μ² / (d^C C^k)`)**: there exists a universal constant
`C ≥ 2` such that for any `[0, 1]`-valued degree-`d` polynomial `f` (`1 ≤ k, d`), setting
`θ = μ² / (d^C C^k)` and `J = {j | Inf_j[f] ≥ θ}` with `∑_{S ⊄ J} f̂(S)² ≥ μ > 0`, the Fourier
tail above degree `k` satisfies `∑_{|S| > k} f̂(S)² ≥ μ / (d^C C^k)`. -/
public theorem theorem28_fourier_tail_lower_bound :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {k d : ℕ},
      1 ≤ k → 1 ≤ d → ∀ {f : (ι → Bool) → ℝ},
      f ∈ lowDegree ℝ ι d → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ {μ : ℝ}, 0 < μ →
      let θ : ℝ := μ ^ 2 / ((d : ℝ) ^ C * (C : ℝ) ^ k)
      let J : Finset ι := Finset.univ.filter fun j => θ ≤ influence j f
      μ ≤ (∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2) →
        μ / ((d : ℝ) ^ C * (C : ℝ) ^ k) ≤ ∑ S with k < #S, fourierCoeff f S ^ 2 := by
  refine ⟨240000, by omega, fun {ι} _ _ {k d} hk hd {f} hf_deg hf_rng {μ} hμ => ?_⟩
  intro θ J hμ_ge
  set tail : ℝ := ∑ S with k < #S, fourierCoeff f S ^ 2
  have htail_nn : 0 ≤ tail := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hC_ge : (2 : ℝ) ≤ (d : ℝ) ^ 240000 * (240000 : ℝ) ^ k := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 240000 := one_le_pow₀ (by exact_mod_cast hd)
    have hk1 : (240000 : ℝ) ≤ (240000 : ℝ) ^ k := le_self_pow₀ (by norm_num) (by omega)
    nlinarith
  by_cases hbig : μ / 2 ≤ tail
  · have hμ2 : μ / ((d : ℝ) ^ 240000 * (240000 : ℝ) ^ k) ≤ μ / 2 := by gcongr
    exact hμ2.trans hbig
  push Not at hbig
  let f₀ : (ι → Bool) → ℝ := fun x => ∑ S with #S ≤ k, fourierCoeff f S * chi ℝ S x
  have hf₀_deg : f₀ ∈ lowDegree ℝ ι k := by
    have hEq : f₀ = ∑ S with #S ≤ k, fourierCoeff f S • chi ℝ S := by
      funext x; simp [f₀, smul_eq_mul]
    rw [hEq]
    exact Submodule.sum_mem _ fun S hS =>
      Submodule.smul_mem _ _ (lowDegree_mono (Finset.mem_filter.1 hS).2 (chi_mem_lowDegree S))
  have hf₀_coeff (S : Finset ι) :
      fourierCoeff f₀ S = if #S ≤ k then fourierCoeff f S else 0 := by
    have hEq : f₀ = fun x => ∑ T : Finset ι,
        (if #T ≤ k then fourierCoeff f T else 0) * chi ℝ T x := by
      funext x
      simp only [f₀, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
    rw [hEq, fourierCoeff_sum_mul_chi]
  have hinf_le (j : ι) : influence j f₀ ≤ influence j f := by
    rw [influence_eq_sum_fourierCoeff_sq, influence_eq_sum_fourierCoeff_sq]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [hf₀_coeff]
    split_ifs
    · exact le_rfl
    · simp [sq_nonneg]
  have hJ_lt : ∀ j ∉ J, influence j f₀ < θ := fun j hj => by
    have hjf : influence j f < θ := by
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      exact hj
    exact (hinf_le j).trans_lt hjf
  have hμ_f₀ : μ / 2 ≤ ∑ S with ¬S ⊆ J, fourierCoeff f₀ S ^ 2 := by
    have hsplit :
        (∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2) =
          (∑ S with ¬S ⊆ J, fourierCoeff f₀ S ^ 2) +
            ∑ S with ¬S ⊆ J ∧ k < #S, fourierCoeff f S ^ 2 := by
      simp only [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hf₀_coeff S]
      by_cases hSJ : ¬S ⊆ J <;> by_cases hSk : #S ≤ k
      · simp [hSJ, hSk, not_lt.2 hSk]
      · simp [hSJ, hSk, lt_of_not_ge hSk]
      · simp [hSJ]
      · simp [hSJ]
    have hsub_tail : (∑ S with ¬S ⊆ J ∧ k < #S, fourierCoeff f S ^ 2) ≤ tail :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun S hS => Finset.mem_filter.2 ⟨Finset.mem_univ S, (Finset.mem_filter.1 hS).2.2⟩)
        fun _ _ _ => sq_nonneg _
    linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hpow_k : (4 : ℝ) * 1600 * (k : ℝ) ^ 2 * 36 ^ k ≤ (240000 : ℝ) ^ k := by
    have hk2 : (k : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
      have hNat : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
      have hR : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hNat
      calc (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hR 2
        _ = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rcases eq_or_lt_of_le hk with rfl | hk2_ge
    · norm_num
    · have h6400 : (6400 : ℝ) * (144 : ℝ) ^ k ≤ (240000 : ℝ) ^ k := by
        calc (6400 : ℝ) * (144 : ℝ) ^ k
            = (6400 * 144 ^ 2) * (144 : ℝ) ^ (k - 2) := by
              rw [mul_assoc, ← pow_add, show 2 + (k - 2) = k by omega]
          _ ≤ (240000 : ℝ) ^ 2 * (240000 : ℝ) ^ (k - 2) :=
              mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
                (by positivity) (by positivity)
          _ = (240000 : ℝ) ^ k := by rw [← pow_add, show 2 + (k - 2) = k by omega]
      calc (4 : ℝ) * 1600 * (k : ℝ) ^ 2 * 36 ^ k
          = (6400 : ℝ) * (k : ℝ) ^ 2 * 36 ^ k := by ring
        _ ≤ (6400 : ℝ) * (4 : ℝ) ^ k * 36 ^ k := by gcongr
        _ = (6400 : ℝ) * (144 : ℝ) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ (240000 : ℝ) ^ k := h6400
  have hd_le : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 240000 :=
    pow_le_pow_right₀ (by exact_mod_cast hd) (by omega)
  have hsmall_sq :
      (6 ^ k * √θ * ((d : ℝ) / 2)) ^ 2 ≤ ((μ / 2) / (80 * (k : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, show ((6 : ℝ) ^ 2) ^ k = 36 ^ k by
      norm_num, Real.sq_sqrt hθ_pos.le]
    dsimp only [θ]
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    calc 36 ^ k * (μ ^ 2 / ((d : ℝ) ^ 240000 * (240000 : ℝ) ^ k)) * ((d : ℝ) / 2) ^ 2
        = μ ^ 2 * (36 ^ k * (d : ℝ) ^ 2) / (4 * ((d : ℝ) ^ 240000 * (240000 : ℝ) ^ k)) := by ring
      _ ≤ μ ^ 2 * (36 ^ k * (d : ℝ) ^ 2) /
            (4 * ((d : ℝ) ^ 2 * (4 * 1600 * (k : ℝ) ^ 2 * 36 ^ k))) := by
          gcongr
      _ = ((μ / 2) / (80 * (k : ℝ))) ^ 2 := by field_simp [hkR, hdR]; ring
  have hsmall : 6 ^ k * √θ * ((d : ℝ) / 2) ≤ (μ / 2) / (80 * (k : ℝ)) :=
    (abs_le_of_sq_le_sq' hsmall_sq (by positivity)).2
  have hdist := (low_degree_linear_junta_tail_bound hd hf₀_deg hf_deg hf_rng J hθ_pos
    (by linarith) hJ_lt hμ_f₀ hsmall).2
  have htail_eq : 𝔼 x, (f₀ x - f x) ^ 2 = tail := by
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    simp only [tail, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fourierCoeff_sub, hf₀_coeff S]
    by_cases hSk : #S ≤ k
    · simp [hSk, not_lt.2 hSk]
    · simp [hSk, lt_of_not_ge hSk]
  have h320 : (320 : ℝ) * (k : ℝ) ≤ (d : ℝ) ^ 240000 * (240000 : ℝ) ^ k := by
    have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 240000 := one_le_pow₀ (by exact_mod_cast hd)
    calc (320 : ℝ) * (k : ℝ)
        ≤ 320 * (2 : ℝ) ^ k := by gcongr
      _ ≤ 1 * (240000 : ℝ) ^ k := by
          rw [one_mul]
          rcases eq_or_lt_of_le hk with rfl | hk2_ge
          · norm_num
          · calc (320 : ℝ) * (2 : ℝ) ^ k
                = (320 * 2 ^ 2) * (2 : ℝ) ^ (k - 2) := by
                  rw [mul_assoc, ← pow_add, show 2 + (k - 2) = k by omega]
              _ ≤ (240000 : ℝ) ^ 2 * (240000 : ℝ) ^ (k - 2) :=
                  mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
                    (by positivity) (by positivity)
              _ = (240000 : ℝ) ^ k := by rw [← pow_add, show 2 + (k - 2) = k by omega]
      _ ≤ (d : ℝ) ^ 240000 * (240000 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hd1 (by positivity)
  have hcomp : μ / ((d : ℝ) ^ 240000 * (240000 : ℝ) ^ k) ≤ (μ / 2) / (160 * (k : ℝ)) := by
    rw [show (μ / 2) / (160 * (k : ℝ)) = μ / (320 * (k : ℝ)) by ring]
    gcongr
  rw [htail_eq] at hdist
  exact hcomp.trans hdist

/-- **Theorem 9 (Improved DFKO junta bound for low-degree functions, `paper.md:189`)**:
there exists a universal constant `C ≥ 2` such that for any `[0, 1]`-valued degree-`d` polynomial
`f` and any `ε > 0`, if `∑_{|S| > k} f̂(S)² ≤ ε / (C^k d^C)`, then `f` is an
`(ε, ε⁻² d^C C^k)`-junta. -/
public theorem theorem9_low_degree_dfko_junta :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {k d : ℕ},
      ∀ {f : (ι → Bool) → ℝ}, f ∈ lowDegree ℝ ι d → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ {ε : ℝ}, 0 < ε →
      (∑ S with k < #S, fourierCoeff f S ^ 2) ≤ ε / ((C : ℝ) ^ k * (d : ℝ) ^ C) →
        IsApproxJunta f ε ((ε ^ 2)⁻¹ * (d : ℝ) ^ C * (C : ℝ) ^ k) := by
  obtain ⟨C₀, hC₀_ge, h28⟩ := theorem28_fourier_tail_lower_bound
  refine ⟨C₀ + 1, by omega, fun {ι} _ _ {k d} {f} hf_deg hf_rng {ε} hε htail => ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    refine isApproxJunta_of_sum_not_subset_le hf_rng (J := ∅) (by simp) ?_
    have hzero : ∑ S with ¬S ⊆ (∅ : Finset ι), fourierCoeff f S ^ 2 = 0 :=
      Finset.sum_eq_zero fun S hS => by
        have hSne : S ≠ ∅ := by simpa using (Finset.mem_filter.1 hS).2
        have hScard : 0 < #S := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hSne)
        rw [fourierCoeff_eq_zero_of_mem_lowDegree hf_deg hScard, zero_pow two_ne_zero]
    rw [hzero]
    exact hε.le
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  by_cases hk0 : k = 0
  · subst hk0
    have hden_ge : (1 : ℝ) ≤ ((C₀ + 1 : ℕ) : ℝ) ^ 0 * (d : ℝ) ^ (C₀ + 1) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ (C₀ + 1) := one_le_pow₀ (by exact_mod_cast hd_pos)
      simpa using hd1
    have hsum_eq :
        (∑ S with ¬S ⊆ (∅ : Finset ι), fourierCoeff f S ^ 2) =
          ∑ S with 0 < #S, fourierCoeff f S ^ 2 := by
      refine Finset.sum_congr (by ext S; simp [Finset.card_pos, Finset.nonempty_iff_ne_empty])
        fun _ _ => rfl
    refine isApproxJunta_of_sum_not_subset_le hf_rng (J := ∅)
      (by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity) ?_
    rw [hsum_eq]
    calc ∑ S with 0 < #S, fourierCoeff f S ^ 2
        ≤ ε / (((C₀ + 1 : ℕ) : ℝ) ^ 0 * (d : ℝ) ^ (C₀ + 1)) := htail
      _ ≤ ε / 1 := div_le_div_of_nonneg_left hε.le (by positivity) hden_ge
      _ = ε := div_one ε
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  set θ : ℝ := ε ^ 2 / ((d : ℝ) ^ C₀ * (C₀ : ℝ) ^ k)
  let J : Finset ι := Finset.univ.filter fun j => θ ≤ influence j f
  have hθ_pos : 0 < θ := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hC0R : (0 : ℝ) < C₀ := by exact_mod_cast (by omega : 0 < C₀)
    positivity
  have hnot_sub : ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2 ≤ ε := by
    by_contra hgt
    push Not at hgt
    have hlow := h28 hk_pos hd_pos hf_deg hf_rng hε hgt.le
    have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ C₀ := one_le_pow₀ (by exact_mod_cast hd_pos)
    have hC0_lt : (C₀ : ℝ) < ((C₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self C₀
    have hCk_lt : (C₀ : ℝ) ^ k < ((C₀ + 1 : ℕ) : ℝ) ^ k :=
      pow_lt_pow_left₀ hC0_lt (by positivity) hk0
    have hd_pow_le : (d : ℝ) ^ C₀ ≤ (d : ℝ) ^ (C₀ + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast hd_pos) (Nat.le_succ C₀)
    have hden_lt :
        (d : ℝ) ^ C₀ * (C₀ : ℝ) ^ k < ((C₀ + 1 : ℕ) : ℝ) ^ k * (d : ℝ) ^ (C₀ + 1) := by
      calc (d : ℝ) ^ C₀ * (C₀ : ℝ) ^ k
          < (d : ℝ) ^ C₀ * ((C₀ + 1 : ℕ) : ℝ) ^ k := by gcongr
        _ ≤ (d : ℝ) ^ (C₀ + 1) * ((C₀ + 1 : ℕ) : ℝ) ^ k := by gcongr
        _ = ((C₀ + 1 : ℕ) : ℝ) ^ k * (d : ℝ) ^ (C₀ + 1) := mul_comm _ _
    have hfrac_lt :
        ε / (((C₀ + 1 : ℕ) : ℝ) ^ k * (d : ℝ) ^ (C₀ + 1)) <
          ε / ((d : ℝ) ^ C₀ * (C₀ : ℝ) ^ k) :=
      div_lt_div_of_pos_left hε (by positivity) hden_lt
    linarith
  have hJ_card : (#J : ℝ) ≤ (ε ^ 2)⁻¹ * (d : ℝ) ^ (C₀ + 1) * ((C₀ + 1 : ℕ) : ℝ) ^ k := by
    have htot := totalInfluence_le_mul_variance_of_mem_lowDegree hf_deg
    have hvar_le : 𝔼 x, (f x - 𝔼 z, f z) ^ 2 ≤ 1 :=
      (variance_le_one_fourth_of_mem_Icc hf_rng).trans (by norm_num)
    have hsum_J : (#J : ℝ) * θ ≤ (d : ℝ) := by
      calc (#J : ℝ) * θ
          = ∑ _j ∈ J, θ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ J, influence j f := Finset.sum_le_sum fun j hj => (Finset.mem_filter.1 hj).2
        _ ≤ ∑ j : ι, influence j f :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun j _ _ =>
              influence_nonneg j f
        _ = totalInfluence f := rfl
        _ ≤ (d : ℝ) * 𝔼 x, (f x - 𝔼 z, f z) ^ 2 := htot
        _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hvar_le (by positivity)
        _ = (d : ℝ) := mul_one _
    have hdiv : (#J : ℝ) ≤ (d : ℝ) / θ := (le_div_iff₀ hθ_pos).2 hsum_J
    have hd_pow_eq : (d : ℝ) * (d : ℝ) ^ C₀ = (d : ℝ) ^ (C₀ + 1) := by
      rw [pow_succ']
    have hCk_le : (C₀ : ℝ) ^ k ≤ ((C₀ + 1 : ℕ) : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ C₀) k
    calc (#J : ℝ) ≤ (d : ℝ) / θ := hdiv
      _ = (ε ^ 2)⁻¹ * (d : ℝ) ^ (C₀ + 1) * (C₀ : ℝ) ^ k := by
          dsimp only [θ]
          rw [← hd_pow_eq]
          field_simp [hε.ne']
      _ ≤ (ε ^ 2)⁻¹ * (d : ℝ) ^ (C₀ + 1) * ((C₀ + 1 : ℕ) : ℝ) ^ k := by gcongr
  exact isApproxJunta_of_sum_not_subset_le hf_rng hJ_card hnot_sub

end

end Papers.lipics_itcs_2025_17
