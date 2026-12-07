module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangcheng Zhang, Yige Hong, Weina Wang,
   "Projection-based Lyapunov method for fully heterogeneous weakly-coupled MDPs",
   arXiv:2502.06072 (v6), https://arxiv.org/abs/2502.06072v6. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06072.SubsetLyapunov

/-!
# ID Upper-Envelope Subset Lyapunov Function

This module defines the ID upper-envelope Lyapunov function
$h_{\mathrm{ID}}(\bm{x}, m) = \max_{m' \in [0,1]_N,\, m' \le m} h(\bm{x}, [Nm'])$, proves its
Lipschitz continuity in $m$ and one-step $2 C_h \sqrt{N}$ drift bound via Doob's $L^2$ maximal
inequality (Lemma `lem:hID drift`), and establishes the horizon-$\ell = 0$ cost/reward projection
and prefix-coupling perturbation bounds used in the focus-set and optimality-gap analyses.

## Main declarations

* `Papers.arxiv_2502_06072.WCMDP.idSubsetLyapunovCount`,
  `Papers.arxiv_2502_06072.WCMDP.idSubsetLyapunov`: integer-indexed and normalized
  $h_{\mathrm{ID}}(\bm{x}, m)$.
* `Papers.arxiv_2502_06072.WCMDP.idSubsetLyapunov_sub_le`,
  `Papers.arxiv_2502_06072.WCMDP.idSubsetLyapunovCount_drift`: Lemma `lem:hID drift` (Lipschitz
  continuity and Doob maximal drift condition).
* `Papers.arxiv_2502_06072.WCMDP.abs_sum_armCost_sub_subsetExpectedCost_le`,
  `Papers.arxiv_2502_06072.WCMDP.abs_sum_armStationaryDist_sub_mul_armReward_le`,
  `Papers.arxiv_2502_06072.WCMDP.idSubsetLyapunovCount_stateIndicator_sub_le`: projection and
  coupling perturbation bounds.

## Source correspondence

Corresponds to Appendix E and Appendix F.3 of `arXiv:2502.06072v6`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2502_06072

section IDSubsetLyapunov

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Integer-indexed upper-envelope Lyapunov function
$h_{\mathrm{ID}}(\bm{x}, n / N) = \max_{0 \le n' \le n} h(\bm{x}, [n'])$ (`eq:hid-def`). -/
noncomputable def WCMDP.idSubsetLyapunovCount (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) (n : ℕ) : ℝ :=
  (Finset.Iic n).sup' ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩
    fun n' ↦ M.subsetLyapunov y hy τ x (prefixSet N n')

lemma WCMDP.idSubsetLyapunovCount_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) (n : ℕ) :
    M.idSubsetLyapunovCount y hy τ x n =
      (Finset.Iic n).sup' ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩
        fun n' ↦ M.subsetLyapunov y hy τ x (prefixSet N n') := by rfl

/-- Normalized upper-envelope Lyapunov function $h_{\mathrm{ID}}(\bm{x}, m)$ for $m \in [0, 1]_N$
(`eq:hid-def`). -/
noncomputable def WCMDP.idSubsetLyapunov (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) (m : ℝ) : ℝ :=
  M.idSubsetLyapunovCount y hy τ x (Nat.floor (m * N))

lemma WCMDP.idSubsetLyapunov_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) (m : ℝ) :
    M.idSubsetLyapunov y hy τ x m = M.idSubsetLyapunovCount y hy τ x (Nat.floor (m * N)) := by
  rfl

lemma WCMDP.idSubsetLyapunov_div_natCast (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) (n : ℕ) :
    M.idSubsetLyapunov y hy τ x ((n : ℝ) / N) = M.idSubsetLyapunovCount y hy τ x n := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [WCMDP.idSubsetLyapunov, div_mul_cancel₀ _ hN, Nat.floor_natCast]

lemma WCMDP.idSubsetLyapunovCount_nonneg (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) (n : ℕ) :
    0 ≤ M.idSubsetLyapunovCount y hy τ x n :=
  (M.subsetLyapunov_nonneg y hy τ x (prefixSet N 0)).trans
    (Finset.le_sup' (fun n' ↦ M.subsetLyapunov y hy τ x (prefixSet N n'))
      (Finset.mem_Iic.2 (Nat.zero_le n)))

@[simp]
lemma WCMDP.idSubsetLyapunovCount_zero (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) :
    M.idSubsetLyapunovCount y hy τ x 0 = 0 := by
  refine le_antisymm ?_ (M.idSubsetLyapunovCount_nonneg y hy τ x 0)
  refine Finset.sup'_le ⟨0, Finset.mem_Iic.2 le_rfl⟩ _ fun n' hn' ↦ ?_
  have hn0 : n' = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hn')
  subst hn0
  simp

lemma WCMDP.subsetLyapunov_le_idSubsetLyapunovCount (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) {n' n : ℕ} (hn : n' ≤ n) :
    M.subsetLyapunov y hy τ x (prefixSet N n') ≤ M.idSubsetLyapunovCount y hy τ x n :=
  Finset.le_sup' (fun k ↦ M.subsetLyapunov y hy τ x (prefixSet N k)) (Finset.mem_Iic.2 hn)

lemma WCMDP.idSubsetLyapunovCount_mono (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    M.idSubsetLyapunovCount y hy τ x n₁ ≤ M.idSubsetLyapunovCount y hy τ x n₂ :=
  Finset.sup'_mono (fun k ↦ M.subsetLyapunov y hy τ x (prefixSet N k))
    (Finset.Iic_subset_Iic.mpr hn) ⟨0, Finset.mem_Iic.2 (Nat.zero_le n₁)⟩

lemma WCMDP.idSubsetLyapunovCount_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    {x : Fin N → S → ℝ} (hx : IsSystemStateDist x) {n : ℕ} (hn : n ≤ N) :
    M.idSubsetLyapunovCount y hy τ x n ≤ M.lyapunovLipschitzConst τ * (n : ℝ) := by
  refine Finset.sup'_le ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ _ fun n' hn' ↦ ?_
  have hn'n : n' ≤ n := Finset.mem_Iic.mp hn'
  refine (M.subsetLyapunov_le hAss hx (prefixSet N n')).trans ?_
  rw [card_prefixSet (hn'n.trans hn)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn'n)
    (M.lyapunovLipschitzConst_nonneg hAss.tau_pos)

lemma WCMDP.idSubsetLyapunovCount_sub_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    {x : Fin N → S → ℝ} (hx : IsSystemStateDist x)
    {n₁ n₂ : ℕ} (hn₁ : n₁ ≤ N) (hn₂ : n₂ ≤ N) :
    |M.idSubsetLyapunovCount y hy τ x n₁ - M.idSubsetLyapunovCount y hy τ x n₂| ≤
      M.lyapunovLipschitzConst τ * |(n₁ : ℝ) - n₂| := by
  suffices hmono : ∀ {a b : ℕ}, a ≤ b → b ≤ N →
      M.idSubsetLyapunovCount y hy τ x b - M.idSubsetLyapunovCount y hy τ x a ≤
        M.lyapunovLipschitzConst τ * ((b : ℝ) - a) by
    rcases le_total n₁ n₂ with hle | hle
    · have hle_real : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hle
      rw [abs_sub_comm (M.idSubsetLyapunovCount y hy τ x n₁), abs_sub_comm (n₁ : ℝ),
        abs_of_nonneg (sub_nonneg.mpr
          (M.idSubsetLyapunovCount_mono y hy τ x hle)),
        abs_of_nonneg (sub_nonneg.mpr hle_real)]
      exact hmono hle hn₂
    · have hle_real : (n₂ : ℝ) ≤ (n₁ : ℝ) := Nat.cast_le.mpr hle
      rw [abs_of_nonneg (sub_nonneg.mpr (M.idSubsetLyapunovCount_mono y hy τ x hle)),
        abs_of_nonneg (sub_nonneg.mpr hle_real)]
      exact hmono hle hn₁
  intro a b hab hbN
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup'
    ⟨0, Finset.mem_Iic.2 (Nat.zero_le b)⟩
    (fun n' ↦ M.subsetLyapunov y hy τ x (prefixSet N n'))
  have hkb : k ≤ b := Finset.mem_Iic.mp hk_mem
  have hk_id : M.idSubsetLyapunovCount y hy τ x b =
      M.subsetLyapunov y hy τ x (prefixSet N k) := hk_eq
  rw [hk_id]
  rcases le_or_gt k a with hka | hka
  · have hle := M.subsetLyapunov_le_idSubsetLyapunovCount y hy τ x hka
    have hnn : 0 ≤ M.lyapunovLipschitzConst τ * ((b : ℝ) - a) :=
      mul_nonneg (M.lyapunovLipschitzConst_nonneg hAss.tau_pos)
        (sub_nonneg.mpr (Nat.cast_le.mpr hab))
    linarith
  · have ha_le : M.subsetLyapunov y hy τ x (prefixSet N a) ≤
        M.idSubsetLyapunovCount y hy τ x a :=
      M.subsetLyapunov_le_idSubsetLyapunovCount y hy τ x le_rfl
    have hlip := M.subsetLyapunov_sub_le_lipschitz hAss hx (prefixSet_mono hka.le)
    have hcard : ((prefixSet N k \ prefixSet N a).card : ℝ) = (k : ℝ) - a := by
      rw [prefixSet_sdiff_eq_intervalSet hka.le]
      have hint : intervalSet N a k =
          (Finset.Ico a k).attach.map
            ⟨fun j : {x : ℕ // x ∈ Finset.Ico a k} ↦
                ⟨j.1, lt_of_lt_of_le (Finset.mem_Ico.mp j.2).2 (hkb.trans hbN)⟩,
              fun _ _ hij ↦ Subtype.ext (Fin.mk.inj hij)⟩ := by
        ext ⟨i, hiN⟩
        simp only [mem_intervalSet, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_Ico]
        exact ⟨fun ⟨hai, hik⟩ ↦ ⟨i, ⟨hai, hik⟩, rfl⟩, fun ⟨j, hj, hij⟩ ↦ Fin.mk.inj hij ▸ hj⟩
      rw [hint, Finset.card_map, Finset.card_attach, Nat.card_Ico, Nat.cast_sub hka.le]
    have hk_le_b : (k : ℝ) - a ≤ (b : ℝ) - a := sub_le_sub_right (Nat.cast_le.mpr hkb) (a : ℝ)
    calc
      M.subsetLyapunov y hy τ x (prefixSet N k) - M.idSubsetLyapunovCount y hy τ x a
          ≤ M.subsetLyapunov y hy τ x (prefixSet N k) -
              M.subsetLyapunov y hy τ x (prefixSet N a) := sub_le_sub_left ha_le _
      _ ≤ |M.subsetLyapunov y hy τ x (prefixSet N k) -
              M.subsetLyapunov y hy τ x (prefixSet N a)| := le_abs_self _
      _ ≤ M.lyapunovLipschitzConst τ * ((prefixSet N k \ prefixSet N a).card : ℝ) := hlip
      _ = M.lyapunovLipschitzConst τ * ((k : ℝ) - a) := by rw [hcard]
      _ ≤ M.lyapunovLipschitzConst τ * ((b : ℝ) - a) :=
            mul_le_mul_of_nonneg_left hk_le_b (M.lyapunovLipschitzConst_nonneg hAss.tau_pos)

/-- **Lemma `lem:hID drift` (Part 1, Lipschitz in $m \in [0, 1]_N$)**:
$$|h_{\mathrm{ID}}(\bm{x}, n_1 / N) - h_{\mathrm{ID}}(\bm{x}, n_2 / N)| \le
N L_h \left|\frac{n_1}{N} - \frac{n_2}{N}\right|.$$ -/
theorem WCMDP.idSubsetLyapunov_sub_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    {x : Fin N → S → ℝ} (hx : IsSystemStateDist x)
    {n₁ n₂ : ℕ} (hn₁ : n₁ ≤ N) (hn₂ : n₂ ≤ N) :
    |M.idSubsetLyapunov y hy τ x ((n₁ : ℝ) / N) -
        M.idSubsetLyapunov y hy τ x ((n₂ : ℝ) / N)| ≤
      (N : ℝ) * M.lyapunovLipschitzConst τ * |(n₁ : ℝ) / N - (n₂ : ℝ) / N| := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [M.idSubsetLyapunov_div_natCast y hy τ x n₁, M.idSubsetLyapunov_div_natCast y hy τ x n₂]
  have hdiv : (N : ℝ) * M.lyapunovLipschitzConst τ * |(n₁ : ℝ) / N - (n₂ : ℝ) / N| =
      M.lyapunovLipschitzConst τ * |(n₁ : ℝ) - n₂| := by
    rw [← sub_div, abs_div, abs_of_pos hNpos]
    field_simp [hNpos.ne']
  rw [hdiv]
  exact M.idSubsetLyapunovCount_sub_le hAss hx hn₁ hn₂

private lemma partialSups_driftInnovation_nonneg (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (g : Fin (K + 1)) (ℓ n : ℕ) (s' : Fin N → S) :
    0 ≤ partialSups (fun m (ω : Fin N → S) ↦
      |∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (ω i) else 0|) n s' := by
  rw [Pi.partialSups_apply]
  exact (abs_nonneg _).trans
    (le_partialSups
      (fun m ↦ |∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (s' i) else 0|) n)

private lemma summable_partialSups_driftInnovation (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s : Fin N → S) (g : Fin (K + 1)) (n : ℕ) (s' : Fin N → S) :
    Summable (fun ℓ : ℕ ↦
      (partialSups (fun m (ω : Fin N → S) ↦
        |∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (ω i) else 0|) n s') /
        (gammaMix τ) ^ ℓ) := by
  obtain ⟨hs_max, _⟩ := M.tsum_max_matLInfNorm_pow_div_gamma_le hAss
  refine Summable.of_nonneg_of_le
    (fun ℓ ↦ div_nonneg (partialSups_driftInnovation_nonneg M y hy s g ℓ n s')
      (pow_pos (gammaMix_pos τ) ℓ).le)
    (fun ℓ ↦ ?_) (hs_max.mul_left
      (2 * (N : ℝ) * ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
        fun j ↦ vecLInfNorm (featureVec M y hy g j))))
  rw [mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos (gammaMix_pos τ) ℓ)]
  simp only [Pi.partialSups_apply, partialSups_apply]
  refine Finset.sup'_le ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ _ fun m _ ↦ ?_
  calc
    |∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (s' i) else 0|
        ≤ ∑ i : Fin N, |if i.1 < m then driftInnovation M y hy s g ℓ i (s' i) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, 2 *
          ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
            fun j ↦ matLInfNorm
              ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ)) *
          ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
            fun j ↦ vecLInfNorm (featureVec M y hy g j)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs
          · exact abs_driftInnovation_le M y hy s g ℓ i (s' i)
          · rw [abs_zero]
            exact mul_nonneg (mul_nonneg (by norm_num)
              ((matLInfNorm_nonneg _).trans (Finset.le_sup'
                (fun j ↦ matLInfNorm
                  ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ))
                (Finset.mem_univ 0))))
              ((vecLInfNorm_nonneg _).trans (Finset.le_sup'
                (fun j ↦ vecLInfNorm (featureVec M y hy g j)) (Finset.mem_univ 0)))
    _ = 2 * (N : ℝ) *
          ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
            fun j ↦ vecLInfNorm (featureVec M y hy g j)) *
          ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
            fun j ↦ matLInfNorm
              ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Lemma `lem:hID drift` (Part 2, one-step drift condition of $h_{\mathrm{ID}}$)**:
For any $n \le N$, if all arms $i \in [n]$ follow their optimal single-armed policies
$\bar{\pi}_i^*(\cdot \mid s_i)$, then
$$\mathbb{E}\big[(h_{\mathrm{ID}}(\bm{X}_{t+1}, n/N) - \gamma h_{\mathrm{ID}}(\bm{X}_t, n/N))^+
\mid \bm{S}_t = \bm{s}\big] \le 2 C_h \sqrt{N}.$$ -/
theorem WCMDP.idSubsetLyapunovCount_drift (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s : Fin N → S) {n : ℕ} (hn : n ≤ N)
    (nextPMF : Fin N → PMF S)
    (hD : ∀ i ∈ prefixSet N n, ∀ s' : S,
      (nextPMF i s').toReal = M.armTransitionMatrix y hy i (s i) s') :
    (∑ s' : Fin N → S, (prodPMF nextPMF s').toReal *
      max (M.idSubsetLyapunovCount y hy τ (stateIndicator s') n -
        gammaMix τ * M.idSubsetLyapunovCount y hy τ (stateIndicator s) n) 0) ≤
      2 * M.lyapunovDriftConst τ * Real.sqrt N := by
  let xP : Fin N → S → ℝ := fun i ↦ stateIndicator s i ᵥ* M.armTransitionMatrix y hy i
  have hpoint : ∀ s' : Fin N → S,
      max (M.idSubsetLyapunovCount y hy τ (stateIndicator s') n -
        gammaMix τ * M.idSubsetLyapunovCount y hy τ (stateIndicator s) n) 0 ≤
        ∑ g : Fin (K + 1), ∑' ℓ : ℕ,
          (partialSups (fun m (ω : Fin N → S) ↦
            |∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (ω i) else 0|) n s') /
            (gammaMix τ) ^ ℓ := by
    intro s'
    refine max_le ?_ (Finset.sum_nonneg fun g _ ↦ tsum_nonneg fun ℓ ↦
      div_nonneg (partialSups_driftInnovation_nonneg M y hy s g ℓ n s')
        (pow_pos (gammaMix_pos τ) ℓ).le)
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ _ fun n' hn' ↦ ?_
    have hn'n : n' ≤ n := Finset.mem_Iic.mp hn'
    have hcontr := M.subsetLyapunov_oneStepMean_le hAss (isSystemStateDist_stateIndicator s)
      (prefixSet N n')
    have hsub_id : M.subsetLyapunov y hy τ (stateIndicator s) (prefixSet N n') ≤
        M.idSubsetLyapunovCount y hy τ (stateIndicator s) n :=
      M.subsetLyapunov_le_idSubsetLyapunovCount y hy τ (stateIndicator s) hn'n
    have h1 : M.subsetLyapunov y hy τ (stateIndicator s') (prefixSet N n') ≤
        gammaMix τ * M.idSubsetLyapunovCount y hy τ (stateIndicator s) n +
          |M.subsetLyapunov y hy τ (stateIndicator s') (prefixSet N n') -
            M.subsetLyapunov y hy τ xP (prefixSet N n')| := by
      have hmul := mul_le_mul_of_nonneg_left hsub_id (gammaMix_pos τ).le
      linarith [le_abs_self (M.subsetLyapunov y hy τ (stateIndicator s') (prefixSet N n') -
        M.subsetLyapunov y hy τ xP (prefixSet N n'))]
    have h2 : |M.subsetLyapunov y hy τ (stateIndicator s') (prefixSet N n') -
        M.subsetLyapunov y hy τ xP (prefixSet N n')| ≤
        ∑ g : Fin (K + 1), ∑' ℓ : ℕ,
          (partialSups (fun m (ω : Fin N → S) ↦
            |∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (ω i) else 0|) n s') /
            (gammaMix τ) ^ ℓ := by
      refine (abs_subsetLyapunov_sub_oneStep_le M hAss s (prefixSet N n') s').trans
        (Finset.sum_le_sum fun g _ ↦ ?_)
      refine (summable_oneStep_diff M hAss s (prefixSet N n') s' g).tsum_le_tsum
        (fun ℓ ↦ div_le_div_of_nonneg_right ?_ (pow_pos (gammaMix_pos τ) ℓ).le)
        (summable_partialSups_driftInnovation M hAss s g n s')
      have hsum_id : (∑ i ∈ prefixSet N n', vecDot
          ((stateIndicator s' i - xP i) ᵥ*
            (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
          (featureVec M y hy g i)) =
          ∑ i : Fin N, if i.1 < n' then driftInnovation M y hy s g ℓ i (s' i) else 0 := by
        rw [← Finset.sum_filter]
        have hfil : Finset.univ.filter (fun i : Fin N ↦ i.1 < n') = prefixSet N n' := rfl
        rw [hfil]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hxP_i : xP i = fun v ↦ M.armTransitionMatrix y hy i (s i) v :=
          funext (stateIndicator_vecMul_armTransitionMatrix_apply M y hy s i)
        have hs'_i : stateIndicator s' i = fun v ↦ if s' i = v then (1 : ℝ) else 0 :=
          funext (stateIndicator_apply s' i)
        rw [driftInnovation_def, ← hxP_i, hs'_i]
      rw [hsum_id, Pi.partialSups_apply]
      exact le_partialSups_of_le
        (fun m ↦ |∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (s' i) else 0|)
        hn'n
    linarith
  obtain ⟨hsumm_max, htsum_max⟩ := M.tsum_max_matLInfNorm_pow_div_gamma_le hAss
  have hdoob_exp : ∀ (g : Fin (K + 1)) (ℓ : ℕ),
      (∑ s' : Fin N → S, (prodPMF nextPMF s').toReal *
        partialSups (fun m (ω : Fin N → S) ↦
          |∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (ω i) else 0|) n s') ≤
        4 * Real.sqrt N *
          ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
            fun i ↦ matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) *
          ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
            fun i ↦ vecLInfNorm (featureVec M y hy g i)) := by
    intro g ℓ
    let Y : Fin N → S → ℝ := fun i u ↦
      if i.1 < n then driftInnovation M y hy s g ℓ i u else 0
    have hmean : ∀ i : Fin N, ∑ u : S, (nextPMF i u).toReal * Y i u = 0 := by
      intro i
      by_cases hiD : i.1 < n
      · simp only [Y, hiD, ↓reduceIte]
        exact driftInnovation_mean_zero M y hy s g ℓ i (nextPMF i) (hD i (mem_prefixSet.mpr hiD))
      · simp only [Y, hiD, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    let Mmat : ℝ := (Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
      fun i ↦ matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
    let Mg : ℝ := (Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
      fun i ↦ vecLInfNorm (featureVec M y hy g i)
    have hMmat_nn : 0 ≤ Mmat :=
      (matLInfNorm_nonneg _).trans (Finset.le_sup'
        (fun i ↦ matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ))
        (Finset.mem_univ 0))
    have hMg_nn : 0 ≤ Mg :=
      (vecLInfNorm_nonneg _).trans (Finset.le_sup'
        (fun i ↦ vecLInfNorm (featureVec M y hy g i)) (Finset.mem_univ 0))
    have hB : 0 ≤ 2 * Mmat * Mg := mul_nonneg (mul_nonneg (by norm_num) hMmat_nn) hMg_nn
    have hbound : ∀ i : Fin N, ∀ u : S, |Y i u| ≤ 2 * Mmat * Mg := by
      intro i u
      by_cases hiD : i.1 < n
      · simp only [Y, hiD, ↓reduceIte]
        exact abs_driftInnovation_le M y hy s g ℓ i u
      · simp only [Y, hiD, ↓reduceIte, abs_zero]
        exact hB
    have hproc_le : ∀ s' : Fin N → S,
        partialSups (fun m (ω : Fin N → S) ↦
          |∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (ω i) else 0|) n s' ≤
        partialSups (fun m (ω : Fin N → S) ↦
          |∑ i : Fin N, if i.1 < m then Y i (ω i) else 0|) n s' := by
      intro s'
      simp only [Pi.partialSups_apply, partialSups_apply]
      refine Finset.sup'_le ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ _ fun m hm ↦ ?_
      have hmn : m ≤ n := Finset.mem_Iic.mp hm
      have heq_m : (∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (s' i) else 0) =
          ∑ i : Fin N, if i.1 < m then Y i (s' i) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases him : i.1 < m
        · have hin : i.1 < n := lt_of_lt_of_le him hmn
          simp only [Y, him, hin, ↓reduceIte]
        · simp only [him, ↓reduceIte]
      rw [heq_m]
      exact Finset.le_sup'
        (fun k ↦ |∑ i : Fin N, if i.1 < k then Y i (s' i) else 0|) hm
    calc
      (∑ s' : Fin N → S, (prodPMF nextPMF s').toReal *
          partialSups (fun m (ω : Fin N → S) ↦
            |∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (ω i) else 0|) n s')
          ≤ ∑ s' : Fin N → S, (prodPMF nextPMF s').toReal *
              partialSups (fun m (ω : Fin N → S) ↦
                |∑ i : Fin N, if i.1 < m then Y i (ω i) else 0|) n s' :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (hproc_le s') ENNReal.toReal_nonneg
      _ ≤ 2 * (2 * Mmat * Mg) * Real.sqrt N :=
            prodPMF_expected_max_prefix_abs_sum_le n hn nextPMF Y hmean hB hbound
      _ = 4 * Real.sqrt N * Mmat * Mg := by ring
  calc
    (∑ s' : Fin N → S, (prodPMF nextPMF s').toReal *
        max (M.idSubsetLyapunovCount y hy τ (stateIndicator s') n -
          gammaMix τ * M.idSubsetLyapunovCount y hy τ (stateIndicator s) n) 0)
        ≤ ∑ s' : Fin N → S, (prodPMF nextPMF s').toReal *
            ∑ g : Fin (K + 1), ∑' ℓ : ℕ,
              (partialSups (fun m (ω : Fin N → S) ↦
                |∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (ω i) else 0|)
                n s') / (gammaMix τ) ^ ℓ :=
          Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (hpoint s') ENNReal.toReal_nonneg
    _ = ∑ g : Fin (K + 1), ∑' ℓ : ℕ,
          (∑ s' : Fin N → S, (prodPMF nextPMF s').toReal *
            partialSups (fun m (ω : Fin N → S) ↦
              |∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (ω i) else 0|)
              n s') / (gammaMix τ) ^ ℓ := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hsumm_s : ∀ s' : Fin N → S, Summable (fun ℓ : ℕ ↦
              (prodPMF nextPMF s').toReal *
                ((partialSups (fun m (ω : Fin N → S) ↦
                  |∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (ω i) else 0|)
                  n s') / (gammaMix τ) ^ ℓ)) :=
            fun s' ↦ (summable_partialSups_driftInnovation M hAss s g n s').mul_left _
          simp_rw [← tsum_mul_left]
          rw [← Summable.tsum_finsetSum fun s' _ ↦ hsumm_s s']
          refine tsum_congr fun ℓ ↦ ?_
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun s' _ ↦ by ring
    _ ≤ ∑ g : Fin (K + 1), ∑' ℓ : ℕ,
          (4 * Real.sqrt N *
            ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
              fun j ↦ vecLInfNorm (featureVec M y hy g j))) *
            (((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
              fun i ↦ matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) /
              (gammaMix τ) ^ ℓ) := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          have hterm_le : ∀ ℓ : ℕ,
              (∑ s' : Fin N → S, (prodPMF nextPMF s').toReal *
                partialSups (fun m (ω : Fin N → S) ↦
                  |∑ i : Fin N, if i.1 < m then driftInnovation M y hy s g ℓ i (ω i) else 0|)
                  n s') / (gammaMix τ) ^ ℓ ≤
                (4 * Real.sqrt N *
                  ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
                    fun j ↦ vecLInfNorm (featureVec M y hy g j))) *
                  (((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
                    fun i ↦ matLInfNorm
                      ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) /
                    (gammaMix τ) ^ ℓ) := fun ℓ ↦ by
            rw [mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos (gammaMix_pos τ) ℓ)]
            exact (hdoob_exp g ℓ).trans_eq (mul_right_comm _ _ _)
          have hsumm_R := hsumm_max.mul_left
            (4 * Real.sqrt N * ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
              fun j ↦ vecLInfNorm (featureVec M y hy g j)))
          have hsumm_L := Summable.of_nonneg_of_le
            (fun ℓ ↦ div_nonneg (Finset.sum_nonneg fun s' _ ↦
              mul_nonneg ENNReal.toReal_nonneg
                (partialSups_driftInnovation_nonneg M y hy s g ℓ n s'))
              (pow_pos (gammaMix_pos τ) ℓ).le)
            hterm_le hsumm_R
          exact hsumm_L.tsum_le_tsum hterm_le hsumm_R
    _ ≤ 2 * M.lyapunovDriftConst τ * Real.sqrt N := by
          simp_rw [tsum_mul_left, ← Finset.sum_mul]
          have h1 := sum_sup_vecLInfNorm_featureVec_le M y hy
          have h2 : ∑ g : Fin (K + 1), 4 * Real.sqrt N *
              ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
                fun j ↦ vecLInfNorm (featureVec M y hy g j)) ≤
              4 * Real.sqrt N * ((K : ℝ) * M.cMax + M.rMax) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          have hnn_rhs : 0 ≤ 4 * Real.sqrt N * ((K : ℝ) * M.cMax + M.rMax) :=
            mul_nonneg (by positivity)
              (add_nonneg (mul_nonneg (Nat.cast_nonneg K) M.cMax_nonneg) M.rMax_nonneg)
          calc
            (∑ g : Fin (K + 1), 4 * Real.sqrt N *
                ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
                  fun j ↦ vecLInfNorm (featureVec M y hy g j))) *
                (∑' ℓ : ℕ, ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
                  fun i ↦ matLInfNorm
                    ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) /
                  (gammaMix τ) ^ ℓ)
                ≤ (4 * Real.sqrt N * ((K : ℝ) * M.cMax + M.rMax)) * cTau τ :=
                  mul_le_mul h2 htsum_max (tsum_nonneg fun ℓ ↦ div_nonneg
                    ((matLInfNorm_nonneg _).trans (Finset.le_sup'
                      (fun i ↦ matLInfNorm
                        ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ))
                      (Finset.mem_univ 0)))
                    (pow_pos (gammaMix_pos τ) ℓ).le) hnn_rhs
            _ = 2 * M.lyapunovDriftConst τ * Real.sqrt N := by
              rw [WCMDP.lyapunovDriftConst_def]; ring

/-- Horizon-$\ell=0$ cost projection bound:
$$\Big|\sum_{i \in [n]} \langle x_i, c_{k,i}^* \rangle - C_k^*([n])\Big| \le
h_{\mathrm{ID}}(\bm{x}, n / N).$$ -/
lemma WCMDP.abs_sum_armCost_sub_subsetExpectedCost_le (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} {hy : M.IsLPFeasible y} {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy τ)
    {x : Fin N → S → ℝ} (hx : IsSystemStateDist x) (k : Fin K) (n : ℕ) :
    |(∑ i ∈ prefixSet N n, vecDot (x i) (M.armCost y hy k i)) -
        M.subsetExpectedCost y k (prefixSet N n)| ≤
      M.idSubsetLyapunovCount y hy τ x n := by
  have h0 := subsetLyapunovTerm_le_subsetLyapunov M hAss hx (prefixSet N n) (Fin.castSucc k) 0
  have h1 := M.subsetLyapunov_le_idSubsetLyapunovCount y hy τ x (le_rfl : n ≤ n)
  refine (le_of_eq ?_).trans (h0.trans h1)
  simp only [subsetLyapunovTerm_def, pow_zero, Matrix.vecMul_one, div_one, featureVec_castSucc,
    subsetExpectedCost_def]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← M.sum_armStationaryDist_mul_armCost y hy k i]
  simp only [vecDot_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Horizon-$\ell=0$ reward projection bound:
$$\Big|\sum_{i \in \mathrm{Fin}\, N} \langle \mu_i^* - x_i, r_i^* \rangle\Big| \le
h_{\mathrm{ID}}(\bm{x}, 1).$$ -/
lemma WCMDP.abs_sum_armStationaryDist_sub_mul_armReward_le (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} {hy : M.IsLPFeasible y} {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy τ)
    {x : Fin N → S → ℝ} (hx : IsSystemStateDist x) :
    |∑ i : Fin N, vecDot (WCMDP.armStationaryDist y i - x i) (M.armReward y hy i)| ≤
      M.idSubsetLyapunovCount y hy τ x N := by
  have h0 := subsetLyapunovTerm_le_subsetLyapunov M hAss hx (prefixSet N N) (Fin.last K) 0
  have h1 := M.subsetLyapunov_le_idSubsetLyapunovCount y hy τ x (le_rfl : N ≤ N)
  refine (le_of_eq ?_).trans (h0.trans h1)
  simp only [subsetLyapunovTerm_def, pow_zero, Matrix.vecMul_one, div_one, featureVec_last,
    prefixSet_self]
  have hneg : (∑ i : Fin N, vecDot (WCMDP.armStationaryDist y i - x i) (M.armReward y hy i)) =
      -(∑ i : Fin N, vecDot (x i - WCMDP.armStationaryDist y i) (M.armReward y hy i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [vecDot_def, Pi.sub_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hneg, abs_neg]

/-- Coupling perturbation bound on $h_{\mathrm{ID}}$ when two state profiles `s₁` and `s₂`
agree on the prefix $\{i : i < m\}$:
$$h_{\mathrm{ID}}(\bm{s}_1, n / N) - h_{\mathrm{ID}}(\bm{s}_2, n / N) \le
L_h \cdot ((n - m : \mathbb{N}) : \mathbb{R}).$$ -/
lemma WCMDP.idSubsetLyapunovCount_stateIndicator_sub_le (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} {hy : M.IsLPFeasible y} {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s₁ s₂ : Fin N → S) {n m : ℕ} (hn : n ≤ N)
    (hagree : ∀ i : Fin N, i.1 < m → s₁ i = s₂ i) :
    M.idSubsetLyapunovCount y hy τ (stateIndicator s₁) n -
        M.idSubsetLyapunovCount y hy τ (stateIndicator s₂) n ≤
      M.lyapunovLipschitzConst τ * ((n - m : ℕ) : ℝ) := by
  rw [sub_le_iff_le_add, WCMDP.idSubsetLyapunovCount_def]
  refine Finset.sup'_le ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ _ fun n' hn' ↦ ?_
  have hn'n : n' ≤ n := Finset.mem_Iic.mp hn'
  rw [WCMDP.subsetLyapunov_def]
  refine Finset.sup'_le ⟨0, Finset.mem_univ 0⟩ _ fun g _ ↦ ciSup_le fun ℓ ↦ ?_
  let u : Fin N → S → ℝ := fun i ↦ stateIndicator s₁ i - stateIndicator s₂ i
  have hu_sum : ∀ i, ∑ v, u i v = 0 := fun i ↦ by
    simp only [u, Pi.sub_apply, Finset.sum_sub_distrib,
      ((isSystemStateDist_iff _).mp (isSystemStateDist_stateIndicator s₁)).2 i,
      ((isSystemStateDist_iff _).mp (isSystemStateDist_stateIndicator s₂)).2 i,
      sub_self]
  have hu_l1 : ∀ i, vecL1Norm (u i) ≤ 2 := fun i ↦
    vecL1Norm_sub_le_two
      (((isSystemStateDist_iff _).mp (isSystemStateDist_stateIndicator s₁)).1 i)
      (((isSystemStateDist_iff _).mp (isSystemStateDist_stateIndicator s₁)).2 i)
      (((isSystemStateDist_iff _).mp (isSystemStateDist_stateIndicator s₂)).1 i)
      (((isSystemStateDist_iff _).mp (isSystemStateDist_stateIndicator s₂)).2 i)
  let Ddiff : Finset (Fin N) := (prefixSet N n').filter fun i ↦ s₁ i ≠ s₂ i
  obtain ⟨hsumm, htsum⟩ := M.summable_subsetLyapunovSeries_of_zero_sum hAss hu_sum hu_l1 Ddiff g
  have hsplit : subsetLyapunovTerm M y hy τ (stateIndicator s₁) (prefixSet N n') g ℓ ≤
      subsetLyapunovTerm M y hy τ (stateIndicator s₂) (prefixSet N n') g ℓ +
        |∑ i ∈ Ddiff, vecDot (u i ᵥ* (M.armTransitionMatrix y hy i) ^ ℓ)
          (featureVec M y hy g i)| / (gammaMix τ) ^ ℓ := by
    simp only [subsetLyapunovTerm_def, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (pow_pos (gammaMix_pos τ) ℓ).le
    have hdiff_eq :
        (∑ i ∈ prefixSet N n', vecDot
          ((stateIndicator s₁ i - WCMDP.armStationaryDist y i) ᵥ*
            (M.armTransitionMatrix y hy i) ^ ℓ) (featureVec M y hy g i)) =
        (∑ i ∈ prefixSet N n', vecDot
          ((stateIndicator s₂ i - WCMDP.armStationaryDist y i) ᵥ*
            (M.armTransitionMatrix y hy i) ^ ℓ) (featureVec M y hy g i)) +
        ∑ i ∈ Ddiff, vecDot (u i ᵥ* (M.armTransitionMatrix y hy i) ^ ℓ)
          (featureVec M y hy g i) := by
      have hfil : (∑ i ∈ Ddiff, vecDot (u i ᵥ* (M.armTransitionMatrix y hy i) ^ ℓ)
          (featureVec M y hy g i)) =
          ∑ i ∈ prefixSet N n', vecDot (u i ᵥ* (M.armTransitionMatrix y hy i) ^ ℓ)
            (featureVec M y hy g i) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ ?_
        have heq : s₁ i = s₂ i := by_contra fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hi, hne⟩)
        have hu0 : u i = 0 := by ext v; simp [u, stateIndicator_apply, heq]
        simp [hu0, vecDot_def]
      rw [hfil, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hu_add : stateIndicator s₁ i - WCMDP.armStationaryDist y i =
          (stateIndicator s₂ i - WCMDP.armStationaryDist y i) + u i := by
        ext v; simp only [u, Pi.sub_apply, Pi.add_apply]; ring
      rw [hu_add, Matrix.add_vecMul]
      simp only [vecDot_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hdiff_eq]
    exact abs_add_le _ _
  have hle_s₂ : subsetLyapunovTerm M y hy τ (stateIndicator s₂) (prefixSet N n') g ℓ ≤
      M.idSubsetLyapunovCount y hy τ (stateIndicator s₂) n :=
    (subsetLyapunovTerm_le_subsetLyapunov M hAss (isSystemStateDist_stateIndicator s₂)
      (prefixSet N n') g ℓ).trans
      (M.subsetLyapunov_le_idSubsetLyapunovCount y hy τ (stateIndicator s₂) hn'n)
  have hcard_le : Ddiff.card ≤ n - m := by
    have hsub : Ddiff ⊆ intervalSet N m n := fun i hi ↦ by
      rcases Finset.mem_filter.mp hi with ⟨hi_pre, hne⟩
      refine mem_intervalSet.mpr ⟨?_, lt_of_lt_of_le (mem_prefixSet.mp hi_pre) hn'n⟩
      exact not_lt.mp fun hlt ↦ hne (hagree i hlt)
    have hint_card : (intervalSet N m n).card ≤ n - m := by
      rcases le_or_gt m n with hmn | hmn
      · rw [← prefixSet_sdiff_eq_intervalSet hmn,
          Finset.card_sdiff_of_subset (prefixSet_mono hmn),
          card_prefixSet hn, card_prefixSet (hmn.trans hn)]
      · have hempty : intervalSet N m n = ∅ := by
          ext i; simp only [mem_intervalSet, Finset.notMem_empty, iff_false]; omega
        rw [hempty]; simp
    exact (Finset.card_le_card hsub).trans hint_card
  have hle_diff : |∑ i ∈ Ddiff, vecDot (u i ᵥ* (M.armTransitionMatrix y hy i) ^ ℓ)
      (featureVec M y hy g i)| / (gammaMix τ) ^ ℓ ≤
      M.lyapunovLipschitzConst τ * ((n - m : ℕ) : ℝ) := by
    refine (Summable.le_tsum hsumm ℓ fun k _ ↦
      div_nonneg (abs_nonneg _) (pow_pos (gammaMix_pos τ) k).le).trans
      (htsum.trans ?_)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_le)
      (M.lyapunovLipschitzConst_nonneg hAss.tau_pos)
  linarith

end IDSubsetLyapunov

end Papers.arxiv_2502_06072
