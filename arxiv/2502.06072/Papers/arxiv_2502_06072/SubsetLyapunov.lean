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

public import Papers.arxiv_2502_06072.Mixing

/-!
# Subset Lyapunov Function and Drift Bound

This module defines the projection-based subset Lyapunov function $h(\bm{x}, D)$ over subsets of
arms $D \subseteq \mathrm{Fin}\, N$, establishing its Lipschitz continuity in subset size and
one-step $O(\sqrt{N})$ drift inequality (Lemma `lem:drift`).

## Main declarations

* `Papers.arxiv_2502_06072.IsSystemStateDist`, `Papers.arxiv_2502_06072.stateIndicator`,
  `Papers.arxiv_2502_06072.featureVec`: row-stochastic system state representation and feature
  family $\mathcal{G} = \{c_1^*, \dots, c_K^*, r^*\}$.
* `Papers.arxiv_2502_06072.WCMDP.subsetLyapunov`,
  `Papers.arxiv_2502_06072.WCMDP.lyapunovLipschitzConst`,
  `Papers.arxiv_2502_06072.WCMDP.lyapunovDriftConst`: subset Lyapunov function $h(\bm{x}, D)$ and
  constants $L_h, C_h$.
* `Papers.arxiv_2502_06072.WCMDP.subsetLyapunov_sub_le_lipschitz`,
  `Papers.arxiv_2502_06072.WCMDP.subsetLyapunov_drift`: Lemma `lem:drift`.

## Source correspondence

Corresponds to Appendix E and Appendix F.2 of `arXiv:2502.06072v6`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2502_06072

section SubsetLyapunov

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- System state probability-matrix representation $\bm{x} \in \mathbb{R}^{N \times S}$
has nonnegative rows summing to $1$. -/
def IsSystemStateDist (x : Fin N → S → ℝ) : Prop :=
  (∀ i : Fin N, ∀ s : S, 0 ≤ x i s) ∧ (∀ i : Fin N, ∑ s : S, x i s = 1)

omit [DecidableEq S] [NeZero N] in
lemma isSystemStateDist_iff (x : Fin N → S → ℝ) :
    IsSystemStateDist x ↔
      (∀ i : Fin N, ∀ s : S, 0 ≤ x i s) ∧ (∀ i : Fin N, ∑ s : S, x i s = 1) := by rfl

/-- Deterministic one-hot state distribution $X_i(s') = \mathbf{1}\{s_i = s'\}$ for state profile
`s : Fin N → S`. -/
def stateIndicator (s : Fin N → S) : Fin N → S → ℝ :=
  fun i s' ↦ if s i = s' then 1 else 0

omit [Fintype S] [NeZero N] in
lemma stateIndicator_apply (s : Fin N → S) (i : Fin N) (s' : S) :
    stateIndicator s i s' = if s i = s' then 1 else 0 := by rfl

omit [NeZero N] in
lemma isSystemStateDist_stateIndicator (s : Fin N → S) :
    IsSystemStateDist (stateIndicator s) := by
  refine ⟨fun i s' ↦ by dsimp [stateIndicator]; split_ifs <;> norm_num, fun i ↦ ?_⟩
  simp [stateIndicator]

omit [DecidableEq S] in
lemma vecL1Norm_sub_le_two {u v : S → ℝ} (hu0 : ∀ s, 0 ≤ u s) (hu1 : ∑ s, u s = 1)
    (hv0 : ∀ s, 0 ≤ v s) (hv1 : ∑ s, v s = 1) :
    vecL1Norm (u - v) ≤ 2 := by
  calc
    vecL1Norm (u - v) = ∑ s : S, |u s - v s| := rfl
    _ ≤ ∑ s : S, (u s + v s) :=
          Finset.sum_le_sum fun s _ ↦ (abs_sub _ _).trans_eq
            (by rw [abs_of_nonneg (hu0 s), abs_of_nonneg (hv0 s)])
    _ = (∑ s : S, u s) + ∑ s : S, v s := Finset.sum_add_distrib
    _ = 2 := by rw [hu1, hv1]; norm_num

/-- Feature family $\mathcal{G} = \{c_1^*, \dots, c_K^*, r^*\}$ indexed by `Fin (K + 1)`. -/
noncomputable def featureVec (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (g : Fin (K + 1)) (i : Fin N) : S → ℝ :=
  Fin.lastCases (M.armReward y hy i) (fun k ↦ M.armCost y hy k i) g

lemma featureVec_castSucc (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (k : Fin K) (i : Fin N) :
    featureVec M y hy (Fin.castSucc k) i = M.armCost y hy k i := by
  exact Fin.lastCases_castSucc _

lemma featureVec_last (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) :
    featureVec M y hy (Fin.last K) i = M.armReward y hy i := by
  exact Fin.lastCases_last

lemma vecLInfNorm_featureVec_le (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (g : Fin (K + 1)) (i : Fin N) :
    vecLInfNorm (featureVec M y hy g i) ≤ max M.cMax M.rMax := by
  refine vecLInfNorm_le (le_max_of_le_left M.cMax_nonneg) fun s ↦ ?_
  induction g using Fin.lastCases with
  | last =>
    rw [featureVec_last]
    exact (M.abs_armReward_le_rMax y hy i s).trans (le_max_right _ _)
  | cast k =>
    rw [featureVec_castSucc, abs_of_nonneg (M.armCost_nonneg y hy k i s)]
    exact (M.armCost_le_cMax y hy k i s).trans (le_max_left _ _)

lemma sum_vecLInfNorm_featureVec_le (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) :
    ∑ g : Fin (K + 1), vecLInfNorm (featureVec M y hy g i) ≤ (K : ℝ) * M.cMax + M.rMax := by
  rw [Fin.sum_univ_castSucc, featureVec_last]
  have h1 :
      ∑ k : Fin K, vecLInfNorm (featureVec M y hy (Fin.castSucc k) i) ≤ (K : ℝ) * M.cMax := by
    calc
      ∑ k : Fin K, vecLInfNorm (featureVec M y hy (Fin.castSucc k) i)
          ≤ ∑ _k : Fin K, M.cMax := by
            refine Finset.sum_le_sum fun k _ ↦
              vecLInfNorm_le M.cMax_nonneg fun s ↦ by
                rw [featureVec_castSucc, abs_of_nonneg (M.armCost_nonneg y hy k i s)]
                exact M.armCost_le_cMax y hy k i s
      _ = (K : ℝ) * M.cMax := by simp
  have h2 : vecLInfNorm (M.armReward y hy i) ≤ M.rMax :=
    vecLInfNorm_le M.rMax_nonneg fun s ↦ M.abs_armReward_le_rMax y hy i s
  linarith

lemma sum_sup_vecLInfNorm_featureVec_le (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) :
    ∑ g : Fin (K + 1),
      ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
        fun i ↦ vecLInfNorm (featureVec M y hy g i)) ≤
      (K : ℝ) * M.cMax + M.rMax := by
  rw [Fin.sum_univ_castSucc]
  have h1 : ∑ k : Fin K,
      ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
        fun i ↦ vecLInfNorm (featureVec M y hy (Fin.castSucc k) i)) ≤ (K : ℝ) * M.cMax := by
    calc
      ∑ k : Fin K,
          ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
            fun i ↦ vecLInfNorm (featureVec M y hy (Fin.castSucc k) i))
          ≤ ∑ _k : Fin K, M.cMax := by
            refine Finset.sum_le_sum fun k _ ↦
              Finset.sup'_le ⟨0, Finset.mem_univ 0⟩ _ fun i _ ↦
                vecLInfNorm_le M.cMax_nonneg fun s ↦ by
                  rw [featureVec_castSucc, abs_of_nonneg (M.armCost_nonneg y hy k i s)]
                  exact M.armCost_le_cMax y hy k i s
      _ = (K : ℝ) * M.cMax := by simp
  have h2 : ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
      fun i ↦ vecLInfNorm (featureVec M y hy (Fin.last K) i)) ≤ M.rMax :=
    Finset.sup'_le ⟨0, Finset.mem_univ 0⟩ _ fun i _ ↦
      vecLInfNorm_le M.rMax_nonneg fun s ↦ by
        rw [featureVec_last]; exact M.abs_armReward_le_rMax y hy i s
  linarith

/-- Single feature/horizon term in the subset Lyapunov function $h(\bm{x}, D)$:
$$\Big|\sum_{i \in D} \langle (x_i - \mu_i^*) P_i^\ell / \gamma^\ell, g_i \rangle\Big|.$$ -/
noncomputable def subsetLyapunovTerm (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) (D : Finset (Fin N))
    (g : Fin (K + 1)) (ℓ : ℕ) : ℝ :=
  |∑ i ∈ D, vecDot
    ((x i - WCMDP.armStationaryDist y i) ᵥ* (M.armTransitionMatrix y hy i) ^ ℓ)
    (featureVec M y hy g i)| / (gammaMix τ) ^ ℓ

lemma subsetLyapunovTerm_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) (D : Finset (Fin N))
    (g : Fin (K + 1)) (ℓ : ℕ) :
    subsetLyapunovTerm M y hy τ x D g ℓ =
      |∑ i ∈ D, vecDot
        ((x i - WCMDP.armStationaryDist y i) ᵥ* (M.armTransitionMatrix y hy i) ^ ℓ)
        (featureVec M y hy g i)| / (gammaMix τ) ^ ℓ := by rfl

lemma subsetLyapunovTerm_nonneg (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) (D : Finset (Fin N))
    (g : Fin (K + 1)) (ℓ : ℕ) :
    0 ≤ subsetLyapunovTerm M y hy τ x D g ℓ :=
  div_nonneg (abs_nonneg _) (pow_pos (gammaMix_pos τ) ℓ).le

lemma subsetLyapunovTerm_eq_sub_statMatrix (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) {x : Fin N → S → ℝ}
    (hx_sum : ∀ i : Fin N, ∑ s : S, x i s = 1) (D : Finset (Fin N))
    (g : Fin (K + 1)) (ℓ : ℕ) :
    subsetLyapunovTerm M y hy τ x D g ℓ =
      |∑ i ∈ D, vecDot
        ((x i - WCMDP.armStationaryDist y i) ᵥ*
          (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
        (featureVec M y hy g i)| / (gammaMix τ) ^ ℓ := by
  simp only [subsetLyapunovTerm]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzero : ∑ s : S, (x i - WCMDP.armStationaryDist y i) s = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hx_sum i,
      WCMDP.sum_armStationaryDist_eq_one hy.sum_eq_one i, sub_self]
  have hstat_eq : WCMDP.armStatMatrix y i = Matrix.of fun _ s' ↦ WCMDP.armStationaryDist y i s' :=
    rfl
  congr 1
  rw [hstat_eq, vecMul_sub_statMatrix_pow (M.isStochasticMatrix_armTransitionMatrix y hy i)
    (WCMDP.armStationaryDist y i) hzero ℓ]

/-- Subset Lyapunov function (`eq:h-def`):
$$h(\bm{x}, D) = \max_{g \in \mathcal{G}} \sup_{\ell \in \mathbb{N}}
\Big|\sum_{i \in D} \langle (x_i - \mu_i^*) P_i^\ell / \gamma^\ell, g_i \rangle\Big|.$$ -/
noncomputable def WCMDP.subsetLyapunov (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) (D : Finset (Fin N)) : ℝ :=
  (Finset.univ : Finset (Fin (K + 1))).sup' ⟨0, Finset.mem_univ 0⟩
    fun g ↦ iSup fun ℓ : ℕ ↦ subsetLyapunovTerm M y hy τ x D g ℓ

lemma WCMDP.subsetLyapunov_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) (D : Finset (Fin N)) :
    M.subsetLyapunov y hy τ x D =
      (Finset.univ : Finset (Fin (K + 1))).sup' ⟨0, Finset.mem_univ 0⟩
        fun g ↦ iSup fun ℓ : ℕ ↦ subsetLyapunovTerm M y hy τ x D g ℓ := by rfl

/-- Lipschitz constant $L_h = 2 \max\{c_{\max}, r_{\max}\} C_\tau$ in Lemma `lem:drift`. -/
noncomputable def WCMDP.lyapunovLipschitzConst (M : WCMDP S A N K) (τ : ℕ) : ℝ :=
  2 * max M.cMax M.rMax * cTau τ

lemma WCMDP.lyapunovLipschitzConst_def (M : WCMDP S A N K) (τ : ℕ) :
    M.lyapunovLipschitzConst τ = 2 * max M.cMax M.rMax * cTau τ := by rfl

lemma WCMDP.lyapunovLipschitzConst_nonneg (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) :
    0 ≤ M.lyapunovLipschitzConst τ :=
  mul_nonneg (mul_nonneg (by norm_num) (le_max_of_le_left M.cMax_nonneg)) (cTau_pos hτ).le

lemma WCMDP.lyapunovLipschitzConst_pos (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ)
    (hmax : 0 < max M.cMax M.rMax) :
    0 < M.lyapunovLipschitzConst τ :=
  mul_pos (mul_pos (by norm_num) hmax) (cTau_pos hτ)

/-- Drift constant $C_h = 2 (K c_{\max} + r_{\max}) C_\tau$ in Lemma `lem:drift`. -/
noncomputable def WCMDP.lyapunovDriftConst (M : WCMDP S A N K) (τ : ℕ) : ℝ :=
  2 * ((K : ℝ) * M.cMax + M.rMax) * cTau τ

lemma WCMDP.lyapunovDriftConst_def (M : WCMDP S A N K) (τ : ℕ) :
    M.lyapunovDriftConst τ = 2 * ((K : ℝ) * M.cMax + M.rMax) * cTau τ := by rfl

lemma WCMDP.lyapunovDriftConst_nonneg (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) :
    0 ≤ M.lyapunovDriftConst τ :=
  mul_nonneg (mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg K) M.cMax_nonneg) M.rMax_nonneg))
    (cTau_pos hτ).le

lemma WCMDP.lyapunovDriftConst_pos (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ)
    (hmax : 0 < max M.cMax M.rMax) :
    0 < M.lyapunovDriftConst τ := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (NeZero.pos K)
  have hc : M.cMax ≤ (K : ℝ) * M.cMax := le_mul_of_one_le_left M.cMax_nonneg hK1
  have hsum : max M.cMax M.rMax ≤ (K : ℝ) * M.cMax + M.rMax :=
    max_le (hc.trans (le_add_of_nonneg_right M.rMax_nonneg))
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg K) M.cMax_nonneg))
  exact mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le hmax hsum)) (cTau_pos hτ)

lemma WCMDP.lyapunovLipschitzConst_le_lyapunovDriftConst (M : WCMDP S A N K) {τ : ℕ}
    (hτ : 1 ≤ τ) :
    M.lyapunovLipschitzConst τ ≤ M.lyapunovDriftConst τ := by
  rw [WCMDP.lyapunovLipschitzConst_def, WCMDP.lyapunovDriftConst_def]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (cTau_pos hτ).le
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (NeZero.pos K)
  have hc : M.cMax ≤ (K : ℝ) * M.cMax := le_mul_of_one_le_left M.cMax_nonneg hK1
  exact max_le (hc.trans (le_add_of_nonneg_right M.rMax_nonneg))
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg K) M.cMax_nonneg))

lemma WCMDP.summable_subsetLyapunovSeries_of_zero_sum (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} {hy : M.IsLPFeasible y} {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy τ)
    {u : Fin N → S → ℝ} (hu_sum : ∀ i, ∑ s, u i s = 0) (hu_l1 : ∀ i, vecL1Norm (u i) ≤ 2)
    (D : Finset (Fin N)) (g : Fin (K + 1)) :
    Summable (fun ℓ : ℕ ↦
      |∑ i ∈ D, vecDot (u i ᵥ* (M.armTransitionMatrix y hy i) ^ ℓ) (featureVec M y hy g i)| /
        (gammaMix τ) ^ ℓ) ∧
      (∑' ℓ : ℕ,
        |∑ i ∈ D, vecDot (u i ᵥ* (M.armTransitionMatrix y hy i) ^ ℓ) (featureVec M y hy g i)| /
          (gammaMix τ) ^ ℓ) ≤
        M.lyapunovLipschitzConst τ * (D.card : ℝ) := by
  obtain ⟨hsumm_max, htsum_max⟩ := M.tsum_max_matLInfNorm_pow_div_gamma_le hAss
  have hmax_nonneg : 0 ≤ max M.cMax M.rMax := le_max_of_le_left M.cMax_nonneg
  have hterm : ∀ ℓ : ℕ,
      |∑ i ∈ D, vecDot (u i ᵥ* (M.armTransitionMatrix y hy i) ^ ℓ) (featureVec M y hy g i)| /
        (gammaMix τ) ^ ℓ ≤
        (2 * (D.card : ℝ) * max M.cMax M.rMax) *
          (((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
            fun i ↦ matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) /
            (gammaMix τ) ^ ℓ) := by
    intro ℓ
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos (gammaMix_pos τ) ℓ)]
    calc
      |∑ i ∈ D, vecDot (u i ᵥ* (M.armTransitionMatrix y hy i) ^ ℓ) (featureVec M y hy g i)|
          ≤ ∑ i ∈ D, |vecDot
              (u i ᵥ* (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
              (featureVec M y hy g i)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
            have hstat_eq : WCMDP.armStatMatrix y i =
                Matrix.of fun _ s' ↦ WCMDP.armStationaryDist y i s' := rfl
            congr 1
            rw [hstat_eq, vecMul_sub_statMatrix_pow
              (M.isStochasticMatrix_armTransitionMatrix y hy i)
              (WCMDP.armStationaryDist y i) (hu_sum i) ℓ]
      _ ≤ ∑ i ∈ D, 2 * max M.cMax M.rMax *
            ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
              fun j ↦ matLInfNorm
                ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hd1 := abs_vecDot_le
              (u i ᵥ* (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
              (featureVec M y hy g i)
            have hd2 := vecL1Norm_vecMul_le (u i)
              ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
            have hd3 :
                matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ) ≤
                  (Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
                    fun j ↦ matLInfNorm
                      ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ) :=
              Finset.le_sup'
                (fun j ↦ matLInfNorm
                  ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ))
                (Finset.mem_univ i)
            have hd4 : vecL1Norm (u i) *
                matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ) ≤
                2 * ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
                  fun j ↦ matLInfNorm
                    ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ)) :=
              mul_le_mul (hu_l1 i) hd3 (matLInfNorm_nonneg _) (by norm_num)
            have hsup_nn :
                0 ≤ (Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
                  fun j ↦ matLInfNorm
                    ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ) :=
              (matLInfNorm_nonneg _).trans (Finset.le_sup'
                (fun j ↦ matLInfNorm
                  ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ))
                (Finset.mem_univ 0))
            have hd5 := mul_le_mul hd4 (vecLInfNorm_featureVec_le M y hy g i)
              (vecLInfNorm_nonneg _) (mul_nonneg (by norm_num) hsup_nn)
            refine hd1.trans ((mul_le_mul_of_nonneg_right hd2 (vecLInfNorm_nonneg _)).trans ?_)
            exact hd5.trans_eq (by ring)
      _ = (2 * (D.card : ℝ) * max M.cMax M.rMax) *
            ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
              fun j ↦ matLInfNorm
                ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
  let C₀ : ℝ := 2 * (D.card : ℝ) * max M.cMax M.rMax
  have hsumm := Summable.of_nonneg_of_le
    (fun ℓ ↦ div_nonneg (abs_nonneg _) (pow_pos (gammaMix_pos τ) ℓ).le)
    hterm (hsumm_max.mul_left C₀)
  refine ⟨hsumm, ?_⟩
  calc
    (∑' ℓ : ℕ,
        |∑ i ∈ D, vecDot (u i ᵥ* (M.armTransitionMatrix y hy i) ^ ℓ) (featureVec M y hy g i)| /
          (gammaMix τ) ^ ℓ)
        ≤ C₀ * ∑' ℓ : ℕ,
            ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
              fun i ↦ matLInfNorm
                ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) /
              (gammaMix τ) ^ ℓ :=
          (hsumm.tsum_le_tsum hterm (hsumm_max.mul_left C₀)).trans_eq tsum_mul_left
    _ ≤ C₀ * cTau τ :=
          mul_le_mul_of_nonneg_left htsum_max (by dsimp [C₀]; positivity)
    _ = M.lyapunovLipschitzConst τ * (D.card : ℝ) := by
          dsimp [C₀]; rw [WCMDP.lyapunovLipschitzConst]; ring

private lemma sum_sub_armStationaryDist_eq_zero {M : WCMDP S A N K} {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) {x : Fin N → S → ℝ} (hx : IsSystemStateDist x) (i : Fin N) :
    ∑ s, (x i - WCMDP.armStationaryDist y i) s = 0 := by
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, hx.2 i,
    WCMDP.sum_armStationaryDist_eq_one hy.sum_eq_one i]
  ring

private lemma vecL1Norm_sub_armStationaryDist_le_two {M : WCMDP S A N K} {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) {x : Fin N → S → ℝ} (hx : IsSystemStateDist x) (i : Fin N) :
    vecL1Norm (x i - WCMDP.armStationaryDist y i) ≤ 2 :=
  vecL1Norm_sub_le_two (hx.1 i) (hx.2 i) (WCMDP.armStationaryDist_nonneg hy.nonneg i)
    (WCMDP.sum_armStationaryDist_eq_one hy.sum_eq_one i)

lemma WCMDP.bddAbove_subsetLyapunovTerm (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    {x : Fin N → S → ℝ} (hx : IsSystemStateDist x) (D : Finset (Fin N)) (g : Fin (K + 1)) :
    BddAbove (Set.range (subsetLyapunovTerm M y hy τ x D g)) := by
  obtain ⟨hsumm, htsum⟩ := M.summable_subsetLyapunovSeries_of_zero_sum hAss
    (sum_sub_armStationaryDist_eq_zero hy hx)
    (vecL1Norm_sub_armStationaryDist_le_two hy hx) D g
  refine ⟨M.lyapunovLipschitzConst τ * (D.card : ℝ), ?_⟩
  rintro _ ⟨ℓ, rfl⟩
  exact (Summable.le_tsum hsumm ℓ fun k _ ↦ subsetLyapunovTerm_nonneg M y hy τ x D g k).trans
    htsum

lemma WCMDP.subsetLyapunov_nonneg (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) (D : Finset (Fin N)) :
    0 ≤ M.subsetLyapunov y hy τ x D := by
  have hiSup : 0 ≤ iSup (subsetLyapunovTerm M y hy τ x D 0) :=
    Real.iSup_nonneg fun ℓ ↦ subsetLyapunovTerm_nonneg M y hy τ x D 0 ℓ
  exact hiSup.trans
    (Finset.le_sup' (fun g ↦ iSup (subsetLyapunovTerm M y hy τ x D g)) (Finset.mem_univ 0))

@[simp]
lemma WCMDP.subsetLyapunov_empty (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) :
    M.subsetLyapunov y hy τ x ∅ = 0 := by
  refine le_antisymm ?_ (M.subsetLyapunov_nonneg y hy τ x ∅)
  refine Finset.sup'_le ⟨0, Finset.mem_univ 0⟩ _ fun g _ ↦ ?_
  have hzero : ∀ ℓ, subsetLyapunovTerm M y hy τ x ∅ g ℓ = 0 := fun ℓ ↦ by
    simp [subsetLyapunovTerm]
  simp [hzero]

lemma subsetLyapunovTerm_le_subsetLyapunov (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    {x : Fin N → S → ℝ} (hx : IsSystemStateDist x) (D : Finset (Fin N))
    (g : Fin (K + 1)) (ℓ : ℕ) :
    subsetLyapunovTerm M y hy τ x D g ℓ ≤ M.subsetLyapunov y hy τ x D :=
  (le_ciSup (M.bddAbove_subsetLyapunovTerm hAss hx D g) ℓ).trans
    (Finset.le_sup' (fun g' ↦ iSup (subsetLyapunovTerm M y hy τ x D g')) (Finset.mem_univ g))

lemma WCMDP.subsetLyapunov_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    {x : Fin N → S → ℝ} (hx : IsSystemStateDist x) (D : Finset (Fin N)) :
    M.subsetLyapunov y hy τ x D ≤ M.lyapunovLipschitzConst τ * (D.card : ℝ) := by
  refine Finset.sup'_le ⟨0, Finset.mem_univ 0⟩ _ fun g _ ↦ ciSup_le fun ℓ ↦ ?_
  obtain ⟨hsumm, htsum⟩ := M.summable_subsetLyapunovSeries_of_zero_sum hAss
    (sum_sub_armStationaryDist_eq_zero hy hx)
    (vecL1Norm_sub_armStationaryDist_le_two hy hx) D g
  exact (Summable.le_tsum hsumm ℓ fun k _ ↦
    div_nonneg (abs_nonneg _) (pow_pos (gammaMix_pos τ) k).le).trans htsum

/-- **Lemma `lem:drift` (Part 1, Lipschitz continuity in subset `D`)**:
For any system state distribution $\bm{x}$ and $D' \subseteq D \subseteq \mathrm{Fin}\, N$,
$$|h(\bm{x}, D) - h(\bm{x}, D')| \le L_h |D \setminus D'|.$$ -/
theorem WCMDP.subsetLyapunov_sub_le_lipschitz (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    {x : Fin N → S → ℝ} (hx : IsSystemStateDist x)
    {D D' : Finset (Fin N)} (hDD' : D' ⊆ D) :
    |M.subsetLyapunov y hy τ x D - M.subsetLyapunov y hy τ x D'| ≤
      M.lyapunovLipschitzConst τ * ((D \ D').card : ℝ) := by
  have hu_sum := sum_sub_armStationaryDist_eq_zero hy hx
  have hu_l1 := vecL1Norm_sub_armStationaryDist_le_two hy hx
  have h1 : M.subsetLyapunov y hy τ x D - M.subsetLyapunov y hy τ x D' ≤
      M.lyapunovLipschitzConst τ * ((D \ D').card : ℝ) := by
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le ⟨0, Finset.mem_univ 0⟩ _ fun g _ ↦ ciSup_le fun ℓ ↦ ?_
    obtain ⟨hsumm, htsum⟩ := M.summable_subsetLyapunovSeries_of_zero_sum hAss hu_sum hu_l1
      (D \ D') g
    have hsplit : subsetLyapunovTerm M y hy τ x D g ℓ ≤
        subsetLyapunovTerm M y hy τ x D' g ℓ + subsetLyapunovTerm M y hy τ x (D \ D') g ℓ := by
      simp only [subsetLyapunovTerm, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (pow_pos (gammaMix_pos τ) ℓ).le
      rw [← Finset.sum_sdiff hDD']
      exact (abs_add_le _ _).trans_eq (add_comm _ _)
    have htermD' : subsetLyapunovTerm M y hy τ x D' g ℓ ≤ M.subsetLyapunov y hy τ x D' :=
      subsetLyapunovTerm_le_subsetLyapunov M hAss hx D' g ℓ
    have htermDiff : subsetLyapunovTerm M y hy τ x (D \ D') g ℓ ≤
        M.lyapunovLipschitzConst τ * ((D \ D').card : ℝ) :=
      (Summable.le_tsum hsumm ℓ fun k _ ↦
        div_nonneg (abs_nonneg _) (pow_pos (gammaMix_pos τ) k).le).trans htsum
    linarith
  have h2 : M.subsetLyapunov y hy τ x D' - M.subsetLyapunov y hy τ x D ≤
      M.lyapunovLipschitzConst τ * ((D \ D').card : ℝ) := by
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le ⟨0, Finset.mem_univ 0⟩ _ fun g _ ↦ ciSup_le fun ℓ ↦ ?_
    obtain ⟨hsumm, htsum⟩ := M.summable_subsetLyapunovSeries_of_zero_sum hAss hu_sum hu_l1
      (D \ D') g
    have hsplit : subsetLyapunovTerm M y hy τ x D' g ℓ ≤
        subsetLyapunovTerm M y hy τ x D g ℓ + subsetLyapunovTerm M y hy τ x (D \ D') g ℓ := by
      simp only [subsetLyapunovTerm, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (pow_pos (gammaMix_pos τ) ℓ).le
      have hsub : (∑ i ∈ D', vecDot ((x i - WCMDP.armStationaryDist y i) ᵥ*
          (M.armTransitionMatrix y hy i) ^ ℓ) (featureVec M y hy g i)) =
          (∑ i ∈ D, vecDot ((x i - WCMDP.armStationaryDist y i) ᵥ*
          (M.armTransitionMatrix y hy i) ^ ℓ) (featureVec M y hy g i)) -
          (∑ i ∈ D \ D', vecDot ((x i - WCMDP.armStationaryDist y i) ᵥ*
          (M.armTransitionMatrix y hy i) ^ ℓ) (featureVec M y hy g i)) := by
        rw [← Finset.sum_sdiff hDD']; ring
      rw [hsub]
      exact abs_sub _ _
    have htermD : subsetLyapunovTerm M y hy τ x D g ℓ ≤ M.subsetLyapunov y hy τ x D :=
      subsetLyapunovTerm_le_subsetLyapunov M hAss hx D g ℓ
    have htermDiff : subsetLyapunovTerm M y hy τ x (D \ D') g ℓ ≤
        M.lyapunovLipschitzConst τ * ((D \ D').card : ℝ) :=
      (Summable.le_tsum hsumm ℓ fun k _ ↦
        div_nonneg (abs_nonneg _) (pow_pos (gammaMix_pos τ) k).le).trans htsum
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma WCMDP.subsetLyapunov_oneStepMean_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    {x : Fin N → S → ℝ} (hx : IsSystemStateDist x) (D : Finset (Fin N)) :
    M.subsetLyapunov y hy τ (fun i ↦ x i ᵥ* M.armTransitionMatrix y hy i) D ≤
      gammaMix τ * M.subsetLyapunov y hy τ x D := by
  refine Finset.sup'_le ⟨0, Finset.mem_univ 0⟩ _ fun g _ ↦ ciSup_le fun ℓ ↦ ?_
  have hterm : subsetLyapunovTerm M y hy τ (fun i ↦ x i ᵥ* M.armTransitionMatrix y hy i) D g ℓ =
      gammaMix τ * subsetLyapunovTerm M y hy τ x D g (ℓ + 1) := by
    rw [subsetLyapunovTerm, subsetLyapunovTerm, pow_succ (gammaMix τ) ℓ]
    have hvec : ∀ i : Fin N,
        ((x i ᵥ* M.armTransitionMatrix y hy i - WCMDP.armStationaryDist y i) ᵥ*
          (M.armTransitionMatrix y hy i) ^ ℓ) =
          ((x i - WCMDP.armStationaryDist y i) ᵥ* (M.armTransitionMatrix y hy i) ^ (ℓ + 1)) :=
      fun i ↦ by
        symm
        rw [pow_succ', ← Matrix.vecMul_vecMul, Matrix.sub_vecMul,
          M.isStationaryMeasure_armTransitionMatrix y hy i]
    simp_rw [hvec]
    have hγ := (gammaMix_pos τ).ne'
    field_simp [hγ]
  rw [hterm]
  exact mul_le_mul_of_nonneg_left
    (subsetLyapunovTerm_le_subsetLyapunov M hAss hx D g (ℓ + 1)) (gammaMix_pos τ).le

lemma stateIndicator_vecMul_armTransitionMatrix_apply (M : WCMDP S A N K)
    (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) (s : Fin N → S) (i : Fin N) (u : S) :
    (stateIndicator s i ᵥ* M.armTransitionMatrix y hy i) u =
      M.armTransitionMatrix y hy i (s i) u := by
  simp [stateIndicator, Matrix.vecMul, dotProduct]

lemma isSystemStateDist_stateIndicator_vecMul_armTransitionMatrix (M : WCMDP S A N K)
    (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) (s : Fin N → S) :
    IsSystemStateDist (fun i ↦ stateIndicator s i ᵥ* M.armTransitionMatrix y hy i) :=
  ⟨fun i u ↦ by
     dsimp only
     rw [stateIndicator_vecMul_armTransitionMatrix_apply]
     exact M.armTransitionMatrix_nonneg y hy i (s i) u,
   fun i ↦ by
     simp_rw [stateIndicator_vecMul_armTransitionMatrix_apply]
     exact M.sum_armTransitionMatrix_eq_one y hy i (s i)⟩

lemma summable_oneStep_diff (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s : Fin N → S) (D : Finset (Fin N)) (s' : Fin N → S) (g : Fin (K + 1)) :
    Summable (fun ℓ : ℕ ↦
      |∑ i ∈ D, vecDot
        ((stateIndicator s' i - (stateIndicator s i ᵥ* M.armTransitionMatrix y hy i)) ᵥ*
          (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
        (featureVec M y hy g i)| / (gammaMix τ) ^ ℓ) := by
  let xP : Fin N → S → ℝ := fun i ↦ stateIndicator s i ᵥ* M.armTransitionMatrix y hy i
  have hxP : IsSystemStateDist xP :=
    isSystemStateDist_stateIndicator_vecMul_armTransitionMatrix M y hy s
  have hu_sum : ∀ i, ∑ u, (stateIndicator s' i - xP i) u = 0 := fun i ↦ by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib,
      (isSystemStateDist_stateIndicator s').2 i, hxP.2 i, sub_self]
  have hu_l1 : ∀ i, vecL1Norm (stateIndicator s' i - xP i) ≤ 2 := fun i ↦
    vecL1Norm_sub_le_two ((isSystemStateDist_stateIndicator s').1 i)
      ((isSystemStateDist_stateIndicator s').2 i) (hxP.1 i) (hxP.2 i)
  obtain ⟨hsumm, _⟩ := M.summable_subsetLyapunovSeries_of_zero_sum hAss hu_sum hu_l1 D g
  refine hsumm.congr fun ℓ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstat_eq : WCMDP.armStatMatrix y i = Matrix.of fun _ u ↦ WCMDP.armStationaryDist y i u := rfl
  congr 1
  rw [hstat_eq, vecMul_sub_statMatrix_pow (M.isStochasticMatrix_armTransitionMatrix y hy i)
    (WCMDP.armStationaryDist y i) (hu_sum i) ℓ]

lemma abs_subsetLyapunov_sub_oneStep_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s : Fin N → S) (D : Finset (Fin N)) (s' : Fin N → S) :
    |M.subsetLyapunov y hy τ (stateIndicator s') D -
        M.subsetLyapunov y hy τ (fun i ↦ stateIndicator s i ᵥ* M.armTransitionMatrix y hy i) D| ≤
      ∑ g : Fin (K + 1), ∑' ℓ : ℕ,
        |∑ i ∈ D, vecDot
          ((stateIndicator s' i - (stateIndicator s i ᵥ* M.armTransitionMatrix y hy i)) ᵥ*
            (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
          (featureVec M y hy g i)| / (gammaMix τ) ^ ℓ := by
  let xP : Fin N → S → ℝ := fun i ↦ stateIndicator s i ᵥ* M.armTransitionMatrix y hy i
  have hxP : IsSystemStateDist xP :=
    isSystemStateDist_stateIndicator_vecMul_armTransitionMatrix M y hy s
  let T : Fin (K + 1) → ℝ := fun g ↦ ∑' ℓ : ℕ,
    |∑ i ∈ D, vecDot
      ((stateIndicator s' i - xP i) ᵥ*
        (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
      (featureVec M y hy g i)| / (gammaMix τ) ^ ℓ
  have hT_nn : ∀ g : Fin (K + 1), 0 ≤ T g := fun g ↦
    tsum_nonneg fun ℓ ↦ div_nonneg (abs_nonneg _) (pow_pos (gammaMix_pos τ) ℓ).le
  have hdiff : ∀ g : Fin (K + 1),
      |iSup (subsetLyapunovTerm M y hy τ (stateIndicator s') D g) -
        iSup (subsetLyapunovTerm M y hy τ xP D g)| ≤ T g := by
    intro g
    have hbdd1 := M.bddAbove_subsetLyapunovTerm hAss (isSystemStateDist_stateIndicator s') D g
    have hbdd2 := M.bddAbove_subsetLyapunovTerm hAss hxP D g
    have ha : iSup (subsetLyapunovTerm M y hy τ (stateIndicator s') D g) ≤
        iSup (subsetLyapunovTerm M y hy τ xP D g) + T g := by
      refine ciSup_le fun ℓ ↦ ?_
      have h1 : subsetLyapunovTerm M y hy τ (stateIndicator s') D g ℓ ≤
          subsetLyapunovTerm M y hy τ xP D g ℓ +
            |∑ i ∈ D, vecDot
              ((stateIndicator s' i - xP i) ᵥ*
                (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
              (featureVec M y hy g i)| / (gammaMix τ) ^ ℓ := by
        rw [subsetLyapunovTerm_eq_sub_statMatrix M y hy τ
          (isSystemStateDist_stateIndicator s').2 D g ℓ,
          subsetLyapunovTerm_eq_sub_statMatrix M y hy τ hxP.2 D g ℓ, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (pow_pos (gammaMix_pos τ) ℓ).le
        have hsub : (∑ i ∈ D, vecDot
            ((stateIndicator s' i - WCMDP.armStationaryDist y i) ᵥ*
              (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
            (featureVec M y hy g i)) =
            (∑ i ∈ D, vecDot
              ((xP i - WCMDP.armStationaryDist y i) ᵥ*
                (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
              (featureVec M y hy g i)) +
            (∑ i ∈ D, vecDot
              ((stateIndicator s' i - xP i) ᵥ*
                (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
              (featureVec M y hy g i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hu_add : stateIndicator s' i - WCMDP.armStationaryDist y i =
              (xP i - WCMDP.armStationaryDist y i) + (stateIndicator s' i - xP i) := by
            ext v; simp only [Pi.sub_apply, Pi.add_apply]; ring
          rw [hu_add, Matrix.add_vecMul]
          simp only [vecDot_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [hsub]
        exact abs_add_le _ _
      exact h1.trans (add_le_add (le_ciSup hbdd2 ℓ)
        (Summable.le_tsum (summable_oneStep_diff M hAss s D s' g) ℓ fun k _ ↦
          div_nonneg (abs_nonneg _) (pow_pos (gammaMix_pos τ) k).le))
    have hb : iSup (subsetLyapunovTerm M y hy τ xP D g) ≤
        iSup (subsetLyapunovTerm M y hy τ (stateIndicator s') D g) + T g := by
      refine ciSup_le fun ℓ ↦ ?_
      have h1 : subsetLyapunovTerm M y hy τ xP D g ℓ ≤
          subsetLyapunovTerm M y hy τ (stateIndicator s') D g ℓ +
            |∑ i ∈ D, vecDot
              ((stateIndicator s' i - xP i) ᵥ*
                (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
              (featureVec M y hy g i)| / (gammaMix τ) ^ ℓ := by
        rw [subsetLyapunovTerm_eq_sub_statMatrix M y hy τ
          (isSystemStateDist_stateIndicator s').2 D g ℓ,
          subsetLyapunovTerm_eq_sub_statMatrix M y hy τ hxP.2 D g ℓ, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (pow_pos (gammaMix_pos τ) ℓ).le
        have hsub : (∑ i ∈ D, vecDot
            ((xP i - WCMDP.armStationaryDist y i) ᵥ*
              (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
            (featureVec M y hy g i)) =
            (∑ i ∈ D, vecDot
              ((stateIndicator s' i - WCMDP.armStationaryDist y i) ᵥ*
                (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
              (featureVec M y hy g i)) -
            (∑ i ∈ D, vecDot
              ((stateIndicator s' i - xP i) ᵥ*
                (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
              (featureVec M y hy g i)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hu_sub : xP i - WCMDP.armStationaryDist y i =
              (stateIndicator s' i - WCMDP.armStationaryDist y i) -
                (stateIndicator s' i - xP i) := by
            ext v; simp only [Pi.sub_apply]; ring
          rw [hu_sub, Matrix.sub_vecMul]
          simp only [vecDot_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [hsub]
        exact abs_sub _ _
      exact h1.trans (add_le_add (le_ciSup hbdd1 ℓ)
        (Summable.le_tsum (summable_oneStep_diff M hAss s D s' g) ℓ fun k _ ↦
          div_nonneg (abs_nonneg _) (pow_pos (gammaMix_pos τ) k).le))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsup1 : M.subsetLyapunov y hy τ (stateIndicator s') D ≤
      M.subsetLyapunov y hy τ xP D + ∑ g : Fin (K + 1), T g := by
    refine Finset.sup'_le ⟨0, Finset.mem_univ 0⟩ _ fun g _ ↦ ?_
    have hg := (abs_le.mp (hdiff g)).2
    have h1 : iSup (subsetLyapunovTerm M y hy τ xP D g) ≤ M.subsetLyapunov y hy τ xP D :=
      Finset.le_sup' (fun g' ↦ iSup (subsetLyapunovTerm M y hy τ xP D g')) (Finset.mem_univ g)
    have h2 : T g ≤ ∑ g' : Fin (K + 1), T g' :=
      Finset.single_le_sum (fun g' _ ↦ hT_nn g') (Finset.mem_univ g)
    linarith
  have hsup2 : M.subsetLyapunov y hy τ xP D ≤
      M.subsetLyapunov y hy τ (stateIndicator s') D + ∑ g : Fin (K + 1), T g := by
    refine Finset.sup'_le ⟨0, Finset.mem_univ 0⟩ _ fun g _ ↦ ?_
    have hg := (abs_le.mp (hdiff g)).1
    have h1 : iSup (subsetLyapunovTerm M y hy τ (stateIndicator s') D g) ≤
        M.subsetLyapunov y hy τ (stateIndicator s') D :=
      Finset.le_sup'
        (fun g' ↦ iSup (subsetLyapunovTerm M y hy τ (stateIndicator s') D g'))
        (Finset.mem_univ g)
    have h2 : T g ≤ ∑ g' : Fin (K + 1), T g' :=
      Finset.single_le_sum (fun g' _ ↦ hT_nn g') (Finset.mem_univ g)
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Single-arm one-step projection innovation
$\langle (\mathbf{1}_{u} - X_{i,t} P_i)(P_i - \Xi_i)^\ell, g_i \rangle$. -/
noncomputable def driftInnovation (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (g : Fin (K + 1)) (ℓ : ℕ) (i : Fin N) (u : S) : ℝ :=
  let xP : S → ℝ := fun v ↦ M.armTransitionMatrix y hy i (s i) v
  vecDot
    (((fun v ↦ if u = v then (1 : ℝ) else 0) - xP) ᵥ*
      (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
    (featureVec M y hy g i)

lemma driftInnovation_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (g : Fin (K + 1)) (ℓ : ℕ) (i : Fin N) (u : S) :
    driftInnovation M y hy s g ℓ i u =
      vecDot
        (((fun v ↦ if u = v then (1 : ℝ) else 0) -
            fun v ↦ M.armTransitionMatrix y hy i (s i) v) ᵥ*
          (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
        (featureVec M y hy g i) := by rfl

private lemma vecDot_centered_vecMul_mean_zero (p : PMF S) (B : Matrix S S ℝ) (f : S → ℝ) :
    ∑ u : S, (p u).toReal *
      vecDot (((fun v ↦ if u = v then (1 : ℝ) else 0) - fun v ↦ (p v).toReal) ᵥ* B) f = 0 := by
  have hrow : ∀ u : S,
      vecDot (((fun v ↦ if u = v then (1 : ℝ) else 0) - fun v ↦ (p v).toReal) ᵥ* B) f =
        (∑ w : S, B u w * f w) - vecDot ((fun v ↦ (p v).toReal) ᵥ* B) f := by
    intro u
    rw [Matrix.sub_vecMul]
    have hind : ((fun v ↦ if u = v then (1 : ℝ) else 0) ᵥ* B) = fun w ↦ B u w := by
      ext w
      simp [Matrix.vecMul, dotProduct]
    rw [hind]
    simp only [vecDot_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp_rw [hrow, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_pmf_toReal, one_mul]
  rw [sub_eq_zero]
  simp only [vecDot_def, Matrix.vecMul, dotProduct]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring

lemma driftInnovation_mean_zero (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (g : Fin (K + 1)) (ℓ : ℕ) (i : Fin N)
    (nextPMF : PMF S) (hD : ∀ u : S, (nextPMF u).toReal = M.armTransitionMatrix y hy i (s i) u) :
    ∑ u : S, (nextPMF u).toReal * driftInnovation M y hy s g ℓ i u = 0 := by
  have hxP : (fun v ↦ M.armTransitionMatrix y hy i (s i) v) = fun v ↦ (nextPMF v).toReal :=
    funext fun v ↦ (hD v).symm
  simp only [driftInnovation]
  simpa [hxP] using vecDot_centered_vecMul_mean_zero nextPMF
    ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ) (featureVec M y hy g i)

lemma abs_driftInnovation_le (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (g : Fin (K + 1)) (ℓ : ℕ) (i : Fin N) (u : S) :
    |driftInnovation M y hy s g ℓ i u| ≤
      2 * ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
          fun j ↦ matLInfNorm ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ)) *
        ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
          fun j ↦ vecLInfNorm (featureVec M y hy g j)) := by
  let xP : S → ℝ := fun v ↦ M.armTransitionMatrix y hy i (s i) v
  have hxP : IsSystemStateDist (fun _ : Fin N ↦ xP) :=
    ⟨fun _ v ↦ M.armTransitionMatrix_nonneg y hy i (s i) v,
     fun _ ↦ M.sum_armTransitionMatrix_eq_one y hy i (s i)⟩
  have hu_dist : IsSystemStateDist (fun _ : Fin N ↦ fun v : S ↦ if u = v then 1 else 0) :=
    isSystemStateDist_stateIndicator (fun _ ↦ u)
  have hl1 : vecL1Norm ((fun v ↦ if u = v then (1 : ℝ) else 0) - xP) ≤ 2 :=
    vecL1Norm_sub_le_two (hu_dist.1 i) (hu_dist.2 i) (hxP.1 i) (hxP.2 i)
  have hd1 := abs_vecDot_le
    (((fun v ↦ if u = v then (1 : ℝ) else 0) - xP) ᵥ*
      (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
    (featureVec M y hy g i)
  have hd2 := vecL1Norm_vecMul_le
    ((fun v ↦ if u = v then (1 : ℝ) else 0) - xP)
    ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
  have hm1 : matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ) ≤
      (Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
        fun j ↦ matLInfNorm ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ) :=
    Finset.le_sup'
      (fun j ↦ matLInfNorm ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ))
      (Finset.mem_univ i)
  have hm2 : vecLInfNorm (featureVec M y hy g i) ≤
      (Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
        fun j ↦ vecLInfNorm (featureVec M y hy g j) :=
    Finset.le_sup' (fun j ↦ vecLInfNorm (featureVec M y hy g j)) (Finset.mem_univ i)
  have hsup1 : 0 ≤ (Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
      fun j ↦ matLInfNorm ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ) :=
    (matLInfNorm_nonneg _).trans (Finset.le_sup'
      (fun j ↦ matLInfNorm ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ))
      (Finset.mem_univ 0))
  have h1 : vecL1Norm ((fun v ↦ if u = v then (1 : ℝ) else 0) - xP) *
      matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ) ≤
      2 * (Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
        fun j ↦ matLInfNorm ((M.armTransitionMatrix y hy j - WCMDP.armStatMatrix y j) ^ ℓ) :=
    mul_le_mul hl1 hm1 (matLInfNorm_nonneg _) (by norm_num)
  exact hd1.trans ((mul_le_mul_of_nonneg_right hd2 (vecLInfNorm_nonneg _)).trans
    (mul_le_mul h1 hm2 (vecLInfNorm_nonneg _) (mul_nonneg (by norm_num) hsup1)))

/-- **Lemma `lem:drift` (Part 2, one-step drift condition)**:
If every arm $i \in D$ transitions independently according to its optimal single-armed policy
$\bar{\pi}_i^*(\cdot \mid s_i)$ (and arms $i \notin D$ transition according to any distributions on
`S`), then
$$\mathbb{E}\big[\max(h(\bm{X}_{t+1}, D) - \gamma h(\bm{X}_t, D),\, 0) \mid \bm{S}_t = \bm{s}\big]
\le C_h \sqrt{N}.$$ -/
theorem WCMDP.subsetLyapunov_drift (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s : Fin N → S) (D : Finset (Fin N))
    (nextPMF : Fin N → PMF S)
    (hD : ∀ i ∈ D, ∀ s' : S, (nextPMF i s').toReal = M.armTransitionMatrix y hy i (s i) s') :
    (∑ s' : Fin N → S, (prodPMF nextPMF s').toReal *
      max (M.subsetLyapunov y hy τ (stateIndicator s') D -
        gammaMix τ * M.subsetLyapunov y hy τ (stateIndicator s) D) 0) ≤
      M.lyapunovDriftConst τ * Real.sqrt N := by
  let xP : Fin N → S → ℝ := fun i ↦ stateIndicator s i ᵥ* M.armTransitionMatrix y hy i
  have hcontr := M.subsetLyapunov_oneStepMean_le hAss (isSystemStateDist_stateIndicator s) D
  have hpos_le : ∀ s' : Fin N → S,
      max (M.subsetLyapunov y hy τ (stateIndicator s') D -
        gammaMix τ * M.subsetLyapunov y hy τ (stateIndicator s) D) 0 ≤
        |M.subsetLyapunov y hy τ (stateIndicator s') D - M.subsetLyapunov y hy τ xP D| := by
    intro s'
    have h1 := sub_le_sub_left hcontr (M.subsetLyapunov y hy τ (stateIndicator s') D)
    exact max_le (h1.trans (le_abs_self _)) (abs_nonneg _)
  obtain ⟨hsumm_max, htsum_max⟩ := M.tsum_max_matLInfNorm_pow_div_gamma_le hAss
  have hsingle_exp : ∀ (g : Fin (K + 1)) (ℓ : ℕ),
      (∑ s' : Fin N → S, (prodPMF nextPMF s').toReal *
        |∑ i ∈ D, vecDot
          ((stateIndicator s' i - xP i) ᵥ*
            (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
          (featureVec M y hy g i)|) ≤
        2 * Real.sqrt N *
          ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
            fun i ↦ matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) *
          ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
            fun i ↦ vecLInfNorm (featureVec M y hy g i)) := by
    intro g ℓ
    let Y : Fin N → S → ℝ := fun i u ↦
      if i ∈ D then driftInnovation M y hy s g ℓ i u else 0
    have hmean : ∀ i : Fin N, ∑ u : S, (nextPMF i u).toReal * Y i u = 0 := by
      intro i
      by_cases hiD : i ∈ D
      · simp only [Y, hiD, ↓reduceIte]
        exact driftInnovation_mean_zero M y hy s g ℓ i (nextPMF i) (hD i hiD)
      · simp [Y, hiD]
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
      by_cases hiD : i ∈ D
      · simp only [Y, hiD, ↓reduceIte]
        exact abs_driftInnovation_le M y hy s g ℓ i u
      · simp [Y, hiD, hB]
    have hsum_eq : ∀ s' : Fin N → S,
        (∑ i ∈ D, vecDot
          ((stateIndicator s' i - xP i) ᵥ*
            (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
          (featureVec M y hy g i)) =
          ∑ i : Fin N, Y i (s' i) := by
      intro s'
      dsimp only [Y]
      rw [← Finset.sum_filter]
      have hfil : Finset.univ.filter (fun i : Fin N ↦ i ∈ D) = D := by ext i; simp
      rw [hfil]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hxP_i : xP i = fun v ↦ M.armTransitionMatrix y hy i (s i) v :=
        funext (stateIndicator_vecMul_armTransitionMatrix_apply M y hy s i)
      simp only [driftInnovation, hxP_i]
      rfl
    simp_rw [hsum_eq]
    exact (prodPMF_expected_abs_sum_le nextPMF Y hmean hB hbound).trans_eq (by ring)
  calc
    (∑ s' : Fin N → S, (prodPMF nextPMF s').toReal *
        max (M.subsetLyapunov y hy τ (stateIndicator s') D -
          gammaMix τ * M.subsetLyapunov y hy τ (stateIndicator s) D) 0)
        ≤ ∑ s' : Fin N → S, (prodPMF nextPMF s').toReal *
            ∑ g : Fin (K + 1), ∑' ℓ : ℕ,
              |∑ i ∈ D, vecDot
                ((stateIndicator s' i - xP i) ᵥ*
                  (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
                (featureVec M y hy g i)| / (gammaMix τ) ^ ℓ := by
          refine Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left
              ((hpos_le s').trans (abs_subsetLyapunov_sub_oneStep_le M hAss s D s'))
              ENNReal.toReal_nonneg
    _ = ∑ g : Fin (K + 1), ∑' ℓ : ℕ,
          (∑ s' : Fin N → S, (prodPMF nextPMF s').toReal *
            |∑ i ∈ D, vecDot
              ((stateIndicator s' i - xP i) ᵥ*
                (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
              (featureVec M y hy g i)|) / (gammaMix τ) ^ ℓ := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hsumm_s : ∀ s' : Fin N → S, Summable (fun ℓ : ℕ ↦
              (prodPMF nextPMF s').toReal *
                (|∑ i ∈ D, vecDot
                  ((stateIndicator s' i - xP i) ᵥ*
                    (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
                  (featureVec M y hy g i)| / (gammaMix τ) ^ ℓ)) :=
            fun s' ↦ (summable_oneStep_diff M hAss s D s' g).mul_left _
          simp_rw [← tsum_mul_left]
          rw [← Summable.tsum_finsetSum fun s' _ ↦ hsumm_s s']
          refine tsum_congr fun ℓ ↦ ?_
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun s' _ ↦ by ring
    _ ≤ ∑ g : Fin (K + 1), ∑' ℓ : ℕ,
          (2 * Real.sqrt N *
            ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
              fun j ↦ vecLInfNorm (featureVec M y hy g j))) *
            (((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
              fun i ↦ matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) /
              (gammaMix τ) ^ ℓ) := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          have hterm_le : ∀ ℓ : ℕ,
              (∑ s' : Fin N → S, (prodPMF nextPMF s').toReal *
                |∑ i ∈ D, vecDot
                  ((stateIndicator s' i - xP i) ᵥ*
                    (M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)
                  (featureVec M y hy g i)|) / (gammaMix τ) ^ ℓ ≤
                (2 * Real.sqrt N *
                  ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
                    fun j ↦ vecLInfNorm (featureVec M y hy g j))) *
                  (((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
                    fun i ↦ matLInfNorm
                      ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) /
                    (gammaMix τ) ^ ℓ) := fun ℓ ↦ by
            rw [mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos (gammaMix_pos τ) ℓ)]
            exact (hsingle_exp g ℓ).trans_eq (mul_right_comm _ _ _)
          have hsumm_R := hsumm_max.mul_left
            (2 * Real.sqrt N * ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
              fun j ↦ vecLInfNorm (featureVec M y hy g j)))
          have hsumm_L := Summable.of_nonneg_of_le
            (fun ℓ ↦ div_nonneg (Finset.sum_nonneg fun s' _ ↦
              mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (pow_pos (gammaMix_pos τ) ℓ).le)
            hterm_le hsumm_R
          exact hsumm_L.tsum_le_tsum hterm_le hsumm_R
    _ ≤ M.lyapunovDriftConst τ * Real.sqrt N := by
          simp_rw [tsum_mul_left, ← Finset.sum_mul]
          have h1 := sum_sup_vecLInfNorm_featureVec_le M y hy
          have h2 : ∑ g : Fin (K + 1), 2 * Real.sqrt N *
              ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
                fun j ↦ vecLInfNorm (featureVec M y hy g j)) ≤
              2 * Real.sqrt N * ((K : ℝ) * M.cMax + M.rMax) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          have hnn_rhs : 0 ≤ 2 * Real.sqrt N * ((K : ℝ) * M.cMax + M.rMax) :=
            mul_nonneg (by positivity)
              (add_nonneg (mul_nonneg (Nat.cast_nonneg K) M.cMax_nonneg) M.rMax_nonneg)
          calc
            (∑ g : Fin (K + 1), 2 * Real.sqrt N *
                ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
                  fun j ↦ vecLInfNorm (featureVec M y hy g j))) *
                (∑' ℓ : ℕ, ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
                  fun i ↦ matLInfNorm
                    ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) /
                  (gammaMix τ) ^ ℓ)
                ≤ (2 * Real.sqrt N * ((K : ℝ) * M.cMax + M.rMax)) * cTau τ :=
                  mul_le_mul h2 htsum_max (tsum_nonneg fun ℓ ↦ div_nonneg
                    ((matLInfNorm_nonneg _).trans (Finset.le_sup'
                      (fun i ↦ matLInfNorm
                        ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ))
                      (Finset.mem_univ 0)))
                    (pow_pos (gammaMix_pos τ) ℓ).le) hnn_rhs
            _ = M.lyapunovDriftConst τ * Real.sqrt N := by
                  rw [WCMDP.lyapunovDriftConst]; ring

end SubsetLyapunov

end Papers.arxiv_2502_06072
