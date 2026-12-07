module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Miki, Toshiyasu Matsushima,
   "Necessary and Sufficient Conditions for Capacity-Achieving Private Information Retrieval
   with Adversarial Servers", arXiv:2511.06003 (v4), https://arxiv.org/abs/2511.06003. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06003.Capacity

import Mathlib.Tactic
import Papers.arxiv_2511_06003.RankHan

/-!
# Sun–Jafar Linear PIR Converse and Repaired Capacity Rank Theorems (Sections 5.3 & 5.5)

Formalizes the information-theoretic linear PIR converse and repaired necessary and sufficient
rank conditions for capacity-achieving basic, robust, Byzantine, and colluding PIR schemes in
Miki–Matsushima (`arXiv:2511.06003v4`), with `B`-Byzantine error-correctability equivalence and
non-uniform row-height generalizations in `Papers.arxiv_2511_06003.CapacityExtensions`:

* **Sun–Jafar Linear PIR Converse** (`expectedStackedRank_ge_geomSum`,
  `downloadRate_le_colludingCapacity`).
* **Repaired Theorem 5 (Colluding PIR)** (`forall_downloadRate_eq_colludingCapacity_iff`,
  `satisfiesColludingCapacityRankCondition_of_forall_downloadRate_eq`).
* **Repaired Lemma 4 (Basic PIR)** (`downloadRate_le_robustCapacity`,
  `forall_downloadRate_eq_robustCapacity_iff`,
  `satisfiesBasicCapacityRankCondition_of_forall_downloadRate_eq`).
* **Repaired Theorem 3 (Robust and Byzantine PIR)**
  (`forall_subsetSubmatrix_compl_rank_eq_iff_stackedSubmatrix`,
  `robust_subset_downloadRate_le_robustCapacity`,
  `robust_full_downloadRate_le_robustCapacity`,
  `forall_robust_subset_downloadRate_eq_robustCapacity_iff`,
  `satisfiesRobustCapacityRankCondition_of_forall_downloadRate_eq`,
  `byzantine_downloadRate_le_byzantineCapacity`,
  `forall_byzantine_downloadRate_eq_byzantineCapacity_iff`,
  `satisfiesByzantineCapacityRankCondition_of_forall_downloadRate_eq`).
-/

public section

namespace Papers.arxiv_2511_06003

open Matrix InformationTheory
open scoped BigOperators ENNReal

/-! ## Sun–Jafar Linear PIR Converse and Repaired Theorem 5 (Colluding PIR) -/

section ColludingCapacityConverse

private noncomputable def expectedStackedRank {S M Lw Lq : ℕ} {F K : Type*} [Fintype F] [Field K]
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K) (m : Fin M) (I : Finset (Fin M)) : ℝ :=
  (∑ f : F, (((Q m f).stackedSubmatrix I).rank : ℝ)) / (Fintype.card F : ℝ)

private noncomputable def expectedSubsetRank {S M Lw Lq : ℕ} {F K : Type*} [Fintype F] [Field K]
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K)
    (m : Fin M) (T_set : Finset (Fin S)) (I : Finset (Fin M)) : ℝ :=
  (∑ f : F, (((Q m f).subsetSubmatrix T_set I).rank : ℝ)) / (Fintype.card F : ℝ)

private lemma sum_div_card_const {F : Type*} [Fintype F] [Nonempty F] (c : ℝ) :
    (∑ _f : F, c) / (Fintype.card F : ℝ) = c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

private lemma card_filter_card_eq (N S : ℕ) :
    (Finset.univ.filter (fun A : Finset (Fin N) ↦ A.card = S)).card = Nat.choose N S := by
  rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private lemma geomSum_step {q : ℝ} (hq : 1 - q ≠ 0) (Lw k : ℕ) :
    (Lw : ℝ) + q * ((Lw : ℝ) * (1 - q ^ k) / (1 - q)) = (Lw : ℝ) * (1 - q ^ (k + 1)) / (1 - q) := by
  apply mul_left_injective₀ hq
  calc ((Lw : ℝ) + q * ((Lw : ℝ) * (1 - q ^ k) / (1 - q))) * (1 - q)
      = (Lw : ℝ) * (1 - q) + q * ((Lw : ℝ) * (1 - q ^ k) / (1 - q) * (1 - q)) := by ring
    _ = (Lw : ℝ) * (1 - q) + q * ((Lw : ℝ) * (1 - q ^ k)) := by rw [div_mul_cancel₀ _ hq]
    _ = (Lw : ℝ) * (1 - q ^ (k + 1)) := by rw [pow_succ']; ring
    _ = (Lw : ℝ) * (1 - q ^ (k + 1)) / (1 - q) * (1 - q) := (div_mul_cancel₀ _ hq).symm

private lemma div_geomSum_eq_colludingCapacity (S T M Lw : ℕ)
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hTS : T < S) (hLw : 0 < Lw) :
    (Lw : ℝ) / ((Lw : ℝ) * (1 - ((T : ℝ) / (S : ℝ)) ^ M) / (1 - (T : ℝ) / (S : ℝ))) =
      colludingCapacity S T M := by
  have hq_lt : (T : ℝ) / (S : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hTS)
  have h1 : 1 - (T : ℝ) / (S : ℝ) ≠ 0 := (sub_pos.mpr hq_lt).ne'
  have h2 : 1 - ((T : ℝ) / (S : ℝ)) ^ M ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (by positivity) hq_lt (by omega))).ne'
  have hLw_ne : (Lw : ℝ) ≠ 0 := (Nat.cast_pos.mpr hLw).ne'
  rw [colludingCapacity_def]; field_simp

private lemma avg_expectedSubsetRank_eq_of_priv {S T M Lw Lq : ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] {Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K}
    (hpriv : ∀ T_set : Finset (Fin S), T_set.card = T → ∀ m m' qT,
      (feasibleFactors (linearQueryConstructor Q) m T_set qT).card =
        (feasibleFactors (linearQueryConstructor Q) m' T_set qT).card)
    (J : Finset (Fin M)) (m m' : Fin M) :
    (∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T),
      expectedSubsetRank Q m T_set J) / (Nat.choose S T : ℝ) =
    (∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T),
      expectedSubsetRank Q m' T_set J) / (Nat.choose S T : ℝ) := by
  congr 1; refine Finset.sum_congr rfl fun T_set hT_set ↦ ?_; unfold expectedSubsetRank
  rw [← Nat.cast_sum, ← Nat.cast_sum, sum_rank_subsetSubmatrix_eq_of_card_feasibleFactors_eq
    Q T_set J m m' (hpriv T_set (Finset.mem_filter.mp hT_set).2 m m')]

private lemma expectedStackedRank_insert_eq {S M Lw Lq : ℕ} {F K : Type*}
    [Field K] [Fintype F] [Nonempty F] (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ m f, (Q m f).SatisfiesCorrectnessCondition m) {m : Fin M} {J : Finset (Fin M)}
    (hmJ : m ∉ J) : expectedStackedRank Q m (insert m J) =
      (Lw : ℝ) + expectedStackedRank Q m J := by
  unfold expectedStackedRank
  have hpt (f : F) : (((Q m f).stackedSubmatrix (insert m J)).rank : ℝ) =
      (Lw : ℝ) + (((Q m f).stackedSubmatrix J).rank : ℝ) := by
    exact_mod_cast (Q m f).rank_stackedSubmatrix_insert_eq_add (hcorr m f) hmJ
  simp_rw [hpt, Finset.sum_add_distrib, add_div, sum_div_card_const]

private lemma expectedStackedRank_singleton_eq {S M Lw Lq : ℕ} {F K : Type*}
    [Field K] [Fintype F] [Nonempty F] (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ m f, (Q m f).SatisfiesCorrectnessCondition m) (m : Fin M) :
    expectedStackedRank Q m {m} = (Lw : ℝ) := by
  unfold expectedStackedRank
  have hpt (f : F) : (((Q m f).stackedSubmatrix ({m} : Finset (Fin M))).rank : ℝ) = Lw := by
    exact_mod_cast (Q m f).rank_stackedSubmatrix_singleton_eq (hcorr m f)
  simp_rw [hpt]; exact sum_div_card_const _

private lemma expectedStackedRank_univ_le_sum {S M Lw Lq : ℕ} {F K : Type*}
    [Field K] [Fintype F] (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K)
    (m : Fin M) : expectedStackedRank Q m Finset.univ ≤
      ∑ j : Fin S, expectedServerDownloadRank Q m j := by
  unfold expectedStackedRank
  simp_rw [expectedServerDownloadRank_def]
  rw [← Finset.sum_div, Finset.sum_comm]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun f _ ↦ ?_) (Nat.cast_nonneg _)
  have hsub := (Q m f).rank_subsetSubmatrix_le_sum Finset.univ Finset.univ
  rw [(Q m f).rank_subsetSubmatrix_univ Finset.univ] at hsub; exact_mod_cast hsub

private lemma han_expected_rank_le {S T M Lw Lq : ℕ} {F K : Type*}
    [Field K] [Fintype F] (hT : 1 ≤ T) (hTS : T ≤ S)
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K) (m' : Fin M) (J : Finset (Fin M)) :
    ((T : ℝ) / (S : ℝ)) * expectedStackedRank Q m' J ≤
      (∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T),
        expectedSubsetRank Q m' T_set J) / (Nat.choose S T : ℝ) := by
  classical
  have hsum_le : ∑ f : F, ((T : ℝ) / (S : ℝ)) * (((Q m' f).stackedSubmatrix J).rank : ℝ) ≤
      ∑ f : F, (∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T),
        (((Q m' f).subsetSubmatrix T_set J).rank : ℝ)) / (Nat.choose S T : ℝ) :=
    Finset.sum_le_sum fun f _ ↦ (Q m' f).han_rank_inequality J hT hTS
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm] at hsum_le
  have hdiv := div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg (Fintype.card F))
  unfold expectedStackedRank expectedSubsetRank
  rw [div_div, mul_comm (Nat.choose S T : ℝ) (Fintype.card F : ℝ)] at hdiv
  rwa [← mul_div_assoc, ← Finset.sum_div, div_div]

private lemma han_expected_rank_eq_iff {S T M Lw Lq : ℕ} {F K : Type*}
    [Field K] [Fintype F] [Nonempty F] (hT : 1 ≤ T) (hTS : T < S)
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K) (m' : Fin M) (J : Finset (Fin M)) :
    (∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T),
        expectedSubsetRank Q m' T_set J) / (Nat.choose S T : ℝ) =
      ((T : ℝ) / (S : ℝ)) * expectedStackedRank Q m' J ↔
      ∀ f : F, ((Q m' f).stackedSubmatrix J).rank =
        ∑ j : Fin S, ((Q m' f).serverSubmatrix j J).rank := by
  classical
  let 𝓕T := Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T)
  have hLHS : (∑ T_set ∈ 𝓕T, expectedSubsetRank Q m' T_set J) / (Nat.choose S T : ℝ) =
      (∑ f : F, (∑ T_set ∈ 𝓕T, (((Q m' f).subsetSubmatrix T_set J).rank : ℝ)) /
        (Nat.choose S T : ℝ)) / (Fintype.card F : ℝ) := by
    unfold expectedSubsetRank
    rw [← Finset.sum_div, Finset.sum_comm, div_div, mul_comm (Fintype.card F : ℝ), ← div_div,
      ← Finset.sum_div]
  have hRHS : ((T : ℝ) / (S : ℝ)) * expectedStackedRank Q m' J =
      (∑ f : F, ((T : ℝ) / (S : ℝ)) * (((Q m' f).stackedSubmatrix J).rank : ℝ)) /
        (Fintype.card F : ℝ) := by unfold expectedStackedRank; rw [← Finset.mul_sum, mul_div_assoc]
  rw [hLHS, hRHS, div_left_inj₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), eq_comm,
    Finset.sum_eq_sum_iff_of_le (fun f _ ↦ (Q m' f).han_rank_inequality J hT hTS.le)]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun f ↦ eq_comm.trans ((Q m' f).han_rank_eq_iff_sum_rank J hT hTS)

private lemma avg_expectedSubsetRank_le {S T M Lw Lq : ℕ} {F K : Type*}
    [Field K] [Fintype F] (hTS : T ≤ S)
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K) (m : Fin M) (J : Finset (Fin M)) :
    (∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T),
        expectedSubsetRank Q m T_set J) / (Nat.choose S T : ℝ) ≤ expectedStackedRank Q m J := by
  classical
  have hle : ∀ T_set, expectedSubsetRank Q m T_set J ≤ expectedStackedRank Q m J := fun T_set ↦
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun f _ ↦
      Nat.cast_le.mpr ((Q m f).rank_subsetSubmatrix_le_rank_stackedSubmatrix T_set J))
      (Nat.cast_nonneg _)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hTS))]
  calc _ ≤ ∑ _T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T),
        expectedStackedRank Q m J := Finset.sum_le_sum fun T_set _ ↦ hle T_set
    _ = _ := by rw [Finset.sum_const, card_filter_card_eq, nsmul_eq_mul, mul_comm]

private lemma avg_expectedSubsetRank_eq_iff {S T M Lw Lq : ℕ} {F K : Type*}
    [Field K] [Fintype F] [Nonempty F] (hTS : T ≤ S)
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K) (m : Fin M) (J : Finset (Fin M)) :
    (∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T),
        expectedSubsetRank Q m T_set J) / (Nat.choose S T : ℝ) = expectedStackedRank Q m J ↔
      ∀ f : F, ∀ T_set : Finset (Fin S), T_set.card = T →
        ((Q m f).stackedSubmatrix J).rank = ((Q m f).subsetSubmatrix T_set J).rank := by
  classical
  let 𝓕T := Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T)
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle : ∀ T_set, expectedSubsetRank Q m T_set J ≤ expectedStackedRank Q m J := fun T_set ↦
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun f _ ↦
      Nat.cast_le.mpr ((Q m f).rank_subsetSubmatrix_le_rank_stackedSubmatrix T_set J)) hF_pos.le
  rw [div_eq_iff (Nat.cast_pos.mpr (Nat.choose_pos hTS)).ne', mul_comm,
    show (Nat.choose S T : ℝ) * expectedStackedRank Q m J = ∑ _T_set ∈ 𝓕T, expectedStackedRank Q m J
      by rw [Finset.sum_const, card_filter_card_eq, nsmul_eq_mul],
    Finset.sum_eq_sum_iff_of_le (fun T_set _ ↦ hle T_set)]
  refine ⟨fun h f T_set hT_set ↦ ?_, fun h T_set hT_set ↦ ?_⟩
  · have hsum_eq := h T_set (Finset.mem_filter.mpr ⟨Finset.mem_univ T_set, hT_set⟩)
    unfold expectedSubsetRank expectedStackedRank at hsum_eq
    rw [div_left_inj₀ hF_pos.ne'] at hsum_eq
    exact Nat.cast_inj.mp ((Finset.sum_eq_sum_iff_of_le (fun f' _ ↦
      Nat.cast_le.mpr ((Q m f').rank_subsetSubmatrix_le_rank_stackedSubmatrix T_set J))).mp
      hsum_eq f (Finset.mem_univ f)).symm
  · unfold expectedSubsetRank expectedStackedRank
    congr 1; exact Finset.sum_congr rfl fun f _ ↦ by rw [h f T_set (Finset.mem_filter.mp hT_set).2]

/-- **Sun–Jafar Linear PIR Converse — Inductive Submatrix Rank Lower Bound**. -/
theorem expectedStackedRank_ge_geomSum
    {S T M Lw Lq : ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hT : 1 ≤ T) (hTS : T < S)
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ m f, (Q m f).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ T_set : Finset (Fin S), T_set.card = T →
      ∀ (m m' : Fin M) (qT : T_set → (Fin M → Matrix (Fin Lq) (Fin Lw) K)),
        (feasibleFactors (linearQueryConstructor Q) m T_set qT).card =
          (feasibleFactors (linearQueryConstructor Q) m' T_set qT).card)
    (I : Finset (Fin M)) (hI : I.Nonempty) (m : Fin M) (hm : m ∈ I) :
    (Lw : ℝ) * (1 - ((T : ℝ) / (S : ℝ)) ^ I.card) / (1 - (T : ℝ) / (S : ℝ)) ≤
      (∑ f : F, (((Q m f).stackedSubmatrix I).rank : ℝ)) / (Fintype.card F : ℝ) := by
  change _ ≤ expectedStackedRank Q m I
  set q : ℝ := (T : ℝ) / (S : ℝ)
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hT) hS_pos
  have hq_ne : 1 - q ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt ((div_lt_one hS_pos).mpr (by exact_mod_cast hTS)))
  suffices h : ∀ n : ℕ, ∀ I : Finset (Fin M), I.card = n → I.Nonempty →
      ∀ m ∈ I, (Lw : ℝ) * (1 - q ^ n) / (1 - q) ≤ expectedStackedRank Q m I from
    h I.card I rfl hI m hm
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I hI_card _ m hm
    let J := I.erase m; have hmJ : m ∉ J := Finset.notMem_erase m I
    have hins : insert m J = I := Finset.insert_erase hm
    by_cases hJ_ne : J.Nonempty
    · rcases hJ_ne with ⟨m', hm'⟩
      have hJ_card : J.card + 1 = n := by rw [← hI_card, ← hins, Finset.card_insert_of_notMem hmJ]
      have hJ_le : q * ((Lw : ℝ) * (1 - q ^ J.card) / (1 - q)) ≤ expectedStackedRank Q m J :=
        (mul_le_mul_of_nonneg_left (ih J.card (by omega) J rfl ⟨m', hm'⟩ m' hm') hq_pos.le).trans
          ((han_expected_rank_le hT hTS.le Q m' J).trans
            ((avg_expectedSubsetRank_eq_of_priv hpriv J m' m).symm ▸
              avg_expectedSubsetRank_le hTS.le Q m J))
      rw [← hins, expectedStackedRank_insert_eq Q hcorr hmJ, ← hJ_card, ← geomSum_step hq_ne]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hJ_ne
      have hI_sing : I = {m} := by rw [← hins, hJ_ne]; rfl
      subst hI_sing; obtain rfl : n = 1 := by simpa using hI_card.symm
      rw [expectedStackedRank_singleton_eq Q hcorr m, pow_one, mul_div_cancel_right₀ _ hq_ne]

private lemma converse_step_squeeze {S T M Lw Lq : ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F] (hT : 1 ≤ T) (hTS : T < S)
    {Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K}
    (hcorr : ∀ m f, (Q m f).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ T_set : Finset (Fin S), T_set.card = T → ∀ m m' qT,
      (feasibleFactors (linearQueryConstructor Q) m T_set qT).card =
        (feasibleFactors (linearQueryConstructor Q) m' T_set qT).card)
    {J : Finset (Fin M)} {m m' : Fin M} (hmJ : m ∉ J) (hm' : m' ∈ J)
    (hins : expectedStackedRank Q m (insert m J) =
      (Lw : ℝ) * (1 - ((T : ℝ) / (S : ℝ)) ^ (J.card + 1)) / (1 - (T : ℝ) / (S : ℝ))) :
    expectedStackedRank Q m' J =
        (Lw : ℝ) * (1 - ((T : ℝ) / (S : ℝ)) ^ J.card) / (1 - (T : ℝ) / (S : ℝ)) ∧
      (∀ f : F, ((Q m' f).stackedSubmatrix J).rank =
        ∑ j : Fin S, ((Q m' f).serverSubmatrix j J).rank) ∧
      (∀ f : F, ∀ T_set : Finset (Fin S), T_set.card = T →
        ((Q m f).stackedSubmatrix J).rank = ((Q m f).subsetSubmatrix T_set J).rank) := by
  set q : ℝ := (T : ℝ) / (S : ℝ)
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hT) hS_pos
  have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr ((div_lt_one hS_pos).mpr (by exact_mod_cast hTS))).ne'
  have hJ_eq_q : expectedStackedRank Q m J = q * ((Lw : ℝ) * (1 - q ^ J.card) / (1 - q)) := by
    rw [expectedStackedRank_insert_eq Q hcorr hmJ, ← geomSum_step h1q_ne] at hins; linarith
  have h1 := mul_le_mul_of_nonneg_left
    (expectedStackedRank_ge_geomSum hT hTS Q hcorr hpriv J ⟨m', hm'⟩ m' hm') hq_pos.le
  have h2 := han_expected_rank_le hT hTS.le Q m' J
  have hpriv_avg := avg_expectedSubsetRank_eq_of_priv hpriv J m' m
  have h3 := avg_expectedSubsetRank_le hTS.le Q m J
  have hq_eq : q * expectedStackedRank Q m' J = q * ((Lw : ℝ) * (1 - q ^ J.card) / (1 - q)) :=
    le_antisymm (h2.trans ((hpriv_avg ▸ h3).trans_eq hJ_eq_q)) h1
  exact ⟨(mul_right_inj' hq_pos.ne').mp hq_eq,
    (han_expected_rank_eq_iff hT hTS Q m' J).mp
      (le_antisymm ((hpriv_avg ▸ h3).trans_eq (hJ_eq_q.trans hq_eq.symm)) h2),
    (avg_expectedSubsetRank_eq_iff hTS.le Q m J).mp
      (le_antisymm h3 (hJ_eq_q.le.trans (h1.trans (h2.trans_eq hpriv_avg))))⟩

/-- **Sun–Jafar Linear PIR Converse — Download Rate Upper Bound**. -/
theorem downloadRate_le_colludingCapacity
    {S T M Lw Lq : ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hTS : T < S) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ m f, (Q m f).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ T_set : Finset (Fin S), T_set.card = T →
      ∀ (m m' : Fin M) (qT : T_set → (Fin M → Matrix (Fin Lq) (Fin Lw) K)),
        (feasibleFactors (linearQueryConstructor Q) m T_set qT).card =
          (feasibleFactors (linearQueryConstructor Q) m' T_set qT).card)
    (m : Fin M) :
    downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) ≤ colludingCapacity S T M := by
  have hgeom := expectedStackedRank_ge_geomSum hT hTS Q hcorr hpriv Finset.univ
    ⟨m, Finset.mem_univ m⟩ m (Finset.mem_univ m)
  rw [Finset.card_univ, Fintype.card_fin] at hgeom
  have hq_lt : (T : ℝ) / (S : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hTS)
  have hdenom_pos : 0 < (Lw : ℝ) * (1 - ((T : ℝ) / (S : ℝ)) ^ M) / (1 - (T : ℝ) / (S : ℝ)) :=
    div_pos (mul_pos (Nat.cast_pos.mpr hLw)
      (sub_pos.mpr (pow_lt_one₀ (by positivity) hq_lt (by omega))))
      (sub_pos.mpr hq_lt)
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg Lw) hdenom_pos
    (hgeom.trans (expectedStackedRank_univ_le_sum Q m))).trans_eq
    (div_geomSum_eq_colludingCapacity S T M Lw hM hT hTS hLw)

/-- **Repaired Theorem 5 — Necessary and Sufficient Conditions for Colluding PIR Capacity**. -/
theorem forall_downloadRate_eq_colludingCapacity_iff
    {S T M Lw Lq : ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hTS : T < S) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ m f, (Q m f).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ T_set : Finset (Fin S), T_set.card = T →
      ∀ (m m' : Fin M) (qT : T_set → (Fin M → Matrix (Fin Lq) (Fin Lw) K)),
        (feasibleFactors (linearQueryConstructor Q) m T_set qT).card =
          (feasibleFactors (linearQueryConstructor Q) m' T_set qT).card) :
    (∀ m : Fin M,
      downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) = colludingCapacity S T M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesRepairedColludingCapacityRankCondition T m := by
  classical
  set q : ℝ := (T : ℝ) / (S : ℝ)
  have hq_lt : q < 1 := (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hTS)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hLw_pos : (0 : ℝ) < (Lw : ℝ) := Nat.cast_pos.mpr hLw
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdenom_pos : 0 < (Lw : ℝ) * (1 - q ^ M) / (1 - q) :=
    div_pos (mul_pos hLw_pos (sub_pos.mpr (pow_lt_one₀ (by positivity) hq_lt (by omega)))) h1q_pos
  have hcap_eq := div_geomSum_eq_colludingCapacity S T M Lw hM hT hTS hLw
  constructor
  · intro hrate
    have huniv : ∀ m : Fin M, expectedStackedRank Q m Finset.univ =
      (Lw : ℝ) * (1 - q ^ M) / (1 - q) ∧
        ∀ f : F, ((Q m f).stackedSubmatrix Finset.univ).rank =
          ∑ j : Fin S, ((Q m f).serverSubmatrix j Finset.univ).rank := by
      intro m
      have hgeom := expectedStackedRank_ge_geomSum hT hTS Q hcorr hpriv Finset.univ
        ⟨m, Finset.mem_univ m⟩ m (Finset.mem_univ m)
      rw [Finset.card_univ, Fintype.card_fin] at hgeom
      have hsum_pos : 0 < ∑ j : Fin S, expectedServerDownloadRank Q m j :=
        hdenom_pos.trans_le (hgeom.trans (expectedStackedRank_univ_le_sum Q m))
      have hrate_m := hrate m
      rw [downloadRate_def, ← hcap_eq, div_eq_div_iff hsum_pos.ne' hdenom_pos.ne'] at hrate_m
      have hsum_eq : (∑ j : Fin S, expectedServerDownloadRank Q m j) =
          (Lw : ℝ) * (1 - q ^ M) / (1 - q) := (mul_right_injective₀ hLw_pos.ne' hrate_m).symm
      have h1 := le_antisymm ((expectedStackedRank_univ_le_sum Q m).trans_eq hsum_eq) hgeom
      refine ⟨h1, fun f ↦ ?_⟩
      have h2 : expectedStackedRank Q m Finset.univ =
        ∑ j : Fin S, expectedServerDownloadRank Q m j :=
        h1.trans hsum_eq.symm
      unfold expectedStackedRank at h2
      simp_rw [expectedServerDownloadRank_def] at h2
      rw [← Finset.sum_div, Finset.sum_comm, div_left_inj₀ hF_pos.ne'] at h2
      have hpt := (Finset.sum_eq_sum_iff_of_le fun f' _ ↦ ?_).mp h2 f (Finset.mem_univ f)
      · exact_mod_cast hpt
      · have hsub := (Q m f').rank_subsetSubmatrix_le_sum Finset.univ Finset.univ
        rw [(Q m f').rank_subsetSubmatrix_univ Finset.univ] at hsub; exact_mod_cast hsub
    have hdown : ∀ d : ℕ, ∀ I : Finset (Fin M), 1 ≤ I.card → I.card = M - d → ∀ m' ∈ I,
        expectedStackedRank Q m' I = (Lw : ℝ) * (1 - q ^ I.card) / (1 - q) ∧
        ∀ f : F, ((Q m' f).stackedSubmatrix I).rank =
          ∑ j : Fin S, ((Q m' f).serverSubmatrix j I).rank := by
      intro d; induction d with
      | zero =>
        intro I _ hcard m' _
        obtain rfl : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hcard)
        simpa using huniv m'
      | succ d ih =>
        intro J hJ1 hJcard m' hm'
        obtain ⟨m, _, hmJ⟩ : ∃ m ∈ (Finset.univ : Finset (Fin M)), m ∉ J := by
          by_contra hall; push Not at hall
          have := Finset.card_le_card (Finset.subset_iff.mpr hall); simp at this; omega
        have hIH := ih (insert m J) (by rw [Finset.card_insert_of_notMem hmJ]; omega)
          (by rw [Finset.card_insert_of_notMem hmJ]; omega) m (Finset.mem_insert_self m J)
        rw [Finset.card_insert_of_notMem hmJ] at hIH
        have hsq := converse_step_squeeze hT hTS hcorr hpriv hmJ hm' hIH.1
        exact ⟨hsq.1, hsq.2.1⟩
    intro m f; refine ⟨?_, ?_⟩
    · rw [forall_compl_subset_compl_singleton_iff (P := fun I ↦ ((Q m f).stackedSubmatrix I).rank =
        ∑ j : Fin S, ((Q m f).serverSubmatrix j I).rank) m]
      intro I hm
      exact (hdown (M - I.card) I (Finset.card_pos.mpr ⟨m, hm⟩)
        (by have := Finset.card_le_univ I; simp at this; omega) m hm).2 f
    · by_cases hM1 : M = 1
      · intro T_set _
        rw [show ({m}ᶜ : Finset (Fin M)) = ∅ by
          rw [← Finset.card_eq_zero, Finset.card_compl, Fintype.card_fin, Finset.card_singleton,
            hM1]]
        have h0 : ∀ {A : Type} [Fintype A]
            (M₀ : Matrix A (LinearPIRQuery.SubsetCol (∅ : Finset (Fin M)) Lw) K), M₀.rank = 0 :=
          fun M₀ ↦ by
            have := M₀.rank_le_card_width
            have : Fintype.card (LinearPIRQuery.SubsetCol (∅ : Finset (Fin M)) Lw) = 0 :=
              Fintype.card_eq_zero
            omega
        exact (h0 ((Q m f).stackedSubmatrix ∅)).trans (h0 ((Q m f).subsetSubmatrix T_set ∅)).symm
      · let J := ({m}ᶜ : Finset (Fin M))
        have hJcard : J.card = M - 1 := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
        obtain ⟨m', hm'⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
        have hins := (huniv m).1; rw [← Finset.insert_compl_self m] at hins
        change expectedStackedRank Q m (insert m J) = _ at hins
        conv_rhs at hins => rw [show M = J.card + 1 by omega]
        exact (converse_step_squeeze hT hTS hcorr hpriv (by simp [J]) hm' hins).2.2 f
  · intro hrep
    have hup : ∀ k : ℕ, 1 ≤ k → k ≤ M → ∀ I : Finset (Fin M), I.card = k → ∀ m ∈ I,
        expectedStackedRank Q m I = (Lw : ℝ) * (1 - q ^ k) / (1 - q) := by
      intro k; induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro _ hkM I hIcard m hm
        by_cases hk0 : k = 0
        · subst hk0
          have hI_sing : I = {m} := by
            rw [← Finset.insert_erase hm, show I.erase m = ∅ by
              rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hm, hIcard]]; rfl
          subst hI_sing
          rw [expectedStackedRank_singleton_eq Q hcorr m, pow_one,
            mul_div_cancel_right₀ _ h1q_pos.ne']
        · let J := I.erase m; have hmJ : m ∉ J := Finset.notMem_erase m I
          have hJcard : J.card = k := by rw [Finset.card_erase_of_mem hm, hIcard]; omega
          obtain ⟨m', hm'⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
          have hJ_sub : J ⊆ ({m}ᶜ : Finset (Fin M)) := fun x hx ↦
            Finset.mem_compl.mpr fun hEq ↦ hmJ (Finset.mem_singleton.mp hEq ▸ hx)
          have havg_eq : (∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T),
              expectedSubsetRank Q m T_set J) / (Nat.choose S T : ℝ) = expectedStackedRank Q m J :=
            (avg_expectedSubsetRank_eq_iff hTS.le Q m J).mpr fun f T_set hT_set ↦
              (Q m f).rank_subsetSubmatrix_eq_of_subset_cols T_set hJ_sub
                ((hrep m f).2 T_set hT_set)
          have hhan_eq : (∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T),
              expectedSubsetRank Q m' T_set J) / (Nat.choose S T : ℝ) =
              q * expectedStackedRank Q m' J :=
            (han_expected_rank_eq_iff hT hTS Q m' J).mpr fun f ↦
              (forall_compl_subset_compl_singleton_iff (P := fun I' ↦
                ((Q m' f).stackedSubmatrix I').rank =
                  ∑ j : Fin S, ((Q m' f).serverSubmatrix j I').rank) m').mp (hrep m' f).1 J hm'
          have hJ_eq : expectedStackedRank Q m J = q * ((Lw : ℝ) * (1 - q ^ k) / (1 - q)) := by
            rw [← havg_eq, ← avg_expectedSubsetRank_eq_of_priv hpriv J m' m, hhan_eq,
              ih (Nat.pos_of_ne_zero hk0) (by omega) J hJcard m' hm']
          rw [← Finset.insert_erase hm, expectedStackedRank_insert_eq Q hcorr hmJ, hJ_eq,
            geomSum_step h1q_pos.ne']
    intro m
    have hsum_eq : (∑ j : Fin S, expectedServerDownloadRank Q m j) =
      expectedStackedRank Q m Finset.univ := by
      unfold expectedStackedRank
      simp_rw [expectedServerDownloadRank_def]
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [(forall_compl_subset_compl_singleton_iff (P :=
        fun I' ↦ ((Q m f).stackedSubmatrix I').rank =
        ∑ j : Fin S, ((Q m f).serverSubmatrix j I').rank) m).mp (hrep m f).1
        Finset.univ (Finset.mem_univ m), Nat.cast_sum]
    rw [downloadRate_def, hsum_eq, hup M hM le_rfl Finset.univ (by simp) m (Finset.mem_univ m),
      hcap_eq]

end ColludingCapacityConverse

/-! ## Repaired Lemma 4 (Basic PIR, $T = 1$) -/

section RepairedLemma4

private lemma card_feasibleFactors_one_eq_of_single {M S Lw Lq : ℕ} {F K : Type*}
    [Fintype F] [DecidableEq K] {Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K}
    (hpriv : ∀ (j : Fin S) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) :
    ∀ T_set : Finset (Fin S), T_set.card = 1 →
      ∀ (m m' : Fin M) (qT : T_set → (Fin M → Matrix (Fin Lq) (Fin Lw) K)),
        (feasibleFactors (linearQueryConstructor Q) m T_set qT).card =
          (feasibleFactors (linearQueryConstructor Q) m' T_set qT).card := by
  intro T_set hT_set m m' qT; rcases Finset.card_eq_one.mp hT_set with ⟨j, rfl⟩
  have hsing : ∀ m₀, feasibleFactors (linearQueryConstructor Q) m₀ {j} qT =
      feasibleFactorsSingle (linearQueryConstructor Q) m₀ j
        (qT ⟨j, Finset.mem_singleton_self j⟩) := fun m₀ ↦ by
    ext f; simp only [mem_feasibleFactors_iff, mem_feasibleFactorsSingle_iff]
    exact ⟨fun h ↦ congr_fun h ⟨j, Finset.mem_singleton_self j⟩,
      fun h ↦ funext fun ⟨j', hj'⟩ ↦ Finset.mem_singleton.mp hj' ▸ h⟩
  rw [hsing m, hsing m']; exact hpriv j m m' (qT ⟨j, Finset.mem_singleton_self j⟩)

/-- **Repaired Lemma 4 — Basic PIR Download Rate Upper Bound**. -/
theorem downloadRate_le_robustCapacity
    {S M Lw Lq : ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 1 < S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ m f, (Q m f).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin S) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card)
    (m : Fin M) :
    downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) ≤ robustCapacity S M := by
  rw [← colludingCapacity_one S M]
  exact downloadRate_le_colludingCapacity hM le_rfl hS hLw Q hcorr
    (card_feasibleFactors_one_eq_of_single hpriv) m

/-- **Repaired Lemma 4 — Necessary and Sufficient Conditions for Basic PIR Capacity**. -/
theorem forall_downloadRate_eq_robustCapacity_iff
    {S M Lw Lq : ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 1 < S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ m f, (Q m f).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin S) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) :
    (∀ m : Fin M,
      downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) = robustCapacity S M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesRepairedBasicCapacityRankCondition m := by
  rw [← colludingCapacity_one S M,
    forall_downloadRate_eq_colludingCapacity_iff hM le_rfl hS hLw Q hcorr
      (card_feasibleFactors_one_eq_of_single hpriv)]
  exact forall₂_congr fun m f ↦ (Q m f).satisfiesRepairedColludingCapacityRankCondition_one_iff m

end RepairedLemma4

/-! ## Repaired Theorem 3 (Robust and Byzantine PIR) -/

section RepairedTheorem3

private lemma rank_restrictServers_stackedSubmatrix {N S M Lw Lq : ℕ} {R : Type*}
    [CommSemiring R] (Q : LinearPIRQuery N M Lw (fun _ ↦ Lq) R)
    {κ : Finset (Fin N)} (e : Fin S ≃ κ) (I : Finset (Fin M)) :
    ((Q.restrictServers e).stackedSubmatrix I).rank = (Q.subsetSubmatrix κ I).rank := by
  let rowE : LinearPIRQuery.StackedRow S (fun _ ↦ Lq) ≃
      LinearPIRQuery.SubsetRow (fun _ : Fin N ↦ Lq) κ :=
    { toFun := fun ⟨j, r⟩ ↦ ⟨e j, r⟩, invFun := fun ⟨j, r⟩ ↦ ⟨e.symm j, r⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  exact Matrix.rank_submatrix (Q.subsetSubmatrix κ I) rowE (Equiv.refl _)

private lemma sum_expectedServerDownloadRank_restrictServers {N S M Lw Lq : ℕ} {F K : Type*}
    [Fintype F] [CommSemiring K]
    (Q : Fin M → F → LinearPIRQuery N M Lw (fun _ ↦ Lq) K)
    {κ : Finset (Fin N)} (e : Fin S ≃ κ) (m : Fin M) :
    (∑ j : Fin S, expectedServerDownloadRank (fun m' f ↦ (Q m' f).restrictServers e) m j) =
      ∑ j ∈ κ, expectedServerDownloadRank Q m j := by
  rw [← Finset.sum_coe_sort κ]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma priv_restrictServers {N S M Lw Lq : ℕ} {F K : Type*} [Fintype F] [DecidableEq K]
    {Q : Fin M → F → LinearPIRQuery N M Lw (fun _ ↦ Lq) K}
    (hpriv : ∀ (j : Fin N) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card)
    {κ : Finset (Fin N)} (e : Fin S ≃ κ)
    (j : Fin S) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K) :
    (feasibleFactorsSingle
      (linearQueryConstructor (fun m₁ f ↦ (Q m₁ f).restrictServers e)) m j qj).card =
      (feasibleFactorsSingle
        (linearQueryConstructor (fun m₁ f ↦ (Q m₁ f).restrictServers e)) m' j qj).card := by
  have h (m₀ : Fin M) : feasibleFactorsSingle
      (linearQueryConstructor (fun m₁ f ↦ (Q m₁ f).restrictServers e)) m₀ j qj =
      feasibleFactorsSingle (linearQueryConstructor Q) m₀ (e j).1 qj := by
    ext f; simp only [mem_feasibleFactorsSingle_iff, singleQuery_apply]; rfl
  rw [h m, h m']; exact hpriv (e j).1 m m' qj

/-- **Subset-to-Full Interference Rank Equivalence (`2 ≤ S ≤ N`)**. -/
theorem forall_subsetSubmatrix_compl_rank_eq_iff_stackedSubmatrix
    {N S M Lw : ℕ} {ℓN : Fin N → ℕ} {K : Type*} [Field K]
    (hS : 2 ≤ S) (hSN : S ≤ N) (Q_real : LinearPIRQuery N M Lw ℓN K) (m : Fin M) :
    (∀ κ : Finset (Fin N), κ.card = S → ∀ j ∈ κ,
        (Q_real.subsetSubmatrix κ ({m}ᶜ)).rank = (Q_real.serverSubmatrix j ({m}ᶜ)).rank) ↔
      ∀ j : Fin N,
        (Q_real.stackedSubmatrix ({m}ᶜ)).rank = (Q_real.serverSubmatrix j ({m}ᶜ)).rank := by
  classical
  let I : Finset (Fin M) := ({m}ᶜ : Finset (Fin M))
  constructor
  · intro hsub
    have hrow_eq (j₁ j₂ : Fin N) : Q_real.rowSpace {j₁} I = Q_real.rowSpace {j₂} I := by
      by_cases hj : j₁ = j₂
      · subst hj; rfl
      · obtain ⟨κ', hκ'_sub, hκ'_card⟩ := Finset.exists_subset_card_eq (by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hj]; omega :
          S - 2 ≤ (Finset.univ \ ({j₁, j₂} : Finset (Fin N))).card)
        have hj₁_not : j₁ ∉ κ' := fun h ↦
          (Finset.mem_sdiff.mp (hκ'_sub h)).2 (Finset.mem_insert_self j₁ {j₂})
        have hj₂_not : j₂ ∉ κ' := fun h ↦ (Finset.mem_sdiff.mp (hκ'_sub h)).2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂))
        let κ : Finset (Fin N) := insert j₁ (insert j₂ κ')
        have hj₁_ins : j₁ ∉ insert j₂ κ' := by
          rw [Finset.mem_insert]; rintro (rfl | h) <;> [exact hj rfl; exact hj₁_not h]
        have hκ_card : κ.card = S := by
          rw [Finset.card_insert_of_notMem hj₁_ins, Finset.card_insert_of_notMem hj₂_not,
            hκ'_card]; omega
        have hsp (j : Fin N) (hj_mem : j ∈ κ) : Q_real.rowSpace {j} I = Q_real.rowSpace κ I := by
          refine Submodule.eq_of_le_of_finrank_eq
            (Q_real.rowSpace_mono (Finset.singleton_subset_iff.mpr hj_mem) I) ?_
          rw [Q_real.finrank_rowSpace_eq_rank, Q_real.finrank_rowSpace_eq_rank,
            Q_real.rank_subsetSubmatrix_singleton_eq_server]
          exact (hsub κ hκ_card j hj_mem).symm
        exact (hsp j₁ (Finset.mem_insert_self j₁ _)).trans
          (hsp j₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self j₂ κ'))).symm
    intro j; have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hfull : Q_real.rowSpace Finset.univ I = Q_real.rowSpace {j} I := by
      rw [Q_real.rowSpace_eq_iSup_singleton,
        iSup_congr fun j' ↦ by simp only [Finset.mem_univ, iSup_pos]; exact hrow_eq j' j,
        iSup_const]
    have hfin := congr_arg
      (fun V : Submodule K (LinearPIRQuery.SubsetCol I Lw → K) ↦ Module.finrank K V) hfull
    rwa [Q_real.finrank_rowSpace_eq_rank, Q_real.finrank_rowSpace_eq_rank,
      Q_real.rank_subsetSubmatrix_univ, Q_real.rank_subsetSubmatrix_singleton_eq_server] at hfin
  · intro hall κ _ j hj
    exact le_antisymm ((Q_real.rank_subsetSubmatrix_le_rank_stackedSubmatrix κ I).trans_eq (hall j))
      (Q_real.rank_serverSubmatrix_le_rank_subsetSubmatrix hj I)

private lemma restrictServers_satisfiesRepairedBasicCapacityRankCondition_iff
    {N S M Lw Lq : ℕ} {K : Type*} [Field K]
    (Q_real : LinearPIRQuery N M Lw (fun _ ↦ Lq) K) {κ : Finset (Fin N)} (e : Fin S ≃ κ) (m : Fin M)
      :
    (Q_real.restrictServers e).SatisfiesRepairedBasicCapacityRankCondition m ↔
      (∀ j ∈ κ, (Q_real.subsetSubmatrix κ ({m}ᶜ)).rank = (Q_real.serverSubmatrix j ({m}ᶜ)).rank) ∧
      ∀ I_bar : Finset (Fin M), I_bar ⊆ ({m}ᶜ : Finset (Fin M)) →
        (Q_real.subsetSubmatrix κ (I_barᶜ)).rank =
          ∑ j ∈ κ, (Q_real.serverSubmatrix j (I_barᶜ)).rank := by
  have hsrv : ∀ j' I, ((Q_real.restrictServers e).serverSubmatrix j' I).rank =
      (Q_real.serverSubmatrix (e j').1 I).rank := fun _ _ ↦ rfl
  rw [LinearPIRQuery.satisfiesRepairedBasicCapacityRankCondition_iff]
  refine and_congr ?_ (forall₂_congr fun I_bar _ ↦ ?_)
  · simp_rw [rank_restrictServers_stackedSubmatrix, hsrv]
    exact ⟨fun h j hj ↦ by simpa using h (e.symm ⟨j, hj⟩), fun h j' ↦ h (e j').1 (e j').2⟩
  · simp_rw [rank_restrictServers_stackedSubmatrix, hsrv]
    rw [← Finset.sum_coe_sort κ,
      Fintype.sum_equiv e _ (fun j : κ ↦ (Q_real.serverSubmatrix j.1 (I_barᶜ)).rank) fun _ ↦ rfl]

/-- **Repaired Theorem 3 — Robust PIR Subset Download Rate Upper Bound**. -/
theorem robust_subset_downloadRate_le_robustCapacity
    {S U M Lw Lq : ℕ} {F K : Type*} [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + U) M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + U)) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card)
    (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ) (m : Fin M) :
    downloadRate (Lw : ℝ)
      (expectedServerDownloadRank (fun m' f ↦ (Q m' f).restrictServers e) m) ≤ robustCapacity S M :=
  downloadRate_le_robustCapacity (by omega : 1 < S) hM hLw
    (fun m' f ↦ (Q m' f).restrictServers e) (fun m' f ↦ hcorr m' f κ e)
    (priv_restrictServers hpriv e) m

/-- **Repaired Theorem 3 — Necessary and Sufficient Conditions for Robust PIR Capacity**. -/
theorem forall_robust_subset_downloadRate_eq_robustCapacity_iff
    {S U M Lw Lq : ℕ} {F K : Type*} [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + U) M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + U)) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) :
    (∀ (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ) (m : Fin M),
      downloadRate (Lw : ℝ)
        (expectedServerDownloadRank (fun m' f ↦ (Q m' f).restrictServers e) m) =
          robustCapacity S M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesRepairedRobustCapacityRankCondition m := by
  have hsub_iff :
      (∀ (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ) (m : Fin M),
        downloadRate (Lw : ℝ)
          (expectedServerDownloadRank (fun m' f ↦ (Q m' f).restrictServers e) m) =
          robustCapacity S M) ↔
        ∀ (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ) (m : Fin M) (f : F),
          ((Q m f).restrictServers e).SatisfiesRepairedBasicCapacityRankCondition m :=
    forall₂_congr fun κ e ↦ forall_downloadRate_eq_robustCapacity_iff (by omega : 1 < S) hM hLw
      (fun m' f ↦ (Q m' f).restrictServers e) (fun m' f ↦ hcorr m' f κ e)
      (priv_restrictServers hpriv e)
  rw [hsub_iff, show (∀ (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ) (m : Fin M) (f : F),
      ((Q m f).restrictServers e).SatisfiesRepairedBasicCapacityRankCondition m) ↔
      ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ),
        ((Q m f).restrictServers e).SatisfiesRepairedBasicCapacityRankCondition m by tauto]
  refine forall₂_congr fun m f ↦ ?_
  simp_rw [restrictServers_satisfiesRepairedBasicCapacityRankCondition_iff]
  let P (κ : Finset (Fin (S + U))) : Prop :=
    (∀ j ∈ κ, ((Q m f).subsetSubmatrix κ ({m}ᶜ)).rank = ((Q m f).serverSubmatrix j ({m}ᶜ)).rank) ∧
      ∀ I_bar : Finset (Fin M), I_bar ⊆ ({m}ᶜ : Finset (Fin M)) →
        ((Q m f).subsetSubmatrix κ (I_barᶜ)).rank =
          ∑ j ∈ κ, ((Q m f).serverSubmatrix j (I_barᶜ)).rank
  have hcard_equiv : (∀ (κ : Finset (Fin (S + U))) (_ : Fin S ≃ κ), P κ) ↔
      ∀ κ : Finset (Fin (S + U)), κ.card = S → P κ :=
    ⟨fun h κ hκ ↦ h κ (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hκ, Fintype.card_fin])).symm,
     fun h κ e ↦ h κ
       (by rw [← Fintype.card_coe]; exact (Fintype.card_congr e).symm.trans (Fintype.card_fin S))⟩
  change (∀ (κ : Finset (Fin (S + U))) (_ : Fin S ≃ κ), P κ) ↔ _ ∧ _
  rw [hcard_equiv]; dsimp only [P]; simp_rw [imp_and, forall_and]
  exact and_congr_left' (forall_subsetSubmatrix_compl_rank_eq_iff_stackedSubmatrix
    hS (Nat.le_add_right S U) (Q m f) m)

private lemma sum_univ_eq_avg_subset_sum {N S : ℕ} (hS : 1 ≤ S) (hSN : S ≤ N) (g : Fin N → ℝ) :
    (∑ j : Fin N, g j) = ((N : ℝ) / (S : ℝ)) *
      ((∑ κ ∈ Finset.univ.filter (fun A : Finset (Fin N) ↦ A.card = S), ∑ j ∈ κ, g j) /
        (Nat.choose N S : ℝ)) := by
  classical
  let 𝓕 := Finset.univ.filter (fun A : Finset (Fin N) ↦ A.card = S)
  have hbij (j : Fin N) :
      (𝓕.filter (fun κ ↦ j ∈ κ)).card = ((Finset.univ.erase j).powersetCard (S - 1)).card :=
    Finset.card_nbij (fun κ ↦ κ.erase j)
      (fun κ hκ ↦ Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
          by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp (Finset.mem_coe.mp hκ)).2,
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hκ)).1).2]⟩))
      (fun κ₁ hκ₁ κ₂ hκ₂ hEq ↦ by
        dsimp only at hEq
        rw [← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_coe.mp hκ₁)).2,
          ← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_coe.mp hκ₂)).2, hEq])
      (fun A hA ↦ by
        rw [Finset.mem_coe, Finset.mem_powersetCard] at hA
        have hjA : j ∉ A := fun h ↦ (Finset.mem_erase.mp (hA.1 h)).1 rfl
        exact ⟨insert j A, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [Finset.card_insert_of_notMem hjA, hA.2]; omega⟩,
          Finset.mem_insert_self j A⟩), Finset.erase_insert hjA⟩)
  have hdouble : (∑ κ ∈ 𝓕, ∑ j ∈ κ, g j) =
      (Nat.choose (N - 1) (S - 1) : ℝ) * ∑ j : Fin N, g j := by
    calc ∑ κ ∈ 𝓕, ∑ j ∈ κ, g j
        = ∑ κ ∈ 𝓕, ∑ j : Fin N, if j ∈ κ then g j else 0 :=
          Finset.sum_congr rfl fun κ _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ j : Fin N, ∑ κ ∈ 𝓕, if j ∈ κ then g j else 0 := Finset.sum_comm
      _ = ∑ j : Fin N, ((𝓕.filter (fun κ ↦ j ∈ κ)).card : ℝ) * g j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j : Fin N, (Nat.choose (N - 1) (S - 1) : ℝ) * g j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hbij j, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin]
      _ = (Nat.choose (N - 1) (S - 1) : ℝ) * ∑ j : Fin N, g j := (Finset.mul_sum _ _ _).symm
  have hbin : (N : ℝ) * (Nat.choose (N - 1) (S - 1) : ℝ) = (Nat.choose N S : ℝ) * (S : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (S - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel hS] at h; exact_mod_cast h
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hCNS_ne : (Nat.choose N S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hSN).ne'
  rw [hdouble]; field_simp; linear_combination (∑ j, g j) * hbin.symm

private lemma subset_sum_expectedServerDownloadRank_ge {S U M Lw Lq : ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F] (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + U) M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + U)) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card)
    (m : Fin M) {κ : Finset (Fin (S + U))} (hκ : κ.card = S) :
    (Lw : ℝ) / robustCapacity S M ≤ ∑ j ∈ κ, expectedServerDownloadRank Q m j := by
  let e : Fin S ≃ κ := (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hκ, Fintype.card_fin])).symm
  have hrate_κ := robust_subset_downloadRate_le_robustCapacity hS hM hLw Q hcorr hpriv κ e m
  rw [downloadRate_def, sum_expectedServerDownloadRank_restrictServers] at hrate_κ
  have hcap_pos : 0 < robustCapacity S M := by
    rw [← colludingCapacity_one S M]; exact colludingCapacity_pos (by omega : 1 < S) hM
  have hsum_pos : 0 < ∑ j ∈ κ, expectedServerDownloadRank Q m j := by
    have hgeom := expectedStackedRank_ge_geomSum le_rfl (by omega : 1 < S)
      (fun m' f ↦ (Q m' f).restrictServers e) (fun m' f ↦ hcorr m' f κ e)
      (card_feasibleFactors_one_eq_of_single (priv_restrictServers hpriv e))
      Finset.univ ⟨m, Finset.mem_univ m⟩ m (Finset.mem_univ m)
    simp only [Nat.cast_one, Finset.card_univ, Fintype.card_fin] at hgeom
    have hq_lt : (1 : ℝ) / (S : ℝ) < 1 :=
      (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast (by omega : 1 < S))
    have hgeom_pos : 0 < (Lw : ℝ) * (1 - ((1 : ℝ) / (S : ℝ)) ^ M) / (1 - (1 : ℝ) / (S : ℝ)) :=
      div_pos (mul_pos (Nat.cast_pos.mpr hLw)
        (sub_pos.mpr (pow_lt_one₀ (by positivity) hq_lt (by omega)))) (sub_pos.mpr hq_lt)
    exact hgeom_pos.trans_le (hgeom.trans
      ((expectedStackedRank_univ_le_sum (fun m' f ↦ (Q m' f).restrictServers e) m).trans_eq
        (sum_expectedServerDownloadRank_restrictServers Q e m)))
  have h1 := (div_le_iff₀ hsum_pos).mp hrate_κ
  rw [mul_comm] at h1; exact (div_le_iff₀ hcap_pos).mpr h1

private lemma div_byzantine_denom_eq (S B M Lw : ℕ) (hS : 0 < S) (hLw : 0 < Lw)
    (hcap : 0 < robustCapacity S M) :
    (Lw : ℝ) / (((((S + 2 * B : ℕ) : ℝ) / (S : ℝ))) * ((Lw : ℝ) / robustCapacity S M)) =
      byzantineCapacity S B M := by
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hLw_ne : (Lw : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hLw.ne'
  have hcast : ((S + 2 * B : ℕ) : ℝ) = (S : ℝ) + 2 * (B : ℝ) := by push_cast; ring
  rw [byzantineCapacity_def, hcast]; field_simp [hLw_ne, hcap.ne', hS_ne]

/-- **Repaired Theorem 3 — Byzantine PIR Download Rate Upper Bound**. -/
theorem byzantine_downloadRate_le_byzantineCapacity
    {S B M Lw Lq : ℕ} {F K : Type*} [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + 2 * B) M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + 2 * B))) (e : Fin S ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + 2 * B)) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card)
    (m : Fin M) :
    downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) ≤ byzantineCapacity S B M := by
  classical
  let N := S + 2 * B; let 𝓕 := Finset.univ.filter (fun A : Finset (Fin N) ↦ A.card = S)
  let C_denom : ℝ := (Lw : ℝ) / robustCapacity S M
  have hLw_pos : (0 : ℝ) < (Lw : ℝ) := Nat.cast_pos.mpr hLw
  have hcap_pos : 0 < robustCapacity S M := by
    rw [← colludingCapacity_one S M]; exact colludingCapacity_pos (by omega : 1 < S) hM
  have hCNS_pos : (0 : ℝ) < (Nat.choose N S : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right S (2 * B)))
  have havg_ge : C_denom ≤
    (∑ κ ∈ 𝓕, ∑ j ∈ κ, expectedServerDownloadRank Q m j) / (Nat.choose N S : ℝ) := by
    rw [le_div_iff₀ hCNS_pos, mul_comm, show (Nat.choose N S : ℝ) * C_denom = ∑ _κ ∈ 𝓕, C_denom by
      rw [Finset.sum_const, card_filter_card_eq, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun κ hκ ↦
      subset_sum_expectedServerDownloadRank_ge hS hM hLw Q hcorr hpriv m (Finset.mem_filter.mp hκ).2
  have htot_ge : ((N : ℝ) / (S : ℝ)) * C_denom ≤ ∑ j : Fin N, expectedServerDownloadRank Q m j := by
    rw [sum_univ_eq_avg_subset_sum (by omega : 1 ≤ S) (Nat.le_add_right S (2 * B))
      (expectedServerDownloadRank Q m)]
    exact mul_le_mul_of_nonneg_left havg_ge (by positivity)
  exact (div_le_div_of_nonneg_left hLw_pos.le (by positivity) htot_ge).trans_eq
    (div_byzantine_denom_eq S B M Lw (by omega) hLw hcap_pos)

/-- **Repaired Theorem 3 — Necessary and Sufficient Conditions for Byzantine PIR Capacity**. -/
theorem forall_byzantine_downloadRate_eq_byzantineCapacity_iff
    {S B M Lw Lq : ℕ} {F K : Type*} [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + 2 * B) M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + 2 * B))) (e : Fin S ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + 2 * B)) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) :
    (∀ m : Fin M,
      downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) = byzantineCapacity S B M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesRepairedByzantineCapacityRankCondition m := by
  classical
  let N := S + 2 * B; let 𝓕 := Finset.univ.filter (fun A : Finset (Fin N) ↦ A.card = S)
  let C_denom : ℝ := (Lw : ℝ) / robustCapacity S M
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLw_pos : (0 : ℝ) < (Lw : ℝ) := Nat.cast_pos.mpr hLw
  have hcap_pos : 0 < robustCapacity S M := by
    rw [← colludingCapacity_one S M]; exact colludingCapacity_pos (by omega : 1 < S) hM
  have hC_pos : 0 < C_denom := div_pos hLw_pos hcap_pos
  have hCNS_pos : (0 : ℝ) < (Nat.choose N S : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right S (2 * B)))
  have hbyz_eq := div_byzantine_denom_eq S B M Lw (by omega) hLw hcap_pos
  have hsub_ge (m : Fin M) (κ : Finset (Fin N)) (hκ : κ ∈ 𝓕) :
      C_denom ≤ ∑ j ∈ κ, expectedServerDownloadRank Q m j :=
    subset_sum_expectedServerDownloadRank_ge hS hM hLw Q hcorr hpriv m (Finset.mem_filter.mp hκ).2
  have hrate_iff :
      (∀ m : Fin M, downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) =
        byzantineCapacity S B M) ↔
        ∀ (κ : Finset (Fin N)) (e : Fin S ≃ κ) (m : Fin M),
          downloadRate (Lw : ℝ)
            (expectedServerDownloadRank (fun m' f ↦ (Q m' f).restrictServers e) m) =
            robustCapacity S M := by
    constructor
    · intro hbyz κ e m
      have hκ_mem : κ ∈ 𝓕 := Finset.mem_filter.mpr ⟨Finset.mem_univ κ, by
        rw [← Fintype.card_coe]; exact (Fintype.card_congr e).symm.trans (Fintype.card_fin S)⟩
      have hm := hbyz m
      have htot_pos : 0 < ∑ j : Fin N, expectedServerDownloadRank Q m j :=
        (lt_of_lt_of_le hC_pos (hsub_ge m κ hκ_mem)).trans_le
          (Finset.sum_le_univ_sum_of_nonneg fun j ↦ expectedServerDownloadRank_nonneg Q m j)
      rw [downloadRate_def, ← hbyz_eq, div_eq_div_iff htot_pos.ne' (by positivity)] at hm
      have htot_eq : (∑ j : Fin N, expectedServerDownloadRank Q m j) =
        ((N : ℝ) / (S : ℝ)) * C_denom :=
        (mul_right_injective₀ hLw_pos.ne' hm).symm
      rw [sum_univ_eq_avg_subset_sum (by omega : 1 ≤ S) (Nat.le_add_right S (2 * B))
        (expectedServerDownloadRank Q m)] at htot_eq
      change ((N : ℝ) / (S : ℝ)) * _ = ((N : ℝ) / (S : ℝ)) * C_denom at htot_eq
      have h1 := mul_right_injective₀ (div_pos hN_pos hS_pos).ne' htot_eq
      rw [div_eq_iff hCNS_pos.ne'] at h1
      have hsum_const : (∑ _κ' ∈ 𝓕, C_denom) = C_denom * (Nat.choose N S : ℝ) := by
        rw [Finset.sum_const, card_filter_card_eq, nsmul_eq_mul, mul_comm C_denom]
      have hκ_sum := (Finset.sum_eq_sum_iff_of_le (hsub_ge m)).mp
        (hsum_const.trans h1.symm) κ hκ_mem
      rw [downloadRate_def, sum_expectedServerDownloadRank_restrictServers, ← hκ_sum]
      exact (div_eq_iff (div_ne_zero hLw_pos.ne' hcap_pos.ne')).mpr
        (mul_div_cancel₀ (Lw : ℝ) hcap_pos.ne').symm
    · intro hsub m
      have havg_eq : (∑ κ ∈ 𝓕, ∑ j ∈ κ, expectedServerDownloadRank Q m j) = ∑ _κ ∈ 𝓕, C_denom := by
        refine Finset.sum_congr rfl fun κ hκ ↦ ?_
        let e : Fin S ≃ κ := (Fintype.equivOfCardEq
          (by rw [Fintype.card_coe, (Finset.mem_filter.mp hκ).2, Fintype.card_fin])).symm
        have hrate_κ := hsub κ e m
        rw [downloadRate_def, sum_expectedServerDownloadRank_restrictServers] at hrate_κ
        have hmul := (div_eq_iff (lt_of_lt_of_le hC_pos (hsub_ge m κ hκ)).ne').mp hrate_κ
        exact eq_div_of_mul_eq hcap_pos.ne' (mul_comm (robustCapacity S M) _ ▸ hmul.symm)
      rw [downloadRate_def, sum_univ_eq_avg_subset_sum (by omega : 1 ≤ S)
          (Nat.le_add_right S (2 * B)) (expectedServerDownloadRank Q m),
        havg_eq, Finset.sum_const, card_filter_card_eq, nsmul_eq_mul,
        mul_comm (Nat.choose N S : ℝ) C_denom, mul_div_cancel_right₀ _ hCNS_pos.ne', hbyz_eq]
  rw [hrate_iff]
  exact forall_robust_subset_downloadRate_eq_robustCapacity_iff hS hM hLw Q hcorr hpriv

end RepairedTheorem3

/-! ## Literal Necessity Corollaries (Lemma 4, Theorem 3, and Theorem 5) -/

section LiteralNecessity

/-- **Necessity of literal Theorem 5**: achieving colluding PIR capacity
$\mathcal{C}_{\mathrm{Col}}(S, T, M)$ across all messages implies
`SatisfiesColludingCapacityRankCondition` for every $(m, f)$. -/
theorem satisfiesColludingCapacityRankCondition_of_forall_downloadRate_eq
    {S T M Lw Lq : ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hTS : T < S) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ m f, (Q m f).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ T_set : Finset (Fin S), T_set.card = T →
      ∀ (m m' : Fin M) (qT : T_set → (Fin M → Matrix (Fin Lq) (Fin Lw) K)),
        (feasibleFactors (linearQueryConstructor Q) m T_set qT).card =
          (feasibleFactors (linearQueryConstructor Q) m' T_set qT).card)
    (hrate : ∀ m : Fin M,
      downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) = colludingCapacity S T M)
    (m : Fin M) (f : F) :
    (Q m f).SatisfiesColludingCapacityRankCondition T m :=
  ((forall_downloadRate_eq_colludingCapacity_iff hM hT hTS hLw Q hcorr hpriv).mp
    hrate m f).to_literal hTS.le

/-- **Necessity of literal Lemma 4**: achieving basic PIR capacity
$\mathcal{C}_{\mathrm{Rob}}(S, M)$ across all messages implies
`SatisfiesBasicCapacityRankCondition` for every $(m, f)$. -/
theorem satisfiesBasicCapacityRankCondition_of_forall_downloadRate_eq
    {S M Lw Lq : ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 1 < S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ m f, (Q m f).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin S) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card)
    (hrate : ∀ m : Fin M,
      downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) = robustCapacity S M)
    (m : Fin M) (f : F) :
    (Q m f).SatisfiesBasicCapacityRankCondition m :=
  ((forall_downloadRate_eq_robustCapacity_iff hS hM hLw Q hcorr hpriv).mp hrate m f).to_literal

/-- **Necessity of literal Theorem 3 (Robust PIR)**: achieving robust PIR capacity
$\mathcal{C}_{\mathrm{Rob}}(S, M)$ on every $S$-server subset implies
`SatisfiesRobustCapacityRankCondition` for every $(m, f)$. -/
theorem satisfiesRobustCapacityRankCondition_of_forall_downloadRate_eq
    {S U M Lw Lq : ℕ} {F K : Type*} [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + U) M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + U)) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card)
    (hrate : ∀ (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ) (m : Fin M),
      downloadRate (Lw : ℝ)
        (expectedServerDownloadRank (fun m' f ↦ (Q m' f).restrictServers e) m) =
          robustCapacity S M)
    (m : Fin M) (f : F) :
    (Q m f).SatisfiesRobustCapacityRankCondition m :=
  ((forall_robust_subset_downloadRate_eq_robustCapacity_iff hS hM hLw Q hcorr hpriv).mp
    hrate m f).to_literal

/-- **Necessity of literal Theorem 3 (Byzantine PIR)**: achieving Byzantine PIR capacity
$\mathcal{C}_{\mathrm{Byz}}(S, B, M)$ across all messages implies
`SatisfiesByzantineCapacityRankCondition` for every $(m, f)$. -/
theorem satisfiesByzantineCapacityRankCondition_of_forall_downloadRate_eq
    {S B M Lw Lq : ℕ} {F K : Type*} [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + 2 * B) M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + 2 * B))) (e : Fin S ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + 2 * B)) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card)
    (hrate : ∀ m : Fin M,
      downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) = byzantineCapacity S B M)
    (m : Fin M) (f : F) :
    (Q m f).SatisfiesByzantineCapacityRankCondition m :=
  ((forall_byzantine_downloadRate_eq_byzantineCapacity_iff hS hM hLw Q hcorr hpriv).mp
    hrate m f).to_literal

/-- **Robust PIR Full `(S + U)`-Server Download Rate Upper Bound** (corresponding to the
corrected full-denominator form of Eqs. (77)–(79), `arxiv.tex:695–697`): the full `(S + U)`-server
download rate is at most any `S`-subset download rate and hence at most
$\mathcal{C}_{\mathrm{Rob}}(S, M)$. -/
theorem robust_full_downloadRate_le_robustCapacity
    {S U M Lw Lq : ℕ} {F K : Type*} [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + U) M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + U)) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card)
    (m : Fin M) :
    downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) ≤ robustCapacity S M := by
  obtain ⟨κ, _, hκ⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (S + U)))) (n := S) (by simp)
  let e : Fin S ≃ κ := (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hκ, Fintype.card_fin])).symm
  have hcap_pos : 0 < robustCapacity S M := by
    rw [← colludingCapacity_one S M]; exact colludingCapacity_pos (by omega : 1 < S) hM
  have hsub_ge : (Lw : ℝ) / robustCapacity S M ≤ ∑ j ∈ κ, expectedServerDownloadRank Q m j :=
    subset_sum_expectedServerDownloadRank_ge hS hM hLw Q hcorr hpriv m hκ
  have hκ_pos : 0 < ∑ j ∈ κ, expectedServerDownloadRank Q m j :=
    (div_pos (Nat.cast_pos.mpr hLw) hcap_pos).trans_le hsub_ge
  have hrate_κ : (Lw : ℝ) / (∑ j ∈ κ, expectedServerDownloadRank Q m j) ≤ robustCapacity S M := by
    simpa [downloadRate_def, sum_expectedServerDownloadRank_restrictServers] using
      robust_subset_downloadRate_le_robustCapacity hS hM hLw Q hcorr hpriv κ e m
  exact (robustRate_le_of_subset_sum_le (expectedServerDownloadRank_nonneg Q m) hκ_pos hrate_κ).2

end LiteralNecessity

/-! ## Literal Theorem 3 Characterization under $U > 0$ and $B > 0$ (`1 ≤ S < N`) -/

section LiteralTheorem3

private lemma rank_restrictServersDep_stackedSubmatrix {N S M Lw : ℕ} {ℓ : Fin N → ℕ}
    {R : Type*} [CommSemiring R] (Q : LinearPIRQuery N M Lw ℓ R)
    {κ : Finset (Fin N)} (e : Fin S ≃ κ) (I : Finset (Fin M)) :
    ((Q.restrictServersDep e).stackedSubmatrix I).rank = (Q.subsetSubmatrix κ I).rank := by
  let rowE : LinearPIRQuery.StackedRow S (fun j ↦ ℓ (e j).1) ≃
      LinearPIRQuery.SubsetRow ℓ κ :=
    { toFun := fun ⟨j, r⟩ ↦ ⟨e j, r⟩
      invFun := fun ⟨j, r⟩ ↦ ⟨e.symm j, Fin.cast (by simp) r⟩
      left_inv := fun ⟨j, r⟩ ↦ by
        refine Sigma.ext (e.symm_apply_apply j) ?_
        exact (Fin.heq_ext_iff (by simp [e.symm_apply_apply j])).mpr rfl
      right_inv := fun ⟨j, r⟩ ↦ by
        refine Sigma.ext (e.apply_symm_apply j) ?_
        exact (Fin.heq_ext_iff (by simp [e.apply_symm_apply j])).mpr rfl }
  have hmat : (Q.restrictServersDep e).stackedSubmatrix I =
      (Q.subsetSubmatrix κ I).submatrix rowE (Equiv.refl _) := by
    ext ⟨j, r⟩ ⟨k, c⟩; rfl
  rw [hmat, Matrix.rank_submatrix]

private lemma rank_subsetSubmatrix_insert_eq_add_of_corr {N S M Lw : ℕ} {ℓ : Fin N → ℕ}
    {K : Type*} [Field K] (Q : LinearPIRQuery N M Lw ℓ K) {m : Fin M}
    (hcorr : ∀ (κ : Finset (Fin N)) (e : Fin S ≃ κ),
      (Q.restrictServersDep e).SatisfiesCorrectnessCondition m)
    {κ : Finset (Fin N)} (hκ : κ.card = S) {J : Finset (Fin M)} (hmJ : m ∉ J) :
    (Q.subsetSubmatrix κ (insert m J)).rank = Lw + (Q.subsetSubmatrix κ J).rank := by
  let e : Fin S ≃ κ := (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hκ, Fintype.card_fin])).symm
  have hins := (Q.restrictServersDep e).rank_stackedSubmatrix_insert_eq_add (hcorr κ e) hmJ
  rwa [rank_restrictServersDep_stackedSubmatrix, rank_restrictServersDep_stackedSubmatrix] at hins

private lemma forall_eq_of_forall_subset_sum_eq {N S : ℕ} (hS1 : 1 ≤ S) (hSN : S < N)
    (g : Fin N → ℕ) (C : ℕ)
    (hsum : ∀ κ : Finset (Fin N), κ.card = S → ∑ j ∈ κ, g j = C) :
    ∀ j : Fin N, g j = C / S := by
  have heq : ∀ j₁ j₂ : Fin N, g j₁ = g j₂ := by
    intro j₁ j₂
    by_cases hj : j₁ = j₂
    · subst hj; rfl
    · obtain ⟨κ', hκ'_sub, hκ'_card⟩ := Finset.exists_subset_card_eq (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_pair hj]; omega :
        S - 1 ≤ (Finset.univ \ ({j₁, j₂} : Finset (Fin N))).card)
      have hj₁ : j₁ ∉ κ' := fun h ↦
        (Finset.mem_sdiff.mp (hκ'_sub h)).2 (Finset.mem_insert_self j₁ {j₂})
      have hj₂ : j₂ ∉ κ' := fun h ↦ (Finset.mem_sdiff.mp (hκ'_sub h)).2
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂))
      have h1 := hsum (insert j₁ κ') (by rw [Finset.card_insert_of_notMem hj₁, hκ'_card]; omega)
      have h2 := hsum (insert j₂ κ') (by rw [Finset.card_insert_of_notMem hj₂, hκ'_card]; omega)
      rw [Finset.sum_insert hj₁] at h1
      rw [Finset.sum_insert hj₂] at h2
      omega
  obtain ⟨κ, _, hκ⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin N))) (n := S) (by simp; omega)
  intro j
  have hκ_sum := hsum κ hκ
  have hconst : ∑ i ∈ κ, g i = S * g j := by
    rw [Finset.sum_congr rfl fun i _ ↦ heq i j, Finset.sum_const, hκ, smul_eq_mul]
  rw [hconst] at hκ_sum
  rw [← hκ_sum, Nat.mul_div_right _ hS1]

private lemma serverSubmatrix_rank_const_of_single_priv {N M Lw : ℕ} {ℓ : Fin N → ℕ}
    {F K : Type*} [Field K] [DecidableEq K] [Fintype F]
    (Q : Fin M → F → LinearPIRQuery N M Lw ℓ K)
    (hpriv : ∀ (j : Fin N) (m m' : Fin M) (qj : Fin M → Matrix (Fin (ℓ j)) (Fin Lw) K),
      (Finset.univ.filter fun f : F ↦ (Q m f).block j = qj).card =
        (Finset.univ.filter fun f : F ↦ (Q m' f).block j = qj).card)
    {m₀ : Fin M} {J : Finset (Fin M)} {c : ℕ}
    (hm₀ : ∀ (f : F) (j : Fin N), ((Q m₀ f).serverSubmatrix j J).rank = c)
    (m : Fin M) (f : F) (j : Fin N) :
    ((Q m f).serverSubmatrix j J).rank = c := by
  let qj := (Q m f).block j
  have hpos : 0 < (Finset.univ.filter fun f' : F ↦ (Q m f').block j = qj).card :=
    Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, rfl⟩⟩
  rw [hpriv j m m₀ qj] at hpos
  obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp hpos
  have hblk : (Q m₀ f₀).block j = (Q m f).block j := (Finset.mem_filter.mp hf₀).2
  have hmat : (Q m f).serverSubmatrix j J = (Q m₀ f₀).serverSubmatrix j J := by
    ext r kc; simp [LinearPIRQuery.serverSubmatrix_apply, hblk]
  rw [hmat]
  exact hm₀ f₀ j

/-- **Literal Theorem 3 Implies Repaired Theorem 3 (`1 ≤ S < N`, Arbitrary `ℓ : Fin N → ℕ`)**:
Under the standing domain hypotheses $U > 0$ (robust PIR, $N = S + U$) or $B > 0$ (Byzantine PIR,
$N = S + 2B$) — i.e., $1 \le S < N$ — literal `SatisfiesAdversarialCapacityRankCondition S m`
together with $S$-subset correctness and single-server privacy automatically forces every server to
achieve the full stacked interference rank, implying
`SatisfiesRepairedAdversarialCapacityRankCondition S m`. -/
theorem literal_theorem3_implies_repaired_nonuniform
    {N S M Lw : ℕ} {ℓ : Fin N → ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F]
    (hS1 : 1 ≤ S) (hSN : S < N)
    (Q : Fin M → F → LinearPIRQuery N M Lw ℓ K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin N)) (e : Fin S ≃ κ),
      ((Q m f).restrictServersDep e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin N) (m m' : Fin M) (qj : Fin M → Matrix (Fin (ℓ j)) (Fin Lw) K),
      (Finset.univ.filter fun f : F ↦ (Q m f).block j = qj).card =
        (Finset.univ.filter fun f : F ↦ (Q m' f).block j = qj).card)
    (hlit : ∀ (m : Fin M) (f : F), (Q m f).SatisfiesAdversarialCapacityRankCondition S m)
    (m : Fin M) (f : F) :
    (Q m f).SatisfiesRepairedAdversarialCapacityRankCondition S m := by
  classical
  have hN_pos : 0 < N := by omega
  have hind : ∀ k : ℕ, ∀ J : Finset (Fin M), 1 ≤ J.card → J.card = k →
      ∃ c : ℕ, ∀ (m' : Fin M) (f' : F) (j : Fin N), ((Q m' f').serverSubmatrix j J).rank = c := by
    intro k
    induction k with
    | zero => intro J hJ1 hJ0; omega
    | succ k ih =>
      intro J _ hJcard
      obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
      let J' := J.erase m₀
      have hm₀J' : m₀ ∉ J' := Finset.notMem_erase m₀ J
      have hins : insert m₀ J' = J := Finset.insert_erase hm₀
      have hJ'card : J'.card = k := by rw [Finset.card_erase_of_mem hm₀, hJcard]; omega
      have hJ'_sub : J' ⊆ ({m₀}ᶜ : Finset (Fin M)) := fun x hx ↦
        Finset.mem_compl.mpr fun hEq ↦ hm₀J' (Finset.mem_singleton.mp hEq ▸ hx)
      have hsub_const : ∃ c_prev : ℕ, ∀ (f' : F) (κ : Finset (Fin N)), κ.card = S →
          ((Q m₀ f').subsetSubmatrix κ J').rank = c_prev := by
        by_cases hk0 : k = 0
        · refine ⟨0, fun f' κ _ ↦ ?_⟩
          have hJ'empty : J' = ∅ := Finset.card_eq_zero.mp (hJ'card.trans hk0)
          rw [hJ'empty]
          have := ((Q m₀ f').subsetSubmatrix κ ∅).rank_le_card_width
          have : Fintype.card (LinearPIRQuery.SubsetCol (∅ : Finset (Fin M)) Lw) = 0 :=
            Fintype.card_eq_zero
          omega
        · obtain ⟨c_prev, hc_prev⟩ := ih J' (by omega) hJ'card
          refine ⟨c_prev, fun f' κ hκ ↦ ?_⟩
          have hmax : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
          obtain ⟨j_star, _, hj_star⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin N))
            hmax (fun j : Fin N ↦ ((Q m₀ f').serverSubmatrix j ({m₀}ᶜ)).rank)
          have hstacked_eq : ((Q m₀ f').stackedSubmatrix ({m₀}ᶜ)).rank =
              ((Q m₀ f').subsetSubmatrix {j_star} ({m₀}ᶜ)).rank := by
            rw [(hlit m₀ f').1, hj_star,
              LinearPIRQuery.rank_subsetSubmatrix_singleton_eq_server]
          have hstacked_J' : ((Q m₀ f').stackedSubmatrix J').rank = c_prev := by
            rw [(Q m₀ f').rank_subsetSubmatrix_eq_of_subset_cols {j_star} hJ'_sub hstacked_eq,
              LinearPIRQuery.rank_subsetSubmatrix_singleton_eq_server, hc_prev m₀ f' j_star]
          obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by rw [hκ]; exact hS1)
          exact le_antisymm
            (((Q m₀ f').rank_subsetSubmatrix_le_rank_stackedSubmatrix κ J').trans_eq hstacked_J')
            ((hc_prev m₀ f' j₀).symm.trans_le
              ((Q m₀ f').rank_serverSubmatrix_le_rank_subsetSubmatrix hj₀ J'))
      rcases hsub_const with ⟨c_prev, hc_prev⟩
      refine ⟨(Lw + c_prev) / S, fun m' f' j ↦ ?_⟩
      refine serverSubmatrix_rank_const_of_single_priv Q hpriv (m₀ := m₀) (J := J)
        (fun f₀ j₀ ↦ ?_) m' f' j
      refine forall_eq_of_forall_subset_sum_eq hS1 hSN
        (fun i ↦ ((Q m₀ f₀).serverSubmatrix i J).rank) (Lw + c_prev) (fun κ hκ ↦ ?_) j₀
      have hJc_sub : Jᶜ ⊆ ({m₀}ᶜ : Finset (Fin M)) := by
        rw [Finset.compl_subset_compl, Finset.singleton_subset_iff]
        exact hm₀
      have hadd := (hlit m₀ f₀).2 κ hκ (Jᶜ) hJc_sub
      rw [compl_compl] at hadd
      rw [← hadd, ← hins,
        rank_subsetSubmatrix_insert_eq_add_of_corr (Q m₀ f₀) (hcorr m₀ f₀) hκ hm₀J',
        hc_prev f₀ κ hκ]
  refine ⟨fun j ↦ ?_, (hlit m f).2⟩
  by_cases hM1 : M = 1
  · have hcompl_empty : ({m}ᶜ : Finset (Fin M)) = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_compl, Fintype.card_fin, Finset.card_singleton, hM1]
    rw [hcompl_empty]
    have h0 : ∀ {A : Type} [Fintype A]
        (M₀ : Matrix A (LinearPIRQuery.SubsetCol (∅ : Finset (Fin M)) Lw) K), M₀.rank = 0 :=
      fun M₀ ↦ by
        have := M₀.rank_le_card_width
        have : Fintype.card (LinearPIRQuery.SubsetCol (∅ : Finset (Fin M)) Lw) = 0 :=
          Fintype.card_eq_zero
        omega
    exact (h0 ((Q m f).stackedSubmatrix ∅)).trans (h0 ((Q m f).serverSubmatrix j ∅)).symm
  · have hM_pos : 1 ≤ M := Fin.pos m
    have hcompl_card : 1 ≤ ({m}ᶜ : Finset (Fin M)).card := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]; omega
    obtain ⟨c, hc⟩ := hind ({m}ᶜ : Finset (Fin M)).card ({m}ᶜ) hcompl_card rfl
    rw [(hlit m f).1]
    have hsup_eq :
        (Finset.univ.sup fun j' : Fin N ↦ ((Q m f).serverSubmatrix j' ({m}ᶜ)).rank) = c := by
      rw [Finset.sup_congr rfl fun j' _ ↦ hc m f j']
      exact Finset.sup_const ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ c
    rw [hsup_eq, hc m f j]

/-- **Literal Theorem 3 Implies Repaired Theorem 3 (`1 ≤ S < N`, Uniform Row Height `Lq`)**. -/
theorem literal_theorem3_implies_repaired
    {N S M Lw Lq : ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F]
    (hS1 : 1 ≤ S) (hSN : S < N)
    (Q : Fin M → F → LinearPIRQuery N M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin N)) (e : Fin S ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin N) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card)
    (hlit : ∀ (m : Fin M) (f : F), (Q m f).SatisfiesAdversarialCapacityRankCondition S m)
    (m : Fin M) (f : F) :
    (Q m f).SatisfiesRepairedAdversarialCapacityRankCondition S m :=
  literal_theorem3_implies_repaired_nonuniform hS1 hSN Q hcorr hpriv hlit m f

/-- **Literal Theorem 3 — Necessary and Sufficient Conditions for Robust PIR Capacity (`0 < U`)**:
Under the paper's standing hypothesis $U > 0$ (`arxiv.tex:179`), literal
`SatisfiesRobustCapacityRankCondition` (Eqs. (80)–(81), `arxiv.tex:708–712`) is both necessary
and sufficient (`↔`) for achieving $\mathcal{C}_{\mathrm{Rob}}(S, M)$ on every $S$-server subset. -/
theorem forall_robust_subset_downloadRate_eq_robustCapacity_iff_literal
    {S U M Lw Lq : ℕ} {F K : Type*} [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hU : 0 < U) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + U) M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + U)) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) :
    (∀ (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ) (m : Fin M),
      downloadRate (Lw : ℝ)
        (expectedServerDownloadRank (fun m' f ↦ (Q m' f).restrictServers e) m) =
          robustCapacity S M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesRobustCapacityRankCondition m := by
  rw [forall_robust_subset_downloadRate_eq_robustCapacity_iff hS hM hLw Q hcorr hpriv]
  exact ⟨fun h m f ↦ (h m f).to_literal,
    literal_theorem3_implies_repaired (by omega : 1 ≤ S) (by omega : S < S + U) Q hcorr hpriv⟩

/-- **Literal Theorem 3 — Necessary and Sufficient Conditions for Byzantine PIR Capacity
(`0 < B`)**:
Under the paper's standing hypothesis $B > 0$ (`arxiv.tex:180`), literal
`SatisfiesByzantineCapacityRankCondition` (Eqs. (85)–(86), `arxiv.tex:729–733`) is both necessary
and sufficient (`↔`) for achieving $\mathcal{C}_{\mathrm{Byz}}(S, B, M)$. -/
theorem forall_byzantine_downloadRate_eq_byzantineCapacity_iff_literal
    {S B M Lw Lq : ℕ} {F K : Type*} [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hB : 0 < B) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + 2 * B) M Lw (fun _ ↦ Lq) K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + 2 * B))) (e : Fin S ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + 2 * B)) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) :
    (∀ m : Fin M,
      downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) = byzantineCapacity S B M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesByzantineCapacityRankCondition m := by
  rw [forall_byzantine_downloadRate_eq_byzantineCapacity_iff hS hM hLw Q hcorr hpriv]
  exact ⟨fun h m f ↦ (h m f).to_literal,
    literal_theorem3_implies_repaired (by omega : 1 ≤ S) (by omega : S < S + 2 * B) Q hcorr hpriv⟩

end LiteralTheorem3

end Papers.arxiv_2511_06003
