module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   "$(\ell,δ)$-Diversity: Linkage-Robustness via a Composition Theorem", arXiv:2506.18405 (v2),
   https://arxiv.org/abs/2506.18405. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Entropy
public import Papers.arxiv_2506_18405.GreedyGeneralize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Order.Partition.Finpartition
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Equal-Block Generalization and Utility Bounds Under Independence

This module formalizes the equal-block contiguous generalization strategy (`Generalize-Ind`) and
equivalence-class utility lower and upper bounds when the quasi-identifier and sensitive-attribute
random variables are independent in `arXiv:2506.18405v2` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.18405».minMarginalScale`,
  `Papers.«arxiv-2506.18405».minMarginalScale_nonneg`,
  `Papers.«arxiv-2506.18405».minMarginalScale_le_one`,
  `Papers.«arxiv-2506.18405».minMarginalScale_uniform`: scaled minimum quasi-identifier marginal
  $\theta := |\mathcal{Q}| \cdot \min_{\mathbf{q} \in \mathcal{Q}} P_{\mathbf{Q}}(\mathbf{q})$.
* `Papers.«arxiv-2506.18405».generalizeIndDivisible`,
  `Papers.«arxiv-2506.18405».card_mem_generalizeIndDivisible`,
  `Papers.«arxiv-2506.18405».lem_lower_divisible`,
  `Papers.«arxiv-2506.18405».remark_uniform_lower_divisible`,
  `Papers.«arxiv-2506.18405».cor_lower_divisible`: equal-block generalization and global optimality
  under independence and divisibility $\lfloor \theta p_\ell / p \rfloor \mid |\mathcal{Q}|$.
* `Papers.«arxiv-2506.18405».repairedBlockSize_bounds`,
  `Papers.«arxiv-2506.18405».generalizeInd`,
  `Papers.«arxiv-2506.18405».lem_lower_repaired`,
  `Papers.«arxiv-2506.18405».cor_lower_repaired`: unconditional integer-block generalization
  achieving $|\mathcal{Q}| / \lceil |\mathcal{Q}| p / p_\ell \rceil$ globally across all
  admissible partitions under uniform $P_{\mathbf{Q}}$.
* `Papers.«arxiv-2506.18405».not_exists_admissible_card_eq_floor_counterexample`,
  `Papers.«arxiv-2506.18405».exists_utility_witness_fin6_fin3`: full-support `Fin 5 × Fin 3`
  non-divisible floor counterexample and joint non-vacuity witness on `Fin 6 × Fin 3`.

## Source correspondence

* `approx-anon.tex` (`sec:utility`, `alg:generalize-ind`, `eq:gen-ind`, `lem:lower`, `remark:1`,
  `cor:lower`) in `arXiv:2506.18405v2`.
-/

public section

namespace Papers.arxiv_2506_18405

open scoped BigOperators ENNReal

/-! ### Scaled minimum quasi-identifier marginal and product marginals -/

/-- Scaled minimum quasi-identifier marginal parameter
$\theta := |\mathcal{Q}| \cdot \min_{\mathbf{q} \in \mathcal{Q}} P_{\mathbf{Q}}(\mathbf{q})$. -/
noncomputable def minMarginalScale {Q S : Type*} [Fintype Q] [Nonempty Q]
    (P : PMF (Q × S)) : ℝ :=
  (Fintype.card Q : ℝ) *
    Finset.univ.inf' Finset.univ_nonempty fun q ↦ ((P.map Prod.fst) q).toReal

/-- Definitional expansion of `minMarginalScale`. -/
lemma minMarginalScale_def {Q S : Type*} [Fintype Q] [Nonempty Q] (P : PMF (Q × S)) :
    minMarginalScale P = (Fintype.card Q : ℝ) *
      Finset.univ.inf' Finset.univ_nonempty fun q ↦ ((P.map Prod.fst) q).toReal := by
  rfl

/-- `minMarginalScale P` is nonnegative. -/
lemma minMarginalScale_nonneg {Q S : Type*} [Fintype Q] [Nonempty Q] (P : PMF (Q × S)) :
    0 ≤ minMarginalScale P := by
  rw [minMarginalScale_def]
  exact mul_nonneg (Nat.cast_nonneg _)
    (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ ENNReal.toReal_nonneg)

/-- `minMarginalScale P` is bounded above by `1`. -/
lemma minMarginalScale_le_one {Q S : Type*} [Fintype Q] [Nonempty Q] (P : PMF (Q × S)) :
    minMarginalScale P ≤ 1 := by
  rw [minMarginalScale_def]
  calc (Fintype.card Q : ℝ) *
        Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ((P.map Prod.fst) q).toReal)
      = ∑ _q : Q, Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ((P.map Prod.fst) q).toReal) := by
        simp [nsmul_eq_mul]
    _ ≤ ∑ q : Q, ((P.map Prod.fst) q).toReal :=
        Finset.sum_le_sum fun q hq ↦ Finset.inf'_le _ hq
    _ = 1 := PMF.sum_toReal_eq_one (P.map Prod.fst)

/-- Under a uniform quasi-identifier marginal $P_{\mathbf{Q}} = \mathrm{Unif}(\mathcal{Q})$,
`minMarginalScale P = 1`. -/
theorem minMarginalScale_uniform {Q S : Type*} [Fintype Q] [Nonempty Q]
    {P : PMF (Q × S)} (hunif : P.map Prod.fst = PMF.uniformFintype Q) :
    minMarginalScale P = 1 := by
  rw [minMarginalScale_def, hunif, show (fun q : Q ↦ ((PMF.uniformFintype Q) q).toReal) =
    fun _ ↦ ((Fintype.card Q : ℝ))⁻¹ by ext q; simp [ENNReal.toReal_inv], Finset.inf'_const]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private lemma map_fst_prod {Q S : Type*} (μ : PMF Q) (ν : PMF S) :
    (μ.prod ν).map Prod.fst = μ := by
  rw [PMF.map_fst_eq_iff]; intro q; simp [ENNReal.tsum_mul_left, ν.tsum_coe]

private lemma map_snd_prod {Q S : Type*} (μ : PMF Q) (ν : PMF S) :
    (μ.prod ν).map Prod.snd = ν := by
  rw [PMF.map_snd_eq_iff]; intro s; simp [ENNReal.tsum_mul_right, μ.tsum_coe]

private lemma classJointProb_eq_of_prod {Q S : Type*} (μ : PMF Q) (ν : PMF S)
    (qbar : Finset Q) (s : S) :
    classJointProb (μ.prod ν) qbar s = (∑ q ∈ qbar, (μ q).toReal) * (ν s).toReal := by
  rw [classJointProb_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [PMF.prod_apply, ENNReal.toReal_mul]

private lemma card_heavySensAttrs_ge_of_indep_card {Q S : Type*} [Fintype Q] [Nonempty Q]
    [Fintype S] {P : PMF (Q × S)} (hindep : P = (P.map Prod.fst).prod (P.map Prod.snd))
    {l : ℕ} {p : ℝ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) {qbar : Finset Q}
    (hcard : (Fintype.card Q : ℝ) * p ≤
      (qbar.card : ℝ) * (minMarginalScale P * sortedMarginalProb P l)) :
    l ≤ (heavySensAttrs P p qbar).card := by
  rw [← card_topLSensAttrs P l hl₂]
  refine Finset.card_le_card fun s hs ↦ ?_
  rw [mem_heavySensAttrs_iff, show classJointProb P qbar s =
      (∑ q ∈ qbar, ((P.map Prod.fst) q).toReal) * ((P.map Prod.snd) s).toReal by
    conv_lhs => rw [hindep]; exact classJointProb_eq_of_prod _ _ qbar s]
  have hMpos : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : ∀ q : Q, minMarginalScale P / (Fintype.card Q : ℝ) ≤ ((P.map Prod.fst) q).toReal :=
    fun q ↦ by rw [minMarginalScale_def, mul_div_cancel_left₀ _ hMpos.ne']
               exact Finset.inf'_le _ (Finset.mem_univ q)
  have hsum : (qbar.card : ℝ) * (minMarginalScale P / (Fintype.card Q : ℝ)) ≤
      ∑ q ∈ qbar, ((P.map Prod.fst) q).toReal := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum fun q (_ : q ∈ qbar) ↦ hdiv q
  have hmul := mul_le_mul hsum (sortedMarginalProb_le_of_mem_topLSensAttrs P hl₁ hl₂ hs)
    (sortedMarginalProb_nonneg P l) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  refine le_trans ?_ hmul
  calc p = ((Fintype.card Q : ℝ) * p) / (Fintype.card Q : ℝ) :=
        (mul_div_cancel_left₀ p hMpos.ne').symm
    _ ≤ ((qbar.card : ℝ) * (minMarginalScale P * sortedMarginalProb P l)) /
          (Fintype.card Q : ℝ) := div_le_div_of_nonneg_right hcard hMpos.le
    _ = (qbar.card : ℝ) * (minMarginalScale P / (Fintype.card Q : ℝ)) *
          sortedMarginalProb P l := by ring

private lemma card_part_ge_of_uniform_admissible {Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] [Fintype S] {P : PMF (Q × S)}
    (hunifProd : P = (PMF.uniformFintype Q).prod (P.map Prod.snd))
    {l : ℕ} {p : ℝ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S)
    {Qbar : Finpartition (Finset.univ : Finset Q)} (hadm : IsAdmissiblePartition P l p Qbar)
    {qbar : Finset Q} (hqbar : qbar ∈ Qbar.parts) :
    (Fintype.card Q : ℝ) * p / sortedMarginalProb P l ≤ (qbar.card : ℝ) := by
  by_contra hlt; replace hlt := not_le.mp hlt
  have hMpos : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hpl_pos : 0 < sortedMarginalProb P l := by
    by_contra hnp
    rw [le_antisymm (not_lt.mp hnp) (sortedMarginalProb_nonneg P l), div_zero] at hlt
    exact (not_lt_of_ge (Nat.cast_nonneg qbar.card)) hlt
  have hprod_lt : (qbar.card : ℝ) / (Fintype.card Q : ℝ) * sortedMarginalProb P l < p := by
    rw [lt_div_iff₀ hpl_pos] at hlt
    calc (qbar.card : ℝ) / (Fintype.card Q : ℝ) * sortedMarginalProb P l
        = ((qbar.card : ℝ) * sortedMarginalProb P l) / (Fintype.card Q : ℝ) := by ring
      _ < ((Fintype.card Q : ℝ) * p) / (Fintype.card Q : ℝ) := div_lt_div_of_pos_right hlt hMpos
      _ = p := mul_div_cancel_left₀ p hMpos.ne'
  have hsub : (heavySensAttrs P p qbar).map (sortedMarginalEquiv P).symm.toEmbedding ⊆
      Finset.univ.filter fun i : Fin (Fintype.card S) ↦ i.val < l - 1 := by
    intro i hi
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_heavySensAttrs_iff] at hi
    obtain ⟨s, hs, rfl⟩ := hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    have hidx : (⟨l - 1, by omega⟩ : Fin (Fintype.card S)) ≤ (sortedMarginalEquiv P).symm s :=
      Fin.mk_le_mk.mpr (not_lt.mp hge)
    have hs_le : ((P.map Prod.snd) s).toReal ≤ sortedMarginalProb P l := by
      rw [sortedMarginalProb_of_mem P hl₁ hl₂]
      simpa [sortedMarginalTuple_apply_eq_equiv] using sortedMarginalTuple_antitone P hidx
    have hprob : classJointProb P qbar s =
        (qbar.card : ℝ) / (Fintype.card Q : ℝ) * ((P.map Prod.snd) s).toReal := by
      conv_lhs => rw [hunifProd]; rw [classJointProb_eq_of_prod]
      simp [ENNReal.toReal_inv, div_eq_mul_inv]
    have hle := mul_le_mul_of_nonneg_left hs_le (div_nonneg (Nat.cast_nonneg qbar.card) hMpos.le)
    linarith
  have h1 : (heavySensAttrs P p qbar).card ≤
      (Finset.univ.filter fun i : Fin (Fintype.card S) ↦ i.val < l - 1).card := by
    rw [← Finset.card_map (sortedMarginalEquiv P).symm.toEmbedding]; exact Finset.card_le_card hsub
  have h2 : (Finset.univ.filter fun i : Fin (Fintype.card S) ↦ i.val < l - 1).card ≤ l - 1 := by
    simpa using Finset.card_le_card_of_injOn Fin.val
      (fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hi).2))
      fun _ _ _ _ h ↦ Fin.ext h
  exact absurd (isAdmissiblePartition_iff.mp hadm qbar hqbar) (by omega)

/-! ### Divisible regime of `Generalize-Ind` -/

/-- Equal-size contiguous block partition `Generalize-Ind` in the divisible regime
$\lfloor \theta p_\ell / p \rfloor \mid |\mathcal{Q}|$, partitioning `Q` into
$K = \lfloor \theta p_\ell / p \rfloor$ contiguous classes of equal size $|\mathcal{Q}| / K$. -/
noncomputable def generalizeIndDivisible {Q S : Type*} [Fintype Q] [LinearOrder Q] [Nonempty Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ)
    (hK₁ : 1 ≤ ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊)
    (hKdvd : ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊ ∣ Fintype.card Q) :
    Finpartition (Finset.univ : Finset Q) :=
  equalBlockPartition Q (Fintype.card Q / ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊)
    (Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hKdvd) hK₁)

/-- Definitional expansion of `generalizeIndDivisible`. -/
lemma generalizeIndDivisible_def {Q S : Type*} [Fintype Q] [LinearOrder Q] [Nonempty Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ)
    (hK₁ : 1 ≤ ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊)
    (hKdvd : ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊ ∣ Fintype.card Q) :
    generalizeIndDivisible P l p hK₁ hKdvd =
      equalBlockPartition Q (Fintype.card Q / ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊)
        (Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hKdvd) hK₁) := by
  rfl

/-- Every equivalence class of `generalizeIndDivisible` has equal cardinality
$|\mathcal{Q}| / \lfloor \theta p_\ell / p \rfloor$. -/
theorem card_mem_generalizeIndDivisible {Q S : Type*} [Fintype Q] [LinearOrder Q] [Nonempty Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ)
    (hK₁ : 1 ≤ ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊)
    (hKdvd : ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊ ∣ Fintype.card Q)
    {qbar : Finset Q} (hqbar : qbar ∈ (generalizeIndDivisible P l p hK₁ hKdvd).parts) :
    qbar.card = Fintype.card Q / ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊ := by
  have hT₁ := Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hKdvd) hK₁
  rw [generalizeIndDivisible_def] at hqbar
  exact ((equalBlockPartition_spec hT₁ (Nat.div_le_self _ _)).2.2 qbar hqbar).2
    (by rw [Nat.div_div_self hKdvd Fintype.card_ne_zero]; exact (Nat.mul_div_cancel' hKdvd).symm)

/-- Under independent quasi-identifiers and sensitive attributes
$P_{\mathbf{Q}, S} = P_{\mathbf{Q}} \cdot P_S$ in the divisible regime
$\lfloor \theta p_\ell / p \rfloor \mid |\mathcal{Q}|$, `generalizeIndDivisible` is contiguous,
admissible, and produces $\lfloor \theta p_\ell / p \rfloor$ equivalence classes, providing the
same lower bound for `greedyGeneralize`. -/
theorem lem_lower_divisible {Q S : Type*} [Fintype Q] [LinearOrder Q] [Nonempty Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ)
    (hindep : P = (P.map Prod.fst).prod (P.map Prod.snd))
    (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) (hp₀ : 0 < p) (hp₁ : p ≤ sortedMarginalProb P l)
    (hK₁ : 1 ≤ ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊)
    (hKdvd : ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊ ∣ Fintype.card Q) :
    IsContiguousPartition (generalizeIndDivisible P l p hK₁ hKdvd) ∧
      IsAdmissiblePartition P l p (generalizeIndDivisible P l p hK₁ hKdvd) ∧
      (generalizeIndDivisible P l p hK₁ hKdvd).parts.card =
        ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊ ∧
      ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊ ≤
        (greedyGeneralize P l p).parts.card := by
  let K := ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊
  have hspec := equalBlockPartition_spec (Q := Q)
    (Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hKdvd) hK₁) (Nat.div_le_self _ _)
  have hcard : (generalizeIndDivisible P l p hK₁ hKdvd).parts.card = K := by
    rw [generalizeIndDivisible_def]
    exact hspec.2.1.trans (Nat.div_div_self hKdvd Fintype.card_ne_zero)
  have hcont : IsContiguousPartition (generalizeIndDivisible P l p hK₁ hKdvd) := by
    rw [generalizeIndDivisible_def]; exact hspec.1
  have hadm : IsAdmissiblePartition P l p (generalizeIndDivisible P l p hK₁ hKdvd) := by
    rw [isAdmissiblePartition_iff]; intro qbar hqbar
    apply card_heavySensAttrs_ge_of_indep_card hindep hl₁ hl₂
    rw [card_mem_generalizeIndDivisible P l p hK₁ hKdvd hqbar]
    have hKT : (K : ℝ) * ((Fintype.card Q / K : ℕ) : ℝ) = Fintype.card Q := by
      exact_mod_cast Nat.mul_div_cancel' hKdvd
    have hKp : (K : ℝ) * p ≤ minMarginalScale P * sortedMarginalProb P l :=
      (le_div_iff₀ hp₀).mp (Nat.floor_le (div_nonneg
        (mul_nonneg (minMarginalScale_nonneg P) (sortedMarginalProb_nonneg P l)) hp₀.le))
    calc (Fintype.card Q : ℝ) * p = ((Fintype.card Q / K : ℕ) : ℝ) * ((K : ℝ) * p) := by
          rw [← hKT]; ring
      _ ≤ ((Fintype.card Q / K : ℕ) : ℝ) * (minMarginalScale P * sortedMarginalProb P l) :=
          mul_le_mul_of_nonneg_left hKp (Nat.cast_nonneg _)
  exact ⟨hcont, hadm, hcard, by
    have hopt := prop_greedy_optimal P l p hl₁ hl₂ hp₁ _ hadm hcont
    rwa [hcard] at hopt⟩

/-- Positivity of $\lfloor \theta p_\ell / p \rfloor$ from uniform $P_{\mathbf{Q}}$ and
$\lfloor p_\ell / p \rfloor \mid |\mathcal{Q}|$. -/
lemma one_le_floor_of_uniform_dvd {Q S : Type*} [Fintype Q] [Nonempty Q] [Fintype S]
    {P : PMF (Q × S)} {l : ℕ} {p : ℝ} (hunif : P.map Prod.fst = PMF.uniformFintype Q)
    (hdvd : ⌊sortedMarginalProb P l / p⌋₊ ∣ Fintype.card Q) :
    1 ≤ ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊ := by
  rw [minMarginalScale_uniform hunif, one_mul]
  exact Nat.pos_of_dvd_of_pos hdvd Fintype.card_pos

/-- Transport of $\lfloor p_\ell / p \rfloor \mid |\mathcal{Q}|$ across
`minMarginalScale_uniform`. -/
lemma dvd_card_of_uniform_dvd {Q S : Type*} [Fintype Q] [Nonempty Q] [Fintype S]
    {P : PMF (Q × S)} {l : ℕ} {p : ℝ} (hunif : P.map Prod.fst = PMF.uniformFintype Q)
    (hdvd : ⌊sortedMarginalProb P l / p⌋₊ ∣ Fintype.card Q) :
    ⌊minMarginalScale P * sortedMarginalProb P l / p⌋₊ ∣ Fintype.card Q := by
  rwa [minMarginalScale_uniform hunif, one_mul]

/-- When the quasi-identifier marginal $P_{\mathbf{Q}}$ is uniform and
$\lfloor p_\ell / p \rfloor \mid |\mathcal{Q}|$, `generalizeIndDivisible` constructs at least
$\lfloor p_\ell / p \rfloor$ equivalence classes. -/
theorem remark_uniform_lower_divisible {Q S : Type*} [Fintype Q] [LinearOrder Q] [Nonempty Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ)
    (hunif : P.map Prod.fst = PMF.uniformFintype Q)
    (hdvd : ⌊sortedMarginalProb P l / p⌋₊ ∣ Fintype.card Q) :
    ⌊sortedMarginalProb P l / p⌋₊ ≤
      (generalizeIndDivisible P l p (one_le_floor_of_uniform_dvd hunif hdvd)
        (dvd_card_of_uniform_dvd hunif hdvd)).parts.card := by
  have hK₁ := one_le_floor_of_uniform_dvd hunif hdvd
  have hKdvd := dvd_card_of_uniform_dvd hunif hdvd
  have hcard := (equalBlockPartition_spec (Q := Q)
    (Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hKdvd) hK₁) (Nat.div_le_self _ _)).2.1.trans
    (Nat.div_div_self hKdvd Fintype.card_ne_zero)
  rw [generalizeIndDivisible_def, hcard, minMarginalScale_uniform hunif, one_mul]

/-- Projection identity $P_{\mathbf{Q}} = \mathrm{Unif}(\mathcal{Q})$ for a uniform-marginal
product distribution. -/
lemma map_fst_eq_uniform_of_prod {Q S : Type*} [Fintype Q] [Nonempty Q]
    {P : PMF (Q × S)} (hunifProd : P = (PMF.uniformFintype Q).prod (P.map Prod.snd)) :
    P.map Prod.fst = PMF.uniformFintype Q := by
  conv_lhs => rw [hunifProd]; exact map_fst_prod _ _

/-- When $P_{\mathbf{Q}, S} = P_{\mathbf{Q}} \cdot P_S$ with uniform $P_{\mathbf{Q}}$ and
$\lfloor p_\ell / p \rfloor \mid |\mathcal{Q}|$, `generalizeIndDivisible` constructs
$\lfloor p_\ell / p \rfloor$ admissible equivalence classes and maximizes `Qbar.parts.card`
across all admissible partitions of `Q` (without requiring contiguity). -/
theorem cor_lower_divisible {Q S : Type*} [Fintype Q] [LinearOrder Q] [Nonempty Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ)
    (hunifProd : P = (PMF.uniformFintype Q).prod (P.map Prod.snd))
    (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) (hp₀ : 0 < p) (hp₁ : p ≤ sortedMarginalProb P l)
    (hdvd : ⌊sortedMarginalProb P l / p⌋₊ ∣ Fintype.card Q) :
    let Qind := generalizeIndDivisible P l p
      (one_le_floor_of_uniform_dvd (map_fst_eq_uniform_of_prod hunifProd) hdvd)
      (dvd_card_of_uniform_dvd (map_fst_eq_uniform_of_prod hunifProd) hdvd)
    IsAdmissiblePartition P l p Qind ∧ Qind.parts.card = ⌊sortedMarginalProb P l / p⌋₊ ∧
      ∀ Qbar : Finpartition (Finset.univ : Finset Q),
        IsAdmissiblePartition P l p Qbar → Qbar.parts.card ≤ Qind.parts.card := by
  intro Qind
  have hfst := map_fst_eq_uniform_of_prod hunifProd
  have hlem := lem_lower_divisible P l p (hfst.symm ▸ hunifProd) hl₁ hl₂ hp₀ hp₁
    (one_le_floor_of_uniform_dvd hfst hdvd) (dvd_card_of_uniform_dvd hfst hdvd)
  have hcard : Qind.parts.card = ⌊sortedMarginalProb P l / p⌋₊ := by
    have hc := hlem.2.2.1; rwa [minMarginalScale_uniform hfst, one_mul] at hc
  refine ⟨hlem.2.1, hcard, fun Qbar hadm ↦ ?_⟩
  rw [hcard]; apply Nat.le_floor
  have hMpos : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hpl_pos : 0 < sortedMarginalProb P l := lt_of_lt_of_le hp₀ hp₁
  have hsum_ge : (Qbar.parts.card : ℝ) * ((Fintype.card Q : ℝ) * p / sortedMarginalProb P l) ≤
      Fintype.card Q := by
    have hle := Finset.sum_le_sum fun qbar hq ↦
      card_part_ge_of_uniform_admissible hunifProd hl₁ hl₂ hadm hq
    have hcards : (∑ qbar ∈ Qbar.parts, (qbar.card : ℝ)) = Fintype.card Q := by
      exact_mod_cast Qbar.sum_card_parts.trans Finset.card_univ
    simpa [nsmul_eq_mul, hcards] using hle
  rw [le_div_iff₀ hp₀]
  have h1 := mul_le_mul_of_nonneg_right hsum_ge hpl_pos.le
  rw [mul_assoc, div_mul_cancel₀ _ hpl_pos.ne'] at h1
  exact le_of_mul_le_mul_right (by linarith) hMpos

/-! ### Unconditional integer-block repair of `Generalize-Ind` -/

/-- Positivity and upper bound $1 \le \lceil |\mathcal{Q}| p / (\theta p_\ell) \rceil \le
|\mathcal{Q}|$ for the integer block size of `generalizeInd`. -/
lemma repairedBlockSize_bounds {Q S : Type*} [Fintype Q] [Nonempty Q] [Fintype S]
    {P : PMF (Q × S)} {l : ℕ} {p : ℝ} (hp₀ : 0 < p)
    (hpθ : p ≤ minMarginalScale P * sortedMarginalProb P l) :
    1 ≤ ⌈(Fintype.card Q : ℝ) * p / (minMarginalScale P * sortedMarginalProb P l)⌉₊ ∧
      ⌈(Fintype.card Q : ℝ) * p / (minMarginalScale P * sortedMarginalProb P l)⌉₊ ≤
        Fintype.card Q := by
  have hden : 0 < minMarginalScale P * sortedMarginalProb P l := lt_of_lt_of_le hp₀ hpθ
  have hM : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨Nat.ceil_pos.mpr (div_pos (mul_pos hM hp₀) hden),
    Nat.ceil_le.mpr ((div_le_iff₀ hden).mpr (mul_le_mul_of_nonneg_left hpθ hM.le))⟩

/-- Unconditional equal-with-remainder contiguous block partition `Generalize-Ind` for arbitrary
finite nonempty `Q` without divisibility: sets integer block size
$T := \lceil |\mathcal{Q}| p / (\theta p_\ell) \rceil$ and partitions `Q` into
$|\mathcal{Q}| / T$ contiguous blocks (the first $|\mathcal{Q}| / T - 1$ of size $T$ and the
final block of size $T + (|\mathcal{Q}| \bmod T) \ge T$). -/
noncomputable def generalizeInd {Q S : Type*} [Fintype Q] [LinearOrder Q] [Nonempty Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ) (hp₀ : 0 < p)
    (hpθ : p ≤ minMarginalScale P * sortedMarginalProb P l) :
    Finpartition (Finset.univ : Finset Q) :=
  equalBlockPartition Q
    ⌈(Fintype.card Q : ℝ) * p / (minMarginalScale P * sortedMarginalProb P l)⌉₊
    (repairedBlockSize_bounds hp₀ hpθ).1

/-- Definitional expansion of `generalizeInd`. -/
lemma generalizeInd_def {Q S : Type*} [Fintype Q] [LinearOrder Q] [Nonempty Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ) (hp₀ : 0 < p)
    (hpθ : p ≤ minMarginalScale P * sortedMarginalProb P l) :
    generalizeInd P l p hp₀ hpθ =
      equalBlockPartition Q
        ⌈(Fintype.card Q : ℝ) * p / (minMarginalScale P * sortedMarginalProb P l)⌉₊
        (repairedBlockSize_bounds hp₀ hpθ).1 := by
  rfl

/-- Unconditional utility lower bound under independence $P_{\mathbf{Q}, S} = P_{\mathbf{Q}}
\cdot P_S$ without divisibility: `generalizeInd` is contiguous, admissible, and constructs
$|\mathcal{Q}| / \lceil |\mathcal{Q}| p / (\theta p_\ell) \rceil$ equivalence classes, yielding
the same lower bound for `greedyGeneralize`. -/
theorem lem_lower_repaired {Q S : Type*} [Fintype Q] [LinearOrder Q] [Nonempty Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ)
    (hindep : P = (P.map Prod.fst).prod (P.map Prod.snd))
    (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) (hp₀ : 0 < p)
    (hpθ : p ≤ minMarginalScale P * sortedMarginalProb P l) :
    IsContiguousPartition (generalizeInd P l p hp₀ hpθ) ∧
      IsAdmissiblePartition P l p (generalizeInd P l p hp₀ hpθ) ∧
      (generalizeInd P l p hp₀ hpθ).parts.card =
        Fintype.card Q /
          ⌈(Fintype.card Q : ℝ) * p / (minMarginalScale P * sortedMarginalProb P l)⌉₊ ∧
      Fintype.card Q /
          ⌈(Fintype.card Q : ℝ) * p / (minMarginalScale P * sortedMarginalProb P l)⌉₊ ≤
        (greedyGeneralize P l p).parts.card := by
  have hT := repairedBlockSize_bounds hp₀ hpθ
  have hspec := equalBlockPartition_spec (Q := Q) hT.1 hT.2
  have hp₁ : p ≤ sortedMarginalProb P l :=
    hpθ.trans (mul_le_of_le_one_left (sortedMarginalProb_nonneg P l) (minMarginalScale_le_one P))
  have hcont : IsContiguousPartition (generalizeInd P l p hp₀ hpθ) := by
    rw [generalizeInd_def]; exact hspec.1
  have hcard : (generalizeInd P l p hp₀ hpθ).parts.card =
      Fintype.card Q /
        ⌈(Fintype.card Q : ℝ) * p / (minMarginalScale P * sortedMarginalProb P l)⌉₊ := by
    rw [generalizeInd_def]; exact hspec.2.1
  have hadm : IsAdmissiblePartition P l p (generalizeInd P l p hp₀ hpθ) := by
    rw [isAdmissiblePartition_iff]; intro qbar hqbar
    rw [generalizeInd_def] at hqbar
    apply card_heavySensAttrs_ge_of_indep_card hindep hl₁ hl₂
    have hden : 0 < minMarginalScale P * sortedMarginalProb P l := lt_of_lt_of_le hp₀ hpθ
    exact ((div_le_iff₀ hden).mp (Nat.le_ceil _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hspec.2.2 qbar hqbar).1) hden.le)
  exact ⟨hcont, hadm, hcard, hcard ▸ prop_greedy_optimal P l p hl₁ hl₂ hp₁ _ hadm hcont⟩

/-- Helper witnessing $p \le \theta p_\ell$ when $P_{\mathbf{Q}}$ is uniform and
$p \le p_\ell$. -/
lemma le_minMarginalScale_mul_of_uniform_prod {Q S : Type*} [Fintype Q] [Nonempty Q] [Fintype S]
    {P : PMF (Q × S)} {l : ℕ} {p : ℝ}
    (hunifProd : P = (PMF.uniformFintype Q).prod (P.map Prod.snd))
    (hp₁ : p ≤ sortedMarginalProb P l) :
    p ≤ minMarginalScale P * sortedMarginalProb P l := by
  rwa [minMarginalScale_uniform (map_fst_eq_uniform_of_prod hunifProd), one_mul]

/-- Unconditional sharp optimality under uniform independent quasi-identifiers
$P_{\mathbf{Q}, S} = \mathrm{Unif}(\mathcal{Q}) \cdot P_S$ for arbitrary finite nonempty `Q`
(without divisibility): `generalizeInd` is contiguous and admissible, achieves the exact global
maximum $|\mathcal{Q}| / \lceil |\mathcal{Q}| p / p_\ell \rceil$ among all admissible partitions
of `Q` (contiguous or not), and `greedyGeneralize` attains the same optimal count. -/
theorem cor_lower_repaired {Q S : Type*} [Fintype Q] [LinearOrder Q] [Nonempty Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ)
    (hunifProd : P = (PMF.uniformFintype Q).prod (P.map Prod.snd))
    (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) (hp₀ : 0 < p) (hp₁ : p ≤ sortedMarginalProb P l) :
    let Qind := generalizeInd P l p hp₀ (le_minMarginalScale_mul_of_uniform_prod hunifProd hp₁)
    IsContiguousPartition Qind ∧ IsAdmissiblePartition P l p Qind ∧
      Qind.parts.card = Fintype.card Q / ⌈(Fintype.card Q : ℝ) * p / sortedMarginalProb P l⌉₊ ∧
      (greedyGeneralize P l p).parts.card =
        Fintype.card Q / ⌈(Fintype.card Q : ℝ) * p / sortedMarginalProb P l⌉₊ ∧
      ∀ Qbar : Finpartition (Finset.univ : Finset Q),
        IsAdmissiblePartition P l p Qbar → Qbar.parts.card ≤ Qind.parts.card := by
  intro Qind
  have hfst := map_fst_eq_uniform_of_prod hunifProd
  have hlem := lem_lower_repaired P l p (hfst.symm ▸ hunifProd) hl₁ hl₂ hp₀
    (le_minMarginalScale_mul_of_uniform_prod hunifProd hp₁)
  have hcard : Qind.parts.card =
      Fintype.card Q / ⌈(Fintype.card Q : ℝ) * p / sortedMarginalProb P l⌉₊ := by
    have hc := hlem.2.2.1; rwa [minMarginalScale_uniform hfst, one_mul] at hc
  have hub : ∀ Qbar : Finpartition (Finset.univ : Finset Q),
      IsAdmissiblePartition P l p Qbar → Qbar.parts.card ≤ Qind.parts.card := by
    intro Qbar hadm; rw [hcard]
    let T₀ := ⌈(Fintype.card Q : ℝ) * p / sortedMarginalProb P l⌉₊
    have hT₀ : 0 < T₀ := Nat.ceil_pos.mpr
      (div_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hp₀) (lt_of_lt_of_le hp₀ hp₁))
    rw [Nat.le_div_iff_mul_le hT₀]
    calc Qbar.parts.card * T₀ = ∑ _qbar ∈ Qbar.parts, T₀ := by simp
      _ ≤ ∑ qbar ∈ Qbar.parts, qbar.card := Finset.sum_le_sum fun qbar hq ↦
            Nat.ceil_le.mpr (card_part_ge_of_uniform_admissible hunifProd hl₁ hl₂ hadm hq)
      _ = Fintype.card Q := Qbar.sum_card_parts.trans Finset.card_univ
  have hgreedy_eq : (greedyGeneralize P l p).parts.card =
      Fintype.card Q / ⌈(Fintype.card Q : ℝ) * p / sortedMarginalProb P l⌉₊ :=
    le_antisymm (hcard ▸ hub _ (greedyGeneralize_isAdmissible P l p hl₁ hl₂ hp₁))
      (by have hge := hlem.2.2.2; rwa [minMarginalScale_uniform hfst, one_mul] at hge)
  exact ⟨hlem.1, hlem.2.1, hcard, hgreedy_eq, hub⟩

/-! ### Non-divisible floor counterexample and joint non-vacuity -/

/-- Full-support counterexample on `Q = Fin 5, S = Fin 3` ($|\mathcal{S}| = 3 \ge 3$) under
`P = (PMF.uniformFintype (Fin 5)).prod (PMF.uniformFintype (Fin 3))` with `l = 2` and
`p = 1 / 10`: $\lfloor p_2 / p \rfloor = 3 \nmid 5$, every admissible partition of `Fin 5` has
at most `2` classes (so $|\overline{\mathcal{Q}}| = \lfloor p_2 / p \rfloor$ is unattainable),
and `greedyGeneralize` achieves the sharp maximum `2`. -/
theorem not_exists_admissible_card_eq_floor_counterexample :
    let P := (PMF.uniformFintype (Fin 5)).prod (PMF.uniformFintype (Fin 3))
    let p : ℝ := 1 / 10
    (∀ q : Fin 5, q ∈ (P.map Prod.fst).support) ∧
      (∀ s : Fin 3, s ∈ (P.map Prod.snd).support) ∧
      0 < p ∧ p ≤ sortedMarginalProb P 2 ∧
      ⌊sortedMarginalProb P 2 / p⌋₊ = 3 ∧
      (greedyGeneralize P 2 p).parts.card = 2 ∧
      ∀ Qbar : Finpartition (Finset.univ : Finset (Fin 5)),
        IsAdmissiblePartition P 2 p Qbar →
          Qbar.parts.card ≤ 2 ∧ Qbar.parts.card ≠ ⌊sortedMarginalProb P 2 / p⌋₊ := by
  intro P p
  have hfst : P.map Prod.fst = PMF.uniformFintype (Fin 5) := map_fst_prod _ _
  have hsnd : P.map Prod.snd = PMF.uniformFintype (Fin 3) := map_snd_prod _ _
  have hfst_val : ∀ q : Fin 5, ((P.map Prod.fst) q).toReal = 1 / 5 := fun q ↦ by
    rw [hfst]; simp [ENNReal.toReal_inv]
  have hsnd_val : ∀ s : Fin 3, ((P.map Prod.snd) s).toReal = 1 / 3 := fun s ↦ by
    rw [hsnd]; simp [ENNReal.toReal_inv]
  have hsupp_fst : ∀ q : Fin 5, q ∈ (P.map Prod.fst).support := fun q ↦ by
    rw [PMF.mem_support_iff]; intro h0; have h := hfst_val q; rw [h0] at h; norm_num at h
  have hsupp_snd : ∀ s : Fin 3, s ∈ (P.map Prod.snd).support := fun s ↦ by
    rw [PMF.mem_support_iff]; intro h0; have h := hsnd_val s; rw [h0] at h; norm_num at h
  have hpl : sortedMarginalProb P 2 = 1 / 3 := by
    rw [sortedMarginalProb_of_mem P (by decide) (by decide),
      sortedMarginalTuple_eq_of_antitone P (Fintype.equivFin (Fin 3)).symm
        fun _ _ _ ↦ by dsimp only; simp only [hsnd_val, le_rfl]]
    exact hsnd_val _
  have hp₀ : 0 < p := by norm_num [p]
  have hp₁ : p ≤ sortedMarginalProb P 2 := by rw [hpl]; norm_num [p]
  have hfloor : ⌊sortedMarginalProb P 2 / p⌋₊ = 3 := by
    rw [hpl, show (1 / 3 : ℝ) / p = 10 / 3 by norm_num [p]]
    exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hceil : ⌈(Fintype.card (Fin 5) : ℝ) * p / sortedMarginalProb P 2⌉₊ = 2 := by
    rw [hpl, show (Fintype.card (Fin 5) : ℝ) * p / (1 / 3 : ℝ) = 3 / 2 by simp [p]; norm_num]
    exact (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num, by norm_num⟩
  have hcor := cor_lower_repaired P 2 p (by rw [hsnd]) (by decide) (by decide) hp₀ hp₁
  refine ⟨hsupp_fst, hsupp_snd, hp₀, hp₁, hfloor, by rw [hcor.2.2.2.1, hceil]; simp,
    fun Qbar hadm ↦ ?_⟩
  have hle := hcor.2.2.2.2 Qbar hadm; rw [hcor.2.2.1, hceil] at hle
  have hle2 : Qbar.parts.card ≤ 2 := by simpa using hle
  exact ⟨hle2, by rw [hfloor]; omega⟩

private noncomputable def nonunifSensPMF : PMF (Fin 3) :=
  PMF.ofFintype (fun i : Fin 3 ↦
    ![ENNReal.ofReal (1 / 2), ENNReal.ofReal (1 / 3), ENNReal.ofReal (1 / 6)] i) (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

/-- Concrete non-degenerate joint non-vacuity witness on `Q = Fin 6, S = Fin 3` with non-uniform
sensitive marginal `(1 / 2, 1 / 3, 1 / 6)` and `l = 2`: both the divisible regime (`p = 1 / 9`,
optimal class count `3` with `1 < 3 < 6`) and the non-divisible regime (`p = 2 / 15`, optimal
class count `2` with `1 < 2 < 6`) satisfy all hypotheses and conclusions simultaneously. -/
theorem exists_utility_witness_fin6_fin3 :
    ∃ P : PMF (Fin 6 × Fin 3),
      P = (PMF.uniformFintype (Fin 6)).prod (P.map Prod.snd) ∧
      sortedMarginalProb P 1 = 1 / 2 ∧ sortedMarginalProb P 2 = 1 / 3 ∧
      sortedMarginalProb P 3 = 1 / 6 ∧
      (0 < (1 / 9 : ℝ) ∧ (1 / 9 : ℝ) ≤ sortedMarginalProb P 2 ∧
        ⌊sortedMarginalProb P 2 / (1 / 9 : ℝ)⌋₊ ∣ Fintype.card (Fin 6) ∧
        (greedyGeneralize P 2 (1 / 9 : ℝ)).parts.card = 3 ∧
        ∀ Qbar : Finpartition (Finset.univ : Finset (Fin 6)),
          IsAdmissiblePartition P 2 (1 / 9 : ℝ) Qbar → Qbar.parts.card ≤ 3) ∧
      (0 < (2 / 15 : ℝ) ∧ (2 / 15 : ℝ) ≤ sortedMarginalProb P 2 ∧
        (greedyGeneralize P 2 (2 / 15 : ℝ)).parts.card = 2 ∧
        ∀ Qbar : Finpartition (Finset.univ : Finset (Fin 6)),
          IsAdmissiblePartition P 2 (2 / 15 : ℝ) Qbar → Qbar.parts.card ≤ 2) := by
  let P := (PMF.uniformFintype (Fin 6)).prod nonunifSensPMF
  have hsnd : P.map Prod.snd = nonunifSensPMF := map_snd_prod _ _
  let w : Fin 3 → ℝ := fun k ↦ if k.val = 0 then 1 / 2 else if k.val = 1 then 1 / 3 else 1 / 6
  have hval : ∀ k : Fin 3, ((P.map Prod.snd) k).toReal = w k := fun k ↦ by
    rw [hsnd]; fin_cases k <;> simp [nonunifSensPMF, w]
  let τ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
    ⟨fun i ↦ ⟨i.val, by simpa using i.isLt⟩,
     fun k ↦ ⟨k.val, by simp [k.isLt]⟩, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
  have htuple : sortedMarginalTuple P = fun i ↦ w (τ i) := by
    have h := sortedMarginalTuple_eq_of_antitone P τ fun i j hij ↦ by
      dsimp only; rw [hval (τ j), hval (τ i)]
      have hij' : i.val ≤ j.val := Fin.le_def.mp hij
      fin_cases i <;> fin_cases j <;> simp [τ, w] at hij' ⊢ <;> norm_num
    ext i; rw [h]; exact hval (τ i)
  have hp1_val : sortedMarginalProb P 1 = 1 / 2 := by
    rw [sortedMarginalProb_of_mem P (by decide) (by decide), htuple]; simp [τ, w]
  have hp2_val : sortedMarginalProb P 2 = 1 / 3 := by
    rw [sortedMarginalProb_of_mem P (by decide) (by decide), htuple]; simp [τ, w]
  have hp3_val : sortedMarginalProb P 3 = 1 / 6 := by
    rw [sortedMarginalProb_of_mem P (by decide) (by decide), htuple]; simp [τ, w]
  have hunifProd : P = (PMF.uniformFintype (Fin 6)).prod (P.map Prod.snd) := by rw [hsnd]
  refine ⟨P, hunifProd, hp1_val, hp2_val, hp3_val, ?_, ?_⟩
  · have hp₀ : 0 < (1 / 9 : ℝ) := by norm_num
    have hp₁ : (1 / 9 : ℝ) ≤ sortedMarginalProb P 2 := by rw [hp2_val]; norm_num
    have hdvd : ⌊sortedMarginalProb P 2 / (1 / 9 : ℝ)⌋₊ ∣ Fintype.card (Fin 6) := by
      rw [hp2_val, show ⌊(1 / 3 : ℝ) / (1 / 9 : ℝ)⌋₊ = 3 by norm_num]; decide
    have hceil : ⌈(Fintype.card (Fin 6) : ℝ) * (1 / 9 : ℝ) / sortedMarginalProb P 2⌉₊ = 2 := by
      rw [hp2_val, show (Fintype.card (Fin 6) : ℝ) * (1 / 9 : ℝ) / (1 / 3 : ℝ) = 2 by
        simp; norm_num]; norm_num
    have hcor := cor_lower_repaired P 2 (1 / 9 : ℝ) hunifProd (by decide) (by decide) hp₀ hp₁
    refine ⟨hp₀, hp₁, hdvd, by rw [hcor.2.2.2.1, hceil]; simp, fun Qbar hadm ↦ ?_⟩
    have hle := hcor.2.2.2.2 Qbar hadm; rw [hcor.2.2.1, hceil] at hle; simpa using hle
  · have hp₀' : 0 < (2 / 15 : ℝ) := by norm_num
    have hp₁' : (2 / 15 : ℝ) ≤ sortedMarginalProb P 2 := by rw [hp2_val]; norm_num
    have hceil' : ⌈(Fintype.card (Fin 6) : ℝ) * (2 / 15 : ℝ) / sortedMarginalProb P 2⌉₊ = 3 := by
      rw [hp2_val, show (Fintype.card (Fin 6) : ℝ) * (2 / 15 : ℝ) / (1 / 3 : ℝ) = 12 / 5 by
        simp; norm_num]
      exact (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num, by norm_num⟩
    have hcor' := cor_lower_repaired P 2 (2 / 15 : ℝ) hunifProd (by decide) (by decide) hp₀' hp₁'
    refine ⟨hp₀', hp₁', by rw [hcor'.2.2.2.1, hceil']; simp, fun Qbar hadm ↦ ?_⟩
    have hle := hcor'.2.2.2.2 Qbar hadm; rw [hcor'.2.2.1, hceil'] at hle; simpa using hle

end Papers.arxiv_2506_18405
