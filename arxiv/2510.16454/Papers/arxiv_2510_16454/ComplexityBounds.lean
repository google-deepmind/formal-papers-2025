module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Kucherov, Yakov Nekrich, "Online
   computation of normalized substring complexity", arXiv:2510.16454,
   https://arxiv.org/abs/2510.16454. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2510_16454.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Complexity Upper Bound and Structure of the Substring Count Array

This module formalizes Sections 2 and 3 of Kucherov and Nekrich (`arXiv:2510.16454`):
* Lemma 1 (`lemma1`): the worst-case upper bound $\delta(w) \le n / \log_\sigma n$ for
  $\sigma \ge 2$ and $|w| > 3$.
* Theorem 1 (`th1`, after de Luca 1999 and Levé–Séébold 2001): the unimodal/plateau decomposition
  of $c_w[1..n]$ into strictly increasing $[1..L]$, constant $[L..R]$, and step-1 decreasing
  $[R..n]$ intervals, together with a public disproof of the literal `L ≤ k ≤ R` boundary typo at
  `main.tex:172`.
* Corollary (line 185): every argmax $\widetilde{k}_w$ satisfies $1 \le \widetilde{k}_w \le L(w)$.
* Examples 1, 2, and Figure 1.

## Main results

* `Papers.«arxiv-2510.16454».lemma1_normSubstrComplexity_le`: Lemma 1.
* `Papers.«arxiv-2510.16454».theorem1_substrCount_shape`: Theorem 1 (i)–(v).
* `Papers.«arxiv-2510.16454».theorem1_literal_le_rightBorder_false`: counterexample to the literal
  `L ≤ k ≤ R` boundary typo in Theorem 1(ii).
* `Papers.«arxiv-2510.16454».corollary_maxComplexityLen_le_leftBorder`: Corollary on
  $\widetilde{k}_w \in [1..L]$.
* `Papers.«arxiv-2510.16454».example1_abaabbabbab`,
  `Papers.«arxiv-2510.16454».example2_abaabbabbab_extensions`,
  `Papers.«arxiv-2510.16454».figure1_example`: verified concrete examples from the paper.

## References

* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454 (2025).
* A. de Luca, *On the combinatorics of finite words*, Theoret. Comput. Sci. 218 (1999), 13–39.
* F. Levé and P. Séébold, *Proof of a conjecture on word complexity*, Bull. Belg. Math. Soc.
  Simon Stevin 8 (2001), 277–291.
-/

namespace Papers.arxiv_2510_16454

public section

variable {α : Type*}

/-! ### Lemma 1 (`lemma1`) -/

private lemma sq_le_two_pow_of_four_le : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hlin : 2 * m + 1 ≤ m ^ 2 := by
      have : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm
      nlinarith
    calc
      (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      _ ≤ m ^ 2 + m ^ 2 := by omega
      _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih ih
      _ = 2 ^ (m + 1) := by ring

private lemma mul_log_le_of_three_le {c n : ℕ} (hc : 3 ≤ c) (hcn : c ≤ n) :
    (c : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * Real.log (c : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1_le_logc : (1 : ℝ) ≤ Real.log (c : ℝ) := by
    rw [Real.le_log_iff_exp_le hc_pos]
    have h3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith [Real.exp_one_lt_d9]
  have hlog_div : Real.log ((n : ℝ) / (c : ℝ)) ≤ (n : ℝ) / (c : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hn_pos hc_pos)
  rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hc_pos)] at hlog_div
  have hsub_nonneg : (0 : ℝ) ≤ (n : ℝ) - (c : ℝ) := by
    have : (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcn
    linarith
  have hstep1 : (c : ℝ) * (Real.log (n : ℝ) - Real.log (c : ℝ)) ≤ (n : ℝ) - (c : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_div (le_of_lt hc_pos)
    have hsimp : (c : ℝ) * ((n : ℝ) / (c : ℝ) - 1) = (n : ℝ) - (c : ℝ) := by
      field_simp
    linarith
  have hstep2 : (n : ℝ) - (c : ℝ) ≤ ((n : ℝ) - (c : ℝ)) * Real.log (c : ℝ) :=
    le_mul_of_one_le_right hsub_nonneg h1_le_logc
  linarith

/-- **Lemma 1 (`lemma1`)**: Over an alphabet of size $\sigma \ge 2$, every string $w$ of length
$n > 3$ satisfies $\delta(w) \le n / \log_\sigma n$. -/
theorem lemma1_normSubstrComplexity_le [DecidableEq α] [Fintype α] (w : List α)
    (hσ : 2 ≤ Fintype.card α) (hw : 3 < w.length) :
    normSubstrComplexity w ≤
      (w.length : ℝ) / Real.logb (Fintype.card α : ℝ) (w.length : ℝ) := by
  set n := w.length
  set σ := Fintype.card α
  have hn4 : 4 ≤ n := hw
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by positivity
  have hlogσ_pos : (0 : ℝ) < Real.log (σ : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
    linarith
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by
    apply Real.log_pos
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  have hlogb_pos : (0 : ℝ) < Real.logb (σ : ℝ) (n : ℝ) := by
    rw [Real.logb]
    exact div_pos hlogn_pos hlogσ_pos
  apply normSubstrComplexity_le (by omega)
  intro k hk1 hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [div_le_div_iff₀ hk_pos hlogb_pos, Real.logb, mul_div_assoc',
    div_le_iff₀ hlogσ_pos]
  set c := substrCount w k
  by_cases hc3 : 3 ≤ c
  · have hcn : c ≤ n := substrCount_le_length hk1
    have hpow : c ≤ σ ^ k := substrCount_le_card_pow w k
    have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
    have hlogc_le : Real.log (c : ℝ) ≤ (k : ℝ) * Real.log (σ : ℝ) := by
      have hpowR : (c : ℝ) ≤ (σ : ℝ) ^ k := by exact_mod_cast hpow
      calc
        Real.log (c : ℝ) ≤ Real.log ((σ : ℝ) ^ k) := Real.log_le_log hc_pos hpowR
        _ = (k : ℝ) * Real.log (σ : ℝ) := Real.log_pow (σ : ℝ) k
    calc
      (c : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * Real.log (c : ℝ) :=
        mul_log_le_of_three_le hc3 hcn
      _ ≤ (n : ℝ) * ((k : ℝ) * Real.log (σ : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogc_le (le_of_lt hn_pos)
      _ = (n : ℝ) * (k : ℝ) * Real.log (σ : ℝ) := by ring
  · have hc2 : (c : ℝ) ≤ 2 := by
      have : c ≤ 2 := by omega
      exact_mod_cast this
    have h2logn : (2 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * Real.log 2 := by
      have hsq : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
        exact_mod_cast sq_le_two_pow_of_four_le n hn4
      have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hlog := Real.log_le_log hsq_pos hsq
      rw [Real.log_pow, Real.log_pow] at hlog
      simpa using hlog
    have hlog2_le : Real.log 2 ≤ Real.log (σ : ℝ) := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hσ
    have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    calc
      (c : ℝ) * Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hc2 (le_of_lt hlogn_pos)
      _ ≤ (n : ℝ) * Real.log 2 := h2logn
      _ ≤ (n : ℝ) * Real.log (σ : ℝ) :=
        mul_le_mul_of_nonneg_left hlog2_le (le_of_lt hn_pos)
      _ ≤ (n : ℝ) * (k : ℝ) * Real.log (σ : ℝ) := by
        have hnk : (n : ℝ) ≤ (n : ℝ) * (k : ℝ) := le_mul_of_one_le_right (le_of_lt hn_pos) h1k
        exact mul_le_mul_of_nonneg_right hnk (le_of_lt hlogσ_pos)

/-! ### Theorem 1 (`th1`): Structure of `c_w[1..n]` -/

/-- The total excess right-branching of length-`k` substrings of `w`:
$S_k(w) = \sum_{u \in F_k(w)} (\mathrm{deg}^+(u) - 1)_+$. -/
def rightBranchSum [DecidableEq α] (w : List α) (k : ℕ) : ℕ :=
  ∑ u ∈ substrSet w k, ((rightExts w u).card - 1)

private lemma substrCount_succ_eq_sum_card_rightExts [DecidableEq α] (w : List α) (k : ℕ) :
    substrCount w (k + 1) = ∑ u ∈ substrSet w k, (rightExts w u).card := by
  rw [substrCount_eq_card]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun v _ => ⟨v.take k, v[k]'(by
      have := length_of_mem_substrSet ‹v ∈ substrSet w (k + 1)›; omega)⟩) ?_ ?_ ?_
  · intro v hv
    have hvlen : v.length = k + 1 := length_of_mem_substrSet hv
    rw [Finset.mem_sigma]
    have hsplit : v = v.take k ++ [v[k]'(by omega)] := by
      apply List.ext_getElem
      · rw [List.length_append, List.length_take, List.length_singleton]; omega
      · intro j hj₁ hj₂
        by_cases hjk : j < k
        · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
        · have hjeq : j = k := by omega
          subst hjeq
          have htk : (v.take j).length = j := by rw [List.length_take]; omega
          rw [List.getElem_append_right (by omega)]
          simp [htk]
    have htake_mem : v.take k ∈ substrSet w k := by
      rcases mem_substrSet_iff.mp hv with ⟨i, hi, rfl⟩
      refine mem_substrSet_iff.mpr ⟨i, by omega, ?_⟩
      exact (substrAt_take_le (by omega)).symm
    refine ⟨htake_mem, ?_⟩
    rw [mem_rightExts_iff]
    have htk_len : (v.take k).length = k := by rw [List.length_take]; omega
    rw [htk_len, ← hsplit]
    exact hv
  · intro v₁ hv₁ v₂ hv₂ heq
    have hl₁ : v₁.length = k + 1 := length_of_mem_substrSet hv₁
    have hl₂ : v₂.length = k + 1 := length_of_mem_substrSet hv₂
    have h1 : v₁.take k = v₂.take k := congrArg Sigma.fst heq
    have h2 : v₁[k]'(by omega) = v₂[k]'(by omega) := by
      have hpair := Sigma.mk.inj heq
      exact eq_of_heq hpair.2
    apply List.ext_getElem (by omega)
    intro j hj₁ hj₂
    by_cases hjk : j < k
    · have := congrArg (fun l => l[j]?) h1
      rw [List.getElem?_eq_getElem (by rw [List.length_take]; omega),
        List.getElem?_eq_getElem (by rw [List.length_take]; omega)] at this
      have hv := Option.some.inj this
      simpa [List.getElem_take] using hv
    · have hjeq : j = k := by omega
      subst hjeq
      exact h2
  · intro p hp
    rw [Finset.mem_sigma] at hp
    rcases hp with ⟨hu, ha⟩
    have hulen : p.1.length = k := length_of_mem_substrSet hu
    rw [mem_rightExts_iff, hulen] at ha
    refine ⟨p.1 ++ [p.2], ha, ?_⟩
    ext
    · simp [hulen]
    · apply heq_of_eq
      rw [List.getElem_append_right (by omega)]
      simp [hulen]

private lemma rightExts_empty_iff_suffix_unique [DecidableEq α] {w u : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkw : k < w.length) (hu : u ∈ substrSet w k) :
    rightExts w u = ∅ ↔ u = w.drop (w.length - k) ∧ alpha w ≤ k := by
  have hw : 1 ≤ w.length := by omega
  have hulen : u.length = k := length_of_mem_substrSet hu
  constructor
  · intro hempty
    have hno_early : ∀ i, i + k < w.length → substrAt w i k ≠ u := by
      intro i hi hsub
      have hmem : w[i + k]'hi ∈ rightExts w u := by
        rw [mem_rightExts_iff, hulen]
        refine mem_substrSet_iff.mpr ⟨i, by omega, ?_⟩
        rw [substrAt_succ_eq_append hi, hsub]
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    rcases mem_substrSet_iff.mp hu with ⟨i, hi, rfl⟩
    have hieq : i = w.length - k := by
      by_contra hne
      exact hno_early i (by omega) rfl
    subst hieq
    have hsuf : substrAt w (w.length - k) k = w.drop (w.length - k) :=
      substrAt_suffix (by omega)
    refine ⟨hsuf, ?_⟩
    apply alpha_le_of_notMem hk1 (by omega)
    intro hmem
    rcases mem_substrSet_iff.mp hmem with ⟨j, hj, hsub⟩
    rw [List.length_take] at hj
    have hjlt : j + k < w.length := by omega
    rw [substrAt_take_eq (by omega)] at hsub
    exact hno_early j hjlt (hsub.trans hsuf.symm)
  · rintro ⟨rfl, hak⟩
    ext a
    simp only [Finset.notMem_empty, iff_false]
    intro ha
    rw [mem_rightExts_iff, hulen] at ha
    rcases mem_substrSet_iff.mp ha with ⟨i, hi, hsub⟩
    apply suffix_notMem_take_pred_of_alpha_le hak (by omega) hw
    refine mem_substrSet_iff.mpr ⟨i, ?_, ?_⟩
    · rw [List.length_take]; omega
    · rw [substrAt_take_eq (by omega)]
      rw [substrAt_succ_eq_append (by omega)] at hsub
      have hlen : (substrAt w i k).length = k := length_substrAt (by omega)
      exact List.append_inj_left hsub (by rw [hlen, List.length_drop]; omega)

private lemma substrCount_succ_step [DecidableEq α] {w : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkw : k < w.length) :
    substrCount w (k + 1) + (if alpha w ≤ k then 1 else 0) =
      substrCount w k + rightBranchSum w k := by
  rw [substrCount_succ_eq_sum_card_rightExts, rightBranchSum]
  rw [substrCount_eq_card]
  have hsuf_mem : w.drop (w.length - k) ∈ substrSet w k :=
    mem_substrSet_iff.mpr ⟨w.length - k, by omega, substrAt_suffix (by omega)⟩
  have hsum :
      ∑ u ∈ substrSet w k, ((rightExts w u).card +
        (if u = w.drop (w.length - k) ∧ alpha w ≤ k then 1 else 0)) =
      ∑ u ∈ substrSet w k, (1 + ((rightExts w u).card - 1)) := by
    refine Finset.sum_congr rfl (fun u hu => ?_)
    by_cases he : rightExts w u = ∅
    · have hiff := (rightExts_empty_iff_suffix_unique hk1 hkw hu).mp he
      rw [he, hiff.1]
      simp [hiff.2]
    · have hnot : ¬ (u = w.drop (w.length - k) ∧ alpha w ≤ k) := by
        intro h
        exact he ((rightExts_empty_iff_suffix_unique hk1 hkw hu).mpr h)
      have hpos : 1 ≤ (rightExts w u).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      simp only [hnot, ↓reduceIte]
      omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have h1 : ∑ _u ∈ substrSet w k, 1 = (substrSet w k).card := by simp
  have h2 : ∑ u ∈ substrSet w k, (if u = w.drop (w.length - k) ∧ alpha w ≤ k then 1 else 0) =
      if alpha w ≤ k then 1 else 0 := by
    by_cases hak : alpha w ≤ k
    · simp [hak, hsuf_mem]
    · simp [hak]
  rw [h1, h2] at hsum
  exact hsum

private lemma rightBranchSum_eq_zero_iff [DecidableEq α] {w : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkw : k ≤ w.length) :
    rightBranchSum w k = 0 ↔ beta w ≤ k := by
  have hw : 1 ≤ w.length := by omega
  unfold rightBranchSum
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    by_contra hlt
    have hkb : k < beta w := by omega
    obtain ⟨u, hu, hsp⟩ := exists_isRightSpecial_of_lt_beta hk1 hkb
    have hz := h u hu
    rw [isRightSpecial_iff] at hsp
    omega
  · intro hbk u hu
    have hnot := not_isRightSpecial_of_beta_le hw hbk hu
    rw [isRightSpecial_iff] at hnot
    omega

private lemma rightExts_drop_one_subset [DecidableEq α] {w v : List α} (hv : 1 ≤ v.length) :
    rightExts w v ⊆ rightExts w (v.drop 1) := by
  intro a ha
  rw [mem_rightExts_iff] at ha ⊢
  rcases mem_substrSet_iff.mp ha with ⟨i, hi, hsub⟩
  have hlen : (v.drop 1).length = v.length - 1 := by simp
  rw [hlen]
  refine mem_substrSet_iff.mpr ⟨i + 1, by omega, ?_⟩
  apply List.ext_getElem
  · rw [length_substrAt (by omega), List.length_append, hlen, List.length_singleton]
  · intro j hj₁ hj₂
    rw [length_substrAt (by omega)] at hj₁
    rw [substrAt_getElem hj₁ (by omega)]
    have hidx : j + 1 < v.length + 1 := by omega
    have hget := congrArg (fun l => l[j + 1]?) hsub
    rw [List.getElem?_eq_getElem (by rw [length_substrAt hi]; exact hidx),
      List.getElem?_eq_getElem (by rw [List.length_append, List.length_singleton]; exact hidx)]
      at hget
    have hval := Option.some.inj hget
    rw [substrAt_getElem hidx hi] at hval
    have hval' : w[i + 1 + j]'(by omega) = (v ++ [a])[j + 1]'(by
        rw [List.length_append, List.length_singleton]; omega) := by
      convert hval using 2
      omega
    rw [hval']
    by_cases hjv : j < v.length - 1
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_drop]
      congr 1; omega
    · have hjeq : j = v.length - 1 := by omega
      subst hjeq
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp

private lemma drop_one_mem_substrSet [DecidableEq α] {w v : List α} {k : ℕ}
    (hv : v ∈ substrSet w (k + 1)) : v.drop 1 ∈ substrSet w k := by
  rcases mem_substrSet_iff.mp hv with ⟨i, hi, rfl⟩
  refine mem_substrSet_iff.mpr ⟨i + 1, by omega, ?_⟩
  apply List.ext_getElem
  · rw [length_substrAt (by omega), List.length_drop, length_substrAt hi]; omega
  · intro j hj₁ hj₂
    rw [length_substrAt (by omega)] at hj₁
    rw [substrAt_getElem hj₁ (by omega), List.getElem_drop, substrAt_getElem (by omega) hi]
    congr 1; omega

/-- Key combinatorial lemma for Theorem 1: once $k \ge \alpha(w)$ and the total right-branching
excess $S_k(w) \le 1$, we also have $S_{k+1}(w) \le 1$. -/
private lemma rightBranchSum_succ_le_one [DecidableEq α] {w : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hak : alpha w ≤ k) (hkw : k < w.length) (hSk : rightBranchSum w k ≤ 1) :
    rightBranchSum w (k + 1) ≤ 1 := by
  have hw : 1 ≤ w.length := by omega
  by_cases hS0 : rightBranchSum w k = 0
  · have hbk : beta w ≤ k := (rightBranchSum_eq_zero_iff hk1 (by omega)).mp hS0
    have h0 : rightBranchSum w (k + 1) = 0 :=
      (rightBranchSum_eq_zero_iff (by omega) (by omega)).mpr (by omega)
    omega
  · have hS1 : rightBranchSum w k = 1 := by omega
    -- Extract the unique right-special u ∈ substrSet w k with (rightExts w u).card = 2.
    have hex_u : ∃ u ∈ substrSet w k, (rightExts w u).card - 1 = 1 := by
      by_contra hno
      push Not at hno
      have hall : ∀ u ∈ substrSet w k, (rightExts w u).card - 1 = 0 := by
        intro u hu
        have hle : (rightExts w u).card - 1 ≤ rightBranchSum w k :=
          Finset.single_le_sum (f := fun v => (rightExts w v).card - 1)
            (fun _ _ => Nat.zero_le _) hu
        have hne := hno u hu
        omega
      have hz : rightBranchSum w k = 0 := Finset.sum_eq_zero hall
      omega
    rcases hex_u with ⟨u, hu_mem, hu_card_sub⟩
    have hu_card : (rightExts w u).card = 2 := by omega
    have hother_le_one : ∀ v ∈ substrSet w k, v ≠ u → (rightExts w v).card ≤ 1 := by
      intro v hv hvu
      have hpair : ((rightExts w v).card - 1) + ((rightExts w u).card - 1) ≤
          rightBranchSum w k := by
        have hsub : ({v, u} : Finset (List α)) ⊆ substrSet w k := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum := Finset.sum_le_sum_of_subset (f := fun x => (rightExts w x).card - 1) hsub
        rw [Finset.sum_pair hvu] at hsum
        exact hsum
      omega
    -- Every right-special v' of length k + 1 has v'.drop 1 = u and (rightExts w v').card = 2.
    have hv'_prop : ∀ v' ∈ substrSet w (k + 1), 1 ≤ (rightExts w v').card - 1 →
        v'.drop 1 = u ∧ rightExts w v' = rightExts w u := by
      intro v' hv' hge
      have hlen : v'.length = k + 1 := length_of_mem_substrSet hv'
      have hdrop : v'.drop 1 ∈ substrSet w k := drop_one_mem_substrSet hv'
      have hsub : rightExts w v' ⊆ rightExts w (v'.drop 1) :=
        rightExts_drop_one_subset (by omega)
      have hcard_le : (rightExts w v').card ≤ (rightExts w (v'.drop 1)).card :=
        Finset.card_le_card hsub
      have heq_u : v'.drop 1 = u := by
        by_contra hne
        have := hother_le_one (v'.drop 1) hdrop hne
        omega
      rw [heq_u] at hsub hcard_le
      have hcard_eq : (rightExts w v').card = (rightExts w u).card := by omega
      exact ⟨heq_u, Finset.eq_of_subset_of_card_le hsub (by omega)⟩
    -- Suppose for contradiction that rightBranchSum w (k + 1) ≥ 2.
    by_contra hgt
    have hge2 : 2 ≤ rightBranchSum w (k + 1) := by omega
    -- Each term in rightBranchSum w (k + 1) is ≤ 1, so there must be two distinct v₁ ≠ v₂.
    have hterm_le_one : ∀ v' ∈ substrSet w (k + 1), (rightExts w v').card - 1 ≤ 1 := by
      intro v' hv'
      by_cases h1 : 1 ≤ (rightExts w v').card - 1
      · have ⟨_, hre⟩ := hv'_prop v' hv' h1
        rw [hre, hu_card]
      · omega
    have hex_two : ∃ v₁ ∈ substrSet w (k + 1), ∃ v₂ ∈ substrSet w (k + 1),
        v₁ ≠ v₂ ∧ 1 ≤ (rightExts w v₁).card - 1 ∧ 1 ≤ (rightExts w v₂).card - 1 := by
      let Spos := (substrSet w (k + 1)).filter (fun v' => 1 ≤ (rightExts w v').card - 1)
      have hcard_Spos : 2 ≤ Spos.card := by
        have hsum_le : rightBranchSum w (k + 1) ≤ Spos.card := by
          unfold rightBranchSum
          calc
            ∑ v' ∈ substrSet w (k + 1), ((rightExts w v').card - 1)
              = ∑ v' ∈ Spos, ((rightExts w v').card - 1) := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) (fun v' hv' hnot => ?_)
                simp only [Spos, Finset.mem_filter, hv', true_and] at hnot
                omega
            _ ≤ ∑ _v' ∈ Spos, 1 := Finset.sum_le_sum (fun v' hv' =>
                hterm_le_one v' (Finset.mem_filter.mp hv').1)
            _ = Spos.card := by simp
        omega
      obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Spos.card)
      rcases Finset.mem_filter.mp hv₁ with ⟨hv₁m, hv₁p⟩
      rcases Finset.mem_filter.mp hv₂ with ⟨hv₂m, hv₂p⟩
      exact ⟨v₁, hv₁m, v₂, hv₂m, hne, hv₁p, hv₂p⟩
    rcases hex_two with ⟨v₁, hv₁, v₂, hv₂, hvne, hp₁, hp₂⟩
    obtain ⟨hdrop₁, hre₁⟩ := hv'_prop v₁ hv₁ hp₁
    obtain ⟨hdrop₂, hre₂⟩ := hv'_prop v₂ hv₂ hp₂
    -- Find p_max: the largest starting index of u in w.
    let occU := (Finset.range (w.length + 1 - k)).filter (fun p => substrAt w p k = u)
    have hocc_ne : occU.Nonempty := by
      rcases mem_substrSet_iff.mp hu_mem with ⟨p, hp, hsub⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsub⟩⟩
    set pmax := occU.max' hocc_ne
    have hpmax_mem := Finset.max'_mem occU hocc_ne
    have hpmax_range : pmax + k ≤ w.length := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hpmax_mem).1; omega
    have hpmax_sub : substrAt w pmax k = u := (Finset.mem_filter.mp hpmax_mem).2
    have hpmax_lt : pmax + k < w.length := by
      by_contra hge
      have hpeq : pmax = w.length - k := by omega
      have hu_suf : u = w.drop (w.length - k) := by
        rw [← hpmax_sub, hpeq, substrAt_suffix (by omega)]
      have hempty := (rightExts_empty_iff_suffix_unique hk1 hkw hu_mem).mpr ⟨hu_suf, hak⟩
      rw [hempty, Finset.card_empty] at hu_card
      omega
    have hpmax_max : ∀ p, p + k ≤ w.length → substrAt w p k = u → p ≤ pmax := by
      intro p hp hsub
      exact Finset.le_max' occU p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsub⟩)
    -- Let z = w[pmax + k]; then z ∈ rightExts w u = rightExts w v₁ = rightExts w v₂.
    set z := w[pmax + k]'hpmax_lt
    have hz_mem : z ∈ rightExts w u := by
      rw [mem_rightExts_iff, length_of_mem_substrSet hu_mem]
      refine mem_substrSet_iff.mpr ⟨pmax, by omega, ?_⟩
      rw [substrAt_succ_eq_append hpmax_lt, hpmax_sub]
    have hz₁ : z ∈ rightExts w v₁ := by rwa [hre₁]
    have hz₂ : z ∈ rightExts w v₂ := by rwa [hre₂]
    rw [mem_rightExts_iff, length_of_mem_substrSet hv₁] at hz₁
    rw [mem_rightExts_iff, length_of_mem_substrSet hv₂] at hz₂
    rcases mem_substrSet_iff.mp hz₁ with ⟨i₁, hi₁, hsub₁⟩
    rcases mem_substrSet_iff.mp hz₂ with ⟨i₂, hi₂, hsub₂⟩
    -- Since v₁ ≠ v₂, we have i₁ ≠ i₂, so i₁ + 1 ≠ i₂ + 1 are two occurrences of u ++ [z].
    have hi_ne : i₁ ≠ i₂ := by
      intro heq
      subst heq
      have hcat : v₁ ++ [z] = v₂ ++ [z] := hsub₁.symm.trans hsub₂
      exact hvne (List.append_inj_left' hcat rfl)
    have hocc_uz : ∀ {v : List α} {i : ℕ}, v ∈ substrSet w (k + 1) → v.drop 1 = u →
        ∀ (hi : i + (k + 1 + 1) ≤ w.length),
        substrAt w i (k + 1 + 1) = v ++ [z] →
        substrAt w (i + 1) k = u ∧ w[i + 1 + k]'(by omega) = z := by
      intro v i hv hdrop hi hsub
      have hvlen : v.length = k + 1 := length_of_mem_substrSet hv
      have hulen : u.length = k := length_of_mem_substrSet hu_mem
      constructor
      · apply List.ext_getElem
        · rw [length_substrAt (by omega), hulen]
        · intro j hj₁ hj₂
          rw [length_substrAt (by omega)] at hj₁
          rw [substrAt_getElem hj₁ (by omega)]
          have hget := congrArg (fun l => l[j + 1]?) hsub
          have hlen_vz : (v ++ [z]).length = k + 2 := by
            rw [List.length_append, hvlen, List.length_singleton]
          rw [List.getElem?_eq_getElem (by rw [length_substrAt hi]; omega),
            List.getElem?_eq_getElem (by omega)] at hget
          have hval := Option.some.inj hget
          rw [substrAt_getElem (by omega) hi] at hval
          have hval' : w[i + 1 + j]'(by omega) = (v ++ [z])[j + 1]'(by omega) := by
            convert hval using 2; omega
          rw [hval', List.getElem_append_left (by omega)]
          have hget2 := congrArg (fun l => l[j]?) hdrop
          rw [List.getElem?_eq_getElem (by rw [List.length_drop, hvlen]; omega),
            List.getElem?_eq_getElem (by omega)] at hget2
          have hv2 := Option.some.inj hget2
          rw [List.getElem_drop] at hv2
          convert hv2 using 2; omega
      · have hlen_vz : (v ++ [z]).length = k + 2 := by
          rw [List.length_append, hvlen, List.length_singleton]
        have hget := congrArg (fun l => l[k + 1]?) hsub
        rw [List.getElem?_eq_getElem (by rw [length_substrAt hi]; omega),
          List.getElem?_eq_getElem (by omega)] at hget
        have hval := Option.some.inj hget
        rw [substrAt_getElem (by omega) hi] at hval
        have hval' : w[i + 1 + k]'(by omega) = (v ++ [z])[k + 1]'(by omega) := by
          convert hval using 2; omega
        rw [hval', List.getElem_append_right (by omega)]
        simp [hvlen]
    obtain ⟨h1u, h1z⟩ := hocc_uz hv₁ hdrop₁ hi₁ hsub₁
    obtain ⟨h2u, h2z⟩ := hocc_uz hv₂ hdrop₂ hi₂ hsub₂
    have h1le : i₁ + 1 ≤ pmax := hpmax_max (i₁ + 1) (by omega) h1u
    have h2le : i₂ + 1 ≤ pmax := hpmax_max (i₂ + 1) (by omega) h2u
    have hex_p1 : ∃ p₁, ∃ hp1 : p₁ < pmax,
        substrAt w p₁ k = u ∧ w[p₁ + k]'(by omega) = z := by
      by_cases hlt1 : i₁ + 1 < pmax
      · exact ⟨i₁ + 1, hlt1, h1u, h1z⟩
      · exact ⟨i₂ + 1, by omega, h2u, h2z⟩
    rcases hex_p1 with ⟨p₁, hp1_lt, hp1_u, hp1_z⟩
    -- Induction on t ≤ w.length - k - pmax: substrAt w (p₁ + t) k = substrAt w (pmax + t) k.
    have hmarch : ∀ t, t ≤ w.length - k - pmax →
        substrAt w (p₁ + t) k = substrAt w (pmax + t) k := by
      intro t
      induction t with
      | zero =>
        intro _
        simpa using hp1_u.trans hpmax_sub.symm
      | succ t ih =>
        intro ht
        have hprev : substrAt w (p₁ + t) k = substrAt w (pmax + t) k := ih (by omega)
        have hchar : w[p₁ + t + k]'(by omega) = w[pmax + t + k]'(by omega) := by
          cases t with
          | zero => simpa [z] using hp1_z
          | succ t' =>
            set vt := substrAt w (pmax + (t' + 1)) k
            have hvt_mem : vt ∈ substrSet w k :=
              mem_substrSet_iff.mpr ⟨pmax + (t' + 1), by omega, rfl⟩
            have hvt_ne : vt ≠ u := by
              intro heq
              have := hpmax_max (pmax + (t' + 1)) (by omega) heq
              omega
            have hvt_card : (rightExts w vt).card ≤ 1 := hother_le_one vt hvt_mem hvt_ne
            have hlen_vt : vt.length = k := length_substrAt (by omega)
            have hm1 : w[p₁ + (t' + 1) + k]'(by omega) ∈ rightExts w vt := by
              rw [mem_rightExts_iff, hlen_vt]
              refine mem_substrSet_iff.mpr ⟨p₁ + (t' + 1), by omega, ?_⟩
              rw [substrAt_succ_eq_append (by omega), hprev]
            have hm2 : w[pmax + (t' + 1) + k]'(by omega) ∈ rightExts w vt := by
              rw [mem_rightExts_iff, hlen_vt]
              refine mem_substrSet_iff.mpr ⟨pmax + (t' + 1), by omega, ?_⟩
              rw [substrAt_succ_eq_append (by omega)]
            exact Finset.card_le_one.mp hvt_card _ hm1 _ hm2
        apply List.ext_getElem
        · rw [length_substrAt (by omega), length_substrAt (by omega)]
        · intro j hj₁ hj₂
          rw [length_substrAt (by omega)] at hj₁
          rw [substrAt_getElem hj₁ (by omega), substrAt_getElem hj₁ (by omega)]
          by_cases hjk : j + 1 < k
          · have hget := congrArg (fun l => l[j + 1]?) hprev
            rw [List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; exact hjk),
              List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; exact hjk)] at hget
            have hv := Option.some.inj hget
            rw [substrAt_getElem hjk (by omega), substrAt_getElem hjk (by omega)] at hv
            convert hv using 2 <;> omega
          · have hjeq : j + 1 = k := by omega
            convert hchar using 2 <;> omega
    -- Plug in t = w.length - k - pmax to obtain an earlier occurrence of the length-k suffix!
    have hfinal := hmarch (w.length - k - pmax) le_rfl
    have hpos_eq : pmax + (w.length - k - pmax) = w.length - k := by omega
    rw [hpos_eq, substrAt_suffix (by omega)] at hfinal
    apply suffix_notMem_take_pred_of_alpha_le hak (by omega) hw
    refine mem_substrSet_iff.mpr ⟨p₁ + (w.length - k - pmax), ?_, ?_⟩
    · rw [List.length_take]; omega
    · rw [substrAt_take_eq (by omega)]
      exact hfinal

private lemma substrCount_mono_of_le_rightBorder [DecidableEq α] {w : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkR : k < rightBorder w) :
    substrCount w k ≤ substrCount w (k + 1) := by
  have hkw : k < w.length := lt_of_lt_of_le hkR (rightBorder_le_length w)
  have hstep := substrCount_succ_step hk1 hkw
  by_cases hak : alpha w ≤ k
  · have hkb : k < beta w := by rw [rightBorder_eq_max] at hkR; omega
    have hSpos : 1 ≤ rightBranchSum w k := by
      by_contra h0
      have hbk := (rightBranchSum_eq_zero_iff (w := w) hk1 (by omega)).mp (by omega)
      omega
    simp only [hak, ↓reduceIte] at hstep
    omega
  · simp only [hak, ↓reduceIte] at hstep
    omega

private lemma substrCount_le_of_le_le_rightBorder [DecidableEq α] {w : List α} {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkR : k ≤ rightBorder w) :
    substrCount w j ≤ substrCount w k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    exact le_trans (ih (by omega))
      (substrCount_mono_of_le_rightBorder (w := w) (by omega) (by omega))

private lemma substrCount_eq_of_plateau_start [DecidableEq α] {w : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (_hkR : k < rightBorder w)
    (heq : substrCount w k = substrCount w (k + 1)) :
    ∀ j, k ≤ j → j < rightBorder w → substrCount w j = substrCount w (j + 1) := by
  have hkw_all : ∀ j, j < rightBorder w → j < w.length :=
    fun j hj => lt_of_lt_of_le hj (rightBorder_le_length w)
  intro j hkj hjR
  induction j, hkj using Nat.le_induction with
  | base => exact heq
  | succ m hm ih =>
    have hprev := ih (by omega)
    have hstep_m := substrCount_succ_step (by omega : 1 ≤ m) (hkw_all m (by omega))
    have hstep_s := substrCount_succ_step (by omega : 1 ≤ m + 1) (hkw_all (m + 1) hjR)
    by_cases ham : alpha w ≤ m
    · simp only [ham, ↓reduceIte] at hstep_m
      have hSm : rightBranchSum w m = 1 := by omega
      have hSnext := rightBranchSum_succ_le_one (by omega) ham (hkw_all m (by omega)) (by omega)
      have has : alpha w ≤ m + 1 := by omega
      simp only [has, ↓reduceIte] at hstep_s
      have hmono := substrCount_mono_of_le_rightBorder (by omega : 1 ≤ m + 1) hjR
      omega
    · simp only [ham, ↓reduceIte] at hstep_m
      have hSm0 : rightBranchSum w m = 0 := by omega
      have hbm : beta w ≤ m :=
        (rightBranchSum_eq_zero_iff (by omega) (le_of_lt (hkw_all m (by omega)))).mp hSm0
      have hSnext0 : rightBranchSum w (m + 1) = 0 :=
        (rightBranchSum_eq_zero_iff (by omega) (le_of_lt (hkw_all (m + 1) hjR))).mpr (by omega)
      have hlt_a : m + 1 < alpha w := by rw [rightBorder_eq_max] at hjR; omega
      have hnot_as : ¬ alpha w ≤ m + 1 := by omega
      simp only [hnot_as, ↓reduceIte, hSnext0] at hstep_s
      omega

/-- **Theorem 1 (`th1`, de Luca 1999; Levé–Séébold 2001)**: For every non-empty string $w$ of
length $n$, the count array $c_w[1..n]$ decomposes into three intervals $[1..L]$, $[L..R]$, and
$[R..n]$ with:
(i) strictly increasing counts on $[1..L]$;
(ii) constant counts on $[L..R]$ (sharply stated as $L \le k < R$, repairing the literal
`L ≤ k ≤ R` boundary typo at `main.tex:172`);
(iii) step-1 decreasing counts on $[R..n]$ ending at $c_w[n] = 1$;
(iv) if $\alpha(w) \ge \beta(w)$, then $L = \beta(w)$ and $R = \alpha(w)$;
(v) if $\alpha(w) \le \beta(w)$, then $L \ge \alpha(w)$ and $R = \beta(w)$. -/
theorem theorem1_substrCount_shape [DecidableEq α] (w : List α) (hw : 1 ≤ w.length) :
    (∀ k, 1 ≤ k → k < leftBorder w → substrCount w k < substrCount w (k + 1)) ∧
    (∀ k, leftBorder w ≤ k → k < rightBorder w → substrCount w k = substrCount w (k + 1)) ∧
    (∀ k, rightBorder w ≤ k → k < w.length → substrCount w (k + 1) + 1 = substrCount w k) ∧
    substrCount w w.length = 1 ∧
    (beta w ≤ alpha w → leftBorder w = beta w ∧ rightBorder w = alpha w) ∧
    (alpha w ≤ beta w → alpha w ≤ leftBorder w ∧ rightBorder w = beta w) := by
  have hL1 : 1 ≤ leftBorder w := leftBorder_pos hw
  have hLR : leftBorder w ≤ rightBorder w := leftBorder_le_rightBorder w
  have hRn : rightBorder w ≤ w.length := rightBorder_le_length w
  have hcL : substrCount w (leftBorder w) = substrCount w (rightBorder w) :=
    substrCount_leftBorder hw
  have hpart2 : ∀ k, leftBorder w ≤ k → k < rightBorder w →
      substrCount w k = substrCount w (k + 1) := by
    intro k hLk hkR
    have h1 := substrCount_le_of_le_le_rightBorder (w := w) hL1 hLk (by omega)
    have h2 := substrCount_mono_of_le_rightBorder (w := w) (by omega) hkR
    have h3 := substrCount_le_of_le_le_rightBorder (w := w) (by omega : 1 ≤ k + 1) (by omega) le_rfl
    omega
  have hpart1 : ∀ k, 1 ≤ k → k < leftBorder w → substrCount w k < substrCount w (k + 1) := by
    intro k hk1 hkL
    have hmono := substrCount_mono_of_le_rightBorder hk1 (lt_of_lt_of_le hkL hLR)
    by_contra hnot
    have heq : substrCount w k = substrCount w (k + 1) := by omega
    have hall := substrCount_eq_of_plateau_start hk1 (lt_of_lt_of_le hkL hLR) heq
    have hkcR : substrCount w k = substrCount w (rightBorder w) := by
      have hreach : ∀ d, k + d ≤ rightBorder w → substrCount w k = substrCount w (k + d) := by
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d ih =>
          intro hd
          rw [ih (by omega), ← Nat.add_assoc]
          exact hall (k + d) (by omega) (by omega)
      have := hreach (rightBorder w - k) (by omega)
      have hadd : k + (rightBorder w - k) = rightBorder w := by omega
      rwa [hadd] at this
    have hLle := leftBorder_le_of_substrCount_eq hk1 (by omega) hkcR
    omega
  have hpart3 : ∀ k, rightBorder w ≤ k → k < w.length →
      substrCount w (k + 1) + 1 = substrCount w k := by
    intro k hRk hkn
    have hak : alpha w ≤ k := le_trans (le_max_left _ _) hRk
    have hbk : beta w ≤ k := le_trans (le_max_right _ _) hRk
    have hstep := substrCount_succ_step (by omega) hkn
    have hS0 : rightBranchSum w k = 0 := (rightBranchSum_eq_zero_iff (by omega) (by omega)).mpr hbk
    simp only [hak, ↓reduceIte, hS0] at hstep
    omega
  refine ⟨hpart1, hpart2, hpart3, substrCount_length w, ?_, ?_⟩
  · intro hba
    have hR : rightBorder w = alpha w := max_eq_left hba
    refine ⟨?_, hR⟩
    have hb1 : 1 ≤ beta w := beta_pos hw
    have hbR : beta w ≤ rightBorder w := by omega
    -- Show c[beta] = c[R] and c[k] < c[k+1] for k < beta.
    have hc_eq : ∀ d, beta w + d ≤ rightBorder w →
        substrCount w (beta w) = substrCount w (beta w + d) := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        rw [ih (by omega), ← Nat.add_assoc]
        set j := beta w + d
        have hjlt : j < alpha w := by omega
        have hstep := substrCount_succ_step (w := w) (by omega : 1 ≤ j) (by omega)
        have hS0 : rightBranchSum w j = 0 :=
          (rightBranchSum_eq_zero_iff (w := w) (by omega) (by omega)).mpr (by omega)
        have hna : ¬ alpha w ≤ j := by omega
        simp only [hna, ↓reduceIte, hS0] at hstep
        omega
    have hcb : substrCount w (beta w) = substrCount w (rightBorder w) := by
      have := hc_eq (rightBorder w - beta w) (by omega)
      have hadd : beta w + (rightBorder w - beta w) = rightBorder w := by omega
      rwa [hadd] at this
    have hL_le : leftBorder w ≤ beta w := leftBorder_le_of_substrCount_eq hb1 hbR hcb
    by_contra hne
    have hL_lt : leftBorder w < beta w := by omega
    have hstep := substrCount_succ_step (w := w) hL1 (by omega)
    have hna : ¬ alpha w ≤ leftBorder w := by omega
    have hSpos : 1 ≤ rightBranchSum w (leftBorder w) := by
      by_contra h0
      have := (rightBranchSum_eq_zero_iff (w := w) hL1 (by omega)).mp (by omega)
      omega
    simp only [hna, ↓reduceIte] at hstep
    have heq := hpart2 (leftBorder w) le_rfl (by omega)
    omega
  · intro hab
    have hR : rightBorder w = beta w := max_eq_right hab
    refine ⟨?_, hR⟩
    by_contra hlt
    have hL_lt : leftBorder w < alpha w := by omega
    have hstep := substrCount_succ_step (w := w) hL1 (by omega)
    have hna : ¬ alpha w ≤ leftBorder w := by omega
    have hSpos : 1 ≤ rightBranchSum w (leftBorder w) := by
      by_contra h0
      have := (rightBranchSum_eq_zero_iff (w := w) hL1 (by omega)).mp (by omega)
      omega
    simp only [hna, ↓reduceIte] at hstep
    have heq := hpart2 (leftBorder w) le_rfl (by omega)
    omega

/-- **Counterexample to the literal boundary typo (`main.tex:172`)**: The literal inequality
$L \le k \le R$ in Theorem 1(ii) fails at $k = R < n$, witnessed by Example 1's word
$w = \mathsf{abaabbabbab}$ ($L = 3, R = 6, c_w[6] = 6 \ne 5 = c_w[7]$). -/
theorem theorem1_literal_le_rightBorder_false :
    ∃ (w : List (Fin 2)), 1 ≤ w.length ∧
      ∃ k, leftBorder w ≤ k ∧ k ≤ rightBorder w ∧ k < w.length ∧
        substrCount w k ≠ substrCount w (k + 1) := by
  refine ⟨[0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1], by decide, 6, by decide, by decide, by decide,
    by decide⟩

/-- **Corollary (Section 3, line 185)**: For $L = L(w) < k \le |w|$, we have
$c_w[k] / k < c_w[L] / L$; consequently every length $\widetilde{k}_w$ attaining
$\delta(w)$ lies in $[1..L(w)]$. -/
theorem corollary_ratio_lt_of_leftBorder_lt [DecidableEq α] {w : List α} {k : ℕ}
    (hw : 1 ≤ w.length) (hLk : leftBorder w < k) (hkw : k ≤ w.length) :
    (substrCount w k : ℝ) / (k : ℝ) <
      (substrCount w (leftBorder w) : ℝ) / (leftBorder w : ℝ) := by
  obtain ⟨_, h2, h3, _, _, _⟩ := theorem1_substrCount_shape w hw
  have hL1 : 1 ≤ leftBorder w := leftBorder_pos hw
  have hLR : leftBorder w ≤ rightBorder w := leftBorder_le_rightBorder w
  have hc_le : substrCount w k ≤ substrCount w (leftBorder w) := by
    have hnoninc : ∀ d, leftBorder w + d ≤ w.length →
        substrCount w (leftBorder w + d) ≤ substrCount w (leftBorder w) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        set j := leftBorder w + d
        have hstep_le : substrCount w (j + 1) ≤ substrCount w j := by
          by_cases hjR : j < rightBorder w
          · have := h2 j (by omega) hjR; omega
          · have := h3 j (by omega) (by omega); omega
        have hj1 : leftBorder w + (d + 1) = j + 1 := by omega
        rw [hj1]
        exact le_trans hstep_le hprev
    have := hnoninc (k - leftBorder w) (by omega)
    have hadd : leftBorder w + (k - leftBorder w) = k := by omega
    rwa [hadd] at this
  have hL_pos : (0 : ℝ) < (leftBorder w : ℝ) := by exact_mod_cast (by omega : 0 < leftBorder w)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hcL_pos : (0 : ℝ) < (substrCount w (leftBorder w) : ℝ) := by
    have hpos : 1 ≤ substrCount w (leftBorder w) :=
      substrCount_pos (le_trans hLR (rightBorder_le_length w))
    exact_mod_cast hpos
  rw [div_lt_div_iff₀ hk_pos hL_pos]
  have hLkR : (leftBorder w : ℝ) < (k : ℝ) := by exact_mod_cast hLk
  have hc_leR : (substrCount w k : ℝ) ≤ (substrCount w (leftBorder w) : ℝ) := by
    exact_mod_cast hc_le
  calc
    (substrCount w k : ℝ) * (leftBorder w : ℝ)
      ≤ (substrCount w (leftBorder w) : ℝ) * (leftBorder w : ℝ) :=
        mul_le_mul_of_nonneg_right hc_leR (le_of_lt hL_pos)
    _ < (substrCount w (leftBorder w) : ℝ) * (k : ℝ) :=
        mul_lt_mul_of_pos_left hLkR hcL_pos

/-- **Corollary (Section 3, line 185)**: Every maximizing length $\widetilde{k}_w$ of
$\delta(w)$ satisfies $1 \le \widetilde{k}_w \le L(w)$. -/
theorem corollary_maxComplexityLen_le_leftBorder [DecidableEq α] {w : List α} {k : ℕ}
    (hk : IsMaxComplexityLen w k) :
    1 ≤ k ∧ k ≤ leftBorder w := by
  rcases hk with ⟨hk1, hkw, hmax⟩
  refine ⟨hk1, ?_⟩
  have hw : 1 ≤ w.length := le_trans hk1 hkw
  by_contra hgt
  have hLk : leftBorder w < k := by omega
  have hlt := corollary_ratio_lt_of_leftBorder_lt hw hLk hkw
  have hle := div_le_normSubstrComplexity (leftBorder_pos hw)
    (le_trans (leftBorder_le_rightBorder w) (rightBorder_le_length w))
  linarith

/-! ### Verified Examples from Sections 3 and 5.2 -/

/-- **Example 1 (`ex1`)**: For $w = \mathsf{abaabbabbab}$, $\alpha(w) = 6$ and $\beta(w) = 3$. -/
theorem example1_abaabbabbab :
    let w : List (Fin 3) := [0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1]
    alpha w = 6 ∧ beta w = 3 ∧ leftBorder w = 3 ∧ rightBorder w = 6 := by
  decide

/-- **Example 2 (`ex2`)**: Substring counts and borders for $w = \mathsf{abaabbabbab}$ and its
three right-extensions $w\mathsf{a}$, $w\mathsf{b}$, and $w\mathsf{c}$. -/
theorem example2_abaabbabbab_extensions :
    let w : List (Fin 3) := [0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1]
    (List.range' 1 11).map (substrCount w) = [2, 4, 6, 6, 6, 6, 5, 4, 3, 2, 1] ∧
    alpha (w ++ [0]) = 4 ∧ beta (w ++ [0]) = 6 ∧
    leftBorder (w ++ [0]) = 4 ∧ rightBorder (w ++ [0]) = 6 ∧
    (List.range' 1 12).map (substrCount (w ++ [0])) = [2, 4, 6, 7, 7, 7, 6, 5, 4, 3, 2, 1] ∧
    alpha (w ++ [1]) = 7 ∧ beta (w ++ [1]) = 3 ∧
    leftBorder (w ++ [1]) = 3 ∧ rightBorder (w ++ [1]) = 7 ∧
    (List.range' 1 12).map (substrCount (w ++ [1])) = [2, 4, 6, 6, 6, 6, 6, 5, 4, 3, 2, 1] ∧
    alpha (w ++ [2]) = 1 ∧ beta (w ++ [2]) = 6 ∧
    leftBorder (w ++ [2]) = 3 ∧ rightBorder (w ++ [2]) = 6 ∧
    (List.range' 1 12).map (substrCount (w ++ [2])) = [3, 5, 7, 7, 7, 7, 6, 5, 4, 3, 2, 1] := by
  decide

/-- **Figure 1 (`fig:ch`)**: For $w = \mathsf{011010011001011010010110011010011}$, $R(w) = 10$
and $\delta(w) = c_w[7] / 7 = 20 / 7$. -/
theorem figure1_example :
    let w : List (Fin 2) :=
      [0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0,
        0, 1, 1]
    rightBorder w = 10 ∧ substrCount w 7 = 20 ∧ normSubstrComplexity w = 20 / 7 := by
  intro w
  have hR : rightBorder w = 10 := by decide
  have hc7 : substrCount w 7 = 20 := by decide
  have hlen : w.length = 33 := rfl
  refine ⟨hR, hc7, ?_⟩
  apply le_antisymm
  · apply normSubstrComplexity_le (by omega)
    intro k hk1 hkw
    have hmul : substrCount w k * 7 ≤ 20 * k := by
      have hall : ∀ j ∈ Finset.Icc 1 33, substrCount w j * 7 ≤ 20 * j := by decide
      exact hall k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 7)]
    exact_mod_cast hmul
  · have hle := div_le_normSubstrComplexity (w := w) (k := 7) (by omega) (by omega)
    rw [hc7] at hle
    norm_num at hle ⊢
    exact hle

end

end Papers.arxiv_2510_16454
