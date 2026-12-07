module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "Generalized upper and
   lower Legendre conjugates for weight functions", arXiv:2505.07497 (v2),
   https://arxiv.org/abs/2505.07497, DOI: https://doi.org/10.36045/j.bbms.250615. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.OrderClosed
public import Papers.arxiv_2505_07497.WeightSequences

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Lemmas
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Sequence Growth Constants and Comparison Indices

Formalization of the asymptotic sequence constants and quotient dichotomy results from Section 2.2
of Gerhard Schindl, *Generalized upper and lower Legendre conjugates for weight functions*
(`arXiv:2505.07497v2`).

## Main declarations

* `seqIota`, `seqInf`: growth indices $\mathbf{M}_\iota$ and $\mathbf{M}_{\inf}$ in
  `ℝ≥0∞`, with monotonicity/limit characterizations for log-convex sequences
  (`seqInf_eq_seqQuot_one`, `tendsto_root_seqIota`, `tendsto_seqQuot_seqIota`, `seqIota_mul_eq`).
* `seqConstInf`, `seqConstLiminf`, `seqConstLimsup`, `seqConstSup`: asymptotic sequence comparison
  constants, comparison chain, alternative `SeqPreceq` bounds
  (`SeqPreceq.div_zero_le_seqConstSup_pow`, `seqPreceq_iff_forall_gt_seqConstLimsup`), and
  `seqIota_le_seqConstLimsup_mul_seqIota`.
* Quotient dichotomy (`seqIota_div_of_lt_top`, `seqIota_div_of_eq_top_of_lt_top`,
  `seqIota_div_of_lt_top_of_eq_top`) and an explicit non-comparable pair
  `exists_inLC_noncomparable` in $\mathcal{LC}$.

## Source correspondence

* `GeneralizedLegendreenvelope.tex`, Section 2.2 ("On weight
  sequences", `preliminarysection`, second part): `seqIota`, `seqInf`, `seqConstInf`,
  `seqConstLiminf`, `seqConstLimsup`, `seqConstSup`, properties `(a)`–`(b)`, Eq.
  `(preceqalternative)`–`(MNiotarelation)`, and item `(ii)` including Eq. `(notcomparable)`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2505_07497

section ENNRealHelpers

private lemma rpow_inv_tendsto_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
  simpa using Filter.Tendsto.rpow (tendsto_const_nhds (x := c))
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (Or.inl hc.ne')

private lemma rpow_inv_bounds {c : ℝ} (hc : 0 < c) {p : ℕ} (hp : 1 ≤ p) :
    min 1 c ≤ c ^ ((p : ℝ)⁻¹) ∧ c ^ ((p : ℝ)⁻¹) ≤ max 1 c := by
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp)
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  rcases le_total 1 c with hc1 | hc1
  · exact ⟨(min_le_left 1 c).trans (Real.one_le_rpow hc1 hp0.le),
      ((Real.rpow_le_rpow_of_exponent_le hc1 hp1).trans_eq (Real.rpow_one c)).trans
        (le_max_right 1 c)⟩
  · exact ⟨(min_le_right 1 c).trans
      ((Real.rpow_one c).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hc hc1 hp1)),
      (Real.rpow_le_one hc.le hc1 hp0.le).trans (le_max_left 1 c)⟩

private lemma liminf_mul_tendsto_one (f : ℕ → ℝ≥0∞) {g : ℕ → ℝ≥0∞}
    (hg : Tendsto g atTop (𝓝 1)) :
    Filter.liminf (fun p ↦ f p * g p) atTop = Filter.liminf f atTop := by
  have h1 : Filter.liminf f atTop * Filter.liminf g atTop ≤
      Filter.liminf (fun p ↦ f p * g p) atTop := ENNReal.le_liminf_mul
  have h2 : Filter.liminf (fun p ↦ g p * f p) atTop ≤
      Filter.limsup g atTop * Filter.liminf f atTop :=
    ENNReal.liminf_mul_le (Or.inl (hg.limsup_eq ▸ one_ne_zero))
      (Or.inl (hg.limsup_eq ▸ ENNReal.one_ne_top))
  rw [hg.liminf_eq, mul_one] at h1
  rw [hg.limsup_eq, one_mul] at h2
  exact le_antisymm (by simpa only [mul_comm (g _) (f _)] using h2) h1

private lemma limsup_mul_tendsto_one (f : ℕ → ℝ≥0∞) {g : ℕ → ℝ≥0∞}
    (hg : Tendsto g atTop (𝓝 1)) :
    Filter.limsup (fun p ↦ f p * g p) atTop = Filter.limsup f atTop := by
  have h1 : Filter.limsup f atTop * Filter.liminf g atTop ≤
      Filter.limsup (fun p ↦ f p * g p) atTop := ENNReal.le_limsup_mul
  have h2 : Filter.limsup (fun p ↦ f p * g p) atTop ≤
      Filter.limsup f atTop * Filter.limsup g atTop :=
    ENNReal.limsup_mul_le' (Or.inr (hg.limsup_eq ▸ ENNReal.one_ne_top))
      (Or.inr (hg.limsup_eq ▸ one_ne_zero))
  rw [hg.liminf_eq, mul_one] at h1; rw [hg.limsup_eq, mul_one] at h2
  exact le_antisymm h2 h1

private lemma iInf_pos_iff_liminf_pos {a : ℕ → ℝ≥0∞} (ha : ∀ p : ℕ, 1 ≤ p → 0 < a p) :
    (0 < ⨅ p : {p : ℕ // 1 ≤ p}, a p.1) ↔ 0 < Filter.liminf a atTop := by
  constructor
  · intro hpos
    refine hpos.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
    exact (eventually_ge_atTop (1 : ℕ)).mono fun p hp ↦
      iInf_le (fun q : {q : ℕ // 1 ≤ q} ↦ a q.1) ⟨p, hp⟩
  · intro hpos
    obtain ⟨c, hc0, hclim⟩ := exists_between hpos
    obtain ⟨P, hP⟩ := eventually_atTop.1 (Filter.eventually_lt_of_lt_liminf hclim)
    by_cases hP1 : P ≤ 1
    · exact hc0.trans_le (le_iInf fun ⟨p, hp⟩ ↦ (hP p (hP1.trans hp)).le)
    · have hne : (Finset.Ico 1 P).Nonempty := ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
      set m := (Finset.Ico 1 P).inf' hne a
      have hm : 0 < m := (Finset.lt_inf'_iff hne).2 fun i hi ↦ ha i (Finset.mem_Ico.1 hi).1
      refine (lt_min hc0 hm).trans_le (le_iInf fun ⟨p, hp⟩ ↦ ?_)
      rcases lt_or_ge p P with hpP | hpP
      · exact (min_le_right c m).trans (Finset.inf'_le a (Finset.mem_Ico.2 ⟨hp, hpP⟩))
      · exact (min_le_left c m).trans (hP p hpP).le

private lemma limsup_lt_top_iff_iSup_lt_top {a : ℕ → ℝ≥0∞} (ha : ∀ p : ℕ, 1 ≤ p → a p < ⊤) :
    Filter.limsup a atTop < ⊤ ↔ (⨆ p : {p : ℕ // 1 ≤ p}, a p.1) < ⊤ := by
  constructor
  · intro hlt
    obtain ⟨c, hclim, hctop⟩ := exists_between hlt
    obtain ⟨P, hP⟩ := eventually_atTop.1 (Filter.eventually_lt_of_limsup_lt hclim)
    by_cases hP1 : P ≤ 1
    · exact (iSup_le fun ⟨p, hp⟩ ↦ (hP p (hP1.trans hp)).le).trans_lt hctop
    · set m := (Finset.Ico 1 P).sup a
      have hm : m < ⊤ := (Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun i hi ↦
        ha i (Finset.mem_Ico.1 hi).1
      refine (iSup_le fun ⟨p, hp⟩ ↦ ?_).trans_lt (max_lt hctop hm)
      rcases lt_or_ge p P with hpP | hpP
      · exact (Finset.le_sup (Finset.mem_Ico.2 ⟨hp, hpP⟩)).trans (le_max_right c m)
      · exact (hP p hpP).le.trans (le_max_left c m)
  · intro hlt
    refine (Filter.limsup_le_of_le (by isBoundedDefault) ?_).trans_lt hlt
    exact (eventually_ge_atTop (1 : ℕ)).mono fun p hp ↦
      le_iSup (fun q : {q : ℕ // 1 ≤ q} ↦ a q.1) ⟨p, hp⟩

private lemma limsup_eq_zero_iff_tendsto_zero (a : ℕ → ℝ≥0∞) :
    Filter.limsup a atTop = 0 ↔ Tendsto a atTop (𝓝 0) :=
  ⟨fun h0 ↦ tendsto_order.2 ⟨fun _ hx ↦ absurd hx not_lt_bot,
    fun _ hε ↦ Filter.eventually_lt_of_limsup_lt (h0.symm ▸ hε)⟩, Tendsto.limsup_eq⟩

private lemma liminf_eq_top_iff_tendsto_top (a : ℕ → ℝ≥0∞) :
    Filter.liminf a atTop = ⊤ ↔ Tendsto a atTop (𝓝 ⊤) :=
  ⟨fun htop ↦ tendsto_order.2 ⟨fun _ hx ↦ Filter.eventually_lt_of_lt_liminf (htop.symm ▸ hx),
    fun _ hx ↦ absurd hx not_top_lt⟩, Tendsto.liminf_eq⟩

private lemma tendsto_ofReal_nhds_zero_iff {g : ℕ → ℝ} (hg : ∀ p : ℕ, 0 ≤ g p) :
    Tendsto (fun p ↦ ENNReal.ofReal (g p)) atTop (𝓝 0) ↔ Tendsto g atTop (𝓝 0) := by
  constructor
  · intro ht
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨P, hP⟩ := eventually_atTop.1
      ((tendsto_order.1 ht).2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε))
    exact ⟨P, fun p hp ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (hg p)] using
        (ENNReal.ofReal_lt_ofReal_iff hε).1 (hP p hp)⟩
  · intro ht
    refine tendsto_order.2 ⟨fun _ hx ↦ absurd hx not_lt_bot, fun b hb ↦ ?_⟩
    rcases eq_or_ne b ⊤ with rfl | hbne
    · exact Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hbne
      filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hb_pos)] with p hp
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg (hg p)] at hp
      rw [← ENNReal.ofReal_toReal hbne]
      exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).2 hp

private lemma tendsto_of_monotone_ge {a : ℕ → ℝ≥0∞} (N : ℕ)
    (ha : ∀ ⦃i j : ℕ⦄, N ≤ i → i ≤ j → a i ≤ a j) :
    Tendsto a atTop (𝓝 (⨆ p : {p : ℕ // N ≤ p}, a p.1)) := by
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨⟨p, hpN⟩, hpy⟩ := lt_iSup_iff.1 hy
    exact eventually_atTop.2 ⟨p, fun q hpq ↦ hpy.trans_le (ha hpN hpq)⟩
  · exact (eventually_ge_atTop N).mono fun p hp ↦
      (le_iSup (fun q : {q : ℕ // N ≤ q} ↦ a q.1) ⟨p, hp⟩).trans_lt hz

end ENNRealHelpers

/-! ### Sequence Growth Constants and Comparisons (Section 2.2) -/

section SequenceConstants

/-- The limit inferior growth index $\mathbf{M}_\iota := \liminf_{p \to \infty}
(M_p / M_0)^{1/p} \in \mathbb{R}_{\ge 0}^\infty$ of a sequence $M$. -/
noncomputable def seqIota (M : ℕ → ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun p : ℕ ↦ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹))) atTop

lemma seqIota_def (M : ℕ → ℝ) :
    seqIota M =
      Filter.liminf (fun p : ℕ ↦ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹))) atTop := rfl

lemma seqIota_eq_liminf_root {M : ℕ → ℝ} (hM : IsPosSeq M) :
    seqIota M = Filter.liminf (fun p : ℕ ↦ ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹))) atTop := by
  have heq : (fun p : ℕ ↦ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹))) =
      fun p : ℕ ↦ ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹)) *
        ENNReal.ofReal ((M 0)⁻¹ ^ ((p : ℝ)⁻¹)) := by
    funext p
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hM p).le _),
      ← Real.mul_rpow (hM p).le (inv_pos.2 (hM 0)).le, div_eq_mul_inv]
  rw [seqIota_def, heq]
  exact liminf_mul_tendsto_one _ (by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal (rpow_inv_tendsto_one (inv_pos.2 (hM 0))))

lemma seqIota_eq_top_iff_tendsto {M : ℕ → ℝ} (hM : IsPosSeq M) :
    seqIota M = ⊤ ↔ Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop := by
  rw [seqIota_eq_liminf_root hM, liminf_eq_top_iff_tendsto_top, ENNReal.tendsto_ofReal_nhds_top]

/-- The infimal growth constant $\mathbf{M}_{\inf} := \inf_{p \ge 1} (M_p / M_0)^{1/p} \in
\mathbb{R}_{\ge 0}^\infty$ of a sequence $M$. -/
noncomputable def seqInf (M : ℕ → ℝ) : ℝ≥0∞ :=
  ⨅ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p.1 / M 0) ^ ((p.1 : ℝ)⁻¹))

lemma seqInf_def (M : ℕ → ℝ) :
    seqInf M = ⨅ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p.1 / M 0) ^ ((p.1 : ℝ)⁻¹)) := rfl

lemma zero_lt_seqInf_iff_zero_lt_seqIota {M : ℕ → ℝ} (hM : IsPosSeq M) :
    0 < seqInf M ↔ 0 < seqIota M := by
  rw [seqInf_def, seqIota_def]
  exact iInf_pos_iff_liminf_pos (a := fun p : ℕ ↦ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹)))
    fun p _ ↦ ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (div_pos (hM p) (hM 0)) _)

lemma seqInf_le_seqIota (M : ℕ → ℝ) : seqInf M ≤ seqIota M := by
  rw [seqInf_def, seqIota_def]
  exact Filter.le_liminf_of_le (by isBoundedDefault) ((eventually_ge_atTop (1 : ℕ)).mono fun p hp ↦
    iInf_le (fun q : {q : ℕ // 1 ≤ q} ↦ ENNReal.ofReal ((M q.1 / M 0) ^ ((q.1 : ℝ)⁻¹))) ⟨p, hp⟩)

lemma seqInf_mul_ge {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    seqInf M * seqInf N ≤ seqInf (M * N) := by
  rw [seqInf_def]; refine le_iInf fun ⟨p, hp⟩ ↦ ?_
  have h1 : seqInf M ≤ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹)) := seqInf_def M ▸
    iInf_le (fun q : {q : ℕ // 1 ≤ q} ↦ ENNReal.ofReal ((M q.1 / M 0) ^ ((q.1 : ℝ)⁻¹))) ⟨p, hp⟩
  have h2 : seqInf N ≤ ENNReal.ofReal ((N p / N 0) ^ ((p : ℝ)⁻¹)) := seqInf_def N ▸
    iInf_le (fun q : {q : ℕ // 1 ≤ q} ↦ ENNReal.ofReal ((N q.1 / N 0) ^ ((q.1 : ℝ)⁻¹))) ⟨p, hp⟩
  refine (mul_le_mul' h1 h2).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos (hM p) (hM 0)).le _),
    ← Real.mul_rpow (div_pos (hM p) (hM 0)).le (div_pos (hN p) (hN 0)).le]
  simp only [Pi.mul_apply, mul_div_mul_comm]

lemma seqIota_mul_ge {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    seqIota M * seqIota N ≤ seqIota (M * N) := by
  have heq : (fun p : ℕ ↦ ENNReal.ofReal (((M * N) p / (M * N) 0) ^ ((p : ℝ)⁻¹))) =
      fun p : ℕ ↦ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹)) *
        ENNReal.ofReal ((N p / N 0) ^ ((p : ℝ)⁻¹)) := by
    funext p
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos (hM p) (hM 0)).le _),
      ← Real.mul_rpow (div_pos (hM p) (hM 0)).le (div_pos (hN p) (hN 0)).le]
    simp only [Pi.mul_apply, mul_div_mul_comm]
  rw [seqIota_def, seqIota_def, seqIota_def, heq]
  exact ENNReal.le_liminf_mul

section LogConvexConstants

lemma seqInf_eq_seqQuot_one {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M) :
    seqInf M = ENNReal.ofReal (seqQuot M 1) := by
  rw [seqInf_def]
  refine le_antisymm ?_ (le_iInf fun ⟨p, hp⟩ ↦ ENNReal.ofReal_le_ofReal ?_)
  · simpa [seqQuot_succ] using iInf_le
      (fun q : {q : ℕ // 1 ≤ q} ↦ ENNReal.ofReal ((M q.1 / M 0) ^ ((q.1 : ℝ)⁻¹))) ⟨1, le_rfl⟩
  · simpa [seqQuot_succ] using hlog.root_mono hM le_rfl hp

lemma tendsto_root_seqIota {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M) :
    Tendsto (fun p : ℕ ↦ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹))) atTop (𝓝 (seqIota M)) := by
  have ht := tendsto_of_monotone_ge (a := fun p : ℕ ↦ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹))) 1
    fun _ _ hi hij ↦ ENNReal.ofReal_le_ofReal (hlog.root_mono hM hi hij)
  rw [← ht.liminf_eq] at ht
  rwa [seqIota_def]

lemma tendsto_seqQuot_seqIota {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M) :
    Tendsto (fun p : ℕ ↦ ENNReal.ofReal (seqQuot M p)) atTop (𝓝 (seqIota M)) := by
  set L := ⨆ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal (seqQuot M p.1)
  have hLq : Tendsto (fun p : ℕ ↦ ENNReal.ofReal (seqQuot M p)) atTop (𝓝 L) :=
    tendsto_of_monotone_ge 1 fun _ _ hi hij ↦ ENNReal.ofReal_le_ofReal (seqQuot_mono hM hlog hi hij)
  suffices h : L = seqIota M by rwa [← h]
  apply le_antisymm
  · refine iSup_le fun ⟨q, hq⟩ ↦ ?_
    set c := (M q / M 0) * (seqQuot M q)⁻¹ ^ q
    have hcq : 0 < c := mul_pos (div_pos (hM q) (hM 0)) (pow_pos (inv_pos.2 (seqQuot_pos hM q)) q)
    have hlow : ∀ p ≥ q, c ^ ((p : ℝ)⁻¹) * seqQuot M q ≤ (M p / M 0) ^ ((p : ℝ)⁻¹) := by
      intro p hpq
      have hdiv : c * (seqQuot M q) ^ p ≤ M p / M 0 := by
        have hprod := div_eq_prod_seqQuot hM p
        have hsplit : Finset.Icc 1 p = Finset.Icc 1 q ∪ Finset.Icc (q + 1) p := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        rw [hsplit, Finset.prod_union (Finset.disjoint_left.2 fun i h1 h2 ↦ by
          simp only [Finset.mem_Icc] at h1 h2; omega), ← div_eq_prod_seqQuot hM q] at hprod
        have htail : (seqQuot M q) ^ (p - q) ≤ ∏ i ∈ Finset.Icc (q + 1) p, seqQuot M i := by
          have hcard : (Finset.Icc (q + 1) p).card = p - q := by rw [Nat.card_Icc]; omega
          calc (seqQuot M q) ^ (p - q)
              = ∏ _ ∈ Finset.Icc (q + 1) p, seqQuot M q := by rw [Finset.prod_const, hcard]
            _ ≤ ∏ i ∈ Finset.Icc (q + 1) p, seqQuot M i :=
                Finset.prod_le_prod₀ (fun _ _ ↦ (seqQuot_pos hM q).le) fun i hi ↦
                  seqQuot_mono hM hlog hq (by have := (Finset.mem_Icc.1 hi).1; omega)
        have hceq : c * (seqQuot M q) ^ p = (M q / M 0) * (seqQuot M q) ^ (p - q) := by
          dsimp only [c]
          nth_rw 1 [show p = q + (p - q) by omega]
          rw [pow_add, ← mul_assoc, mul_assoc (M q / M 0), inv_pow,
            inv_mul_cancel₀ (pow_ne_zero q (seqQuot_pos hM q).ne'), mul_one]
        rw [hceq, hprod]
        exact mul_le_mul_of_nonneg_left htail (div_pos (hM q) (hM 0)).le
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hq.trans hpq
      have hpow := Real.rpow_le_rpow (mul_nonneg hcq.le (pow_nonneg (seqQuot_pos hM q).le p))
        hdiv (inv_nonneg.2 hp0.le)
      rwa [Real.mul_rpow hcq.le (pow_nonneg (seqQuot_pos hM q).le p),
        ← Real.rpow_natCast (seqQuot M q) p, ← Real.rpow_mul (seqQuot_pos hM q).le,
        mul_inv_cancel₀ hp0.ne', Real.rpow_one] at hpow
    have hlim_low : Tendsto (fun p : ℕ ↦ ENNReal.ofReal (c ^ ((p : ℝ)⁻¹) * seqQuot M q))
        atTop (𝓝 (ENNReal.ofReal (seqQuot M q))) := by
      simpa only [one_mul] using ENNReal.tendsto_ofReal ((rpow_inv_tendsto_one hcq).mul_const _)
    exact hlim_low.liminf_eq.symm.trans_le (Filter.liminf_le_liminf ((eventually_ge_atTop q).mono
      fun p hp ↦ ENNReal.ofReal_le_ofReal (hlow p hp)) (by isBoundedDefault) (by isBoundedDefault))
  · refine (tendsto_root_seqIota hM hlog).liminf_eq ▸ ?_
    exact (Filter.liminf_le_liminf ((eventually_ge_atTop (1 : ℕ)).mono fun p hp ↦
      ENNReal.ofReal_le_ofReal (hlog.root_le_seqQuot hM hp)) (by isBoundedDefault)
      (by isBoundedDefault)).trans_eq hLq.liminf_eq

lemma zero_lt_seqIota {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M) :
    0 < seqIota M :=
  (seqInf_eq_seqQuot_one hM hlog ▸ ENNReal.ofReal_pos.2 (seqQuot_pos hM 1)).trans_le
    (seqInf_le_seqIota M)

lemma seqIota_mul_eq {M N : ℕ → ℝ} (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N) :
    seqIota (M * N) = seqIota M * seqIota N := by
  have hprod := ENNReal.Tendsto.mul (tendsto_root_seqIota hM hMlog)
    (Or.inl (zero_lt_seqIota hM hMlog).ne') (tendsto_root_seqIota hN hNlog)
    (Or.inl (zero_lt_seqIota hN hNlog).ne')
  have heq : (fun p : ℕ ↦ ENNReal.ofReal (((M * N) p / (M * N) 0) ^ ((p : ℝ)⁻¹))) =
      fun p : ℕ ↦ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹)) *
        ENNReal.ofReal ((N p / N 0) ^ ((p : ℝ)⁻¹)) := funext fun p ↦ by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos (hM p) (hM 0)).le _),
      ← Real.mul_rpow (div_pos (hM p) (hM 0)).le (div_pos (hN p) (hN 0)).le]
    simp only [Pi.mul_apply, mul_div_mul_comm]
  exact tendsto_nhds_unique (heq ▸ tendsto_root_seqIota (hM.mul hN) (hMlog.mul hNlog)) hprod

lemma InLC.seqIota_eq_top {M : ℕ → ℝ} (hM : InLC M) : seqIota M = ⊤ :=
  (seqIota_eq_top_iff_tendsto hM.isPosSeq).2 hM.tendsto_root

end LogConvexConstants

section ComparisonConstants

/-- Infimal comparison constant $\inf_{p \ge 1} \left(\frac{M_p / M_0}{N_p / N_0}\right)^{1/p}$. -/
noncomputable def seqConstInf (M N : ℕ → ℝ) : ℝ≥0∞ :=
  ⨅ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal (((M p.1 / M 0) / (N p.1 / N 0)) ^ ((p.1 : ℝ)⁻¹))

lemma seqConstInf_def (M N : ℕ → ℝ) :
    seqConstInf M N =
      ⨅ p : {p : ℕ // 1 ≤ p},
        ENNReal.ofReal (((M p.1 / M 0) / (N p.1 / N 0)) ^ ((p.1 : ℝ)⁻¹)) := rfl

/-- Limit inferior comparison constant
$\liminf_{p \to \infty} \left(\frac{M_p / M_0}{N_p / N_0}\right)^{1/p}$. -/
noncomputable def seqConstLiminf (M N : ℕ → ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun p : ℕ ↦ ENNReal.ofReal (((M p / M 0) / (N p / N 0)) ^ ((p : ℝ)⁻¹))) atTop

lemma seqConstLiminf_def (M N : ℕ → ℝ) :
    seqConstLiminf M N =
      Filter.liminf (fun p : ℕ ↦ ENNReal.ofReal (((M p / M 0) / (N p / N 0)) ^ ((p : ℝ)⁻¹)))
        atTop := rfl

/-- Limit superior comparison constant $\underline{C}_{\mathbf{M} \preceq \mathbf{N}} :=
\limsup_{p \to \infty} \left(\frac{M_p / M_0}{N_p / N_0}\right)^{1/p}$. -/
noncomputable def seqConstLimsup (M N : ℕ → ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun p : ℕ ↦ ENNReal.ofReal (((M p / M 0) / (N p / N 0)) ^ ((p : ℝ)⁻¹))) atTop

lemma seqConstLimsup_def (M N : ℕ → ℝ) :
    seqConstLimsup M N =
      Filter.limsup (fun p : ℕ ↦ ENNReal.ofReal (((M p / M 0) / (N p / N 0)) ^ ((p : ℝ)⁻¹)))
        atTop := rfl

/-- Supremal comparison constant $C_{\mathbf{M} \preceq \mathbf{N}} :=
\sup_{p \ge 1} \left(\frac{M_p / M_0}{N_p / N_0}\right)^{1/p}$. -/
noncomputable def seqConstSup (M N : ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal (((M p.1 / M 0) / (N p.1 / N 0)) ^ ((p.1 : ℝ)⁻¹))

lemma seqConstSup_def (M N : ℕ → ℝ) :
    seqConstSup M N =
      ⨆ p : {p : ℕ // 1 ≤ p},
        ENNReal.ofReal (((M p.1 / M 0) / (N p.1 / N 0)) ^ ((p.1 : ℝ)⁻¹)) := rfl

lemma seqConstInf_le_seqConstLiminf (M N : ℕ → ℝ) : seqConstInf M N ≤ seqConstLiminf M N := by
  rw [seqConstInf_def, seqConstLiminf_def]
  exact Filter.le_liminf_of_le (by isBoundedDefault) ((eventually_ge_atTop (1 : ℕ)).mono fun p hp ↦
    iInf_le (fun q : {q : ℕ // 1 ≤ q} ↦
      ENNReal.ofReal (((M q.1 / M 0) / (N q.1 / N 0)) ^ ((q.1 : ℝ)⁻¹))) ⟨p, hp⟩)

lemma seqConstLiminf_le_seqConstLimsup (M N : ℕ → ℝ) :
    seqConstLiminf M N ≤ seqConstLimsup M N :=
  Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)

lemma seqConstLimsup_le_seqConstSup (M N : ℕ → ℝ) :
    seqConstLimsup M N ≤ seqConstSup M N := by
  rw [seqConstLimsup_def, seqConstSup_def]
  exact Filter.limsup_le_of_le (by isBoundedDefault) ((eventually_ge_atTop (1 : ℕ)).mono fun p hp ↦
    le_iSup (fun q : {q : ℕ // 1 ≤ q} ↦
      ENNReal.ofReal (((M q.1 / M 0) / (N q.1 / N 0)) ^ ((q.1 : ℝ)⁻¹))) ⟨p, hp⟩)

lemma zero_lt_seqConstSup {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    0 < seqConstSup M N := by
  rw [seqConstSup_def]
  have h1 : 0 < ENNReal.ofReal (((M 1 / M 0) / (N 1 / N 0)) ^ ((1 : ℝ)⁻¹)) :=
    ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (div_pos (div_pos (hM 1) (hM 0))
      (div_pos (hN 1) (hN 0))) _)
  refine h1.trans_le ?_
  simpa using le_iSup (fun q : {q : ℕ // 1 ≤ q} ↦
    ENNReal.ofReal (((M q.1 / M 0) / (N q.1 / N 0)) ^ ((q.1 : ℝ)⁻¹))) ⟨1, le_rfl⟩

lemma zero_lt_seqConstInf_iff_zero_lt_seqConstLiminf {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hN : IsPosSeq N) :
    0 < seqConstInf M N ↔ 0 < seqConstLiminf M N := by
  rw [seqConstInf_def, seqConstLiminf_def]
  exact iInf_pos_iff_liminf_pos
    (a := fun p : ℕ ↦ ENNReal.ofReal (((M p / M 0) / (N p / N 0)) ^ ((p : ℝ)⁻¹)))
    fun p _ ↦ ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (div_pos (div_pos (hM p) (hM 0))
      (div_pos (hN p) (hN 0))) _)

lemma seqConstLimsup_lt_top_iff_seqConstSup_lt_top (M N : ℕ → ℝ) :
    seqConstLimsup M N < ⊤ ↔ seqConstSup M N < ⊤ := by
  rw [seqConstLimsup_def, seqConstSup_def]
  exact limsup_lt_top_iff_iSup_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

lemma seqConstSup_eq_sInf {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    seqConstSup M N =
      sInf {x : ℝ≥0∞ | ∃ C : ℝ, 0 < C ∧ x = ENNReal.ofReal C ∧
        ∀ p : ℕ, M p / M 0 ≤ C ^ p * (N p / N 0)} := by
  apply le_antisymm
  · refine le_sInf fun _ ⟨C, hC0, hxeq, hC⟩ ↦ hxeq ▸ (seqConstSup_def M N ▸ iSup_le fun ⟨p, hp⟩ ↦
      ENNReal.ofReal_le_ofReal ?_)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
    have hpow := Real.rpow_le_rpow (div_pos (div_pos (hM p) (hM 0))
      (div_pos (hN p) (hN 0))).le ((div_le_iff₀ (div_pos (hN p) (hN 0))).2 (hC p))
      (inv_nonneg.2 hp0.le)
    rwa [← Real.rpow_natCast C p, ← Real.rpow_mul hC0.le, mul_inv_cancel₀ hp0.ne',
      Real.rpow_one] at hpow
  · rcases eq_or_ne (seqConstSup M N) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · set C := (seqConstSup M N).toReal
      have hC0 : 0 < C := ENNReal.toReal_pos (zero_lt_seqConstSup hM hN).ne' hne
      have hCb : ∀ p : ℕ, M p / M 0 ≤ C ^ p * (N p / N 0) := fun p ↦ by
        rcases eq_or_ne p 0 with rfl | hp0
        · simp [div_self (hM.ne_zero 0), div_self (hN.ne_zero 0)]
        · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
          have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
          have hle := ENNReal.toReal_mono hne (seqConstSup_def M N ▸ le_iSup
            (fun q : {q : ℕ // 1 ≤ q} ↦
              ENNReal.ofReal (((M q.1 / M 0) / (N q.1 / N 0)) ^ ((q.1 : ℝ)⁻¹))) ⟨p, hp1⟩)
          rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (div_pos (div_pos (hM p) (hM 0))
            (div_pos (hN p) (hN 0))).le _)] at hle
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos (div_pos (hM p) (hM 0))
            (div_pos (hN p) (hN 0))).le _) hle hpR.le
          rwa [← Real.rpow_mul (div_pos (div_pos (hM p) (hM 0)) (div_pos (hN p) (hN 0))).le,
            inv_mul_cancel₀ hpR.ne', Real.rpow_one, Real.rpow_natCast,
            div_le_iff₀ (div_pos (hN p) (hN 0))] at hpow
      exact (ENNReal.ofReal_toReal hne) ▸ sInf_le ⟨C, hC0, rfl, hCb⟩

lemma seqConstLimsup_eq_zero_iff_seqTriangle {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hN : IsPosSeq N) :
    seqConstLimsup M N = 0 ↔ SeqTriangle M N := by
  have heq : (fun p : ℕ ↦ ENNReal.ofReal (((M p / M 0) / (N p / N 0)) ^ ((p : ℝ)⁻¹))) =
      fun p : ℕ ↦ ENNReal.ofReal ((M p / N p) ^ ((p : ℝ)⁻¹)) *
        ENNReal.ofReal ((N 0 / M 0) ^ ((p : ℝ)⁻¹)) := funext fun p ↦ by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos (hM p) (hN p)).le _),
      ← Real.mul_rpow (div_pos (hM p) (hN p)).le (div_pos (hN 0) (hM 0)).le]
    congr 2; field_simp [hM.ne_zero 0, hN.ne_zero 0, hN.ne_zero p]
  have h1 : Tendsto (fun p : ℕ ↦ ENNReal.ofReal ((N 0 / M 0) ^ ((p : ℝ)⁻¹))) atTop (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal (rpow_inv_tendsto_one (div_pos (hN 0) (hM 0)))
  rw [seqConstLimsup_def, heq, limsup_mul_tendsto_one _ h1, limsup_eq_zero_iff_tendsto_zero,
    seqTriangle_iff]
  exact tendsto_ofReal_nhds_zero_iff fun p ↦ Real.rpow_nonneg (div_pos (hM p) (hN p)).le _

lemma seqPreceq_iff_seqConstSup_lt_top {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    SeqPreceq M N ↔ seqConstSup M N < ⊤ := by
  have hc : 0 < N 0 / M 0 := div_pos (hN 0) (hM 0)
  have hmin : 0 < ENNReal.ofReal (min 1 (N 0 / M 0)) := ENNReal.ofReal_pos.2 (lt_min zero_lt_one hc)
  have hmax : ENNReal.ofReal (max 1 (N 0 / M 0)) < ⊤ := ENNReal.ofReal_lt_top
  have hrel : ∀ p : {p : ℕ // 1 ≤ p},
      ENNReal.ofReal (((M p.1 / M 0) / (N p.1 / N 0)) ^ ((p.1 : ℝ)⁻¹)) =
        ENNReal.ofReal ((M p.1 / N p.1) ^ ((p.1 : ℝ)⁻¹)) *
          ENNReal.ofReal ((N 0 / M 0) ^ ((p.1 : ℝ)⁻¹)) := fun p ↦ by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos (hM p.1) (hN p.1)).le _),
      ← Real.mul_rpow (div_pos (hM p.1) (hN p.1)).le hc.le]
    congr 2; field_simp [hM.ne_zero 0, hN.ne_zero 0, hN.ne_zero p.1]
  rw [seqPreceq_iff, seqConstSup_def]
  constructor
  · intro hlt
    refine (iSup_le fun p ↦ ?_).trans_lt (ENNReal.mul_lt_top hlt hmax)
    rw [hrel p]
    exact mul_le_mul' (le_iSup (fun q : {q : ℕ // 1 ≤ q} ↦
      ENNReal.ofReal ((M q.1 / N q.1) ^ ((q.1 : ℝ)⁻¹))) p)
      (ENNReal.ofReal_le_ofReal (rpow_inv_bounds hc p.2).2)
  · intro hlt
    have hmul : (⨆ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p.1 / N p.1) ^ ((p.1 : ℝ)⁻¹))) *
        ENNReal.ofReal (min 1 (N 0 / M 0)) ≤
        ⨆ q : {q : ℕ // 1 ≤ q},
          ENNReal.ofReal (((M q.1 / M 0) / (N q.1 / N 0)) ^ ((q.1 : ℝ)⁻¹)) := by
      rw [ENNReal.iSup_mul]
      refine iSup_le fun p ↦ (mul_le_mul' le_rfl
        (ENNReal.ofReal_le_ofReal (rpow_inv_bounds hc p.2).1)).trans ?_
      rw [← hrel p]
      exact le_iSup (fun q : {q : ℕ // 1 ≤ q} ↦
        ENNReal.ofReal (((M q.1 / M 0) / (N q.1 / N 0)) ^ ((q.1 : ℝ)⁻¹))) p
    by_contra htop; rw [not_lt_top_iff] at htop
    have hmul_lt := hmul.trans_lt hlt
    rw [htop, ENNReal.top_mul hmin.ne'] at hmul_lt
    exact not_top_lt hmul_lt

lemma seqPreceq_iff_seqConstLimsup_lt_top {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    SeqPreceq M N ↔ seqConstLimsup M N < ⊤ :=
  (seqPreceq_iff_seqConstSup_lt_top hM hN).trans
    (seqConstLimsup_lt_top_iff_seqConstSup_lt_top M N).symm

/-- Eq. `(preceqalternative)`: if $\mathbf{M} \preceq \mathbf{N}$, then
$M_p / M_0 \le C_{\mathbf{M} \preceq \mathbf{N}}^p (N_p / N_0)$ for all $p \in \mathbb{N}$. -/
lemma SeqPreceq.div_zero_le_seqConstSup_pow {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hMN : SeqPreceq M N) (p : ℕ) :
    M p / M 0 ≤ (seqConstSup M N).toReal ^ p * (N p / N 0) := by
  have hlt := (seqPreceq_iff_seqConstSup_lt_top hM hN).1 hMN
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [div_self (hM.ne_zero 0), div_self (hN.ne_zero 0)]
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
    have hle := ENNReal.toReal_mono hlt.ne (seqConstSup_def M N ▸ le_iSup
      (fun q : {q : ℕ // 1 ≤ q} ↦
        ENNReal.ofReal (((M q.1 / M 0) / (N q.1 / N 0)) ^ ((q.1 : ℝ)⁻¹))) ⟨p, hp1⟩)
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (div_pos (div_pos (hM p) (hM 0))
      (div_pos (hN p) (hN 0))).le _)] at hle
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos (div_pos (hM p) (hM 0))
      (div_pos (hN p) (hN 0))).le _) hle hpR.le
    rwa [← Real.rpow_mul (div_pos (div_pos (hM p) (hM 0)) (div_pos (hN p) (hN 0))).le,
      inv_mul_cancel₀ hpR.ne', Real.rpow_one, Real.rpow_natCast,
      div_le_iff₀ (div_pos (hN p) (hN 0))] at hpow

lemma seqPreceq_iff_forall_le_seqConstSup {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    SeqPreceq M N ↔
      seqConstSup M N < ⊤ ∧ ∀ p : ℕ, M p / M 0 ≤ (seqConstSup M N).toReal ^ p * (N p / N 0) :=
  ⟨fun hMN ↦ ⟨(seqPreceq_iff_seqConstSup_lt_top hM hN).1 hMN,
    fun p ↦ hMN.div_zero_le_seqConstSup_pow hM hN p⟩,
    fun h ↦ (seqPreceq_iff_seqConstSup_lt_top hM hN).2 h.1⟩

lemma exists_le_mul_pow_of_seqConstLimsup_lt_ofReal {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hN : IsPosSeq N) {h : ℝ}
    (hh : seqConstLimsup M N < ENNReal.ofReal h) :
    ∃ C > (0 : ℝ), ∀ p : ℕ, M p ≤ C * h ^ p * N p := by
  have hh0 : 0 < h := by
    by_contra hle; push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hh; exact not_lt_bot hh
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.1 (Filter.eventually_lt_of_limsup_lt hh)
  set P := max 1 P₀
  set C := max (M 0 / N 0) ((Finset.range P).sup' ⟨0, Finset.mem_range.2 (by omega)⟩
    (fun q ↦ M q / (h ^ q * N q)))
  refine ⟨C, (div_pos (hM 0) (hN 0)).trans_le (le_max_left _ _), fun p ↦ ?_⟩
  rcases lt_or_ge p P with hpP | hpP
  · have hle := (Finset.le_sup' (fun q ↦ M q / (h ^ q * N q)) (Finset.mem_range.2 hpP)).trans
      (le_max_right (M 0 / N 0) _)
    rw [div_le_iff₀ (mul_pos (pow_pos hh0 p) (hN p))] at hle
    simpa [mul_assoc] using hle
  · have hpR : (0 : ℝ) < p := by exact_mod_cast (le_max_left 1 P₀).trans hpP
    have hlt := (ENNReal.ofReal_lt_ofReal_iff hh0).1 (hP₀ p ((le_max_right 1 P₀).trans hpP))
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos (div_pos (hM p) (hM 0))
      (div_pos (hN p) (hN 0))).le _) hlt.le hpR.le
    rw [← Real.rpow_mul (div_pos (div_pos (hM p) (hM 0)) (div_pos (hN p) (hN 0))).le,
      inv_mul_cancel₀ hpR.ne', Real.rpow_one, Real.rpow_natCast,
      div_le_iff₀ (div_pos (hN p) (hN 0))] at hpow
    have h1 := mul_le_mul_of_nonneg_right hpow (hM 0).le
    rw [div_mul_cancel₀ _ (hM.ne_zero 0)] at h1
    calc M p ≤ (M 0 / N 0) * h ^ p * N p := h1.trans_eq (by ring)
      _ ≤ C * h ^ p * N p := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh0.le p)) (hN p).le

/-- Eq. `(preceqalternative1)`: characterization of $\mathbf{M} \preceq \mathbf{N}$ via bounds
with arbitrary $h > \underline{C}_{\mathbf{M} \preceq \mathbf{N}}$. -/
lemma seqPreceq_iff_forall_gt_seqConstLimsup {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    SeqPreceq M N ↔
      seqConstLimsup M N < ⊤ ∧
        ∀ h : ℝ, seqConstLimsup M N < ENNReal.ofReal h →
          ∃ C > (0 : ℝ), ∀ p : ℕ, M p ≤ C * h ^ p * N p :=
  ⟨fun hMN ↦ ⟨(seqPreceq_iff_seqConstLimsup_lt_top hM hN).1 hMN,
    fun _ hh ↦ exists_le_mul_pow_of_seqConstLimsup_lt_ofReal hM hN hh⟩,
    fun h ↦ (seqPreceq_iff_seqConstLimsup_lt_top hM hN).2 h.1⟩

lemma seqConstSup_le_mul_seqConstLimsup {M N : ℕ → ℝ}
    (hpos : 0 < seqConstLimsup M N) (hlt : seqConstLimsup M N < ⊤) :
    ∃ D ≥ (1 : ℝ), seqConstSup M N ≤ ENNReal.ofReal D * seqConstLimsup M N := by
  have hsup := (seqConstLimsup_lt_top_iff_seqConstSup_lt_top M N).1 hlt
  have hl_pos := ENNReal.toReal_pos hpos.ne' hlt.ne
  set D := max 1 ((seqConstSup M N).toReal / (seqConstLimsup M N).toReal)
  refine ⟨D, le_max_left 1 _, ?_⟩
  rw [← ENNReal.ofReal_toReal hsup.ne, ← ENNReal.ofReal_toReal hlt.ne,
    ← ENNReal.ofReal_mul (zero_le_one.trans (le_max_left 1 _))]
  exact ENNReal.ofReal_le_ofReal (by
    calc (seqConstSup M N).toReal
        = ((seqConstSup M N).toReal / (seqConstLimsup M N).toReal) *
            (seqConstLimsup M N).toReal := (div_mul_cancel₀ _ hl_pos.ne').symm
      _ ≤ D * (seqConstLimsup M N).toReal :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hl_pos.le)

/-- Eq. `(MNiotarelation)`: when $\underline{C}_{\mathbf{M} \preceq \mathbf{N}} \in (0, +\infty)$,
$\mathbf{M}_\iota \le \underline{C}_{\mathbf{M} \preceq \mathbf{N}} \mathbf{N}_\iota$. -/
lemma seqIota_le_seqConstLimsup_mul_seqIota {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hpos : 0 < seqConstLimsup M N) (hlt : seqConstLimsup M N < ⊤) :
    seqIota M ≤ seqConstLimsup M N * seqIota N := by
  rcases eq_or_ne (seqIota N) ⊤ with hNtop | hNne
  · rw [hNtop, ENNReal.mul_top hpos.ne']; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set δ : ℝ := (ε : ℝ) / ((seqIota N).toReal + 1)
    have hδ : 0 < δ := div_pos hε (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one)
    set h : ℝ := (seqConstLimsup M N).toReal + δ
    have hh0 : 0 < h := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδ
    have hlt_h : seqConstLimsup M N < ENNReal.ofReal h :=
      ENNReal.ofReal_toReal hlt.ne ▸ (ENNReal.ofReal_lt_ofReal_iff hh0).2 (lt_add_of_pos_right _ hδ)
    have hev : ∀ᶠ p in atTop,
        ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹)) ≤
          ENNReal.ofReal h * ENNReal.ofReal ((N p / N 0) ^ ((p : ℝ)⁻¹)) := by
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt_h, eventually_ge_atTop (1 : ℕ)] with
        p hp _
      have hp_le := ((ENNReal.ofReal_lt_ofReal_iff hh0).1 hp).le
      rw [Real.div_rpow (div_pos (hM p) (hM 0)).le (div_pos (hN p) (hN 0)).le,
        div_le_iff₀ (Real.rpow_pos_of_pos (div_pos (hN p) (hN 0)) _)] at hp_le
      exact (ENNReal.ofReal_mul hh0.le).symm ▸ ENNReal.ofReal_le_ofReal hp_le
    have hlim : seqIota M ≤ ENNReal.ofReal h * seqIota N := by
      have hle := (Filter.liminf_le_liminf hev (by isBoundedDefault) (by isBoundedDefault)).trans
        (ENNReal.liminf_mul_le (u := fun _ : ℕ ↦ ENNReal.ofReal h)
          (Or.inl (by simp [Filter.limsup_const, hh0]))
          (Or.inl (by simp [Filter.limsup_const])))
      simpa only [seqIota_def, Filter.limsup_const] using hle
    refine hlim.trans ?_
    rw [show h = (seqConstLimsup M N).toReal + δ from rfl,
      ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le, ENNReal.ofReal_toReal hlt.ne, add_mul]
    refine add_le_add le_rfl ?_
    rw [← ENNReal.ofReal_toReal hNne, ← ENNReal.ofReal_mul hδ.le]
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal
    calc δ * (seqIota N).toReal
        = (ε : ℝ) * ((seqIota N).toReal / ((seqIota N).toReal + 1)) := by dsimp [δ]; ring
      _ ≤ (ε : ℝ) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one)).2
              (le_add_of_nonneg_right zero_le_one)) ε.coe_nonneg
      _ = (ε : ℝ) := mul_one _

lemma SeqTriangle.seqIota_eq_top {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hMN : SeqTriangle M N) (hpos : 0 < seqIota M) : seqIota N = ⊤ := by
  obtain ⟨c, hc0, hclim⟩ := exists_between hpos
  have hcne := hclim.ne_top
  have hcR0 := ENNReal.toReal_pos hc0.ne' hcne
  have hlim0 := (seqConstLimsup_eq_zero_iff_seqTriangle hM hN).2 hMN
  rw [seqIota_def, eq_top_iff]; refine le_of_forall_lt fun x hx ↦ ?_
  set R : ℝ := max (x.toReal + 1) 1
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_gt : x < ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal hx.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hR0).2 ((lt_add_one x.toReal).trans_le (le_max_left _ _))
  have hr_lt : seqConstLimsup M N < ENNReal.ofReal (c.toReal / R) :=
    hlim0.symm ▸ ENNReal.ofReal_pos.2 (div_pos hcR0 hR0)
  have hev : ∀ᶠ p in atTop, ENNReal.ofReal R ≤ ENNReal.ofReal ((N p / N 0) ^ ((p : ℝ)⁻¹)) := by
    filter_upwards [Filter.eventually_lt_of_lt_liminf hclim,
      Filter.eventually_lt_of_limsup_lt hr_lt] with p hpM hpR
    rw [← ENNReal.ofReal_toReal hcne] at hpM
    have hcMp := (ENNReal.ofReal_lt_ofReal_iff
      (Real.rpow_pos_of_pos (div_pos (hM p) (hM 0)) _)).1 hpM
    have hrp := (ENNReal.ofReal_lt_ofReal_iff (div_pos hcR0 hR0)).1 hpR
    rw [Real.div_rpow (div_pos (hM p) (hM 0)).le (div_pos (hN p) (hN 0)).le,
      div_lt_div_iff₀ (Real.rpow_pos_of_pos (div_pos (hN p) (hN 0)) _) hR0] at hrp
    exact ENNReal.ofReal_le_ofReal
      (lt_of_mul_lt_mul_left ((mul_lt_mul_of_pos_right hcMp hR0).trans hrp) hcR0.le).le
  exact hR_gt.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hev)

end ComparisonConstants

/-! ### Quotient Dichotomy and Non-Comparable Sequences in $\mathcal{LC}$ -/

section QuotientDichotomy

private lemma seqIota_div_eq_div_root_limit {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N) :
    Tendsto (fun p : ℕ ↦ ENNReal.ofReal (((M / N) p / (M / N) 0) ^ ((p : ℝ)⁻¹))) atTop
      (𝓝 (seqIota M / seqIota N)) ∨ (seqIota M = ⊤ ∧ seqIota N = ⊤) := by
  by_cases hMN : seqIota M = ⊤ ∧ seqIota N = ⊤
  · exact Or.inr hMN
  · left
    have heq : (fun p : ℕ ↦ ENNReal.ofReal (((M / N) p / (M / N) 0) ^ ((p : ℝ)⁻¹))) =
        fun p : ℕ ↦ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹)) /
          ENNReal.ofReal ((N p / N 0) ^ ((p : ℝ)⁻¹)) := funext fun p ↦ by
      rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (div_pos (hN p) (hN 0)) _),
        ← Real.div_rpow (div_pos (hM p) (hM 0)).le (div_pos (hN p) (hN 0)).le]
      simp only [Pi.div_apply, div_div_div_comm]
    rw [heq]
    exact ENNReal.Tendsto.div (tendsto_root_seqIota hM hMlog)
      (Or.inl (zero_lt_seqIota hM hMlog).ne') (tendsto_root_seqIota hN hNlog)
      (not_and_or.1 hMN).symm

lemma seqIota_div_of_lt_top {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    (hMlt : seqIota M < ⊤) (hNlt : seqIota N < ⊤) :
    seqIota (M / N) = seqIota M / seqIota N ∧ SeqEquiv M N := by
  have ht := (seqIota_div_eq_div_root_limit hM hMlog hN hNlog).resolve_right fun h ↦ hMlt.ne h.1
  have ht' := (seqIota_div_eq_div_root_limit hN hNlog hM hMlog).resolve_right fun h ↦ hNlt.ne h.1
  have hlim_mn : Tendsto (fun p : ℕ ↦ ENNReal.ofReal (((M p / M 0) / (N p / N 0)) ^ ((p : ℝ)⁻¹)))
      atTop (𝓝 (seqIota M / seqIota N)) := by
    convert ht using 2 with p; simp only [Pi.div_apply, div_div_div_comm]
  have hlim_nm : Tendsto (fun p : ℕ ↦ ENNReal.ofReal (((N p / N 0) / (M p / M 0)) ^ ((p : ℝ)⁻¹)))
      atTop (𝓝 (seqIota N / seqIota M)) := by
    convert ht' using 2 with p; simp only [Pi.div_apply, div_div_div_comm]
  refine ⟨ht.liminf_eq, (seqPreceq_iff_seqConstLimsup_lt_top hM hN).2 ?_,
    (seqPreceq_iff_seqConstLimsup_lt_top hN hM).2 ?_⟩
  · rw [seqConstLimsup_def, hlim_mn.limsup_eq]
    exact ENNReal.div_lt_top hMlt.ne (zero_lt_seqIota hN hNlog).ne'
  · rw [seqConstLimsup_def, hlim_nm.limsup_eq]
    exact ENNReal.div_lt_top hNlt.ne (zero_lt_seqIota hM hMlog).ne'

lemma seqIota_div_of_eq_top_of_lt_top {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    (hMtop : seqIota M = ⊤) (hNlt : seqIota N < ⊤) :
    seqIota (M / N) = ⊤ ∧ SeqTriangle N M := by
  have ht := (seqIota_div_eq_div_root_limit hM hMlog hN hNlog).resolve_right fun h ↦ hNlt.ne h.2
  rw [hMtop, ENNReal.top_div] at ht
  simp only [hNlt.ne, ↓reduceIte] at ht
  have ht' := (seqIota_div_eq_div_root_limit hN hNlog hM hMlog).resolve_right fun h ↦ hNlt.ne h.1
  rw [hMtop, ENNReal.div_top] at ht'
  refine ⟨ht.liminf_eq, (seqConstLimsup_eq_zero_iff_seqTriangle hN hM).1 ?_⟩
  rw [seqConstLimsup_def]
  have heq : (fun p : ℕ ↦ ENNReal.ofReal (((N p / N 0) / (M p / M 0)) ^ ((p : ℝ)⁻¹))) =
      fun p : ℕ ↦ ENNReal.ofReal (((N / M) p / (N / M) 0) ^ ((p : ℝ)⁻¹)) := funext fun p ↦ by
    simp only [Pi.div_apply, div_div_div_comm]
  exact heq ▸ ht'.limsup_eq

lemma seqIota_div_of_lt_top_of_eq_top {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    (hMlt : seqIota M < ⊤) (hNtop : seqIota N = ⊤) :
    seqIota (M / N) = 0 ∧ SeqTriangle M N := by
  have h := seqIota_div_of_eq_top_of_lt_top hN hNlog hM hMlog hNtop hMlt
  have ht := (seqIota_div_eq_div_root_limit hM hMlog hN hNlog).resolve_right fun h' ↦ hMlt.ne h'.1
  rw [hNtop, ENNReal.div_top] at ht
  exact ⟨ht.liminf_eq, h.2⟩

private def nonCompMuExp (i : ℕ) : ℕ :=
  if i = 0 then 0 else 3 ^ (2 * (Nat.log 2 i / 2))

private def nonCompNuExp (i : ℕ) : ℕ :=
  if Nat.log 2 i = 0 then 0 else 3 ^ (2 * ((Nat.log 2 i - 1) / 2) + 1)

private lemma nonCompMuExp_mono : Monotone nonCompMuExp := by
  intro i j hij; dsimp only [nonCompMuExp]
  split_ifs with hi hj hj
  · rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 2
      (Nat.div_le_div_right (Nat.log_mono_right hij)))

private lemma nonCompNuExp_mono : Monotone nonCompNuExp := by
  intro i j hij; dsimp only [nonCompNuExp]
  split_ifs with hi hj hj
  · rfl
  · exact Nat.zero_le _
  · have := Nat.log_mono_right (b := 2) hij; omega
  · have := Nat.log_mono_right (b := 2) hij
    exact Nat.pow_le_pow_right (by norm_num)
      (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.div_le_div_right (by omega))))

private lemma nonCompMuExp_tendsto : Tendsto nonCompMuExp atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b ↦ ⟨2 ^ (2 * b), fun i hi ↦ ?_⟩
  have hi0 : i ≠ 0 := by have := Nat.one_le_pow (2 * b) 2 (by norm_num); omega
  have hlog : 2 * b ≤ Nat.log 2 i := (Nat.le_log_iff_pow_le (by norm_num) hi0).2 hi
  dsimp only [nonCompMuExp]; simp only [hi0, ↓reduceIte]
  exact le_trans (by omega) (Nat.lt_pow_self (by norm_num : 1 < 3)).le

private lemma nonCompNuExp_tendsto : Tendsto nonCompNuExp atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b ↦ ⟨2 ^ (2 * b + 1), fun i hi ↦ ?_⟩
  have hi0 : i ≠ 0 := by have := Nat.one_le_pow (2 * b + 1) 2 (by norm_num); omega
  have hlog : 2 * b + 1 ≤ Nat.log 2 i := (Nat.le_log_iff_pow_le (by norm_num) hi0).2 hi
  have hlog0 : Nat.log 2 i ≠ 0 := by omega
  dsimp only [nonCompNuExp]; simp only [hlog0, ↓reduceIte]
  exact le_trans (by omega) (Nat.lt_pow_self (by norm_num : 1 < 3)).le

private lemma nonComp_sum_gap (n : ℕ) (hn : 1 ≤ n) (a b : ℕ → ℕ)
    (ha_head : ∀ i < 2 ^ n, a i ≤ 3 ^ (n - 1))
    (ha_tail : ∀ i ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), a i = 3 ^ (n - 1))
    (hb_tail : ∀ i ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), b i = 3 ^ n) :
    ∑ i ∈ Finset.range (2 ^ (n + 1)), a i + 2 ^ n * 3 ^ (n - 1) ≤
      ∑ i ∈ Finset.range (2 ^ (n + 1)), b i := by
  have hr : Finset.range (2 ^ (n + 1)) =
      Finset.range (2 ^ n) ∪ Finset.Ico (2 ^ n) (2 ^ (n + 1)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_succ n); omega
  have hdisj : Disjoint (Finset.range (2 ^ n)) (Finset.Ico (2 ^ n) (2 ^ (n + 1))) :=
    Finset.disjoint_left.2 fun i h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hcard : (Finset.Ico (2 ^ n) (2 ^ (n + 1))).card = 2 ^ n := by
    rw [Nat.card_Ico, pow_succ]; omega
  have ha_h : ∑ i ∈ Finset.range (2 ^ n), a i ≤ 2 ^ n * 3 ^ (n - 1) :=
    (Finset.sum_le_sum fun i hi ↦ ha_head i (Finset.mem_range.1 hi)).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul])
  have ha_t : ∑ i ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), a i = 2 ^ n * 3 ^ (n - 1) := by
    rw [Finset.sum_congr rfl ha_tail, Finset.sum_const, hcard, smul_eq_mul]
  have hb_t : ∑ i ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), b i = 3 * (2 ^ n * 3 ^ (n - 1)) := by
    rw [Finset.sum_congr rfl hb_tail, Finset.sum_const, hcard, smul_eq_mul]
    nth_rw 2 [show n = (n - 1) + 1 by omega]; rw [pow_succ]; ring
  rw [hr, Finset.sum_union hdisj, Finset.sum_union hdisj, ha_t, hb_t]; omega

private lemma nonComp_log_eq {n i : ℕ} (hi : i ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1))) :
    Nat.log 2 i = n := by
  have hi0 : i ≠ 0 := by
    have := Nat.one_le_pow n 2 (by norm_num); have := (Finset.mem_Ico.1 hi).1; omega
  have h1 := (Nat.le_log_iff_pow_le (by norm_num) hi0).2 (Finset.mem_Ico.1 hi).1
  have h2 := (Nat.log_lt_iff_lt_pow (by norm_num) hi0).2 (Finset.mem_Ico.1 hi).2
  omega

private lemma two_mul_le_three_pow_sub {m : ℕ} (hm : 1 ≤ m) : 2 * m ≤ 3 ^ (2 * m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ r _ ih =>
    have hpow := Nat.one_le_pow (2 * r - 1) 3 (by norm_num)
    rw [show 2 * (r + 1) - 1 = (2 * r - 1) + 2 by omega, pow_add]; omega

/-- Explicit construction of two sequences $\mathbf{M}, \mathbf{N} \in \mathcal{LC}$ exhibiting
the maximal oscillation Eq. `(notcomparable)`. -/
theorem exists_inLC_noncomparable :
    ∃ M N : ℕ → ℝ, InLC M ∧ InLC N ∧
      (⨅ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p.1 / N p.1) ^ ((p.1 : ℝ)⁻¹))) = 0 ∧
      (⨆ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p.1 / N p.1) ^ ((p.1 : ℝ)⁻¹))) = ⊤ ∧
      ¬ SeqPreceq M N ∧ ¬ SeqPreceq N M ∧ seqIota (M / N) = 0 := by
  let μ : ℕ → ℝ := fun i ↦ (2 : ℝ) ^ nonCompMuExp i
  let ν : ℕ → ℝ := fun i ↦ (2 : ℝ) ^ nonCompNuExp i
  let M : ℕ → ℝ := fun p ↦ ∏ i ∈ Finset.range (p + 1), μ i
  let N : ℕ → ℝ := fun p ↦ ∏ i ∈ Finset.range (p + 1), ν i
  have hMlc : InLC M := (inLC_of_monotone_quot (by simp [nonCompMuExp])
    (fun _ _ h ↦ pow_le_pow_right₀ (by norm_num) (nonCompMuExp_mono h))
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_natCast_atTop_atTop.comp nonCompMuExp_tendsto))).1
  have hNlc : InLC N := (inLC_of_monotone_quot (by simp [nonCompNuExp])
    (fun _ _ h ↦ pow_le_pow_right₀ (by norm_num) (nonCompNuExp_mono h))
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_natCast_atTop_atTop.comp nonCompNuExp_tendsto))).1
  have hMpow : ∀ p, M p = (2 : ℝ) ^ ∑ i ∈ Finset.range (p + 1), nonCompMuExp i := fun p ↦ by
    dsimp only [M, μ]; rw [Finset.prod_pow_eq_pow_sum]
  have hNpow : ∀ p, N p = (2 : ℝ) ^ ∑ i ∈ Finset.range (p + 1), nonCompNuExp i := fun p ↦ by
    dsimp only [N, ν]; rw [Finset.prod_pow_eq_pow_sum]
  have hratio : ∀ (A B : ℕ → ℝ) (eA eB : ℕ → ℕ) (n : ℕ), 1 ≤ n →
      (∀ p, A p = (2 : ℝ) ^ ∑ i ∈ Finset.range (p + 1), eA i) →
      (∀ p, B p = (2 : ℝ) ^ ∑ i ∈ Finset.range (p + 1), eB i) →
      (∑ i ∈ Finset.range (2 ^ (n + 1)), eB i + 2 ^ n * 3 ^ (n - 1) ≤
        ∑ i ∈ Finset.range (2 ^ (n + 1)), eA i) →
      let q := 2 ^ (n + 1) - 1
      1 ≤ q ∧ (2 : ℝ) ^ ((3 ^ (n - 1) : ℝ) / 2) ≤ (A q / B q) ^ ((q : ℝ)⁻¹) := by
    intro A B eA eB n _ hA hB hsum q
    have hq1 : 1 ≤ q := by have := le_self_pow₀ (by norm_num : 1 ≤ 2) (by omega : n + 1 ≠ 0); omega
    have hq_succ : q + 1 = 2 ^ (n + 1) := by
      have := Nat.one_le_pow (n + 1) 2 (by norm_num); omega
    have hpow_le : (2 : ℝ) ^ (2 ^ n * 3 ^ (n - 1)) ≤ A q / B q := by
      rw [hA, hB, hq_succ, le_div_iff₀ (pow_pos (by norm_num) _), ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by simpa only [add_comm] using hsum)
    have hq_le : ((q : ℕ) : ℝ) ≤ 2 * (2 ^ n : ℝ) := by
      have : q ≤ 2 * 2 ^ n := by dsimp only [q]; rw [pow_succ']; omega
      exact_mod_cast this
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hexp : (3 ^ (n - 1) : ℝ) / 2 ≤ ((2 ^ n * 3 ^ (n - 1) : ℕ) : ℝ) * (q : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) hq0]; push_cast
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (n - 1)]
    refine ⟨hq1, (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans ?_⟩
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact Real.rpow_le_rpow (pow_nonneg (by norm_num) _) hpow_le (inv_nonneg.2 hq0.le)
  have heven : ∀ k ≥ 1,
      let q := 2 ^ (2 * k + 1) - 1
      1 ≤ q ∧ (2 : ℝ) ^ ((3 ^ (2 * k - 1) : ℝ) / 2) ≤ (M q / N q) ^ ((q : ℝ)⁻¹) := fun k hk ↦
    hratio M N nonCompMuExp nonCompNuExp (2 * k) (by omega) hMpow hNpow
      (nonComp_sum_gap (2 * k) (by omega) nonCompNuExp nonCompMuExp
        (fun i hi ↦ by
          dsimp only [nonCompNuExp]; split_ifs with h0
          · exact Nat.zero_le _
          · have hi0 : i ≠ 0 := by intro rfl; exact h0 rfl
            have := (Nat.log_lt_iff_lt_pow (by norm_num) hi0).2 hi
            exact Nat.pow_le_pow_right (by norm_num) (by omega))
        (fun i hi ↦ by
          dsimp only [nonCompNuExp]
          rw [nonComp_log_eq hi]; simp only [show 2 * k ≠ 0 by omega, ↓reduceIte]; congr 1; omega)
        (fun i hi ↦ by
          have := (Finset.mem_Ico.1 hi).1; have := Nat.one_le_pow (2 * k) 2 (by norm_num)
          dsimp only [nonCompMuExp]
          simp only [show i ≠ 0 by omega, ↓reduceIte, nonComp_log_eq hi]; congr 1; omega))
  have hodd : ∀ k : ℕ,
      let q := 2 ^ (2 * k + 2) - 1
      1 ≤ q ∧ (2 : ℝ) ^ ((3 ^ (2 * k) : ℝ) / 2) ≤ (N q / M q) ^ ((q : ℝ)⁻¹) ∧
        (M q / N q) ^ ((q : ℝ)⁻¹) ≤ ((2 : ℝ) ^ ((3 ^ (2 * k) : ℝ) / 2))⁻¹ := fun k ↦ by
    have hsum := nonComp_sum_gap (2 * k + 1) (by omega) nonCompMuExp nonCompNuExp
      (fun i hi ↦ by
        dsimp only [nonCompMuExp]; split_ifs with hi0
        · exact Nat.zero_le _
        · have := (Nat.log_lt_iff_lt_pow (by norm_num) hi0).2 hi
          exact Nat.pow_le_pow_right (by norm_num) (by omega))
      (fun i hi ↦ by
        have := (Finset.mem_Ico.1 hi).1; have := Nat.one_le_pow (2 * k + 1) 2 (by norm_num)
        dsimp only [nonCompMuExp]; simp only [show i ≠ 0 by omega, ↓reduceIte, nonComp_log_eq hi]
        congr 1; omega)
      (fun i hi ↦ by
        dsimp only [nonCompNuExp]; rw [nonComp_log_eq hi]
        simp only [show 2 * k + 1 ≠ 0 by omega, ↓reduceIte]; congr 1; omega)
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, add_tsub_cancel_right] at hsum
    obtain ⟨hq1, hNM⟩ := hratio N M nonCompNuExp nonCompMuExp (2 * k + 1) (by omega)
      hNpow hMpow hsum
    have hq1' : 1 ≤ 2 ^ (2 * k + 2) - 1 := by
      simpa only [show 2 * k + 1 + 1 = 2 * k + 2 by omega] using hq1
    have hNM' : (2 : ℝ) ^ ((3 ^ (2 * k) : ℝ) / 2) ≤
        (N (2 ^ (2 * k + 2) - 1) / M (2 ^ (2 * k + 2) - 1)) ^
          (((2 ^ (2 * k + 2) - 1 : ℕ) : ℝ)⁻¹) := by
      simpa only [show 2 * k + 1 + 1 = 2 * k + 2 by omega, add_tsub_cancel_right] using hNM
    refine ⟨hq1', hNM', ?_⟩
    rw [← inv_div (N _) (M _), Real.inv_rpow (div_pos (hNlc.isPosSeq _) (hMlc.isPosSeq _)).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hNM'
  have hpow_gt : ∀ n : ℕ, 1 ≤ n → (n : ℝ) < (2 : ℝ) ^ ((3 ^ (2 * n - 1) : ℝ) / 2) := fun n hn ↦ by
    have h1 : (n : ℝ) ≤ (3 ^ (2 * n - 1) : ℝ) / 2 := by
      have : (2 : ℝ) * (n : ℝ) ≤ (3 : ℝ) ^ (2 * n - 1) := by
        exact_mod_cast two_mul_le_three_pow_sub hn
      linarith
    have h2 : (n : ℝ) < (2 : ℝ) ^ (n : ℝ) := by
      have : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
      rwa [Real.rpow_natCast]
    exact h2.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1)
  have hodd_gt : ∀ k : ℕ, (k : ℝ) < (2 : ℝ) ^ ((3 ^ (2 * k) : ℝ) / 2) := fun k ↦ by
    have hk_le : (k : ℝ) ≤ (3 ^ (2 * k) : ℝ) / 2 := by
      have hnat : 2 * k ≤ 3 ^ (2 * k) := by
        induction k with
        | zero => norm_num
        | succ r ih =>
          have := Nat.one_le_pow (2 * r) 3 (by norm_num)
          rw [show 2 * (r + 1) = 2 * r + 2 by ring, pow_add]; omega
      have hR : (2 : ℝ) * (k : ℝ) ≤ (3 : ℝ) ^ (2 * k) := by exact_mod_cast hnat
      linarith
    have hk2 : (k : ℝ) < (2 : ℝ) ^ (k : ℝ) := by
      have : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
      rwa [Real.rpow_natCast]
    exact hk2.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le)
  have hsup_mn :
      (⨆ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p.1 / N p.1) ^ ((p.1 : ℝ)⁻¹))) = ⊤ := by
    rw [eq_top_iff]; refine le_of_forall_lt fun x hx ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt x.toReal; set m := max k 1
    obtain ⟨hq1, hq_ge⟩ := heven m (le_max_right k 1)
    have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left k 1
    have hlt : x < ENNReal.ofReal ((2 : ℝ) ^ ((3 ^ (2 * m - 1) : ℝ) / 2)) := by
      rw [← ENNReal.ofReal_toReal hx.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by norm_num) _)).2
        ((hk.trans_le hkm).trans (hpow_gt m (le_max_right k 1)))
    exact hlt.trans_le ((ENNReal.ofReal_le_ofReal hq_ge).trans (le_iSup
      (fun p : {p : ℕ // 1 ≤ p} ↦ ENNReal.ofReal ((M p.1 / N p.1) ^ ((p.1 : ℝ)⁻¹)))
      ⟨2 ^ (2 * m + 1) - 1, hq1⟩))
  have hsup_nm :
      (⨆ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((N p.1 / M p.1) ^ ((p.1 : ℝ)⁻¹))) = ⊤ := by
    rw [eq_top_iff]; refine le_of_forall_lt fun x hx ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt x.toReal; obtain ⟨hq1, hq_ge, _⟩ := hodd k
    have hlt : x < ENNReal.ofReal ((2 : ℝ) ^ ((3 ^ (2 * k) : ℝ) / 2)) := by
      rw [← ENNReal.ofReal_toReal hx.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by norm_num) _)).2
        (hk.trans (hodd_gt k))
    exact hlt.trans_le ((ENNReal.ofReal_le_ofReal hq_ge).trans (le_iSup
      (fun p : {p : ℕ // 1 ≤ p} ↦ ENNReal.ofReal ((N p.1 / M p.1) ^ ((p.1 : ℝ)⁻¹)))
      ⟨2 ^ (2 * k + 2) - 1, hq1⟩))
  have hinf_mn :
      (⨅ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p.1 / N p.1) ^ ((p.1 : ℝ)⁻¹))) = 0 := by
    have h_inv : ∀ p : {p : ℕ // 1 ≤ p},
        (ENNReal.ofReal ((N p.1 / M p.1) ^ ((p.1 : ℝ)⁻¹)))⁻¹ =
          ENNReal.ofReal ((M p.1 / N p.1) ^ ((p.1 : ℝ)⁻¹)) := fun p ↦ by
      rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos
        (div_pos (hNlc.isPosSeq p.1) (hMlc.isPosSeq p.1)) _),
        ← Real.inv_rpow (div_pos (hNlc.isPosSeq p.1) (hMlc.isPosSeq p.1)).le, inv_div]
    rw [show (⨅ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p.1 / N p.1) ^ ((p.1 : ℝ)⁻¹))) =
        (⨆ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((N p.1 / M p.1) ^ ((p.1 : ℝ)⁻¹)))⁻¹ by
      rw [ENNReal.inv_iSup]; congr 1; funext p; exact (h_inv p).symm, hsup_nm, ENNReal.inv_top]
  have hiota_mn : seqIota (M / N) = 0 := by
    rw [seqIota_def]
    have hMN0 : (M / N) 0 = 1 := by
      dsimp only [Pi.div_apply, M, N, μ, ν]
      simp [nonCompMuExp, nonCompNuExp]
    have heq : (fun p : ℕ ↦ ENNReal.ofReal (((M / N) p / (M / N) 0) ^ ((p : ℝ)⁻¹))) =
        fun p : ℕ ↦ ENNReal.ofReal ((M p / N p) ^ ((p : ℝ)⁻¹)) := funext fun p ↦ by
      simp only [Pi.div_apply, hMN0, div_one]
    rw [heq, ← bot_eq_zero, eq_bot_iff]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [bot_eq_zero, zero_add]
    refine Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.2 fun P ↦ ?_)
    obtain ⟨m, hm⟩ := exists_nat_gt ((ε : ℝ)⁻¹); set k := max P (m + 1)
    have hqk : k ≤ 2 ^ (2 * k + 2) - 1 := by
      have := Nat.lt_pow_self (by norm_num : 1 < 2) (n := 2 * k + 2); omega
    refine ⟨2 ^ (2 * k + 2) - 1, (le_max_left P (m + 1)).trans hqk, ?_⟩
    obtain ⟨_, _, hMN⟩ := hodd k
    have hk_gt : (ε : ℝ)⁻¹ < (k : ℝ) :=
      hm.trans_le (by exact_mod_cast (Nat.lt_succ_self m).le.trans (le_max_right P (m + 1)))
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hMN.trans ((inv_le_comm₀
      (NNReal.coe_pos.2 hε) (Real.rpow_pos_of_pos (by norm_num) _)).1
      (hk_gt.trans (hodd_gt k)).le))
  exact ⟨M, N, hMlc, hNlc, hinf_mn, hsup_mn, by rw [seqPreceq_iff, hsup_mn]; simp,
    by rw [seqPreceq_iff, hsup_nm]; simp, hiota_mn⟩

end QuotientDichotomy

end SequenceConstants

end Papers.arxiv_2505_07497

end
