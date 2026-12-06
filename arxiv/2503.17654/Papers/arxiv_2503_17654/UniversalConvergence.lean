module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Ding, Abhiram Gorle, Sagnik
   Bhattacharya, Divija Hasteer, Naomi Sagan, Tsachy Weissman, "LZMidi: Compression-Based
   Symbolic Music Generation", arXiv:2503.17654 (v1), https://arxiv.org/abs/2503.17654v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17654.SequentialAssignment
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Universal Convergence of LZ78 Sequential Probability Assignment

This module formalizes the strong-law asymptotic convergence analysis and universal
Kullback-Leibler divergence consistency of the LZ78 sequential probability assignment from
Connor Ding, Abhiram Gorle, Sagnik Bhattacharya, Divija Hasteer, Naomi Sagan, and Tsachy
Weissman, *LZMidi: Compression-Based Symbolic Music Generation* (`arXiv:2503.17654v1`), proved
under standard Lean axioms.

## Main declarations

- `prefixProb`, `prefixProb_nonneg`, `prefixProb_nil`, `prefixProb_pos_of_pos`,
  `prefixProb_prefixList_n`, `prod_prefixProb_ratio_eq`: true prefix probabilities $P(w)$ and
  the telescoping conditional probability product $\prod_{t=1}^n P(y_t \mid y^{t-1}) = P(y^n)$.
- `tendsto_prefixSampleCount_div_ae`, `tendsto_all_prefixSampleCount_div_ae`: almost-sure
  convergence $\mathcal{C}_m(w)/m \to P(w)$ simultaneously for all finite prefixes
  $w \in \mathcal{A}^*$ via Etemadi's strong law of large numbers
  (`ProbabilityTheory.strong_law_ae`).
- `tendsto_nodeVisits_ae`, `tendsto_empirical_condRatio_ae`, `tendsto_nodeSPA_prob_ae`:
  almost-sure divergence of node visit counts $\ell(z_t^m) \to \infty$, convergence of empirical
  transition ratios $N(a \mid z_t^m)/\ell(z_t^m) \to P(a \mid y^{t-1})$, and convergence of any
  asymptotically consistent node SPA $q(a \mid z_t^m) \to P(a \mid y^{t-1})$.
- `tendsto_klDiv_lz78_ae`, `tendsto_toReal_klDiv_lz78_ae`, `tendsto_klDiv_dirichletLZ78_ae`,
  `tendsto_toReal_klDiv_dirichletLZ78_ae`: almost-sure universal convergence
  $D_{\mathrm{KL}}(P_{X^n} \,\|\, Q^m_{X^n}) \to 0$ as $m \to \infty$ for general asymptotically
  consistent LZ78 SPAs and for the Dirichlet-smoothed LZ78 SPA with parameter $\gamma > 0$.
- `uniformMidiSeqPMF`, `midiCorpusMeasure`, `midi_dirichletLZ78_universal_convergence`:
  non-vacuity check on `MidiSymbol` (`Fin 90`) and the infinite i.i.d. uniform MIDI sequence
  product space.

## Source correspondence

- `Mathematical_Background.tex` (Section III, Theorem III.1):
  `tendsto_klDiv_dirichletLZ78_ae`, `tendsto_toReal_klDiv_dirichletLZ78_ae`.
- `Appendix.tex` (Appendix B, Theorem B.4, Fact B.5,
  Corollary B.6, Corollary B.7): `prefixProb`,
  `prod_prefixProb_ratio_eq`, `tendsto_all_prefixSampleCount_div_ae`, `tendsto_nodeVisits_ae`,
  `tendsto_empirical_condRatio_ae`, `tendsto_nodeSPA_prob_ae`, and `tendsto_klDiv_lz78_ae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_17654

open Filter Topology MeasureTheory ProbabilityTheory ENNReal

/-! ### Prefix Probabilities and Telescoping Chain Rule -/

/-- True marginal probability $P(w) = \sum_{y : y^{|w|} = w} P(y)$ of a prefix `w : List α`
under a sequence distribution `P : PMF (Fin n → α)`. -/
@[nolint defsWithUnderscore]
noncomputable def prefixProb {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : PMF (Fin n → α)) (w : List α) : ℝ :=
  ∑ y : Fin n → α, if prefixList y w.length = w then (P y).toReal else 0

/-- Every prefix probability is nonnegative. -/
theorem prefixProb_nonneg {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : PMF (Fin n → α)) (w : List α) :
    0 ≤ prefixProb P w := by
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- The empty prefix `[]` has probability `1`. -/
theorem prefixProb_nil {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : PMF (Fin n → α)) :
    prefixProb P [] = 1 := by
  have hsum : ∑ y : Fin n → α, P y = 1 :=
    (tsum_eq_sum fun y hy ↦ absurd (Finset.mem_univ y) hy).symm.trans P.tsum_coe
  have hfin : ∀ y ∈ (Finset.univ : Finset (Fin n → α)), P y ≠ ⊤ :=
    fun y _ ↦ P.apply_ne_top y
  simp only [prefixProb, List.length_nil, prefixList_zero, ↓reduceIte]
  rw [← ENNReal.toReal_sum hfin, hsum, ENNReal.toReal_one]

/-- Every prefix of length `k ≤ n` of a positive-probability sequence `y` has strictly positive
prefix probability. -/
theorem prefixProb_pos_of_pos {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : PMF (Fin n → α)) (y : Fin n → α) (hy : 0 < (P y).toReal) {k : ℕ} (hk : k ≤ n) :
    0 < prefixProb P (prefixList y k) := by
  refine lt_of_lt_of_le hy ?_
  have hy_term :
      (if prefixList y (prefixList y k).length = prefixList y k then (P y).toReal else 0) =
        (P y).toReal := by
    simp [prefixList_length_of_le y hk]
  rw [← hy_term]
  refine Finset.single_le_sum
    (f := fun z ↦ if prefixList z (prefixList y k).length = prefixList y k then
      (P z).toReal else 0)
    (fun z _ ↦ ?_) (Finset.mem_univ y)
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- The prefix probability of the full length-`n` prefix of `y` equals `(P y).toReal`. -/
theorem prefixProb_prefixList_n {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : PMF (Fin n → α)) (y : Fin n → α) :
    prefixProb P (prefixList y n) = (P y).toReal := by
  have hlen : (prefixList y n).length = n := prefixList_length_of_le y le_rfl
  simp only [prefixProb, hlen]
  have hiff : ∀ z : Fin n → α, prefixList z n = prefixList y n ↔ z = y := by
    intro z
    rw [prefixList_eq_iff z y le_rfl]
    refine ⟨fun h ↦ funext fun i ↦ h i.val i.isLt, fun h ↦ ?_⟩
    subst h
    intro _ _
    rfl
  simp_rw [hiff, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- Telescoping product of conditional prefix probabilities along any sequence `y : Fin n → α`
with `0 < (P y).toReal` recovers `(P y).toReal`. -/
theorem prod_prefixProb_ratio_eq {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : PMF (Fin n → α)) (y : Fin n → α) (hy : 0 < (P y).toReal) :
    (∏ t : Fin n,
      prefixProb P (prefixList y t.val ++ [y t]) / prefixProb P (prefixList y t.val)) =
      (P y).toReal := by
  have hstep : ∀ t : Fin n,
      prefixProb P (prefixList y t.val ++ [y t]) / prefixProb P (prefixList y t.val) =
        prefixProb P (prefixList y (t.val + 1)) / prefixProb P (prefixList y t.val) := by
    intro t
    rw [← prefixList_succ y t.isLt]
  simp_rw [hstep]
  rw [Fin.prod_univ_eq_prod_range
    (fun k ↦ prefixProb P (prefixList y (k + 1)) / prefixProb P (prefixList y k))]
  have htele : ∀ m : ℕ, m ≤ n →
      (∏ k ∈ Finset.range m,
        prefixProb P (prefixList y (k + 1)) / prefixProb P (prefixList y k)) =
        prefixProb P (prefixList y m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [prefixProb_nil]
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hm)]
      have hpos_m : 0 < prefixProb P (prefixList y m) :=
        prefixProb_pos_of_pos P y hy (Nat.le_of_succ_le hm)
      exact mul_div_cancel₀ _ hpos_m.ne'
  rw [htele n le_rfl, prefixProb_prefixList_n]

/-! ### Strong Law of Large Numbers for Empirical Prefix Frequencies -/

/-- For a fixed prefix `w : List α`, the empirical frequency $\mathcal{C}_m(w)/m$ converges
almost surely to $P(w)$ as $m \to \infty$ for pairwise independent identically distributed draws
from `P`. -/
theorem tendsto_prefixSampleCount_div_ae {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : PMF (Fin n → α))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → (Fin n → α))
    (hmeas : ∀ i, @Measurable Ω (Fin n → α) _ ⊤ (X i))
    (hindep : Pairwise fun i j ↦ @IndepFun Ω (Fin n → α) (Fin n → α) _ ⊤ ⊤ (X i) (X j) μ)
    (hlaw : ∀ i, @Measure.map Ω (Fin n → α) _ ⊤ (X i) μ = (@PMF.toMeasure (Fin n → α) ⊤ P))
    (w : List α) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ (prefixSampleCount (fun i ↦ X i ω) m w : ℝ) / (m : ℝ))
      atTop (nhds (prefixProb P w)) := by
  let _ : MeasurableSpace (Fin n → α) := ⊤
  let _ : DiscreteMeasurableSpace (Fin n → α) := ⟨fun _ ↦ trivial⟩
  let f : (Fin n → α) → ℝ := fun y ↦ if prefixList y w.length = w then 1 else 0
  have hf_meas : Measurable f := fun _ _ ↦ trivial
  have hident_X : ∀ i, IdentDistrib (X i) (X 0) μ μ :=
    fun i ↦ ⟨(hmeas i).aemeasurable, (hmeas 0).aemeasurable, (hlaw i).trans (hlaw 0).symm⟩
  let Y : ℕ → Ω → ℝ := fun i ω ↦ f (X i ω)
  have hint_Y0 : Integrable (Y 0) μ :=
    (integrable_map_measure hf_meas.aestronglyMeasurable (hmeas 0).aemeasurable).mp
      (by rw [hlaw 0]; exact Integrable.of_finite)
  have hindep_Y : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) Y) :=
    fun i j hij ↦ (hindep hij).comp hf_meas hf_meas
  have hident_Y : ∀ i, IdentDistrib (Y i) (Y 0) μ μ :=
    fun i ↦ (hident_X i).comp hf_meas
  have h_slln := ProbabilityTheory.strong_law_ae Y hint_Y0 hindep_Y hident_Y
  have hexp : ∫ ω, Y 0 ω ∂μ = prefixProb P w := by
    change ∫ ω, f (X 0 ω) ∂μ = prefixProb P w
    rw [← integral_map (hmeas 0).aemeasurable hf_meas.aestronglyMeasurable, hlaw 0,
      PMF.integral_eq_sum P f]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp [f]
    split_ifs <;> simp
  rw [hexp] at h_slln
  filter_upwards [h_slln] with ω hω
  refine hω.congr fun m ↦ ?_
  have hsum : ∀ k : ℕ, ∑ i ∈ Finset.range k, Y i ω =
      (prefixSampleCount (fun i ↦ X i ω) k w : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, prefixSampleCount_succ, Nat.cast_add]
      congr 1
      dsimp [Y, f]
      split_ifs <;> simp
  rw [hsum m, smul_eq_mul, div_eq_inv_mul, mul_comm]

/-- Simultaneous almost-sure convergence $\mathcal{C}_m(w)/m \to P(w)$ across all finite prefixes
`w : List α` over a finite alphabet `α`. -/
theorem tendsto_all_prefixSampleCount_div_ae {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : PMF (Fin n → α))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → (Fin n → α))
    (hmeas : ∀ i, @Measurable Ω (Fin n → α) _ ⊤ (X i))
    (hindep : Pairwise fun i j ↦ @IndepFun Ω (Fin n → α) (Fin n → α) _ ⊤ ⊤ (X i) (X j) μ)
    (hlaw : ∀ i, @Measure.map Ω (Fin n → α) _ ⊤ (X i) μ = (@PMF.toMeasure (Fin n → α) ⊤ P)) :
    ∀ᵐ ω ∂μ, ∀ w : List α,
      Tendsto (fun m : ℕ ↦ (prefixSampleCount (fun i ↦ X i ω) m w : ℝ) / (m : ℝ))
        atTop (nhds (prefixProb P w)) :=
  ae_all_iff.mpr (tendsto_prefixSampleCount_div_ae P μ X hmeas hindep hlaw)

/-! ### Pathwise Asymptotics for LZ78 Node Visits, Empirical Ratios, and Node SPAs -/

private lemma tendsto_prefixSampleCount_atTop_of_conv {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (P : PMF (Fin n → α)) (x : ℕ → Fin n → α) (w : List α)
    (hw_pos : 0 < prefixProb P w)
    (hconv : Tendsto (fun m : ℕ ↦ (prefixSampleCount x m w : ℝ) / (m : ℝ))
      atTop (nhds (prefixProb P w))) :
    Tendsto (fun m : ℕ ↦ (prefixSampleCount x m w : ℝ)) atTop atTop := by
  have hev_half : ∀ᶠ m : ℕ in atTop,
      prefixProb P w / 2 < (prefixSampleCount x m w : ℝ) / (m : ℝ) :=
    (tendsto_order.mp hconv).1 (prefixProb P w / 2) (half_lt_self hw_pos)
  have hev_ge : ∀ᶠ m : ℕ in atTop,
      (prefixProb P w / 2) * (m : ℝ) ≤ (prefixSampleCount x m w : ℝ) := by
    filter_upwards [hev_half, eventually_ge_atTop 1] with m hm hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (lt_div_iff₀ hm_pos).mp hm |>.le
  have hlin : Tendsto (fun m : ℕ ↦ (prefixProb P w / 2) * (m : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos hw_pos) tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono' atTop hev_ge hlin

private lemma eventually_traceNode_eq_prefixList_of_conv {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (P : PMF (Fin n → α)) (x : ℕ → Fin n → α) (y : Fin n → α)
    (hy : 0 < (P y).toReal) (t : Fin n)
    (hconv : Tendsto (fun m : ℕ ↦ (prefixSampleCount x m (prefixList y t.val) : ℝ) / (m : ℝ))
      atTop (nhds (prefixProb P (prefixList y t.val)))) :
    ∀ᶠ m : ℕ in atTop, (LZ78State.trainCorpus x m).traceNode y t = prefixList y t.val := by
  have hw_pos : 0 < prefixProb P (prefixList y t.val) :=
    prefixProb_pos_of_pos P y hy (Nat.le_of_lt t.isLt)
  have hatTop := tendsto_prefixSampleCount_atTop_of_conv P x (prefixList y t.val) hw_pos hconv
  filter_upwards [hatTop.eventually_ge_atTop (t.val : ℝ)] with m hm
  exact traceNode_eq_prefixList x m y t (Nat.cast_le.mp hm)

private lemma tendsto_nodeVisits_of_prefix_conv {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (P : PMF (Fin n → α)) (x : ℕ → Fin n → α) (y : Fin n → α)
    (hy : 0 < (P y).toReal) (t : Fin n)
    (hconv : Tendsto (fun m : ℕ ↦ (prefixSampleCount x m (prefixList y t.val) : ℝ) / (m : ℝ))
      atTop (nhds (prefixProb P (prefixList y t.val)))) :
    Tendsto (fun m : ℕ ↦
      ((LZ78State.trainCorpus x m).nodeVisits ((LZ78State.trainCorpus x m).traceNode y t) : ℝ))
      atTop atTop := by
  set w := prefixList y t.val
  have hw_lt : w.length < n := by
    rw [prefixList_length_of_le y (Nat.le_of_lt t.isLt)]
    exact t.isLt
  have hw_pos : 0 < prefixProb P w := prefixProb_pos_of_pos P y hy (Nat.le_of_lt t.isLt)
  have hcnt_top := tendsto_prefixSampleCount_atTop_of_conv P x w hw_pos hconv
  have hvisits_w : Tendsto (fun m : ℕ ↦ ((LZ78State.trainCorpus x m).nodeVisits w : ℝ))
      atTop atTop := by
    have hshift : Tendsto (fun m : ℕ ↦ (prefixSampleCount x m w : ℝ) + (-(w.length : ℝ)))
        atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop (-(w.length : ℝ)) hcnt_top
    refine tendsto_atTop_mono (fun m ↦ ?_) hshift
    have hb : prefixSampleCount x m w ≤ (LZ78State.trainCorpus x m).nodeVisits w + w.length :=
      (nodeVisits_sandwich_bounds x m hw_lt).1
    have hbR : (prefixSampleCount x m w : ℝ) ≤
        ((LZ78State.trainCorpus x m).nodeVisits w : ℝ) + (w.length : ℝ) := by
      exact_mod_cast hb
    linarith
  refine hvisits_w.congr' ?_
  filter_upwards [eventually_traceNode_eq_prefixList_of_conv P x y hy t hconv] with m hm
  rw [hm]

private lemma tendsto_empirical_condRatio_of_prefix_conv {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (P : PMF (Fin n → α)) (x : ℕ → Fin n → α) (y : Fin n → α)
    (hy : 0 < (P y).toReal) (t : Fin n) (a : α)
    (hw_conv : Tendsto (fun m : ℕ ↦ (prefixSampleCount x m (prefixList y t.val) : ℝ) / (m : ℝ))
      atTop (nhds (prefixProb P (prefixList y t.val))))
    (hwa_conv : Tendsto (fun m : ℕ ↦
      (prefixSampleCount x m (prefixList y t.val ++ [a]) : ℝ) / (m : ℝ))
      atTop (nhds (prefixProb P (prefixList y t.val ++ [a])))) :
    Tendsto (fun m : ℕ ↦
      ((LZ78State.trainCorpus x m).counts ((LZ78State.trainCorpus x m).traceNode y t) a : ℝ) /
        ((LZ78State.trainCorpus x m).nodeVisits
          ((LZ78State.trainCorpus x m).traceNode y t) : ℝ))
      atTop
      (nhds (prefixProb P (prefixList y t.val ++ [a]) / prefixProb P (prefixList y t.val))) := by
  set w := prefixList y t.val
  have hw_lt : w.length < n := by
    rw [prefixList_length_of_le y (Nat.le_of_lt t.isLt)]
    exact t.isLt
  have hw_pos : 0 < prefixProb P w := prefixProb_pos_of_pos P y hy (Nat.le_of_lt t.isLt)
  set C : ℕ := n * maxTreeNodes (Fintype.card α) n
  have hzero_w : Tendsto (fun m : ℕ ↦ (w.length : ℝ) / (m : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hzero_C : Tendsto (fun m : ℕ ↦ (C : ℝ) / (m : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hvis_div : Tendsto (fun m : ℕ ↦ ((LZ78State.trainCorpus x m).nodeVisits w : ℝ) / (m : ℝ))
      atTop (nhds (prefixProb P w)) := by
    have hlow : Tendsto (fun m : ℕ ↦
        (prefixSampleCount x m w : ℝ) / (m : ℝ) - (w.length : ℝ) / (m : ℝ))
        atTop (nhds (prefixProb P w - 0)) := hw_conv.sub hzero_w
    have hhigh : Tendsto (fun m : ℕ ↦
        (prefixSampleCount x m w : ℝ) / (m : ℝ) + (C : ℝ) / (m : ℝ))
        atTop (nhds (prefixProb P w + 0)) := hw_conv.add hzero_C
    rw [sub_zero] at hlow
    rw [add_zero] at hhigh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb : (prefixSampleCount x m w : ℝ) ≤
          ((LZ78State.trainCorpus x m).nodeVisits w : ℝ) + (w.length : ℝ) := by
        exact_mod_cast (nodeVisits_sandwich_bounds x m hw_lt).1
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
    · filter_upwards [eventually_ge_atTop 1] with m hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb : ((LZ78State.trainCorpus x m).nodeVisits w : ℝ) ≤
          (prefixSampleCount x m w : ℝ) + (C : ℝ) := by
        exact_mod_cast (nodeVisits_sandwich_bounds x m hw_lt).2
      rw [← add_div]
      exact div_le_div_of_nonneg_right hb hm_pos.le
  have hcnt_div : Tendsto (fun m : ℕ ↦ ((LZ78State.trainCorpus x m).counts w a : ℝ) / (m : ℝ))
      atTop (nhds (prefixProb P (w ++ [a]))) := by
    have hlow : Tendsto (fun m : ℕ ↦
        (prefixSampleCount x m (w ++ [a]) : ℝ) / (m : ℝ) - (w.length : ℝ) / (m : ℝ))
        atTop (nhds (prefixProb P (w ++ [a]) - 0)) := hwa_conv.sub hzero_w
    have hhigh : Tendsto (fun m : ℕ ↦
        (prefixSampleCount x m (w ++ [a]) : ℝ) / (m : ℝ) + (C : ℝ) / (m : ℝ))
        atTop (nhds (prefixProb P (w ++ [a]) + 0)) := hwa_conv.add hzero_C
    rw [sub_zero] at hlow
    rw [add_zero] at hhigh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb : (prefixSampleCount x m (w ++ [a]) : ℝ) ≤
          ((LZ78State.trainCorpus x m).counts w a : ℝ) + (w.length : ℝ) := by
        exact_mod_cast (counts_sandwich_bounds x m hw_lt a).1
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
    · filter_upwards [eventually_ge_atTop 1] with m hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb : ((LZ78State.trainCorpus x m).counts w a : ℝ) ≤
          (prefixSampleCount x m (w ++ [a]) : ℝ) + (C : ℝ) := by
        exact_mod_cast (counts_sandwich_bounds x m hw_lt a).2
      rw [← add_div]
      exact div_le_div_of_nonneg_right hb hm_pos.le
  have hquot : Tendsto (fun m : ℕ ↦
      (((LZ78State.trainCorpus x m).counts w a : ℝ) / (m : ℝ)) /
        (((LZ78State.trainCorpus x m).nodeVisits w : ℝ) / (m : ℝ)))
      atTop (nhds (prefixProb P (w ++ [a]) / prefixProb P w)) :=
    hcnt_div.div hvis_div hw_pos.ne'
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    eventually_traceNode_eq_prefixList_of_conv P x y hy t hw_conv] with m hm1 htr
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [htr, div_div_div_cancel_right₀ hm_ne]

private lemma tendsto_nodeSPA_prob_of_prefix_conv {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (P : PMF (Fin n → α)) (q : NodeSPA α) (hq : IsAsymptoticallyConsistent q)
    (x : ℕ → Fin n → α) (y : Fin n → α) (hy : 0 < (P y).toReal) (t : Fin n) (a : α)
    (hw_conv : Tendsto (fun m : ℕ ↦ (prefixSampleCount x m (prefixList y t.val) : ℝ) / (m : ℝ))
      atTop (nhds (prefixProb P (prefixList y t.val))))
    (hwa_conv : Tendsto (fun m : ℕ ↦
      (prefixSampleCount x m (prefixList y t.val ++ [a]) : ℝ) / (m : ℝ))
      atTop (nhds (prefixProb P (prefixList y t.val ++ [a])))) :
    Tendsto (fun m : ℕ ↦
      q.prob ((LZ78State.trainCorpus x m).history ((LZ78State.trainCorpus x m).traceNode y t)) a)
      atTop
      (nhds (prefixProb P (prefixList y t.val ++ [a]) / prefixProb P (prefixList y t.val))) := by
  set w := prefixList y t.val
  let h : ℕ → List α := fun m ↦ (LZ78State.trainCorpus x m).history w
  have hev_tr := eventually_traceNode_eq_prefixList_of_conv P x y hy t hw_conv
  have hvis_w : Tendsto (fun m : ℕ ↦ ((LZ78State.trainCorpus x m).nodeVisits w : ℝ))
      atTop atTop := by
    refine (tendsto_nodeVisits_of_prefix_conv P x y hy t hw_conv).congr' ?_
    filter_upwards [hev_tr] with m hm
    rw [hm]
  have h_len_top : Tendsto (fun m : ℕ ↦ (h m).length) atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
    simpa only [h, LZ78State.nodeVisits_eq_length_history] using hvis_w
  have hex : ∀ k : ℕ, ∃ m : ℕ, k < (h m).length :=
    fun k ↦ (h_len_top.eventually_gt_atTop k).exists
  let z : ℕ → α := fun k ↦ (h (Classical.choose (hex k)))[k]'(Classical.choose_spec (hex k))
  have hz_eq : ∀ m : ℕ, h m = seqPrefix z (h m).length := by
    intro m
    apply List.ext_getElem
    · simp
    · intro k hk1 _
      have hk2 : k < (h (Classical.choose (hex k))).length := Classical.choose_spec (hex k)
      rw [seqPrefix_getElem]
      dsimp [z]
      rcases le_total m (Classical.choose (hex k)) with hm | hm
      · exact (LZ78State.history_isPrefix_trainCorpus x hm w).getElem hk1
      · exact ((LZ78State.history_isPrefix_trainCorpus x hm w).getElem hk2).symm
  have hq_diff : Tendsto (fun m : ℕ ↦
      q.prob (h m) a - (symbolCount a (h m) : ℝ) / ((h m).length : ℝ))
      atTop (nhds 0) := by
    have hc := (hq z a).comp h_len_top
    refine hc.congr fun m ↦ ?_
    dsimp [Function.comp_def]
    rw [← hz_eq m]
  have hratio : Tendsto (fun m : ℕ ↦ (symbolCount a (h m) : ℝ) / ((h m).length : ℝ))
      atTop (nhds (prefixProb P (w ++ [a]) / prefixProb P w)) := by
    refine (tendsto_empirical_condRatio_of_prefix_conv P x y hy t a hw_conv hwa_conv).congr' ?_
    filter_upwards [hev_tr] with m hm
    rw [hm, LZ78State.counts_def, LZ78State.nodeVisits_eq_length_history]
  have hprob_w : Tendsto (fun m : ℕ ↦ q.prob (h m) a)
      atTop (nhds (prefixProb P (w ++ [a]) / prefixProb P w)) := by
    simpa only [zero_add, sub_add_cancel] using hq_diff.add hratio
  refine hprob_w.congr' ?_
  filter_upwards [hev_tr] with m hm
  rw [hm]

/-! ### Fact B.5, Corollary B.6, and Corollary B.7 -/

/-- Almost-sure divergence $\ell(z_t^m) \to \infty$ of the visit count of the traversed context
node $z_t^m$ along every positive-probability test sequence `y` (Corollary B.6). -/
theorem tendsto_nodeVisits_ae {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : PMF (Fin n → α))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → (Fin n → α))
    (hmeas : ∀ i, @Measurable Ω (Fin n → α) _ ⊤ (X i))
    (hindep : Pairwise fun i j ↦ @IndepFun Ω (Fin n → α) (Fin n → α) _ ⊤ ⊤ (X i) (X j) μ)
    (hlaw : ∀ i, @Measure.map Ω (Fin n → α) _ ⊤ (X i) μ = (@PMF.toMeasure (Fin n → α) ⊤ P))
    (y : Fin n → α) (hy : 0 < (P y).toReal) (t : Fin n) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦
      ((LZ78State.trainCorpus (fun i ↦ X i ω) m).nodeVisits
        ((LZ78State.trainCorpus (fun i ↦ X i ω) m).traceNode y t) : ℝ))
      atTop atTop := by
  filter_upwards
    [tendsto_prefixSampleCount_div_ae P μ X hmeas hindep hlaw (prefixList y t.val)] with ω hω
  exact tendsto_nodeVisits_of_prefix_conv P (fun i ↦ X i ω) y hy t hω

/-- Almost-sure convergence of empirical transition ratios $N(a \mid z_t^m) / \ell(z_t^m)$ to
the true conditional probability $P(a \mid y^{t-1})$ (Fact B.5). -/
theorem tendsto_empirical_condRatio_ae {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : PMF (Fin n → α))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → (Fin n → α))
    (hmeas : ∀ i, @Measurable Ω (Fin n → α) _ ⊤ (X i))
    (hindep : Pairwise fun i j ↦ @IndepFun Ω (Fin n → α) (Fin n → α) _ ⊤ ⊤ (X i) (X j) μ)
    (hlaw : ∀ i, @Measure.map Ω (Fin n → α) _ ⊤ (X i) μ = (@PMF.toMeasure (Fin n → α) ⊤ P))
    (y : Fin n → α) (hy : 0 < (P y).toReal) (t : Fin n) (a : α) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦
      ((LZ78State.trainCorpus (fun i ↦ X i ω) m).counts
        ((LZ78State.trainCorpus (fun i ↦ X i ω) m).traceNode y t) a : ℝ) /
        ((LZ78State.trainCorpus (fun i ↦ X i ω) m).nodeVisits
          ((LZ78State.trainCorpus (fun i ↦ X i ω) m).traceNode y t) : ℝ))
      atTop
      (nhds (prefixProb P (prefixList y t.val ++ [a]) / prefixProb P (prefixList y t.val))) := by
  filter_upwards [tendsto_prefixSampleCount_div_ae P μ X hmeas hindep hlaw (prefixList y t.val),
    tendsto_prefixSampleCount_div_ae P μ X hmeas hindep hlaw (prefixList y t.val ++ [a])]
    with ω hw hwa
  exact tendsto_empirical_condRatio_of_prefix_conv P (fun i ↦ X i ω) y hy t a hw hwa

/-- Almost-sure convergence of any asymptotically consistent node SPA $q(a \mid z_t^m)$ to the
true conditional probability $P(a \mid y^{t-1})$ (Corollary B.7). -/
theorem tendsto_nodeSPA_prob_ae {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : PMF (Fin n → α)) (q : NodeSPA α) (hq : IsAsymptoticallyConsistent q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → (Fin n → α))
    (hmeas : ∀ i, @Measurable Ω (Fin n → α) _ ⊤ (X i))
    (hindep : Pairwise fun i j ↦ @IndepFun Ω (Fin n → α) (Fin n → α) _ ⊤ ⊤ (X i) (X j) μ)
    (hlaw : ∀ i, @Measure.map Ω (Fin n → α) _ ⊤ (X i) μ = (@PMF.toMeasure (Fin n → α) ⊤ P))
    (y : Fin n → α) (hy : 0 < (P y).toReal) (t : Fin n) (a : α) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦
      q.prob ((LZ78State.trainCorpus (fun i ↦ X i ω) m).history
        ((LZ78State.trainCorpus (fun i ↦ X i ω) m).traceNode y t)) a)
      atTop
      (nhds (prefixProb P (prefixList y t.val ++ [a]) / prefixProb P (prefixList y t.val))) := by
  filter_upwards [tendsto_prefixSampleCount_div_ae P μ X hmeas hindep hlaw (prefixList y t.val),
    tendsto_prefixSampleCount_div_ae P μ X hmeas hindep hlaw (prefixList y t.val ++ [a])]
    with ω hw hwa
  exact tendsto_nodeSPA_prob_of_prefix_conv P q hq (fun i ↦ X i ω) y hy t a hw hwa

/-! ### Universal Convergence of LZ78-SPA (Theorems B.4 and III.1) -/

/-- Almost-sure universal convergence $D_{\mathrm{KL}}(P_{X^n} \,\|\, Q^m_{X^n}) \to 0$ as
$m \to \infty$ in `ℝ≥0∞` for any asymptotically consistent LZ78 sequential probability assignment
(Theorem B.4). -/
theorem tendsto_klDiv_lz78_ae {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : PMF (Fin n → α)) (q : NodeSPA α) (hq : IsAsymptoticallyConsistent q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → (Fin n → α))
    (hmeas : ∀ i, @Measurable Ω (Fin n → α) _ ⊤ (X i))
    (hindep : Pairwise fun i j ↦ @IndepFun Ω (Fin n → α) (Fin n → α) _ ⊤ ⊤ (X i) (X j) μ)
    (hlaw : ∀ i, @Measure.map Ω (Fin n → α) _ ⊤ (X i) μ = (@PMF.toMeasure (Fin n → α) ⊤ P)) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦
      InformationTheory.klDiv (@PMF.toMeasure (Fin n → α) ⊤ P)
        (@PMF.toMeasure (Fin n → α) ⊤ (lz78SeqPMF (LZ78State.trainCorpus (fun i ↦ X i ω) m) q n)))
      atTop (nhds 0) := by
  filter_upwards [tendsto_all_prefixSampleCount_div_ae P μ X hmeas hindep hlaw] with ω hall
  set x : ℕ → Fin n → α := fun i ↦ X i ω
  have hseq_pos : ∀ y : Fin n → α, P y ≠ 0 →
      ∀ᶠ m : ℕ in atTop, 0 < ((lz78SeqPMF (LZ78State.trainCorpus x m) q n) y).toReal := by
    intro y hPy
    have hy : 0 < (P y).toReal := ENNReal.toReal_pos hPy (P.apply_ne_top y)
    have hstep_pos : ∀ t : Fin n, ∀ᶠ m : ℕ in atTop,
        0 < q.prob ((LZ78State.trainCorpus x m).history
          ((LZ78State.trainCorpus x m).traceNode y t)) (y t) := by
      intro t
      have hconv_t := tendsto_nodeSPA_prob_of_prefix_conv P q hq x y hy t (y t)
        (hall (prefixList y t.val)) (hall (prefixList y t.val ++ [y t]))
      have hlim_pos :
          0 < prefixProb P (prefixList y t.val ++ [y t]) / prefixProb P (prefixList y t.val) := by
        refine div_pos ?_ (prefixProb_pos_of_pos P y hy (Nat.le_of_lt t.isLt))
        rw [← prefixList_succ y t.isLt]
        exact prefixProb_pos_of_pos P y hy t.isLt
      exact (tendsto_order.mp hconv_t).1 0 hlim_pos
    filter_upwards [eventually_all.mpr hstep_pos] with m hm
    exact lz78SeqPMF_pos_of_prob_pos (LZ78State.trainCorpus x m) q y hm
  have hsupp_ev : ∀ᶠ m : ℕ in atTop,
      ∀ y : Fin n → α, P y ≠ 0 → (lz78SeqPMF (LZ78State.trainCorpus x m) q n) y ≠ 0 := by
    have hall_y : ∀ y : Fin n → α, ∀ᶠ m : ℕ in atTop,
        P y ≠ 0 → (lz78SeqPMF (LZ78State.trainCorpus x m) q n) y ≠ 0 := by
      intro y
      by_cases hPy : P y = 0
      · exact Eventually.of_forall fun _ h ↦ absurd hPy h
      · filter_upwards [hseq_pos y hPy] with m hm _ hzero
        simp [hzero] at hm
    exact eventually_all.mpr hall_y
  have hterm_tendsto : ∀ y : Fin n → α,
      Tendsto (fun m : ℕ ↦
        (P y).toReal * Real.log ((P y).toReal /
          ((lz78SeqPMF (LZ78State.trainCorpus x m) q n) y).toReal))
        atTop (nhds 0) := by
    intro y
    by_cases hPy : P y = 0
    · simp [hPy]
    · have hy : 0 < (P y).toReal := ENNReal.toReal_pos hPy (P.apply_ne_top y)
      have hprod_conv : Tendsto (fun m : ℕ ↦
          ((lz78SeqPMF (LZ78State.trainCorpus x m) q n) y).toReal)
          atTop (nhds ((P y).toReal)) := by
        simp_rw [lz78SeqPMF_apply_toReal, lz78SeqWeight_def]
        rw [← prod_prefixProb_ratio_eq P y hy]
        exact tendsto_finsetProd Finset.univ fun t _ ↦
          tendsto_nodeSPA_prob_of_prefix_conv P q hq x y hy t (y t)
            (hall (prefixList y t.val)) (hall (prefixList y t.val ++ [y t]))
      have hdiv_conv : Tendsto (fun m : ℕ ↦
          (P y).toReal / ((lz78SeqPMF (LZ78State.trainCorpus x m) q n) y).toReal)
          atTop (nhds 1) := by
        have hd := (tendsto_const_nhds (x := (P y).toReal)).div hprod_conv hy.ne'
        rwa [div_self hy.ne'] at hd
      have hlog_conv : Tendsto (fun m : ℕ ↦
          Real.log ((P y).toReal / ((lz78SeqPMF (LZ78State.trainCorpus x m) q n) y).toReal))
          atTop (nhds 0) := by
        have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv_conv
        rwa [Function.comp_def, Real.log_one] at hl
      have hmul := tendsto_const_nhds.mul hlog_conv (a := (P y).toReal)
      rwa [mul_zero] at hmul
  have hsum_conv : Tendsto (fun m : ℕ ↦ ∑ y : Fin n → α,
      (P y).toReal * Real.log ((P y).toReal /
        ((lz78SeqPMF (LZ78State.trainCorpus x m) q n) y).toReal))
      atTop (nhds 0) := by
    have hs := tendsto_finsetSum Finset.univ fun y _ ↦ hterm_tendsto y
    rwa [Finset.sum_const_zero] at hs
  have hofReal_conv : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (∑ y : Fin n → α,
      (P y).toReal * Real.log ((P y).toReal /
        ((lz78SeqPMF (LZ78State.trainCorpus x m) q n) y).toReal)))
      atTop (nhds 0) := by
    have ho := (ENNReal.continuous_ofReal.tendsto 0).comp hsum_conv
    rwa [Function.comp_def, ENNReal.ofReal_zero] at ho
  refine hofReal_conv.congr' ?_
  filter_upwards [hsupp_ev] with m hsupp
  exact (klDiv_pmf_eq_ofReal_sum P (lz78SeqPMF (LZ78State.trainCorpus x m) q n) hsupp).symm

/-- Real-valued almost-sure universal convergence
$(D_{\mathrm{KL}}(P_{X^n} \,\|\, Q^m_{X^n})).\mathrm{toReal} \to 0$ as $m \to \infty$ for any
asymptotically consistent LZ78 sequential probability assignment. -/
theorem tendsto_toReal_klDiv_lz78_ae {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : PMF (Fin n → α)) (q : NodeSPA α) (hq : IsAsymptoticallyConsistent q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → (Fin n → α))
    (hmeas : ∀ i, @Measurable Ω (Fin n → α) _ ⊤ (X i))
    (hindep : Pairwise fun i j ↦ @IndepFun Ω (Fin n → α) (Fin n → α) _ ⊤ ⊤ (X i) (X j) μ)
    (hlaw : ∀ i, @Measure.map Ω (Fin n → α) _ ⊤ (X i) μ = (@PMF.toMeasure (Fin n → α) ⊤ P)) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦
      (InformationTheory.klDiv (@PMF.toMeasure (Fin n → α) ⊤ P)
        (@PMF.toMeasure (Fin n → α) ⊤
          (lz78SeqPMF (LZ78State.trainCorpus (fun i ↦ X i ω) m) q n))).toReal)
      atTop (nhds 0) := by
  filter_upwards [tendsto_klDiv_lz78_ae P q hq μ X hmeas hindep hlaw] with ω hω
  have hcont := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hω
  simpa only [Function.comp_def, ENNReal.toReal_zero] using hcont

/-- Universal convergence of the Dirichlet-smoothed LZ78 sequential probability assignment
($\gamma > 0$): $D_{\mathrm{KL}}(P_{X^n} \,\|\, Q^m_{X^n}) \to 0$ almost surely as $m \to \infty$
in `ℝ≥0∞` (Theorem III.1). -/
theorem tendsto_klDiv_dirichletLZ78_ae {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {n : ℕ} (P : PMF (Fin n → α)) (γ : ℝ) (hγ : 0 < γ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → (Fin n → α))
    (hmeas : ∀ i, @Measurable Ω (Fin n → α) _ ⊤ (X i))
    (hindep : Pairwise fun i j ↦ @IndepFun Ω (Fin n → α) (Fin n → α) _ ⊤ ⊤ (X i) (X j) μ)
    (hlaw : ∀ i, @Measure.map Ω (Fin n → α) _ ⊤ (X i) μ = (@PMF.toMeasure (Fin n → α) ⊤ P)) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦
      InformationTheory.klDiv (@PMF.toMeasure (Fin n → α) ⊤ P)
        (@PMF.toMeasure (Fin n → α) ⊤
          (lz78SeqPMF (LZ78State.trainCorpus (fun i ↦ X i ω) m)
            (dirichletNodeSPA γ hγ) n)))
      atTop (nhds 0) :=
  tendsto_klDiv_lz78_ae P (dirichletNodeSPA γ hγ)
    (dirichletNodeSPA_isAsymptoticallyConsistent γ hγ) μ X hmeas hindep hlaw

/-- Real-valued universal convergence of the Dirichlet-smoothed LZ78 sequential probability
assignment ($\gamma > 0$): $(D_{\mathrm{KL}}(P_{X^n} \,\|\, Q^m_{X^n})).\mathrm{toReal} \to 0$
almost surely as $m \to \infty$ (Theorem III.1). -/
theorem tendsto_toReal_klDiv_dirichletLZ78_ae {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {n : ℕ} (P : PMF (Fin n → α)) (γ : ℝ) (hγ : 0 < γ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → (Fin n → α))
    (hmeas : ∀ i, @Measurable Ω (Fin n → α) _ ⊤ (X i))
    (hindep : Pairwise fun i j ↦ @IndepFun Ω (Fin n → α) (Fin n → α) _ ⊤ ⊤ (X i) (X j) μ)
    (hlaw : ∀ i, @Measure.map Ω (Fin n → α) _ ⊤ (X i) μ = (@PMF.toMeasure (Fin n → α) ⊤ P)) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦
      (InformationTheory.klDiv (@PMF.toMeasure (Fin n → α) ⊤ P)
        (@PMF.toMeasure (Fin n → α) ⊤
          (lz78SeqPMF (LZ78State.trainCorpus (fun i ↦ X i ω) m)
            (dirichletNodeSPA γ hγ) n))).toReal)
      atTop (nhds 0) :=
  tendsto_toReal_klDiv_lz78_ae P (dirichletNodeSPA γ hγ)
    (dirichletNodeSPA_isAsymptoticallyConsistent γ hγ) μ X hmeas hindep hlaw

/-! ### Intended-Domain Non-Vacuity on the 90-Symbol MIDI Corpus Space -/

/-- Uniform probability mass function over length-`n` MIDI symbol sequences. -/
@[nolint defsWithUnderscore]
noncomputable def uniformMidiSeqPMF (n : ℕ) : PMF (Fin n → MidiSymbol) :=
  PMF.ofFintype
    (fun _ : Fin n → MidiSymbol ↦ ((Fintype.card (Fin n → MidiSymbol) : ℝ≥0∞))⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)])

/-- Infinite product probability measure on `ℕ → (Fin n → MidiSymbol)` induced by i.i.d. draws
from `uniformMidiSeqPMF n`. -/
@[nolint defsWithUnderscore]
noncomputable def midiCorpusMeasure (n : ℕ) :
    @Measure (ℕ → (Fin n → MidiSymbol))
      (@MeasurableSpace.pi ℕ (fun _ ↦ Fin n → MidiSymbol) (fun _ ↦ ⊤)) :=
  let _ : MeasurableSpace (Fin n → MidiSymbol) := ⊤
  Measure.infinitePi fun _ : ℕ ↦ (uniformMidiSeqPMF n).toMeasure

/-- Non-vacuity check on `MidiSymbol` (`Fin 90`): on the infinite product probability space
`ℕ → (Fin n → MidiSymbol)` governed by i.i.d. draws from `uniformMidiSeqPMF n`, all hypotheses
of `tendsto_klDiv_dirichletLZ78_ae` hold simultaneously and the Dirichlet-smoothed LZ78 model
converges almost surely in KL divergence to `0`. -/
theorem midi_dirichletLZ78_universal_convergence (n : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ∀ᵐ ω ∂(midiCorpusMeasure n),
      Tendsto (fun m : ℕ ↦
        InformationTheory.klDiv
          (@PMF.toMeasure (Fin n → MidiSymbol) ⊤ (uniformMidiSeqPMF n))
          (@PMF.toMeasure (Fin n → MidiSymbol) ⊤
            (lz78SeqPMF (LZ78State.trainCorpus (fun i ↦ ω i) m)
              (dirichletNodeSPA γ hγ) n)))
        atTop (nhds 0) := by
  let _ : MeasurableSpace (Fin n → MidiSymbol) := ⊤
  let _ : MeasurableSpace (ℕ → (Fin n → MidiSymbol)) :=
    @MeasurableSpace.pi ℕ (fun _ ↦ Fin n → MidiSymbol) (fun _ ↦ ⊤)
  have hmeas : ∀ i : ℕ, Measurable (fun (ω : ℕ → (Fin n → MidiSymbol)) ↦ ω i) :=
    fun i ↦ measurable_pi_apply i
  have h_iindep :
      iIndepFun (fun (i : ℕ) (ω : ℕ → (Fin n → MidiSymbol)) ↦ ω i) (midiCorpusMeasure n) :=
    ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ (uniformMidiSeqPMF n).toMeasure)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hindep :
      Pairwise (Function.onFun (· ⟂ᵢ[midiCorpusMeasure n] ·)
        fun (i : ℕ) (ω : ℕ → (Fin n → MidiSymbol)) ↦ ω i) :=
    fun i j hij ↦ h_iindep.indepFun hij
  have hlaw : ∀ i : ℕ,
      Measure.map (fun (ω : ℕ → (Fin n → MidiSymbol)) ↦ ω i) (midiCorpusMeasure n) =
        (uniformMidiSeqPMF n).toMeasure :=
    fun i ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ (uniformMidiSeqPMF n).toMeasure) i
  exact tendsto_klDiv_dirichletLZ78_ae (uniformMidiSeqPMF n) γ hγ (midiCorpusMeasure n)
    (fun i ω ↦ ω i) hmeas hindep hlaw

end Papers.arxiv_2503_17654
end
