module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth J. Falconer, Shuqin Zhang,
   "Frostman and Fourier characterisations of fractal dimensions", arXiv:2505.21217v2,
   https://arxiv.org/abs/2505.21217v1, DOI: https://doi.org/10.1007/s00209-026-03961-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21217.UpperCorrelation
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.Polish

/-!
# Analytic and Borel Inequality Between Modified Lower Box and Upper Correlation Dimensions

This module proves the first inequality of Proposition 3.1 (`\label{ine}`) from Falconer and
Zhang's paper for every analytic (and in particular every Borel) subset of $\mathbb{R}^d$:
$$\underline{\dim}_{\mathrm{MB}}\,E \le \overline{\dim}_{\mathrm{C}}\,E.$$

## Main declarations

- `modifiedLowerBoxDim_le_upperCorrelationDimSet_of_analyticSet`: for every analytic set
  $E \subseteq \mathbb{R}^d$, $\underline{\dim}_{\mathrm{MB}}\,E \le
  \overline{\dim}_{\mathrm{C}}\,E$.
- `modifiedLowerBoxDim_le_upperCorrelationDimSet`: specialization to every Borel measurable set
  $E \subseteq \mathbb{R}^d$.

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`, §3.1 Proposition 3.1
first inequality (`\label{ine}`, `\label{ineqs}`, lines 644–656), proved under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2505_21217

open Filter Function MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

section BaireCylinderHelpers

private def baireCyl (w : List ℕ) : Set (ℕ → ℕ) :=
  {σ | ∀ i : Fin w.length, σ i.1 = w[i]}

private lemma baireCyl_nil : baireCyl [] = Set.univ := by
  ext σ; simp [baireCyl]

private lemma isClosed_baireCyl (w : List ℕ) : IsClosed (baireCyl w) := by
  have heq : baireCyl w = ⋂ i : Fin w.length, (fun σ : ℕ → ℕ ↦ σ i.1) ⁻¹' {w[i]} := by
    ext σ; simp [baireCyl]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (continuous_apply i.1)

private lemma baireCyl_subset_of_prefix {u v : List ℕ} (h : u <+: v) :
    baireCyl v ⊆ baireCyl u := by
  intro σ hσ i
  have hi : i.1 < v.length := lt_of_lt_of_le i.2 h.length_le
  have hget : u[i.1] = v[i.1] := h.getElem i.2
  simpa [hget] using hσ ⟨i.1, hi⟩

private lemma mem_baireCyl_ofFn (σ : ℕ → ℕ) (n : ℕ) :
    σ ∈ baireCyl (List.ofFn fun i : Fin n ↦ σ i.1) := by
  intro i; simp

private lemma list_getD_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, hi]

private lemma exists_prefix_ball_image {d : ℕ} {f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) {w : List ℕ} {σ : ℕ → ℕ} (hσ : σ ∈ baireCyl w) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, w.length < N ∧
      w <+: (List.ofFn fun i : Fin N ↦ σ i.1) ∧
      f '' baireCyl (List.ofFn fun i : Fin N ↦ σ i.1) ⊆ Metric.ball (f σ) r := by
  have hmem : f ⁻¹' Metric.ball (f σ) r ∈ 𝓝 σ :=
    hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f σ) hr)
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, hI_fin, t, ht, hpi⟩ := hmem
  let Ifin : Finset ℕ := hI_fin.toFinset
  let N : ℕ := max (w.length + 1) (Ifin.sup id + 1)
  have hwN : w.length < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  let u : List ℕ := List.ofFn fun i : Fin N ↦ σ i.1
  have hpref : w <+: u := by
    rw [List.prefix_iff_getElem]
    refine ⟨by simpa [u] using hwN.le, fun i hi ↦ ?_⟩
    simpa [u] using (hσ ⟨i, hi⟩).symm
  refine ⟨N, hwN, hpref, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have hτ_pi : τ ∈ Set.pi I t := by
    intro i hi
    have hi_fin : i ∈ Ifin := hI_fin.mem_toFinset.mpr hi
    have hiN : i < N := lt_of_le_of_lt (Finset.le_sup (f := id) hi_fin)
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    have hτi : τ i = σ i := by
      have := hτ ⟨i, by simpa [u] using hiN⟩
      simpa [u] using this
    rw [hτi]
    exact mem_of_mem_nhds (ht i)
  exact hpi hτ_pi

private lemma exists_separated_finset_of_lt_lowerBoxDim {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S)
    {t : ℝ} (ht : 0 < t) (hdim : ENNReal.ofReal t < lowerBoxDim S) (p : ℝ) (hp : 0 < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
        P.Nonempty ∧
        (∀ x ∈ P, x ∈ S) ∧
        (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 6 * r < dist x y) ∧
        p / (P.card : ℝ) ≤ r ^ t := by
  let C : ℝ≥0 := Real.toNNReal p * (6 : ℝ≥0) ^ t
  have hnot : ¬ HasLowerBoxScaling C (Real.toNNReal t) S := fun hscal ↦
    not_lt_of_ge (lowerBoxDim_le_of_hasLowerBoxScaling hscal) hdim
  rw [hasLowerBoxScaling_iff] at hnot
  have hδ_ex : ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ δ₀ →
      ((C * ε⁻¹ ^ t : ℝ≥0) : ℝ≥0∞) < (Metric.coveringNumber ε S : ℝ≥0∞) := by
    by_contra hall
    push Not at hall
    apply hnot
    refine ⟨hS, fun δ₀ hδ₀ ↦ ?_⟩
    obtain ⟨ε, hε0, hεδ, hle⟩ := hall δ₀ hδ₀
    exact ⟨ε, hε0, hεδ, by simpa [Real.coe_toNNReal t ht.le] using hle⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hδ_ex
  refine ⟨(δ₀ : ℝ) / 6, by positivity, fun r hr0 hrδ ↦ ?_⟩
  let ε : ℝ≥0 := Real.toNNReal (6 * r)
  have hε_coe : (ε : ℝ) = 6 * r := Real.coe_toNNReal _ (by positivity)
  have hε_pos : 0 < ε := by
    rw [← NNReal.coe_pos, hε_coe]; positivity
  have hε_le : ε ≤ δ₀ := by
    rw [← NNReal.coe_le_coe, hε_coe]; linarith
  have hcov_lt := hδ₀ ε hε_pos hε_le
  have htot : TotallyBounded S := hS.isCompact_closure.totallyBounded.subset subset_closure
  have hpack_ne_top : Metric.packingNumber ε S ≠ ⊤ := by
    obtain ⟨T, hT_fin, hT_cov⟩ := Metric.totallyBounded_iff.mp htot ((ε : ℝ) / 2) (by positivity)
    have hiscov : Metric.IsCover (ε / 2) S T := by
      intro x hx
      obtain ⟨y, hyT, hxy⟩ := Set.mem_iUnion₂.mp (hT_cov hx)
      refine ⟨y, hyT, ?_⟩
      change edist x y ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by simpa [Metric.mem_ball] using (Metric.mem_ball.mp hxy).le)
    have hle1 : Metric.packingNumber ε S ≤ Metric.externalCoveringNumber (ε / 2) S := by
      have heq : 2 * (ε / 2) = ε := mul_div_cancel₀ ε two_ne_zero
      simpa [heq] using Metric.packingNumber_two_mul_le_externalCoveringNumber (ε / 2) S
    have hlt_top : Metric.packingNumber ε S < ⊤ :=
      (hle1.trans hiscov.externalCoveringNumber_le_encard).trans_lt hT_fin.encard_lt_top
    exact hlt_top.ne
  obtain ⟨Pset, hP_sub, hP_fin, hP_sep, hP_card⟩ :=
    Metric.exists_set_encard_eq_packingNumber hpack_ne_top
  let P : Finset (EuclideanSpace ℝ (Fin d)) := hP_fin.toFinset
  have hP_encard : (P.card : ℕ∞) = Metric.packingNumber ε S := by
    rw [← Set.encard_coe_eq_coe_finsetCard P, hP_fin.coe_toFinset, hP_card]
  have hlt_card : ((C * ε⁻¹ ^ t : ℝ≥0) : ℝ≥0∞) < (P.card : ℝ≥0∞) := by
    have h1 : (Metric.coveringNumber ε S : ℝ≥0∞) ≤ (P.card : ℝ≥0∞) := by
      rw [← ENat.toENNReal_coe, hP_encard]
      exact ENat.toENNReal_mono (Metric.coveringNumber_le_packingNumber ε S)
    exact hcov_lt.trans_le h1
  have hreal_lt : ((C * ε⁻¹ ^ t : ℝ≥0) : ℝ) < (P.card : ℝ) := by
    have hnn : (C * ε⁻¹ ^ t : ℝ≥0) < (P.card : ℝ≥0) := by exact_mod_cast hlt_card
    exact_mod_cast hnn
  have hcalc : ((C * ε⁻¹ ^ t : ℝ≥0) : ℝ) = p * (r ^ t)⁻¹ := by
    have hε_inv : ((ε : ℝ)⁻¹) = (6 : ℝ)⁻¹ * r⁻¹ := by rw [hε_coe, mul_inv]
    calc ((C * ε⁻¹ ^ t : ℝ≥0) : ℝ)
        = p * (6 : ℝ) ^ t * ((6 : ℝ)⁻¹ * r⁻¹) ^ t := by
          push_cast [C]; rw [Real.coe_toNNReal p hp.le, hε_inv]
      _ = p * ((6 : ℝ) ^ t * ((6 : ℝ)⁻¹) ^ t) * (r⁻¹) ^ t := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
      _ = p * (r ^ t)⁻¹ := by
          rw [← Real.mul_rpow (by positivity) (by positivity), mul_inv_cancel₀ (by norm_num),
            Real.one_rpow, mul_one, Real.inv_rpow hr0.le]
  rw [hcalc] at hreal_lt
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := (by positivity : (0 : ℝ) < p * (r ^ t)⁻¹).trans hreal_lt
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by exact_mod_cast hP_pos)
  refine ⟨P, hP_ne, fun x hx ↦ hP_sub (hP_fin.mem_toFinset.mp hx), fun x hx y hy hxy ↦ ?_, ?_⟩
  · have hsep : (ε : ℝ≥0∞) < edist x y :=
      hP_sep (hP_fin.mem_toFinset.mp hx) (hP_fin.mem_toFinset.mp hy) hxy
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hxy), hε_coe] at hsep
    exact hsep
  · rw [div_le_iff₀ hP_pos]
    have hrt_pos : 0 < r ^ t := Real.rpow_pos_of_pos hr0 t
    have h1 := mul_le_mul_of_nonneg_right hreal_lt.le hrt_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hrt_pos.ne', mul_one] at h1
    linarith

private lemma exists_weak_limit_on_compact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} (hμs : ∀ m, μs m ∈ probMeasuresOn K) :
    ∃ (φ : ℕ → ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))),
      StrictMono φ ∧ μ ∈ probMeasuresOn K ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U →
        μ U ≤ Filter.liminf (fun k ↦ μs (φ k) U) atTop := by
  let P : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun m ↦ ⟨μs m, (hμs m).1⟩
  have hS_compact :
      IsCompact {Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) |
        ∀ _ : ℕ, (Q : Measure (EuclideanSpace ℝ (Fin d))) Kᶜ ≤ ((0 : ℝ≥0) : ℝ≥0∞)} := by
    simpa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      (isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
        (E := EuclideanSpace ℝ (Fin d)) (u := fun _ : ℕ ↦ (0 : ℝ≥0)) (K := fun _ : ℕ ↦ K)
        tendsto_const_nhds (fun _ ↦ hK) (Or.inr monotone_const))
  have hP_mem : ∀ m, P m ∈ {Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) |
      ∀ _ : ℕ, (Q : Measure (EuclideanSpace ℝ (Fin d))) Kᶜ ≤ ((0 : ℝ≥0) : ℝ≥0∞)} :=
    fun m _ ↦ by simpa [P] using (hμs m).2.le
  obtain ⟨Q, hQ_mem, φ, hφ_mono, hφ_tend⟩ := hS_compact.tendsto_subseq hP_mem
  have hQ_compl : (Q : Measure (EuclideanSpace ℝ (Fin d))) Kᶜ = 0 :=
    le_antisymm (by simpa using hQ_mem 0) zero_le
  exact ⟨φ, (Q : Measure (EuclideanSpace ℝ (Fin d))), hφ_mono, ⟨Q.prop, hQ_compl⟩,
    fun U hU ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hφ_tend hU⟩

end BaireCylinderHelpers

section AnalyticInequality

private lemma modifiedLowerBoxDim_le_upperCorrelationDimSet_of_bounded_analytic {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) (hEbdd : Bornology.IsBounded E) :
    modifiedLowerBoxDim E ≤ upperCorrelationDimSet E := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨r_mid, hlt1, hlt2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hnot
  let t : ℝ := (r_mid : ℝ)
  have ht0 : 0 < t := by
    have : (0 : ℝ≥0∞) < r_mid := bot_le.trans_lt hlt1
    exact_mod_cast ENNReal.coe_pos.mp this
  have hdim_gt : ENNReal.ofReal t < modifiedLowerBoxDim E := by simpa [t] using hlt2
  have hE_ne : E.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, modifiedLowerBoxDim_empty] at hdim_gt
    exact not_lt_of_ge zero_le hdim_gt
  obtain ⟨β, τβ, hβ_polish, g, hg_cont, hg_range⟩ :=
    analyticSet_iff_exists_polishSpace_range.mp hE
  have hβ_ne : Nonempty β := by
    obtain ⟨y, hy⟩ := hE_ne
    rw [← hg_range] at hy
    obtain ⟨b, _⟩ := hy
    exact ⟨b⟩
  obtain ⟨h, hh_cont, hh_surj⟩ :=
    @PolishSpace.exists_nat_nat_continuous_surjective β τβ hβ_polish hβ_ne
  let f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin d) := g ∘ h
  have hf_cont : Continuous f := hg_cont.comp hh_cont
  have hf_range : Set.range f = E := by
    rw [Set.range_comp, hh_surj.range_eq, Set.image_univ, hg_range]
  let W : Set (List ℕ) := {w | ENNReal.ofReal t < modifiedLowerBoxDim (f '' baireCyl w)}
  let G : Set (ℕ → ℕ) := {σ | ∀ n : ℕ, (List.ofFn fun i : Fin n ↦ σ i.1) ∈ W}
  have hnil_W : ([] : List ℕ) ∈ W := by
    simp only [W, Set.mem_ofPred_eq, baireCyl_nil, Set.image_univ, hf_range]
    exact hdim_gt
  have hW_G_dim : ∀ w ∈ W, ENNReal.ofReal t < lowerBoxDim (f '' (baireCyl w ∩ G)) := by
    intro w hw
    have hcov : f '' baireCyl w ⊆ f '' (baireCyl w ∩ G) ∪
        ⋃ u : {u : List ℕ // u ∉ W}, f '' baireCyl u.1 := by
      rintro _ ⟨σ, hσw, rfl⟩
      by_cases hσG : σ ∈ G
      · exact Or.inl ⟨σ, ⟨hσw, hσG⟩, rfl⟩
      · right
        simp only [G, Set.mem_ofPred_eq, not_forall] at hσG
        obtain ⟨n, hn⟩ := hσG
        exact Set.mem_iUnion.mpr ⟨⟨List.ofFn fun i : Fin n ↦ σ i.1, hn⟩,
          ⟨σ, mem_baireCyl_ofFn σ n, rfl⟩⟩
    have hbad : modifiedLowerBoxDim (⋃ u : {u : List ℕ // u ∉ W}, f '' baireCyl u.1) ≤
        ENNReal.ofReal t := by
      rw [modifiedLowerBoxDim_iUnion]
      refine iSup_le fun ⟨u, hu⟩ ↦ le_of_not_gt hu
    have hle := (modifiedLowerBoxDim_mono hcov).trans_eq (modifiedLowerBoxDim_union _ _)
    have hlt_max : ENNReal.ofReal t <
        max (modifiedLowerBoxDim (f '' (baireCyl w ∩ G))) (ENNReal.ofReal t) :=
      hw.trans_le (hle.trans (max_le_max_left _ hbad))
    have hmb : ENNReal.ofReal t < modifiedLowerBoxDim (f '' (baireCyl w ∩ G)) :=
      lt_of_not_ge fun hle' ↦ not_lt_of_ge (max_le hle' le_rfl) hlt_max
    exact hmb.trans_le (modifiedLowerBoxDim_le_lowerBoxDim _)
  -- Inductively build (L_m, r_m, p_m)
  let Level (m : ℕ) :=
    {t_lvl : Finset (List ℕ) × ℝ × (List ℕ → ℝ) //
      t_lvl.1.Nonempty ∧
      0 < t_lvl.2.1 ∧ t_lvl.2.1 < (2 : ℝ)⁻¹ ^ m ∧
      (∀ u ∈ t_lvl.1, u ∈ W) ∧
      (∀ u ∈ t_lvl.1, m ≤ u.length) ∧
      (∀ u ∈ t_lvl.1, 0 < t_lvl.2.2 u) ∧
      (∑ u ∈ t_lvl.1, t_lvl.2.2 u = 1) ∧
      (∀ u ∈ t_lvl.1, ∀ v ∈ t_lvl.1, u ≠ v →
        ∀ x ∈ f '' baireCyl u, ∀ y ∈ f '' baireCyl v, 4 * t_lvl.2.1 < dist x y) ∧
      (0 < m → ∀ u ∈ t_lvl.1, t_lvl.2.2 u ≤ t_lvl.2.1 ^ t)}
  have hbase : Level 0 :=
    ⟨⟨{[]}, 1 / 2, fun _ ↦ 1⟩, Finset.singleton_nonempty [], by norm_num, by norm_num,
      fun u hu ↦ by simp only [Finset.mem_singleton] at hu; exact hu ▸ hnil_W,
      fun _ _ ↦ Nat.zero_le _,
      fun _ _ ↦ zero_lt_one, by simp,
      fun u hu v hv hne ↦ by
        simp only [Finset.mem_singleton] at hu hv; exact (hne (hu.trans hv.symm)).elim,
      fun h0 ↦ (Nat.not_lt_zero 0 h0).elim⟩
  have hstep : ∀ (m : ℕ) (cur : Level m),
      ∃ nxt : Level (m + 1),
        nxt.1.2.1 < cur.1.2.1 ∧
        (∀ u ∈ nxt.1.1, ∃ w ∈ cur.1.1, w <+: u ∧ w.length < u.length) ∧
        (∀ w ∈ cur.1.1, ∃ u ∈ nxt.1.1, w <+: u ∧ w.length < u.length) ∧
        (∀ w ∈ cur.1.1, ∑ u ∈ nxt.1.1.filter (fun u ↦ w <+: u), nxt.1.2.2 u = cur.1.2.2 w) := by
    intro m ⟨⟨L, r, p⟩, hL_ne, hr_pos, _, hL_W, hL_len, hp_pos, hp_sum, hL_sep, _⟩
    have hex_sep : ∀ w ∈ L, ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
        ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
          P.Nonempty ∧
          (∀ x ∈ P, x ∈ f '' (baireCyl w ∩ G)) ∧
          (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 6 * ρ < dist x y) ∧
          p w / (P.card : ℝ) ≤ ρ ^ t := fun w hw ↦
      exists_separated_finset_of_lt_lowerBoxDim
        (hEbdd.subset (by rintro _ ⟨σ, _, rfl⟩; rw [← hf_range]; exact Set.mem_range_self σ))
        ht0 (hW_G_dim w (hL_W w hw)) (p w) (hp_pos w hw)
    choose δ hδ_pos hδ using hex_sep
    have hL_att_ne : L.attach.Nonempty := Finset.attach_nonempty_iff.mpr hL_ne
    let δmin : ℝ := L.attach.inf' hL_att_ne fun w ↦ δ w.1 w.2
    have hδmin_pos : 0 < δmin :=
      (Finset.lt_inf'_iff hL_att_ne).mpr fun w _ ↦ hδ_pos w.1 w.2
    let r' : ℝ := min (min (r / 2) ((2 : ℝ)⁻¹ ^ (m + 2))) (δmin / 2)
    have hr'_pos : 0 < r' := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hr'_lt_r : r' < r :=
      lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
    have hr'_lt_pow : r' < (2 : ℝ)⁻¹ ^ (m + 1) := by
      have h1 : r' ≤ (2 : ℝ)⁻¹ ^ (m + 2) := (min_le_left _ _).trans (min_le_right _ _)
      have h2 : (2 : ℝ)⁻¹ ^ (m + 2) < (2 : ℝ)⁻¹ ^ (m + 1) :=
        pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self _)
      exact h1.trans_lt h2
    have hr'_le_δ : ∀ w (hw : w ∈ L), r' ≤ δ w hw := fun w hw ↦ by
      have h1 : r' ≤ δmin / 2 := min_le_right _ _
      have h2 : δmin ≤ δ w hw := Finset.inf'_le (f := fun x : {x // x ∈ L} ↦ δ x.1 x.2)
        (Finset.mem_attach _ ⟨w, hw⟩)
      linarith
    choose P hP_ne hP_sub hP_sep hP_card using fun w (hw : w ∈ L) ↦
      hδ w hw r' hr'_pos (hr'_le_δ w hw)
    -- For each w ∈ L and x ∈ P w hw, pick a refined cylinder u(w, x) ∈ W
    have hex_u : ∀ (w : List ℕ) (hw : w ∈ L) (x : EuclideanSpace ℝ (Fin d)), x ∈ P w hw →
        ∃ u : List ℕ, u ∈ W ∧ w <+: u ∧ w.length < u.length ∧
          f '' baireCyl u ⊆ Metric.ball x (r' / 2) ∧ x ∈ f '' baireCyl u := by
      intro w hw x hx
      obtain ⟨σ, ⟨hσw, hσG⟩, hfx⟩ := hP_sub w hw x hx
      obtain ⟨N, hN_gt, hpref, himg⟩ := exists_prefix_ball_image hf_cont hσw (r := r' / 2)
        (by positivity)
      let u : List ℕ := List.ofFn fun i : Fin N ↦ σ i.1
      refine ⟨u, hσG N, hpref, by simpa [u] using hN_gt, by simpa [u, hfx] using himg,
        ⟨σ, mem_baireCyl_ofFn σ N, hfx⟩⟩
    choose ufun hu_W hu_pref hu_len hu_ball hu_mem using hex_u
    let childrenW : ∀ (w : List ℕ) (_ : w ∈ L), Finset (List ℕ) := fun w hw ↦
      (P w hw).attach.image fun x ↦ ufun w hw x.1 x.2
    let L' : Finset (List ℕ) := L.attach.biUnion fun w ↦ childrenW w.1 w.2
    -- Disjointness and separation between ufun w₁ x₁ and ufun w₂ x₂
    have hsep_ufun : ∀ {w₁} (hw₁ : w₁ ∈ L) {x₁} (hx₁ : x₁ ∈ P w₁ hw₁)
        {w₂} (hw₂ : w₂ ∈ L) {x₂} (hx₂ : x₂ ∈ P w₂ hw₂),
        (w₁ ≠ w₂ ∨ x₁ ≠ x₂) →
        ∀ a ∈ f '' baireCyl (ufun w₁ hw₁ x₁ hx₁), ∀ b ∈ f '' baireCyl (ufun w₂ hw₂ x₂ hx₂),
          4 * r' < dist a b := by
      intro w₁ hw₁ x₁ hx₁ w₂ hw₂ x₂ hx₂ hne a ha b hb
      by_cases hw_eq : w₁ = w₂
      · subst hw_eq
        have hx_ne : x₁ ≠ x₂ := hne.resolve_left (not_not.mpr rfl)
        have hdx : 6 * r' < dist x₁ x₂ := hP_sep w₁ hw₁ x₁ hx₁ x₂ hx₂ hx_ne
        have ha1 : dist a x₁ < r' / 2 := Metric.mem_ball.mp (hu_ball w₁ hw₁ x₁ hx₁ ha)
        have hb2 : dist b x₂ < r' / 2 := Metric.mem_ball.mp (hu_ball w₁ hw₁ x₂ hx₂ hb)
        linarith [dist_triangle x₁ b x₂, dist_triangle x₁ a b, dist_comm x₁ a]
      · have ha' : a ∈ f '' baireCyl w₁ :=
          Set.image_mono (baireCyl_subset_of_prefix (hu_pref w₁ hw₁ x₁ hx₁)) ha
        have hb' : b ∈ f '' baireCyl w₂ :=
          Set.image_mono (baireCyl_subset_of_prefix (hu_pref w₂ hw₂ x₂ hx₂)) hb
        have hdist : 4 * r < dist a b := hL_sep w₁ hw₁ w₂ hw₂ hw_eq a ha' b hb'
        linarith
    have hinj_ufun : ∀ {w₁} (hw₁ : w₁ ∈ L) {x₁} (hx₁ : x₁ ∈ P w₁ hw₁)
        {w₂} (hw₂ : w₂ ∈ L) {x₂} (hx₂ : x₂ ∈ P w₂ hw₂),
        ufun w₁ hw₁ x₁ hx₁ = ufun w₂ hw₂ x₂ hx₂ → w₁ = w₂ ∧ x₁ = x₂ := by
      intro w₁ hw₁ x₁ hx₁ w₂ hw₂ x₂ hx₂ heq
      by_contra hnot_eq
      have hne : w₁ ≠ w₂ ∨ x₁ ≠ x₂ := not_and_or.mp hnot_eq
      have hx1_mem : x₁ ∈ f '' baireCyl (ufun w₁ hw₁ x₁ hx₁) := hu_mem w₁ hw₁ x₁ hx₁
      have hx1_mem2 : x₁ ∈ f '' baireCyl (ufun w₂ hw₂ x₂ hx₂) := heq ▸ hx1_mem
      have hgt := hsep_ufun hw₁ hx₁ hw₂ hx₂ hne x₁ hx1_mem x₁ hx1_mem2
      rw [dist_self] at hgt
      linarith
    have hcard_children : ∀ (w : List ℕ) (hw : w ∈ L), (childrenW w hw).card = (P w hw).card := by
      intro w hw
      rw [Finset.card_image_of_injective _ (fun x₁ x₂ heq ↦
        Subtype.ext (hinj_ufun hw x₁.2 hw x₂.2 heq).2), Finset.card_attach]
    have hdisj_children : Set.PairwiseDisjoint (L.attach : Set {w // w ∈ L})
        (fun w ↦ childrenW w.1 w.2) := by
      intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨x₂, _, heq⟩ := Finset.mem_image.mp hu₂
      exact hne (Subtype.ext (hinj_ufun w₁.2 x₁.2 w₂.2 x₂.2 heq.symm).1)
    -- Unique parent in L for every u ∈ L'
    have huniq_pref : ∀ {w₁} (_ : w₁ ∈ L) {w₂} (_ : w₂ ∈ L) {u},
        w₁ <+: u → u ∈ childrenW w₂ (by assumption) → w₁ = w₂ := by
      intro w₁ hw₁ w₂ hw₂ u hpref hu
      by_contra hne
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hu
      have hx₂_mem : x₂.1 ∈ f '' baireCyl (ufun w₂ hw₂ x₂.1 x₂.2) := hu_mem w₂ hw₂ x₂.1 x₂.2
      have h1 : x₂.1 ∈ f '' baireCyl w₁ :=
        Set.image_mono (baireCyl_subset_of_prefix hpref) hx₂_mem
      have h2 : x₂.1 ∈ f '' baireCyl w₂ :=
        Set.image_mono (baireCyl_subset_of_prefix (hu_pref w₂ hw₂ x₂.1 x₂.2)) hx₂_mem
      have hgt := hL_sep w₁ hw₁ w₂ hw₂ hne x₂.1 h1 x₂.1 h2
      rw [dist_self] at hgt
      linarith
    have hfilter_eq : ∀ w (hw : w ∈ L), L'.filter (fun u ↦ w <+: u) = childrenW w hw := by
      intro w hw
      ext u
      simp only [Finset.mem_filter, L', Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists]
      constructor
      · rintro ⟨⟨w₂, hw₂, hu₂⟩, hpref⟩
        have heq : w = w₂ := huniq_pref hw hw₂ hpref hu₂
        subst heq; exact hu₂
      · intro hu
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
        exact ⟨⟨w, hw, hu⟩, hu_pref w hw x.1 x.2⟩
    have hex_par : ∀ u ∈ L', ∃ w : {w // w ∈ L}, u ∈ childrenW w.1 w.2 := fun u hu ↦ by
      obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp hu
      exact ⟨w, huw⟩
    let p' : List ℕ → ℝ := fun u ↦
      if hu : u ∈ L' then
        let w := (hex_par u hu).choose
        p w.1 / ((P w.1 w.2).card : ℝ)
      else 0
    have hp'_on : ∀ w (hw : w ∈ L), ∀ u ∈ childrenW w hw,
        p' u = p w / ((P w hw).card : ℝ) := by
      intro w hw u hu
      have huL' : u ∈ L' := Finset.mem_biUnion.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, hu⟩
      simp only [p', huL', ↓reduceDIte]
      have hspec := (hex_par u huL').choose_spec
      set w' := (hex_par u huL').choose
      have heq : w' = ⟨w, hw⟩ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj_children (Finset.mem_attach _ w')
          (Finset.mem_attach _ ⟨w, hw⟩) hne) hspec hu
      rw [heq]
    have hsum_child : ∀ w (hw : w ∈ L), ∑ u ∈ childrenW w hw, p' u = p w := by
      intro w hw
      rw [Finset.sum_congr rfl (hp'_on w hw), Finset.sum_const, nsmul_eq_mul, hcard_children w hw]
      have hpos : (0 : ℝ) < ((P w hw).card : ℝ) := by exact_mod_cast (hP_ne w hw).card_pos
      exact mul_div_cancel₀ _ hpos.ne'
    have hL'_ne : L'.Nonempty := by
      obtain ⟨w₀, hw₀⟩ := hL_ne
      obtain ⟨x₀, hx₀⟩ := hP_ne w₀ hw₀
      exact ⟨ufun w₀ hw₀ x₀ hx₀, Finset.mem_biUnion.mpr ⟨⟨w₀, hw₀⟩, Finset.mem_attach _ _,
        Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨x₀, hx₀⟩)⟩⟩
    refine ⟨⟨⟨L', r', p'⟩, hL'_ne, hr'_pos, hr'_lt_pow, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      hr'_lt_r, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp huw
      exact hu_W w.1 w.2 x.1 x.2
    · intro u hu
      obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp huw
      exact Nat.succ_le_of_lt ((hL_len w.1 w.2).trans_lt (hu_len w.1 w.2 x.1 x.2))
    · intro u hu
      dsimp only
      obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp hu
      rw [hp'_on w.1 w.2 u huw]
      exact div_pos (hp_pos w.1 w.2) (by exact_mod_cast (hP_ne w.1 w.2).card_pos)
    · dsimp only
      rw [Finset.sum_biUnion hdisj_children, Finset.sum_congr rfl fun w _ ↦ hsum_child w.1 w.2,
        Finset.sum_attach L p]
      exact hp_sum
    · intro u₁ hu₁ u₂ hu₂ hne a ha b hb
      obtain ⟨w₁, _, huw₁⟩ := Finset.mem_biUnion.mp hu₁
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp huw₁
      obtain ⟨w₂, _, huw₂⟩ := Finset.mem_biUnion.mp hu₂
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp huw₂
      have hne' : w₁.1 ≠ w₂.1 ∨ x₁.1 ≠ x₂.1 := by
        by_contra hnot'
        push Not at hnot'
        obtain ⟨rfl_w, rfl_x⟩ := hnot'
        have hw_eq : w₁ = w₂ := Subtype.ext rfl_w
        subst hw_eq
        have hx_eq : x₁ = x₂ := Subtype.ext rfl_x
        subst hx_eq
        exact hne rfl
      exact hsep_ufun w₁.2 x₁.2 w₂.2 x₂.2 hne' a ha b hb
    · intro _ u hu
      dsimp only
      obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp hu
      rw [hp'_on w.1 w.2 u huw]
      exact hP_card w.1 w.2
    · intro u hu
      obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp huw
      exact ⟨w.1, w.2, hu_pref w.1 w.2 x.1 x.2, hu_len w.1 w.2 x.1 x.2⟩
    · intro w hw
      obtain ⟨x, hx⟩ := hP_ne w hw
      exact ⟨ufun w hw x hx, Finset.mem_biUnion.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _,
        Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨x, hx⟩)⟩,
        hu_pref w hw x hx, hu_len w hw x hx⟩
    · intro w hw
      dsimp only
      rw [hfilter_eq w hw]
      exact hsum_child w hw
  let lvls : (m : ℕ) → Level m := Nat.rec hbase (fun m cur ↦ (hstep m cur).choose)
  have hlvls_step : ∀ m, (lvls (m + 1)).1.2.1 < (lvls m).1.2.1 ∧
      (∀ u ∈ (lvls (m + 1)).1.1, ∃ w ∈ (lvls m).1.1, w <+: u ∧ w.length < u.length) ∧
      (∀ w ∈ (lvls m).1.1, ∃ u ∈ (lvls (m + 1)).1.1, w <+: u ∧ w.length < u.length) ∧
      (∀ w ∈ (lvls m).1.1,
        ∑ u ∈ (lvls (m + 1)).1.1.filter (fun u ↦ w <+: u), (lvls (m + 1)).1.2.2 u =
          (lvls m).1.2.2 w) := fun m ↦ (hstep m (lvls m)).choose_spec
  let Lm : ℕ → Finset (List ℕ) := fun m ↦ (lvls m).1.1
  let rm : ℕ → ℝ := fun m ↦ (lvls m).1.2.1
  let pm : ℕ → List ℕ → ℝ := fun m ↦ (lvls m).1.2.2
  have hrm_anti : StrictAnti rm := strictAnti_nat_of_succ_lt fun m ↦ (hlvls_step m).1
  have hrm_pos : ∀ m, 0 < rm m := fun m ↦ (lvls m).2.2.1
  have hrm_tend : Tendsto rm atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ (hrm_pos m).le) (fun m ↦ (lvls m).2.2.2.1.le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  have hLm_len : ∀ m, ∀ u ∈ Lm m, m ≤ u.length := fun m ↦ (lvls m).2.2.2.2.2.1
  have hpm_pos : ∀ m, ∀ u ∈ Lm m, 0 < pm m u := fun m ↦ (lvls m).2.2.2.2.2.2.1
  have hpm_sum : ∀ m, ∑ u ∈ Lm m, pm m u = 1 := fun m ↦ (lvls m).2.2.2.2.2.2.2.1
  have hLm_sep : ∀ m, ∀ u ∈ Lm m, ∀ v ∈ Lm m, u ≠ v →
      ∀ x ∈ f '' baireCyl u, ∀ y ∈ f '' baireCyl v, 4 * rm m < dist x y :=
    fun m ↦ (lvls m).2.2.2.2.2.2.2.2.1
  have hpm_le : ∀ m, 0 < m → ∀ u ∈ Lm m, pm m u ≤ rm m ^ t :=
    fun m ↦ (lvls m).2.2.2.2.2.2.2.2.2
  -- Unique ancestor relation between levels i ≤ m
  have hanc : ∀ i m, i ≤ m → ∀ u ∈ Lm m, ∃ w ∈ Lm i, w <+: u := by
    intro i m him
    induction m, him using Nat.le_induction with
    | base => intro u hu; exact ⟨u, hu, List.prefix_rfl⟩
    | succ m _ ih =>
      intro u hu
      obtain ⟨v, hv, hvu, _⟩ := (hlvls_step m).2.1 u hu
      obtain ⟨w, hw, hwv⟩ := ih v hv
      exact ⟨w, hw, hwv.trans hvu⟩
  have hanc_uniq : ∀ i, ∀ w₁ ∈ Lm i, ∀ w₂ ∈ Lm i, ∀ u, w₁ <+: u → w₂ <+: u → w₁ = w₂ := by
    intro i w₁ hw₁ w₂ hw₂ u h₁ h₂
    by_contra hne
    let σ : ℕ → ℕ := fun k ↦ u.getD k 0
    have hσu : σ ∈ baireCyl u := fun k ↦ by simp [σ]
    have h1 : f σ ∈ f '' baireCyl w₁ := ⟨σ, baireCyl_subset_of_prefix h₁ hσu, rfl⟩
    have h2 : f σ ∈ f '' baireCyl w₂ := ⟨σ, baireCyl_subset_of_prefix h₂ hσu, rfl⟩
    have hgt := hLm_sep i w₁ hw₁ w₂ hw₂ hne (f σ) h1 (f σ) h2
    rw [dist_self] at hgt
    linarith [hrm_pos i]
  have hpm_desc : ∀ i m, i ≤ m → ∀ w ∈ Lm i,
      ∑ u ∈ (Lm m).filter (fun u ↦ w <+: u), pm m u = pm i w := by
    intro i m him
    induction m, him using Nat.le_induction with
    | base =>
      intro w hw
      have hfilt : (Lm i).filter (fun u ↦ w <+: u) = {w} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hu, hwu⟩ ↦ (hanc_uniq i w hw u hu u hwu List.prefix_rfl).symm,
          fun h ↦ by subst h; exact ⟨hw, List.prefix_rfl⟩⟩
      rw [hfilt, Finset.sum_singleton]
    | succ m him ih =>
      intro w hw
      have hbi : (Lm (m + 1)).filter (fun u ↦ w <+: u) =
          ((Lm m).filter (fun v ↦ w <+: v)).biUnion
            (fun v ↦ (Lm (m + 1)).filter (fun u ↦ v <+: u)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hu, hwu⟩
          obtain ⟨v, hv, hvu, _⟩ := (hlvls_step m).2.1 u hu
          obtain ⟨w', hw', hw'v⟩ := hanc i m him v hv
          have heq : w = w' := hanc_uniq i w hw w' hw' u hwu (hw'v.trans hvu)
          exact ⟨v, ⟨hv, heq ▸ hw'v⟩, hu, hvu⟩
        · rintro ⟨v, ⟨_, hwv⟩, hu, hvu⟩
          exact ⟨hu, hwv.trans hvu⟩
      have hdisj : Set.PairwiseDisjoint (((Lm m).filter (fun v ↦ w <+: v)) : Set (List ℕ))
          (fun v ↦ (Lm (m + 1)).filter (fun u ↦ v <+: u)) := by
        intro v₁ hv₁ v₂ hv₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        exact hne (hanc_uniq m v₁ (Finset.mem_filter.mp hv₁).1 v₂ (Finset.mem_filter.mp hv₂).1 u
          (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2)
      rw [hbi, Finset.sum_biUnion hdisj,
        Finset.sum_congr rfl fun v hv ↦ (hlvls_step m).2.2.2 v (Finset.mem_filter.mp hv).1]
      exact ih w hw
  -- Compact tree T ⊆ ℕ → ℕ and compact K = f '' T ⊆ E
  let T : Set (ℕ → ℕ) := ⋂ m : ℕ, ⋃ u ∈ Lm m, baireCyl u
  have hT_closed : IsClosed T :=
    isClosed_iInter fun m ↦ (Lm m).finite_toSet.isClosed_biUnion fun u _ ↦ isClosed_baireCyl u
  have hT_compact : IsCompact T := by
    let B : ℕ → Set ℕ := fun k ↦ ⋃ u ∈ Lm (k + 1), ({u.getD k 0} : Set ℕ)
    have hB_compact : ∀ k, IsCompact (B k) := fun k ↦
      ((Lm (k + 1)).finite_toSet.biUnion fun _ _ ↦ Set.finite_singleton _).isCompact
    have hT_sub : T ⊆ Set.univ.pi B := by
      intro σ hσ k _
      obtain ⟨u, hu, hσu⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hσ (k + 1))
      have hk : k < u.length := Nat.lt_of_succ_le (hLm_len (k + 1) u hu)
      refine Set.mem_iUnion₂.mpr ⟨u, hu, ?_⟩
      simp only [Set.mem_singleton_iff, list_getD_eq hk]
      exact hσu ⟨k, hk⟩
    exact (isCompact_univ_pi hB_compact).of_isClosed_subset hT_closed hT_sub
  let K : Set (EuclideanSpace ℝ (Fin d)) := f '' T
  have hK_compact : IsCompact K := hT_compact.image hf_cont
  have hKE : K ⊆ E := by rintro _ ⟨σ, _, rfl⟩; rw [← hf_range]; exact Set.mem_range_self σ
  -- Every u ∈ Lm m has a branch σ ∈ T ∩ baireCyl u
  have hex_branch : ∀ m, ∀ u ∈ Lm m, ∃ σ ∈ T, σ ∈ baireCyl u := by
    intro m u hu
    let Node (k : ℕ) := {v : List ℕ // v ∈ Lm (m + k)}
    let br : (k : ℕ) → Node k := Nat.rec ⟨u, hu⟩
      (fun k cur ↦ ⟨((hlvls_step (m + k)).2.2.1 cur.1 cur.2).choose,
        ((hlvls_step (m + k)).2.2.1 cur.1 cur.2).choose_spec.1⟩)
    have hbr_step : ∀ k, (br k).1 <+: (br (k + 1)).1 ∧ (br k).1.length < (br (k + 1)).1.length :=
      fun k ↦ ((hlvls_step (m + k)).2.2.1 (br k).1 (br k).2).choose_spec.2
    have hbr_pref : ∀ k₁ k₂, k₁ ≤ k₂ → (br k₁).1 <+: (br k₂).1 := by
      intro k₁ k₂ hle
      induction k₂, hle using Nat.le_induction with
      | base => exact List.prefix_rfl
      | succ k _ ih => exact ih.trans (hbr_step k).1
    have hbr_len : ∀ k, k ≤ (br k).1.length := fun k ↦
      (Nat.le_add_left k m).trans (hLm_len (m + k) (br k).1 (br k).2)
    let σ : ℕ → ℕ := fun i ↦ (br (i + 1)).1.getD i 0
    have hσ_br : ∀ k, σ ∈ baireCyl (br k).1 := by
      intro k i
      have hi1 : i.1 < (br (i.1 + 1)).1.length := Nat.lt_of_succ_le (hbr_len (i.1 + 1))
      simp only [σ, list_getD_eq hi1]
      rcases le_total k (i.1 + 1) with hle | hle
      · exact ((hbr_pref k (i.1 + 1) hle).getElem i.2).symm
      · exact (hbr_pref (i.1 + 1) k hle).getElem hi1
    refine ⟨σ, Set.mem_iInter.mpr fun j ↦ ?_, hσ_br 0⟩
    rcases le_total m j with hmj | hjm
    · have hsub : m + (j - m) = j := Nat.add_sub_cancel' hmj
      refine Set.mem_iUnion₂.mpr ⟨(br (j - m)).1, ?_, hσ_br (j - m)⟩
      exact (congrArg (fun k ↦ (br (j - m)).1 ∈ Lm k) hsub).mp (br (j - m)).2
    · obtain ⟨w, hw, hwu⟩ := hanc j m hjm u hu
      exact Set.mem_iUnion₂.mpr ⟨w, hw, baireCyl_subset_of_prefix hwu (hσ_br 0)⟩
  -- Build discrete probability measures μ_m on K and extract weak limit μ
  let pt : ∀ m, List ℕ → EuclideanSpace ℝ (Fin d) := fun m u ↦
    if hu : u ∈ Lm m then f (hex_branch m u hu).choose else 0
  let μm : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun m ↦
    ∑ u ∈ Lm m, ENNReal.ofReal (pm m u) • Measure.dirac (pt m u)
  have hμm_prob : ∀ m, μm m ∈ probMeasuresOn K := fun m ↦ by
    have huniv : μm m Set.univ = 1 := by
      have h1 : μm m Set.univ = ∑ u ∈ Lm m, ENNReal.ofReal (pm m u) := by simp [μm]
      rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun u hu ↦ (hpm_pos m u hu).le),
        hpm_sum m, ENNReal.ofReal_one]
    have hcompl : μm m Kᶜ = 0 := by
      have h1 : μm m Kᶜ = ∑ u ∈ Lm m, ENNReal.ofReal (pm m u) * Measure.dirac (pt m u) Kᶜ := by
        simp [μm]
      rw [h1]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hpt_K : pt m u ∈ K := by
        simpa [pt, hu, K] using Set.mem_image_of_mem f (hex_branch m u hu).choose_spec.1
      rw [Measure.dirac_apply' _ hK_compact.isClosed.isOpen_compl.measurableSet,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hpt_K), mul_zero]
    exact ⟨⟨huniv⟩, hcompl⟩
  obtain ⟨φ, μ, hφ_mono, hμ_K, hμ_open⟩ := exists_weak_limit_on_compact hK_compact hμm_prob
  have hμ_E : μ ∈ probMeasuresOn E :=
    ⟨hμ_K.1, measure_mono_null (Set.compl_subset_compl.mpr hKE) hμ_K.2⟩
  -- Ball bound along r_{m+1}
  have hball_bound : ∀ i : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      μ (Metric.closedBall x (rm (i + 1))) ≤ ENNReal.ofReal ((rm (i + 1)) ^ t) := by
    intro i x
    let m := i + 1
    have hm_pos : 0 < m := Nat.succ_pos i
    have hball_sub : Metric.closedBall x (rm m) ⊆ Metric.ball x (2 * rm m) :=
      Metric.closedBall_subset_ball (by linarith [hrm_pos m])
    have hev : ∀ᶠ k in atTop,
        μm (φ k) (Metric.ball x (2 * rm m)) ≤ ENNReal.ofReal ((rm m) ^ t) := by
      refine Filter.eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩
      have hmk : m ≤ φ k := hk.trans (hφ_mono.id_le k)
      have happly : μm (φ k) (Metric.ball x (2 * rm m)) =
          ∑ u ∈ Lm (φ k), ENNReal.ofReal (pm (φ k) u) *
            (Metric.ball x (2 * rm m)).indicator 1 (pt (φ k) u) := by
        simp [μm, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet]
      rw [happly]
      by_cases hex_hit : ∃ w₀ ∈ Lm m, ∃ y ∈ f '' baireCyl w₀, y ∈ Metric.ball x (2 * rm m)
      · obtain ⟨w₀, hw₀, y₀, hy₀_img, hy₀_ball⟩ := hex_hit
        have hhit_anc : ∀ u ∈ Lm (φ k), pt (φ k) u ∈ Metric.ball x (2 * rm m) → w₀ <+: u := by
          intro u hu hpt_ball
          obtain ⟨w, hw, hwu⟩ := hanc m (φ k) hmk u hu
          have hpt_img : pt (φ k) u ∈ f '' baireCyl w := by
            have hmem_u : pt (φ k) u ∈ f '' baireCyl u := by
              simpa [pt, hu] using Set.mem_image_of_mem f (hex_branch (φ k) u hu).choose_spec.2
            exact Set.image_mono (baireCyl_subset_of_prefix hwu) hmem_u
          have hw_eq : w = w₀ := by
            by_contra hne
            have hsep := hLm_sep m w hw w₀ hw₀ hne (pt (φ k) u) hpt_img y₀ hy₀_img
            have h1 : dist (pt (φ k) u) x < 2 * rm m := Metric.mem_ball.mp hpt_ball
            have h2 : dist y₀ x < 2 * rm m := Metric.mem_ball.mp hy₀_ball
            have htri : dist (pt (φ k) u) y₀ ≤ dist (pt (φ k) u) x + dist x y₀ :=
              dist_triangle _ _ _
            rw [dist_comm x y₀] at htri
            linarith
          exact hw_eq ▸ hwu
        calc ∑ u ∈ Lm (φ k), ENNReal.ofReal (pm (φ k) u) *
                (Metric.ball x (2 * rm m)).indicator 1 (pt (φ k) u)
            ≤ ∑ u ∈ (Lm (φ k)).filter (fun u ↦ w₀ <+: u), ENNReal.ofReal (pm (φ k) u) := by
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun u hu ↦ ?_
              by_cases hhit : pt (φ k) u ∈ Metric.ball x (2 * rm m)
              · rw [Set.indicator_of_mem hhit, Pi.one_apply, mul_one,
                  ite_eq_left_iff.mpr (fun h ↦ (h (hhit_anc u hu hhit)).elim)]
              · rw [Set.indicator_of_notMem hhit, mul_zero]; exact zero_le
          _ = ENNReal.ofReal (∑ u ∈ (Lm (φ k)).filter (fun u ↦ w₀ <+: u), pm (φ k) u) :=
              (ENNReal.ofReal_sum_of_nonneg fun u hu ↦
                (hpm_pos (φ k) u (Finset.mem_filter.mp hu).1).le).symm
          _ = ENNReal.ofReal (pm m w₀) := by rw [hpm_desc m (φ k) hmk w₀ hw₀]
          _ ≤ ENNReal.ofReal ((rm m) ^ t) :=
              ENNReal.ofReal_le_ofReal (hpm_le m hm_pos w₀ hw₀)
      · push Not at hex_hit
        have hzero : ∀ u ∈ Lm (φ k), pt (φ k) u ∉ Metric.ball x (2 * rm m) := by
          intro u hu
          obtain ⟨w, hw, hwu⟩ := hanc m (φ k) hmk u hu
          have hpt_img : pt (φ k) u ∈ f '' baireCyl w := by
            have hmem_u : pt (φ k) u ∈ f '' baireCyl u := by
              simpa [pt, hu] using Set.mem_image_of_mem f (hex_branch (φ k) u hu).choose_spec.2
            exact Set.image_mono (baireCyl_subset_of_prefix hwu) hmem_u
          exact hex_hit w hw (pt (φ k) u) hpt_img
        rw [Finset.sum_eq_zero fun u hu ↦ by rw [Set.indicator_of_notMem (hzero u hu), mul_zero]]
        exact zero_le
    calc μ (Metric.closedBall x (rm m))
        ≤ μ (Metric.ball x (2 * rm m)) := measure_mono hball_sub
      _ ≤ Filter.liminf (fun k ↦ μm (φ k) (Metric.ball x (2 * rm m))) atTop :=
          hμ_open _ Metric.isOpen_ball
      _ ≤ ENNReal.ofReal ((rm m) ^ t) :=
          Filter.liminf_le_of_le (by isBoundedDefault) fun _ hb ↦ by
            obtain ⟨_, hk1, hk2⟩ := (hb.and hev).exists; exact hk1.trans hk2
  have hle_uc : ENNReal.ofReal t ≤ upperCorrelationDimSet E := by
    rw [upperCorrelationDimSet_eq_iSup_exists_closedBall_le]
    exact le_iSup_of_le t <| le_iSup_of_le ht0.le <| le_iSup_of_le
      ⟨μ, hμ_E, fun i ↦ rm (i + 1), fun _ _ hab ↦ hrm_anti (Nat.add_lt_add_right hab 1),
        fun i ↦ hrm_pos (i + 1), hrm_tend.comp (tendsto_add_atTop_nat 1), hball_bound⟩ le_rfl
  have hlt_uc : upperCorrelationDimSet E < ENNReal.ofReal t := by simpa [t] using hlt1
  exact not_lt_of_ge hle_uc hlt_uc

/-- Analytic-set inequality between modified lower box dimension and upper correlation dimension:
for every analytic set $E \subseteq \mathbb{R}^d$, $\underline{\dim}_{\mathrm{MB}}\,E \le
\overline{\dim}_{\mathrm{C}}\,E$. -/
theorem modifiedLowerBoxDim_le_upperCorrelationDimSet_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) :
    modifiedLowerBoxDim E ≤ upperCorrelationDimSet E := by
  have hcov : E = ⋃ R : ℕ, (E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun hx ↦ ⟨⌈‖x‖⌉₊, hx, Nat.le_ceil ‖x‖⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  conv_lhs => rw [hcov]
  rw [modifiedLowerBoxDim_iUnion]
  refine iSup_le fun R ↦ ?_
  have hER_analytic :
      AnalyticSet (E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)) := by
    have heq : E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ) =
        ⋂ b : Bool, if b then E else Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ) := by
      ext x; simp [and_comm]
    rw [heq]
    exact AnalyticSet.iInter fun b ↦ by
      cases b
      · exact isClosed_closedBall.analyticSet
      · exact hE
  have hER_bdd : Bornology.IsBounded
      (E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)) :=
    Metric.isBounded_closedBall.subset Set.inter_subset_right
  have hmono : upperCorrelationDimSet
      (E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)) ≤
      upperCorrelationDimSet E := by
    rw [upperCorrelationDimSet_def, upperCorrelationDimSet_def]
    refine iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ
      ⟨hμ.1, measure_mono_null (Set.compl_subset_compl.mpr Set.inter_subset_left) hμ.2⟩ le_rfl
  exact (modifiedLowerBoxDim_le_upperCorrelationDimSet_of_bounded_analytic hER_analytic
    hER_bdd).trans hmono

/-- Borel-set inequality between modified lower box dimension and upper correlation dimension:
for every Borel measurable set $E \subseteq \mathbb{R}^d$, $\underline{\dim}_{\mathrm{MB}}\,E \le
\overline{\dim}_{\mathrm{C}}\,E$. -/
theorem modifiedLowerBoxDim_le_upperCorrelationDimSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    modifiedLowerBoxDim E ≤ upperCorrelationDimSet E :=
  modifiedLowerBoxDim_le_upperCorrelationDimSet_of_analyticSet hE.analyticSet

end AnalyticInequality

end Papers.arxiv_2505_21217
