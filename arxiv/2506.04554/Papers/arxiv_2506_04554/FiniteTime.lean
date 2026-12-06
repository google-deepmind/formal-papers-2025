module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Huang, Zelda B. Zabinsky, "Non-linear
   Multi-objective Optimization with Probabilistic Branch and Bound", arXiv:2506.04554 (v1),
   https://arxiv.org/abs/2506.04554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.TwoStageNormal
public import Papers.arxiv_2506_04554.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-Time Performance of Deterministic and Noisy MOPBnB

Finite-time high-quality solution discovery guarantees for Multi-Objective Probabilistic Branch and
Bound (`MOPBnB(wr)` and `MOPBnB(so)`) on mixed continuous-integer domains (`arXiv:2506.04554v1`,
Section 3), proved under standard Lean axioms:

- **Pareto-dominance closure**: `paretoDomClosure`, `IsDominanceClosedOn`, and dominance closure of
  `highQualitySet` for `m ≤ 1` or ideal-point problems.
- **Subregion pigeonhole & Step-1 hit bound**: `exists_subregion_highQualitySet_prob_ge` and
  `measureReal_exists_sample_mem_highQualitySet_ge` under `detSampleSize α δ B 1` uniform draws.
- **Deterministic finite-time bounds**: `K ≥ 1` retention on `paretoDomClosure` unconditionally and
  on `highQualitySet` under `IsDominanceClosedOn` for `MOPBnB(wr)` and `MOPBnB(so)`.
- **Noisy `MOPBnB(wr)` bounds**: Gaussian bridge `isCommonVarNormalNoise_of_stdGaussian`, two-stage
  estimator `wrTwoStageEstimatedObj` / `wrTwoStageStepNonDomSet`, schedule bound
  `sum_alphaSchedule_succ_le`, adaptive `(1 - α)(1 - m α)` bounds, and finite/integer gap existence.
- **Mixed-integer non-vacuity**: joint witness `exists_finiteTime_mopbnb_mixed_witness`.

## Main declarations

- `Papers.arxiv_2506_04554.paretoDomClosure`, `Papers.arxiv_2506_04554.IsDominanceClosedOn`,
  `Papers.arxiv_2506_04554.isDominanceClosedOn_highQualitySet_of_le_one`,
  `Papers.arxiv_2506_04554.isDominanceClosedOn_highQualitySet_of_ideal_point`,
  `Papers.arxiv_2506_04554.exists_subregion_highQualitySet_prob_ge`,
  `Papers.arxiv_2506_04554.measureReal_exists_sample_mem_highQualitySet_ge`.
- `Papers.arxiv_2506_04554.detStepNonDomSet`,
  `Papers.arxiv_2506_04554.theorem1_mopbnbWr_paretoDomClosure_ge`,
  `Papers.arxiv_2506_04554.theorem1_mopbnbWr_highQualitySet_ge`,
  `Papers.arxiv_2506_04554.theorem1_mopbnbSo_paretoDomClosure_ge`,
  `Papers.arxiv_2506_04554.theorem1_mopbnbSo_highQualitySet_ge`.
- `Papers.arxiv_2506_04554.isCommonVarNormalNoise_of_stdGaussian`,
  `Papers.arxiv_2506_04554.wrTwoStageEstimatedObj`,
  `Papers.arxiv_2506_04554.wrTwoStageStepNonDomSet`,
  `Papers.arxiv_2506_04554.sum_alphaSchedule_succ_le`,
  `Papers.arxiv_2506_04554.theorem2_mopbnbWr_indifferenceRelaxed_ge`,
  `Papers.arxiv_2506_04554.theorem2_mopbnbWr_highQualitySet_ge`,
  `Papers.arxiv_2506_04554.exists_pos_delta_highQualitySet_of_finite`,
  `Papers.arxiv_2506_04554.exists_finiteTime_mopbnb_mixed_witness`.

## Source correspondence

Anchored to `MCDA-articleMOPBnB_FINAL.tex` (`arXiv:2506.04554v1`):
Section 3 (deterministic sample-size rule, line 631), Theorem 1 (lines 645--651),
Theorem 2 (lines 700--706), and Appendix Assumption 1 (lines 1228--1229).

## Formalization Notes

1. In Theorem 1, for $m \ge 2$ without an ideal point, $D(x)$ need not be
   monotone under Pareto dominance; dominating samples lie in `paretoDomClosure` unconditionally and
   in `highQualitySet` under `IsDominanceClosedOn`. For `MOPBnB(so)` at $K \ge 2$, active union
   $\Sigma_{K+1}$ supersedes $S \setminus \bigcup_{k=1}^K \sigma_p^k$ (equal at $K = 1$).
2. In Theorem 2, two-stage normal ranking uses indifference margin
   $\Delta > 0$ (`r₀ ≥ 2`, `B ≥ 2`), giving $(K\Delta)$-relaxed dominance unconditionally and
   `highQualitySet` retention when $\Delta$ is below the boundary gap (positive on finite/compact
   integer domains).
-/

public section

namespace Papers.arxiv_2506_04554

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Pareto-dominance closure and concrete domain sufficient conditions -/

/-- Feasible Pareto-dominance downward closure $\{y \in S : \exists x \in A,\, f(y) \le f(x)\}$. -/
@[nolint defsWithUnderscore]
def paretoDomClosure {X : Type*} {m : ℕ} (S : Set X) (f : X → Fin m → ℝ) (A : Set X) : Set X :=
  {y ∈ S | ∃ x ∈ A, f y ≤ f x}

theorem paretoDomClosure_def {X : Type*} {m : ℕ} (S : Set X) (f : X → Fin m → ℝ) (A : Set X) :
    paretoDomClosure S f A = {y ∈ S | ∃ x ∈ A, f y ≤ f x} := by rfl

@[simp, grind =]
theorem mem_paretoDomClosure_iff {X : Type*} {m : ℕ} {S : Set X} {f : X → Fin m → ℝ} {A : Set X}
    {y : X} : y ∈ paretoDomClosure S f A ↔ y ∈ S ∧ ∃ x ∈ A, f y ≤ f x := by rfl

/-- Every subset `A ⊆ S` is contained in its feasible Pareto-dominance closure. -/
theorem subset_paretoDomClosure {X : Type*} {m : ℕ} {S A : Set X} (f : X → Fin m → ℝ)
    (hAS : A ⊆ S) : A ⊆ paretoDomClosure S f A := fun x hx ↦ ⟨hAS hx, x, hx, le_rfl⟩

/-- `A` is downward closed under Pareto dominance on `S` (`x ∈ A`, `y ∈ S`, `f y ≤ f x → y ∈ A`). -/
@[nolint defsWithUnderscore]
def IsDominanceClosedOn {X : Type*} {m : ℕ} (S : Set X) (f : X → Fin m → ℝ) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ S, f y ≤ f x → y ∈ A

theorem isDominanceClosedOn_def {X : Type*} {m : ℕ} (S : Set X) (f : X → Fin m → ℝ) (A : Set X) :
    IsDominanceClosedOn S f A = (∀ x ∈ A, ∀ y ∈ S, f y ≤ f x → y ∈ A) := by rfl

@[simp, grind =]
theorem isDominanceClosedOn_iff {X : Type*} {m : ℕ} {S : Set X} {f : X → Fin m → ℝ} {A : Set X} :
    IsDominanceClosedOn S f A ↔ ∀ x ∈ A, ∀ y ∈ S, f y ≤ f x → y ∈ A := by rfl

/-- When `A ⊆ S` is dominance-closed on `S`, its Pareto-dominance closure equals `A`. -/
theorem paretoDomClosure_eq_self_of_isDominanceClosedOn {X : Type*} {m : ℕ} {S A : Set X}
    {f : X → Fin m → ℝ} (hAS : A ⊆ S) (hcl : IsDominanceClosedOn S f A) :
    paretoDomClosure S f A = A :=
  Set.Subset.antisymm (fun y ⟨hyS, x, hxA, hle⟩ ↦ hcl x hxA y hyS hle)
    (subset_paretoDomClosure f hAS)

/-- For `m ≤ 1`, compact `S`, and continuous `f` on `S`, `highQualitySet n₁ n₂ S f δ` is downward
closed under Pareto dominance on `S`. -/
theorem isDominanceClosedOn_highQualitySet_of_le_one {n₁ n₂ m : ℕ} {S : Set (MixedSpace n₁ n₂)}
    {f : MixedSpace n₁ n₂ → Fin m → ℝ} (hm : m ≤ 1) (hS : IsCompact S)
    (hf : IsContinuousObjectiveOn S f) (δ : ℝ) :
    IsDominanceClosedOn S f (highQualitySet n₁ n₂ S f δ) := by
  intro x hx y hyS hle; rw [mem_highQualitySet_iff] at hx ⊢; refine ⟨hyS, ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · simpa [frontierDist_apply, show f y = f x from funext fun i ↦ i.elim0] using hx.2
  · have hP := paretoSet_nonempty_of_isCompact hS ⟨y, hyS⟩ (isContinuousObjectiveOn_iff.mp hf)
    refine (le_csInf (hP.image fun zStar ↦ √(∑ ℓ : Fin 1, (f x ℓ - f zStar ℓ) ^ 2)) ?_).trans
      (frontierDist_apply S f x ▸ hx.2)
    rintro _ ⟨zStar, hzStar, rfl⟩
    have hz_min : f zStar 0 ≤ f y 0 := by
      by_contra hlt; push Not at hlt; exact (Multiobjective.mem_paretoSet_iff.mp hzStar).not_lt hyS
        (Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i; exact hlt.le, 0, hlt⟩)
    exact (frontierDist_le_of_mem_paretoSet hzStar).trans (Real.sqrt_le_sqrt <| by
      simpa [Fin.sum_univ_one] using
        pow_le_pow_left₀ (sub_nonneg.mpr hz_min) (sub_le_sub_right (hle 0) _) 2)

/-- Whenever `S` contains an ideal (utopia) point `xStar ∈ S` minimizing all objectives on `S`,
`highQualitySet n₁ n₂ S f δ` is downward closed under Pareto dominance. -/
theorem isDominanceClosedOn_highQualitySet_of_ideal_point {n₁ n₂ m : ℕ}
    {S : Set (MixedSpace n₁ n₂)} {f : MixedSpace n₁ n₂ → Fin m → ℝ} {xStar : MixedSpace n₁ n₂}
    (hxStar : xStar ∈ S) (hideal : ∀ z ∈ S, f xStar ≤ f z) (δ : ℝ) :
    IsDominanceClosedOn S f (highQualitySet n₁ n₂ S f δ) := by
  have hxStar_eff : xStar ∈ Multiobjective.paretoSet S f := by
    rw [Multiobjective.mem_paretoSet_iff, Multiobjective.isEfficient_iff]
    exact ⟨hxStar, fun z hz hlt ↦ by
      rcases Pi.lt_def.mp hlt with ⟨_, ℓ, hℓ⟩; exact not_lt_of_ge (hideal z hz ℓ) hℓ⟩
  intro x hx y hyS hle; rw [mem_highQualitySet_iff] at hx ⊢
  have himg_ne : ((fun zStar ↦ √(∑ ℓ : Fin m, (f x ℓ - f zStar ℓ) ^ 2)) ''
      Multiobjective.paretoSet S f).Nonempty := ⟨_, ⟨xStar, hxStar_eff, rfl⟩⟩
  refine ⟨hyS, (le_csInf himg_ne ?_).trans (frontierDist_apply S f x ▸ hx.2)⟩
  rintro _ ⟨zStar, hzStar, rfl⟩; have hz_eff := Multiobjective.mem_paretoSet_iff.mp hzStar
  have hfx_eq : f zStar = f xStar := by
    by_contra hne
    exact hz_eff.not_lt hxStar (lt_of_le_of_ne (hideal zStar hz_eff.mem) (Ne.symm hne))
  exact (frontierDist_le_of_mem_paretoSet hzStar).trans (Real.sqrt_le_sqrt (Finset.sum_le_sum
    fun ℓ _ ↦ pow_le_pow_left₀ (sub_nonneg.mpr (hfx_eq ▸ hideal y hyS ℓ))
      (sub_le_sub_right (hle ℓ) _) 2))

/-! ### Initial partition pigeonhole and Step-1 hit-probability bound -/

private lemma measurableSet_highQualitySet {n₁ n₂ m : ℕ} {S : Set (MixedSpace n₁ n₂)}
    {f : MixedSpace n₁ n₂ → Fin m → ℝ} (hS : IsCompact S) (hf : IsContinuousOnMixedSlices S f)
    (δ : ℝ) : MeasurableSet (highQualitySet n₁ n₂ S f δ) :=
  highQualitySet_def n₁ n₂ S f δ ▸ measurableSet_sublevel_frontierDist_of_continuousOn
    hS.isClosed.measurableSet
    (isContinuousObjectiveOn_iff.mp (isContinuousOnMixedSlices_iff_isContinuousObjectiveOn.mp hf)) _

private lemma measurableSet_regionListUnion {X : Type*} [MeasurableSpace X] {L : List (Set X)}
    (hmeas : ∀ σ ∈ L, MeasurableSet σ) : MeasurableSet (regionListUnion L) := by
  induction L with | nil => simp [regionListUnion_def] | cons σ tl ih =>
    rw [regionListUnion_def, List.foldr_cons, ← regionListUnion_def]
    exact (hmeas σ List.mem_cons_self).union (ih fun τ hτ ↦ hmeas τ (List.mem_cons_of_mem σ hτ))

private lemma measureReal_regionListUnion_inter {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {L : List (Set X)} (hpw : L.Pairwise Disjoint) (hmeas : ∀ σ ∈ L, MeasurableSet σ)
    (hfin : ∀ σ ∈ L, ν σ ≠ ⊤) {A : Set X} (hA : MeasurableSet A) :
    ν.real (regionListUnion L ∩ A) = (L.map fun σ ↦ ν.real (σ ∩ A)).sum ∧
      ν (regionListUnion L ∩ A) ≠ ⊤ := by
  induction L with | nil => simp [regionListUnion_def] | cons σ tl ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hdisj_hd, hpw_tl⟩
    have htl_meas : ∀ τ ∈ tl, MeasurableSet τ := fun τ hτ ↦ hmeas τ (List.mem_cons_of_mem σ hτ)
    obtain ⟨hsum_tl, hfin_tl⟩ := ih hpw_tl htl_meas fun τ hτ ↦ hfin τ (List.mem_cons_of_mem σ hτ)
    have hσ_fin : ν (σ ∩ A) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt (hfin σ List.mem_cons_self).lt_top).ne
    have hdisj : Disjoint (σ ∩ A) (regionListUnion tl ∩ A) :=
      Set.disjoint_left.mpr fun x ⟨hxσ, _⟩ ⟨hxtl, _⟩ ↦ by
        rcases mem_regionListUnion_iff.mp hxtl with ⟨τ, hτ, hxτ⟩
        exact Set.disjoint_left.mp (hdisj_hd τ hτ) hxσ hxτ
    rw [regionListUnion_def, List.foldr_cons, ← regionListUnion_def, Set.union_inter_distrib_right,
      measureReal_union hdisj ((measurableSet_regionListUnion htl_meas).inter hA) hσ_fin hfin_tl,
      hsum_tl, List.map_cons, List.sum_cons]
    exact ⟨rfl, (measure_union_lt_top_iff.mpr ⟨hσ_fin.lt_top, hfin_tl.lt_top⟩).ne⟩

private lemma list_sum_map_le {α : Type*} {L : List α} {f g : α → ℝ} (hle : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with | nil => simp | cons b bs ihb =>
    exact add_le_add (hle b List.mem_cons_self) (ihb fun z hz ↦ hle z (List.mem_cons_of_mem b hz))

private lemma list_sum_map_lt_of_le_of_exists_lt {α : Type*} {L : List α} {f g : α → ℝ}
    (hle : ∀ x ∈ L, f x ≤ g x) (hlt : ∃ x ∈ L, f x < g x) : (L.map f).sum < (L.map g).sum := by
  induction L with | nil => rcases hlt with ⟨_, hmem, _⟩; cases hmem | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]; rcases hlt with ⟨x, hx, hfg⟩
    rcases List.mem_cons.mp hx with rfl | hxtl
    · linarith [list_sum_map_le fun z hz ↦ hle z (List.mem_cons_of_mem x hz)]
    · linarith [hle hd List.mem_cons_self,
        ih (fun z hz ↦ hle z (List.mem_cons_of_mem hd hz)) ⟨x, hxtl, hfg⟩]

/-- Pigeonhole subregion bound: some `σ₀ ∈ initActive` has positive `mixedRefMeasure` and
conditional probability at least `δ` of hitting `highQualitySet`. -/
theorem exists_subregion_highQualitySet_prob_ge {n₁ n₂ m : ℕ} {S : Set (MixedSpace n₁ n₂)}
    {f : MixedSpace n₁ n₂ → Fin m → ℝ} {initActive : List (Set (MixedSpace n₁ n₂))} {δ : ℝ}
    (hS : IsCompact S) (hνS : 0 < mixedRefMeasure n₁ n₂ S) (hδ : δ ∈ Set.Ioo 0 1)
    (hf : IsContinuousOnMixedSlices S f) (hpart : IsSubregionPartition S initActive)
    (hmeas : ∀ σ ∈ initActive, MeasurableSet σ) :
    ∃ σ₀ ∈ initActive, 0 < mixedRefMeasure n₁ n₂ σ₀ ∧
      δ ≤ (uniformOnSubregion n₁ n₂ σ₀).real (highQualitySet n₁ n₂ S f δ) := by
  let ν := mixedRefMeasure n₁ n₂; let L_set := highQualitySet n₁ n₂ S f δ
  have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hνS
  have hS_top : ν S ≠ ⊤ := mixedRefMeasure_ne_top_of_isCompact hS
  have hνS_pos : 0 < ν.real S := ENNReal.toReal_pos hνS.ne' hS_top
  let : IsProbabilityMeasure (uniformOnSubregion n₁ n₂ S) :=
    isProbabilityMeasure_uniformOnSubregion hνS.ne' hS_top
  have hglobal := le_uniformOnSubregion_highQualitySet_of_isCompact hS hS_ne hδ.2
    (isContinuousObjectiveOn_iff.mp (isContinuousOnMixedSlices_iff_isContinuousObjectiveOn.mp hf))
  have hLS : S ∩ L_set = L_set := Set.inter_eq_right.mpr fun _ hx ↦ (mem_highQualitySet_iff.mp hx).1
  have hglobal_mul : δ * ν.real S ≤ ν.real L_set := by
    rw [Measure.real, uniformOnSubregion_apply n₁ n₂ hS.isClosed.measurableSet L_set, hLS,
      ENNReal.toReal_mul, ENNReal.toReal_inv] at hglobal
    have hmul := (le_inv_mul_iff₀ hνS_pos).mp hglobal
    change ν.real S * δ ≤ ν.real L_set at hmul; linarith
  rcases isSubregionPartition_iff.mp hpart with ⟨hunion, hpw⟩
  have hfin : ∀ σ ∈ initActive, ν σ ≠ ⊤ := fun σ hσ ↦
    ((measure_mono fun x hx ↦ hunion ▸ mem_regionListUnion_iff.mpr ⟨σ, hσ, hx⟩).trans_lt
      hS_top.lt_top).ne
  have hsum_S : ν.real S = (initActive.map fun σ ↦ ν.real σ).sum := by
    simpa [hunion] using (measureReal_regionListUnion_inter ν hpw hmeas hfin MeasurableSet.univ).1
  have hsum_L : ν.real L_set = (initActive.map fun σ ↦ ν.real (σ ∩ L_set)).sum := by
    have h := (measureReal_regionListUnion_inter ν hpw hmeas hfin
      (measurableSet_highQualitySet hS hf δ)).1; rwa [hunion, hLS] at h
  by_contra hnone; push Not at hnone
  have hlt_of_pos : ∀ σ ∈ initActive, 0 < ν σ → ν.real (σ ∩ L_set) < δ * ν.real σ := by
    intro σ hσ hpos; have hlt := hnone σ hσ hpos
    rw [Measure.real, uniformOnSubregion_apply n₁ n₂ (hmeas σ hσ) L_set, ENNReal.toReal_mul,
      ENNReal.toReal_inv] at hlt
    have hσ_pos : 0 < ν.real σ := ENNReal.toReal_pos hpos.ne' (hfin σ hσ)
    change (ν.real σ)⁻¹ * ν.real (σ ∩ L_set) < δ at hlt; linarith [(inv_mul_lt_iff₀ hσ_pos).mp hlt]
  have hterm_le : ∀ σ ∈ initActive, ν.real (σ ∩ L_set) ≤ δ * ν.real σ := fun σ hσ ↦
    (eq_zero_or_pos (ν σ)).elim
      (fun h0 ↦ by simp [Measure.real, h0, measure_mono_null Set.inter_subset_left h0])
      fun hpos ↦ (hlt_of_pos σ hσ hpos).le
  have hex_pos : ∃ σ₁ ∈ initActive, 0 < ν σ₁ := by
    by_contra hall0; push Not at hall0
    have hzero : (initActive.map fun σ ↦ ν.real σ).sum = 0 := List.sum_eq_zero fun r hr ↦ by
      rcases List.mem_map.mp hr with ⟨σ, hσ, rfl⟩
      simp [Measure.real, nonpos_iff_eq_zero.mp (hall0 σ hσ)]
    linarith
  rcases hex_pos with ⟨σ₁, hσ₁, hpos₁⟩
  have hstrict := list_sum_map_lt_of_le_of_exists_lt hterm_le ⟨σ₁, hσ₁, hlt_of_pos σ₁ hσ₁ hpos₁⟩
  have hmul_sum : (initActive.map fun σ ↦ δ * ν.real σ).sum = δ * ν.real S := by
    rw [hsum_S]; clear * -
    induction initActive with
    | nil => simp
    | cons _ _ ih => simp [ih, mul_add]
  linarith

/-- Step-1 hit-probability lower bound: under `detSampleSize α δ B 1` independent uniform draws per
positive-measure subregion, `pts₀` hits `highQualitySet` with probability `≥ 1 - α`. -/
theorem measureReal_exists_sample_mem_highQualitySet_ge {n₁ n₂ m : ℕ} {Ω κ₀ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S : Set (MixedSpace n₁ n₂)}
    {f : MixedSpace n₁ n₂ → Fin m → ℝ} {initActive : List (Set (MixedSpace n₁ n₂))}
    {pts₀ : κ₀ → Ω → MixedSpace n₁ n₂} {α δ : ℝ} {B : ℕ}
    (hS : IsCompact S) (hνS : 0 < mixedRefMeasure n₁ n₂ S) (hα : 0 < α) (hδ : δ ∈ Set.Ioo 0 1)
    (hB : 1 ≤ B) (hf : IsContinuousOnMixedSlices S f) (hpart : IsSubregionPartition S initActive)
    (hmeas : ∀ σ ∈ initActive, MeasurableSet σ) (hindep : iIndepFun pts₀ P)
    (hlaw : ∀ σ ∈ initActive, 0 < mixedRefMeasure n₁ n₂ σ → ∃ I : Finset κ₀,
      detSampleSize α δ B 1 ≤ I.card ∧ ∀ i ∈ I, HasLaw (pts₀ i) (uniformOnSubregion n₁ n₂ σ) P) :
    1 - alphaSchedule α B 1 ≤ P.real {ω | ∃ i : κ₀, pts₀ i ω ∈ highQualitySet n₁ n₂ S f δ} ∧
    1 - α ≤ P.real {ω | ∃ i : κ₀, pts₀ i ω ∈ highQualitySet n₁ n₂ S f δ} := by
  let L_set := highQualitySet n₁ n₂ S f δ; have hL_meas := measurableSet_highQualitySet hS hf δ
  obtain ⟨σ₀, hσ₀_mem, hσ₀_pos, hσ₀_prob⟩ :=
    exists_subregion_highQualitySet_prob_ge hS hνS hδ hf hpart hmeas
  obtain ⟨I, hI_card, hI_law⟩ := hlaw σ₀ hσ₀_mem hσ₀_pos
  have hσ₀_top : mixedRefMeasure n₁ n₂ σ₀ ≠ ⊤ :=
    ((measure_mono fun x hx ↦ (isSubregionPartition_iff.mp hpart).1 ▸
      mem_regionListUnion_iff.mpr ⟨σ₀, hσ₀_mem, hx⟩).trans_lt
      (mixedRefMeasure_ne_top_of_isCompact hS).lt_top).ne
  let μ₀ := uniformOnSubregion n₁ n₂ σ₀; let ptsI : I → Ω → MixedSpace n₁ n₂ := fun i ↦ pts₀ i.1
  let : IsProbabilityMeasure μ₀ := isProbabilityMeasure_uniformOnSubregion hσ₀_pos.ne' hσ₀_top
  have hpi_law : HasLaw (fun ω (i : I) ↦ ptsI i ω) (Measure.pi fun _ : I ↦ μ₀) P :=
    (hindep.precomp Subtype.val_injective).hasLaw_pi fun i ↦ hI_law i.1 i.2
  let M_box : Set (I → MixedSpace n₁ n₂) := Set.univ.pi fun _ : I ↦ L_setᶜ
  have hmiss_meas : MeasurableSet M_box := MeasurableSet.univ_pi fun _ ↦ hL_meas.compl
  have hmiss_eq : P.real ((fun ω (i : I) ↦ ptsI i ω) ⁻¹' M_box) = (1 - μ₀.real L_set) ^ I.card := by
    have h1 := hpi_law.measureReal_eq (p := fun g : I → MixedSpace n₁ n₂ ↦ g ∈ M_box) hmiss_meas
    change P.real ((fun ω (i : I) ↦ ptsI i ω) ⁻¹' M_box) = (Measure.pi fun _ : I ↦ μ₀).real M_box
      at h1
    rw [h1, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [show (μ₀ L_setᶜ).toReal = μ₀.real L_setᶜ from rfl,
      measureReal_compl₀ hL_meas.nullMeasurableSet, probReal_univ]
  have hμ₀_le_one : μ₀.real L_set ≤ 1 :=
    probReal_univ (μ := μ₀) ▸ measureReal_mono (Set.subset_univ _)
  have hmiss_le : P.real ((fun ω (i : I) ↦ ptsI i ω) ⁻¹' M_box) ≤ alphaSchedule α B 1 :=
    hmiss_eq ▸ (pow_le_pow_left₀ (sub_nonneg.mpr hμ₀_le_one)
      (sub_le_sub_left hσ₀_prob 1) I.card).trans
      ((pow_le_pow_of_le_one (by linarith [hδ.2]) (by linarith [hδ.1]) hI_card).trans
        (one_sub_pow_detSampleSize_le hα hδ.1 hδ.2 (by omega) 1))
  have hhitI : 1 - alphaSchedule α B 1 ≤ P.real {ω | ∃ i : κ₀, pts₀ i ω ∈ L_set} := by
    have hsub : 1 - alphaSchedule α B 1 ≤ P.real (((fun ω (i : I) ↦ ptsI i ω) ⁻¹' M_box)ᶜ) := by
      rw [measureReal_compl₀ (hpi_law.aemeasurable.nullMeasurable hmiss_meas), probReal_univ]
      linarith
    refine hsub.trans (measureReal_mono fun ω hω ↦ ?_)
    simp only [M_box, Set.mem_compl_iff, Set.mem_preimage, Set.mem_univ_pi, not_forall, not_not,
      ptsI] at hω; exact ⟨hω.choose.1, hω.choose_spec⟩
  exact ⟨hhitI, (sub_le_sub_left
    (alphaSchedule_one α B ▸ div_le_self hα.le (by exact_mod_cast hB)) 1).trans hhitI⟩

/-! ### Deterministic finite-time performance (`MOPBnB(wr)` and `MOPBnB(so)`) -/

/-- Non-dominated sample subset $\mathcal{S}_k = \mathcal{A}(f(x_j))$ of `pts : κ → X`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def detStepNonDomSet {X κ : Type*} [Fintype κ] {m : ℕ}
    (f : X → Fin m → ℝ) (pts : κ → X) : Finset X := by
  classical exact nonDominatedSamples (Finset.univ.image pts) f

theorem detStepNonDomSet_def {X κ : Type*} [Fintype κ] {m : ℕ} (f : X → Fin m → ℝ) (pts : κ → X) :
    detStepNonDomSet f pts = (by classical exact nonDominatedSamples (Finset.univ.image pts) f) :=
  rfl

@[simp, grind =]
theorem mem_detStepNonDomSet_iff {X κ : Type*} [Fintype κ] {m : ℕ}
    {f : X → Fin m → ℝ} {pts : κ → X} {z : X} :
    z ∈ detStepNonDomSet f pts ↔ (∃ i : κ, pts i = z) ∧ ∀ j : κ, ¬ f (pts j) < f z := by
  classical rw [detStepNonDomSet_def, mem_nonDominatedSamples_iff]; simp

private lemma det_exists_dom_in_step {X : Type*} {m : ℕ} {κ : ℕ → Type*} [∀ t, Fintype (κ t)]
    (f : X → Fin m → ℝ) (pts : ∀ t : ℕ, κ t → X) {K : ℕ}
    (hretain : ∀ t, t + 1 < K → ∀ z ∈ detStepNonDomSet f (pts t), ∃ j, pts (t + 1) j = z)
    (i₀ : κ 0) : ∀ t < K, ∃ z ∈ detStepNonDomSet f (pts t), f z ≤ f (pts 0 i₀) := by
  intro t; induction t with
  | zero =>
    intro _; classical
    have hx₀ : pts 0 i₀ ∈ Finset.univ.image (pts 0) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    by_cases hmem : pts 0 i₀ ∈ nonDominatedSamples (Finset.univ.image (pts 0)) f
    · exact ⟨pts 0 i₀, by rw [detStepNonDomSet_def]; exact hmem, le_rfl⟩
    · obtain ⟨z, hz, hlt⟩ := exists_dom_in_nonDominatedSamples hx₀ hmem
      exact ⟨z, by rw [detStepNonDomSet_def]; exact hz, hlt.le⟩
  | succ t ih =>
    intro ht; classical
    obtain ⟨z_t, hz_t, hle⟩ := ih (Nat.lt_of_succ_lt ht); obtain ⟨j, hj⟩ := hretain t ht z_t hz_t
    have hz_mem : z_t ∈ Finset.univ.image (pts (t + 1)) :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    by_cases hmem : z_t ∈ nonDominatedSamples (Finset.univ.image (pts (t + 1))) f
    · exact ⟨z_t, by rw [detStepNonDomSet_def]; exact hmem, hle⟩
    · obtain ⟨z', hz', hlt⟩ := exists_dom_in_nonDominatedSamples hz_mem hmem
      exact ⟨z', by rw [detStepNonDomSet_def]; exact hz', hlt.le.trans hle⟩

private lemma mem_wr_unpruned_of_mem_stepNonDom {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} {S : Set X} {initActive : List (Set X)} {S_seq : ℕ → Finset X}
    {K : ℕ} (hinit : IsSubregionPartition S initActive)
    (hbranch : IsPartitionBranching branch isBranchable) (hK : 1 ≤ K) {z : X}
    (hz_nd : z ∈ S_seq (K - 1))
    (hz_act : z ∈ ⋃ σ ∈ (mopbnbWrRunRegions branch isBranchable initActive [] S_seq (K - 1)).1, σ) :
    z ∈ S \ ⋃ t < K, wrStepPrunedUnion branch isBranchable initActive S_seq t := by
  rcases Set.mem_iUnion₂.mp hz_act with ⟨σ, hσ, hzσ⟩
  rcases mem_regionListUnion_iff.mp
    ((isSubregionPartition_iff.mp (isSubregionPartition_branchOrKeep hbranch σ)).1.symm ▸ hzσ) with
      ⟨τ, hτ, hzτ⟩
  have hτ_next : τ ∈ (mopbnbWrRunRegions branch isBranchable initActive [] S_seq K).1 := by
    rw [show K = K - 1 + 1 by omega, mopbnbWrRunRegions_succ, mem_mopbnbWrStepRegions_fst_iff]
    exact ⟨σ, hσ, ⟨z, hz_nd, hzσ⟩, hτ⟩
  exact (mopbnbWrRunRegions_unpruned_eq_sdiff hinit hbranch S_seq K).2.2 ▸
    Set.mem_iUnion₂.mpr ⟨τ, hτ_next, hzτ⟩

private lemma mem_so_active_of_mem_stepNonDom {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} {S : Set X} {initActive : List (Set X)} {S_seq : ℕ → Finset X}
    {K : ℕ} (hinit : IsSubregionPartition S initActive)
    (hbranch : IsPartitionBranching branch isBranchable) (hK : 1 ≤ K) {z : X} (hzS : z ∈ S)
    (hz_nd : z ∈ S_seq (K - 1)) :
    z ∈ ⋃ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive [] S_seq K).1, σ := by
  have hpart := (mopbnbSoRunRegions_sdiff_subset_unpruned hinit hbranch S_seq (K - 1)).1
  rcases mem_regionListUnion_iff.mp ((isSubregionPartition_iff.mp hpart).1.symm ▸ hzS) with
    ⟨σ, hσ, hzσ⟩
  rcases mem_regionListUnion_iff.mp
    ((isSubregionPartition_iff.mp (isSubregionPartition_branchOrKeep hbranch σ)).1.symm ▸ hzσ) with
      ⟨τ, hτ, hzτ⟩
  have hτ_next : τ ∈ (mopbnbSoRunRegions branch isBranchable initActive [] S_seq K).1 := by
    rw [show K = K - 1 + 1 by omega, mopbnbSoRunRegions_succ, mem_mopbnbSoStepRegions_fst_iff]
    exact ⟨σ, hσ, ⟨z, hz_nd, hzσ⟩, hτ⟩
  exact Set.mem_iUnion₂.mpr ⟨τ, hτ_next, hzτ⟩

section DeterministicFiniteTime

variable {n₁ n₂ m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Set (MixedSpace n₁ n₂)} {f : MixedSpace n₁ n₂ → Fin m → ℝ}
  {branch : Set (MixedSpace n₁ n₂) → List (Set (MixedSpace n₁ n₂))}
  {isBranchable : Set (MixedSpace n₁ n₂) → Prop} {initActive : List (Set (MixedSpace n₁ n₂))}
  {κ : ℕ → Type*} [∀ t, Fintype (κ t)] {pts : ∀ t : ℕ, κ t → Ω → MixedSpace n₁ n₂} {α δ : ℝ}
  {B : ℕ} (hS : IsCompact S) (hνS : 0 < mixedRefMeasure n₁ n₂ S) (hα : 0 < α) (hδ : δ ∈ Set.Ioo 0 1)
  (hB : 1 ≤ B) (hf : IsContinuousOnMixedSlices S f) (hinit : IsSubregionPartition S initActive)
  (hinit_meas : ∀ σ ∈ initActive, MeasurableSet σ)
  (hbranch : IsPartitionBranching branch isBranchable) (hpts0_indep : iIndepFun (pts 0) P)
  (hpts0_law : ∀ σ ∈ initActive, 0 < mixedRefMeasure n₁ n₂ σ → ∃ I : Finset (κ 0),
    detSampleSize α δ B 1 ≤ I.card ∧ ∀ i ∈ I, HasLaw (pts 0 i) (uniformOnSubregion n₁ n₂ σ) P)

include hS hνS hα hδ hB hf hinit hinit_meas hbranch hpts0_indep hpts0_law

section DetWr

variable {K : ℕ} (hK : 1 ≤ K)
  (hpool : ∀ ω, ∀ t < K, ∀ i : κ t, pts t i ω ∈ ⋃ σ ∈ (mopbnbWrRunRegions branch isBranchable
    initActive [] (fun s ↦ detStepNonDomSet f (fun j ↦ pts s j ω)) t).1, σ)
  (hretain : ∀ ω, ∀ t, t + 1 < K →
    ∀ z ∈ detStepNonDomSet f (fun j ↦ pts t j ω), ∃ j : κ (t + 1), pts (t + 1) j ω = z)

include hK hpool hretain

/-- Deterministic finite-time guarantee for `MOPBnB(wr)` (unconditional on `m`) on
`paretoDomClosure S f (highQualitySet n₁ n₂ S f δ)` across `K ≥ 1` iterations. -/
theorem theorem1_mopbnbWr_paretoDomClosure_ge :
    1 - α ≤ P.real {ω | ((S \ ⋃ t < K, wrStepPrunedUnion branch isBranchable initActive
        (fun s ↦ detStepNonDomSet f (fun j ↦ pts s j ω)) t) ∩
      paretoDomClosure S f (highQualitySet n₁ n₂ S f δ)).Nonempty} := by
  refine (measureReal_exists_sample_mem_highQualitySet_ge hS hνS hα hδ hB hf hinit hinit_meas
    hpts0_indep hpts0_law).2.trans (measureReal_mono fun ω ⟨i₀, hi₀⟩ ↦ ?_)
  obtain ⟨z, hz_nd, hle⟩ :=
    det_exists_dom_in_step f (fun s j ↦ pts s j ω) (hretain ω) i₀ (K - 1) (by omega)
  rcases (mem_detStepNonDomSet_iff.mp hz_nd).1 with ⟨i_z, hi_z⟩
  have hz_unpruned := mem_wr_unpruned_of_mem_stepNonDom hinit hbranch hK hz_nd
    (hi_z ▸ hpool ω (K - 1) (by omega) i_z)
  exact ⟨z, hz_unpruned, hz_unpruned.1, pts 0 i₀ ω, hi₀, hle⟩

/-- Deterministic finite-time guarantee for `MOPBnB(wr)` on `highQualitySet` under
`IsDominanceClosedOn S f (highQualitySet n₁ n₂ S f δ)`. -/
theorem theorem1_mopbnbWr_highQualitySet_ge
    (hcl : IsDominanceClosedOn S f (highQualitySet n₁ n₂ S f δ)) :
    1 - α ≤ P.real {ω | ((S \ ⋃ t < K, wrStepPrunedUnion branch isBranchable initActive
        (fun s ↦ detStepNonDomSet f (fun j ↦ pts s j ω)) t) ∩
      highQualitySet n₁ n₂ S f δ).Nonempty} := by
  have heq := paretoDomClosure_eq_self_of_isDominanceClosedOn
    (fun _ hx ↦ (mem_highQualitySet_iff.mp hx).1) hcl
  simpa only [heq] using theorem1_mopbnbWr_paretoDomClosure_ge hS hνS hα hδ hB hf hinit
    hinit_meas hbranch hpts0_indep hpts0_law hK hpool hretain

/-- Scalar (`m ≤ 1`) specialization of `theorem1_mopbnbWr_highQualitySet_ge`. -/
theorem theorem1_mopbnbWr_highQualitySet_ge_of_le_one (hm : m ≤ 1) :
    1 - α ≤ P.real {ω | ((S \ ⋃ t < K, wrStepPrunedUnion branch isBranchable initActive
        (fun s ↦ detStepNonDomSet f (fun j ↦ pts s j ω)) t) ∩
      highQualitySet n₁ n₂ S f δ).Nonempty} :=
  theorem1_mopbnbWr_highQualitySet_ge hS hνS hα hδ hB hf hinit hinit_meas hbranch hpts0_indep
    hpts0_law hK hpool hretain (isDominanceClosedOn_highQualitySet_of_le_one hm hS
      (isContinuousOnMixedSlices_iff_isContinuousObjectiveOn.mp hf) δ)

/-- Ideal-point specialization of `theorem1_mopbnbWr_highQualitySet_ge`. -/
theorem theorem1_mopbnbWr_highQualitySet_ge_of_ideal_point {xStar : MixedSpace n₁ n₂}
    (hxStar : xStar ∈ S) (hideal : ∀ z ∈ S, f xStar ≤ f z) :
    1 - α ≤ P.real {ω | ((S \ ⋃ t < K, wrStepPrunedUnion branch isBranchable initActive
        (fun s ↦ detStepNonDomSet f (fun j ↦ pts s j ω)) t) ∩
      highQualitySet n₁ n₂ S f δ).Nonempty} :=
  theorem1_mopbnbWr_highQualitySet_ge hS hνS hα hδ hB hf hinit hinit_meas hbranch hpts0_indep
    hpts0_law hK hpool hretain (isDominanceClosedOn_highQualitySet_of_ideal_point hxStar hideal δ)

end DetWr

section DetSo

variable {K : ℕ} (hK : 1 ≤ K) (hpool : ∀ ω, ∀ t < K, ∀ i : κ t, pts t i ω ∈ S)
  (hretain : ∀ ω, ∀ t, t + 1 < K →
    ∀ z ∈ detStepNonDomSet f (fun j ↦ pts t j ω), ∃ j : κ (t + 1), pts (t + 1) j ω = z)

include hK hpool hretain

/-- Deterministic finite-time guarantee for `MOPBnB(so)` across `K ≥ 1` iterations on
`paretoDomClosure S f (highQualitySet n₁ n₂ S f δ)`. -/
theorem theorem1_mopbnbSo_paretoDomClosure_ge :
    1 - α ≤ P.real {ω | ((⋃ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
        (fun s ↦ detStepNonDomSet f (fun j ↦ pts s j ω)) K).1, σ) ∩
      paretoDomClosure S f (highQualitySet n₁ n₂ S f δ)).Nonempty} := by
  refine (measureReal_exists_sample_mem_highQualitySet_ge hS hνS hα hδ hB hf hinit hinit_meas
    hpts0_indep hpts0_law).2.trans (measureReal_mono fun ω ⟨i₀, hi₀⟩ ↦ ?_)
  obtain ⟨z, hz_nd, hle⟩ :=
    det_exists_dom_in_step f (fun s j ↦ pts s j ω) (hretain ω) i₀ (K - 1) (by omega)
  rcases (mem_detStepNonDomSet_iff.mp hz_nd).1 with ⟨i_z, hi_z⟩
  have hzS : z ∈ S := hi_z ▸ hpool ω (K - 1) (by omega) i_z
  exact ⟨z, mem_so_active_of_mem_stepNonDom hinit hbranch hK hzS hz_nd, hzS, pts 0 i₀ ω, hi₀, hle⟩

/-- Deterministic finite-time guarantee for `MOPBnB(so)` on `highQualitySet` under
`IsDominanceClosedOn S f (highQualitySet n₁ n₂ S f δ)`. -/
theorem theorem1_mopbnbSo_highQualitySet_ge
    (hcl : IsDominanceClosedOn S f (highQualitySet n₁ n₂ S f δ)) :
    1 - α ≤ P.real {ω | ((⋃ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
        (fun s ↦ detStepNonDomSet f (fun j ↦ pts s j ω)) K).1, σ) ∩
      highQualitySet n₁ n₂ S f δ).Nonempty} := by
  have heq := paretoDomClosure_eq_self_of_isDominanceClosedOn
    (fun _ hx ↦ (mem_highQualitySet_iff.mp hx).1) hcl
  simpa only [heq] using theorem1_mopbnbSo_paretoDomClosure_ge hS hνS hα hδ hB hf hinit
    hinit_meas hbranch hpts0_indep hpts0_law hK hpool hretain

end DetSo

/-- First-iteration (`K = 1`) permanent-form corollary for `MOPBnB(so)`
(`S \ soStepPrunedUnion`). -/
theorem theorem1_mopbnbSo_highQualitySet_step_one_ge
    (hcl : IsDominanceClosedOn S f (highQualitySet n₁ n₂ S f δ))
    (hpool : ∀ ω, ∀ i : κ 0, pts 0 i ω ∈ S) :
    1 - α ≤ P.real {ω | ((S \ soStepPrunedUnion branch isBranchable initActive
        (fun s ↦ detStepNonDomSet f (fun j ↦ pts s j ω)) 0) ∩
      highQualitySet n₁ n₂ S f δ).Nonempty} := by
  have hpool' : ∀ ω, ∀ t < 1, ∀ i : κ t, pts t i ω ∈ S := fun ω t ht ↦ by
    cases t with
    | zero => exact hpool ω
    | succ => omega
  refine (theorem1_mopbnbSo_highQualitySet_ge (K := 1) hS hνS hα hδ hB hf hinit hinit_meas hbranch
    hpts0_indep hpts0_law le_rfl hpool' (fun _ _ ht ↦ by omega) hcl).trans
      (measureReal_mono fun ω hne ↦ ?_)
  let S_seq : ℕ → Finset (MixedSpace n₁ n₂) := fun s ↦ detStepNonDomSet f (fun j ↦ pts s j ω)
  have heq := (mopbnbSoRunRegions_sdiff_subset_unpruned hinit hbranch S_seq 1).2.1
  have hpr : (⋃ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive [] S_seq 1).2, σ) =
      soStepPrunedUnion branch isBranchable initActive S_seq 0 := by
    ext x; simp only [mopbnbSoRunRegions_succ, mopbnbSoRunRegions_zero, Set.mem_iUnion,
      mem_mopbnbSoStepRegions_snd_iff, List.append_nil, mem_soStepPrunedUnion_iff, exists_prop]
    tauto
  change ((⋃ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive [] S_seq 1).1, σ) ∩
    highQualitySet n₁ n₂ S f δ).Nonempty at hne
  change ((S \ soStepPrunedUnion branch isBranchable initActive S_seq 0) ∩
    highQualitySet n₁ n₂ S f δ).Nonempty; rwa [heq, hpr] at hne

end DeterministicFiniteTime

/-! ### Noisy finite-time performance of `MOPBnB(wr)` under common-variance Gaussian noise -/

/-- Standard-Gaussian realization of heterogeneous common-variance normal noise (`a j > 0`,
`σ ≥ 0`, i.i.d. $\mathcal{N}(0, 1)$ innovations `Z ℓ`) satisfying `IsCommonVarNormalNoise`. -/
theorem isCommonVarNormalNoise_of_stdGaussian {X ι Ω : Type*} {m : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} {f : X → Fin m → ℝ} {x : ι → X} {a : ι → ℝ} {σ : ℝ}
    {Z : Fin m → ι × ℕ → Ω → ℝ} (ha : ∀ j : ι, 0 < a j) (hσ : 0 ≤ σ)
    (hZ_indep : ∀ ℓ : Fin m, iIndepFun (Z ℓ) P)
    (hZ_law : ∀ (ℓ : Fin m) (p : ι × ℕ), HasLaw (Z ℓ p) (gaussianReal 0 1) P) :
    IsCommonVarNormalNoise P f x a (fun ℓ j r ω ↦ f (x j) ℓ + √(a j) * σ * Z ℓ (j, r) ω) := by
  rw [isCommonVarNormalNoise_iff]; refine ⟨ha, σ, hσ, fun ℓ ↦ ⟨?_, fun j r ↦ ?_⟩⟩
  · exact (hZ_indep ℓ).comp (fun p z ↦ f (x p.1) ℓ + √(a p.1) * σ * z) (fun _ ↦ by fun_prop)
  · let μ₀ := f (x j) ℓ; let c := √(a j) * σ
    have hmul : HasLaw (c * ·) (gaussianReal 0 (.mk (c ^ 2) (sq_nonneg c))) (gaussianReal 0 1) :=
      ⟨(by fun_prop : Measurable (c * ·)).aemeasurable,
        by simpa using gaussianReal_map_const_mul (μ := 0) (v := 1) c⟩
    have hvar : NNReal.mk (c ^ 2) (sq_nonneg c) = Real.toNNReal (a j * σ ^ 2) := NNReal.eq <| by
      simp [c, mul_pow, Real.sq_sqrt (ha j).le, max_eq_left (mul_nonneg (ha j).le (sq_nonneg σ))]
    have hadd : HasLaw (μ₀ + ·) (gaussianReal μ₀ (Real.toNNReal (a j * σ ^ 2)))
        (gaussianReal 0 (.mk (c ^ 2) (sq_nonneg c))) :=
      ⟨(by fun_prop : Measurable (μ₀ + ·)).aemeasurable, by
        simpa [hvar] using
          gaussianReal_map_const_add (μ := 0) (v := .mk (c ^ 2) (sq_nonneg c)) μ₀⟩
    exact hadd.fun_comp (hmul.fun_comp (hZ_law ℓ (j, r)))

/-- Two-stage sample-mean objective estimator $\hat{f}_\ell(x_j)$ at iteration `t` (`k = t + 1`)
of `MOPBnB(wr)` built from `twoStageSampleMean` and `twoStageCriticalConst`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def wrTwoStageEstimatedObj {X κ : Type*} [Fintype κ] {m : ℕ}
    (r₀ B t : ℕ) (α Δ : ℝ) (a_fn : X → ℝ) (pts : κ → X) (obs : Fin m → κ → ℕ → ℝ)
    (j : κ) (ℓ : Fin m) : ℝ :=
  twoStageSampleMean r₀ (twoStageCriticalConst (Fintype.card κ) r₀ (alphaSchedule α B (t + 1)))
    Δ (fun i ↦ a_fn (pts i)) (obs ℓ) j

theorem wrTwoStageEstimatedObj_def {X κ : Type*} [Fintype κ] {m : ℕ}
    (r₀ B t : ℕ) (α Δ : ℝ) (a_fn : X → ℝ) (pts : κ → X) (obs : Fin m → κ → ℕ → ℝ) :
    wrTwoStageEstimatedObj r₀ B t α Δ a_fn pts obs = fun j ℓ ↦
      twoStageSampleMean r₀ (twoStageCriticalConst (Fintype.card κ) r₀ (alphaSchedule α B (t + 1)))
        Δ (fun i ↦ a_fn (pts i)) (obs ℓ) j := by rfl

@[simp, grind =] theorem wrTwoStageEstimatedObj_apply {X κ : Type*} [Fintype κ] {m : ℕ}
    (r₀ B t : ℕ) (α Δ : ℝ) (a_fn : X → ℝ) (pts : κ → X) (obs : Fin m → κ → ℕ → ℝ) (j : κ)
    (ℓ : Fin m) : wrTwoStageEstimatedObj r₀ B t α Δ a_fn pts obs j ℓ =
      twoStageSampleMean r₀ (twoStageCriticalConst (Fintype.card κ) r₀ (alphaSchedule α B (t + 1)))
        Δ (fun i ↦ a_fn (pts i)) (obs ℓ) j := by rfl

/-- Estimated non-dominated sample set $\mathcal{S}_{t+1} = \mathcal{A}(\hat{f}(x_j))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def wrTwoStageStepNonDomSet {X κ : Type*} [Fintype κ] {m : ℕ}
    (r₀ B t : ℕ) (α Δ : ℝ) (a_fn : X → ℝ) (pts : κ → X) (obs : Fin m → κ → ℕ → ℝ) : Finset X := by
  classical exact (nonDominatedSamples (Finset.univ : Finset κ)
    (wrTwoStageEstimatedObj r₀ B t α Δ a_fn pts obs)).image pts

theorem wrTwoStageStepNonDomSet_def {X κ : Type*} [Fintype κ] {m : ℕ}
    (r₀ B t : ℕ) (α Δ : ℝ) (a_fn : X → ℝ) (pts : κ → X) (obs : Fin m → κ → ℕ → ℝ) :
    wrTwoStageStepNonDomSet r₀ B t α Δ a_fn pts obs = (by
      classical exact (nonDominatedSamples (Finset.univ : Finset κ)
        (wrTwoStageEstimatedObj r₀ B t α Δ a_fn pts obs)).image pts) := by rfl

@[simp, grind =] theorem mem_wrTwoStageStepNonDomSet_iff {X κ : Type*} [Fintype κ] {m : ℕ}
    {r₀ B t : ℕ} {α Δ : ℝ} {a_fn : X → ℝ} {pts : κ → X} {obs : Fin m → κ → ℕ → ℝ} {z : X} :
    z ∈ wrTwoStageStepNonDomSet r₀ B t α Δ a_fn pts obs ↔
      ∃ j : κ, (∀ i : κ, ¬ wrTwoStageEstimatedObj r₀ B t α Δ a_fn pts obs i <
        wrTwoStageEstimatedObj r₀ B t α Δ a_fn pts obs j) ∧ pts j = z := by
  classical rw [wrTwoStageStepNonDomSet_def]
  simp only [Finset.mem_image, mem_nonDominatedSamples_iff, Finset.mem_univ, true_and, forall_const]

/-- Geometric significance budget bound $\sum_{t=0}^{K-1} \alpha_{t+1} \le \alpha$ (`2 ≤ B`). -/
theorem sum_alphaSchedule_succ_le {α : ℝ} {B : ℕ} (hα : 0 ≤ α) (hB : 2 ≤ B) (K : ℕ) :
    ∑ t ∈ Finset.range K, alphaSchedule α B (t + 1) ≤ α := by
  have hB_ge : (2 : ℝ) ≤ B := Nat.ofNat_le_cast.mpr hB; have hB_ne : (B : ℝ) ≠ 0 := by linarith
  have htel : ∀ n : ℕ,
      ((B : ℝ) - 1) * ∑ t ∈ Finset.range n, ((B : ℝ)⁻¹) ^ (t + 1) = 1 - ((B : ℝ)⁻¹) ^ n := by
    intro n; induction n with | zero => simp | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ ((B : ℝ)⁻¹) n]
      calc 1 - ((B : ℝ)⁻¹) ^ n + ((B : ℝ) - 1) * (((B : ℝ)⁻¹) ^ n * (B : ℝ)⁻¹)
          = 1 - ((B : ℝ)⁻¹) ^ n + ((B : ℝ) * (B : ℝ)⁻¹ - (B : ℝ)⁻¹) * ((B : ℝ)⁻¹) ^ n := by ring
        _ = 1 - ((B : ℝ)⁻¹) ^ n * (B : ℝ)⁻¹ := by rw [mul_inv_cancel₀ hB_ne]; ring
  have hsum_le_one : ∑ t ∈ Finset.range K, ((B : ℝ)⁻¹) ^ (t + 1) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (B : ℝ) - 1 by linarith)
      (Finset.sum_nonneg fun t (_ : t ∈ Finset.range K) ↦
        show 0 ≤ ((B : ℝ)⁻¹) ^ (t + 1) by positivity)
    linarith [htel K, show 0 ≤ ((B : ℝ)⁻¹) ^ K by positivity]
  have hrew : (∑ t ∈ Finset.range K, alphaSchedule α B (t + 1)) =
      α * ∑ t ∈ Finset.range K, ((B : ℝ)⁻¹) ^ (t + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [alphaSchedule_apply, div_eq_mul_inv, inv_pow]
  exact hrew ▸ mul_le_of_le_one_right hα hsum_le_one

private lemma measurable_nat_ceil_real : Measurable (Nat.ceil : ℝ → ℕ) :=
  measurable_to_countable' fun n ↦ by
    have heq : (Nat.ceil : ℝ → ℕ) ⁻¹' {n} =
        Set.Iic (n : ℝ) \ ⋃ m ∈ Finset.range n, Set.Iic (m : ℝ) := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Iic,
        ← Nat.ceil_le, Set.mem_iUnion, Finset.mem_range, not_exists]
      exact ⟨fun h ↦ ⟨h.le, fun _ _ _ ↦ by omega⟩,
        fun ⟨hle, hall⟩ ↦ le_antisymm hle <| by by_contra hlt; exact hall ⌈x⌉₊ (by omega) le_rfl⟩
    exact heq ▸ measurableSet_Iic.diff
      (Finset.measurableSet_biUnion (Finset.range n) fun _ _ ↦ measurableSet_Iic)

private lemma measurable_sum_range_nat {M : Type*} [MeasurableSpace M] {R : M → ℕ} {g : M → ℕ → ℝ}
    (hR : Measurable R) (hg : ∀ r, Measurable (fun w ↦ g w r)) :
    Measurable (fun w ↦ ∑ r ∈ Finset.range (R w), g w r) := fun U hU ↦ by
  rw [show (fun w ↦ ∑ r ∈ Finset.range (R w), g w r) ⁻¹' U =
    ⋃ N : ℕ, R ⁻¹' {N} ∩ (fun w ↦ ∑ r ∈ Finset.range N, g w r) ⁻¹' U by ext w; simp]
  exact MeasurableSet.iUnion fun N ↦ (hR (measurableSet_singleton N)).inter
    ((Finset.measurable_sum (Finset.range N) fun r _ ↦ hg r) hU)

private lemma measurable_twoStageSampleMean_joint {M ι : Type*} [MeasurableSpace M] [Fintype ι]
    (r₀ : ℕ) (h Δ : ℝ) {a_m : M → ι → ℝ} {y_m : M → ι → ℕ → ℝ}
    (ha : ∀ i, Measurable (fun w ↦ a_m w i)) (hy : ∀ i r, Measurable (fun w ↦ y_m w i r)) (j : ι) :
    Measurable (fun w ↦ twoStageSampleMean r₀ h Δ (a_m w) (y_m w) j) := by
  have hm1 : ∀ i, Measurable (fun w ↦ stageOneSampleMean r₀ (y_m w) i) := fun i ↦ by
    simp only [stageOneSampleMean_apply]
    exact (Finset.measurable_sum (Finset.range r₀) fun r _ ↦ hy i r).const_mul _
  have hvar : Measurable (fun w ↦ pooledWeightedSampleVar r₀ (a_m w) (y_m w)) := by
    simp only [PaperLib.ProbabilityTheory.pooledWeightedSampleVar_apply]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ (ha i).inv.mul
      (Finset.measurable_sum (Finset.range r₀) fun r _ ↦
        ((hy i r).sub (hm1 i)).pow_const 2)).const_mul _
  have hrep : Measurable (fun w ↦
      twoStageRepCount r₀ h Δ (a_m w) (pooledWeightedSampleVar r₀ (a_m w) (y_m w)) j) := by
    simp only [twoStageRepCount_apply]; exact measurable_const.max (measurable_nat_ceil_real.comp
      (((ha j).mul ((hvar.max measurable_const).const_mul (h ^ 2))).div_const (Δ ^ 2)))
  simp only [twoStageSampleMean_apply]
  exact ((measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ)⁻¹)).comp hrep).mul
    (measurable_sum_range_nat hrep (hy j))

private lemma noisy_step_dom_or_eq {X κ : Type*} [Fintype κ] {m r₀ B t : ℕ} {α Δ : ℝ}
    {a_fn : X → ℝ} {f : X → Fin m → ℝ} {pts : κ → X} {obs : Fin m → κ → ℕ → ℝ}
    (hgood : ∀ (ℓ : Fin m) (j : κ),
      |wrTwoStageEstimatedObj r₀ B t α Δ a_fn pts obs j ℓ - f (pts j) ℓ| < Δ / 2) (i₀ : κ) :
    ∃ jStar : κ, pts jStar ∈ wrTwoStageStepNonDomSet r₀ B t α Δ a_fn pts obs ∧
      (pts jStar = pts i₀ ∨ ∀ ℓ : Fin m, f (pts jStar) ℓ < f (pts i₀) ℓ + Δ) := by
  classical
  by_cases hmem : i₀ ∈ nonDominatedSamples (Finset.univ : Finset κ)
      (wrTwoStageEstimatedObj r₀ B t α Δ a_fn pts obs)
  · exact ⟨i₀, wrTwoStageStepNonDomSet_def r₀ B t α Δ a_fn pts obs ▸
      Finset.mem_image.mpr ⟨i₀, hmem, rfl⟩, Or.inl rfl⟩
  · obtain ⟨jStar, hjStar, hlt⟩ := exists_dom_in_nonDominatedSamples (Finset.mem_univ i₀) hmem
    exact ⟨jStar, wrTwoStageStepNonDomSet_def r₀ B t α Δ a_fn pts obs ▸
      Finset.mem_image.mpr ⟨jStar, hjStar, rfl⟩, Or.inr fun ℓ ↦ by
        linarith [(Pi.lt_def.mp hlt).1 ℓ, abs_lt.mp (hgood ℓ jStar), abs_lt.mp (hgood ℓ i₀)]⟩

private lemma noisy_exists_in_step {X : Type*} {m r₀ B K : ℕ} {κ : ℕ → Type*} [∀ t, Fintype (κ t)]
    {α Δ : ℝ} {a_fn : X → ℝ} {f : X → Fin m → ℝ} {pts : ∀ t : ℕ, κ t → X}
    {obs : ∀ t : ℕ, Fin m → κ t → ℕ → ℝ} {P_inv : ℕ → X → Prop}
    (hgood : ∀ t < K, ∀ (ℓ : Fin m) (j : κ t),
      |wrTwoStageEstimatedObj r₀ B t α Δ a_fn (pts t) (obs t) j ℓ - f (pts t j) ℓ| < Δ / 2)
    (hretain : ∀ t, t + 1 < K →
      ∀ z ∈ wrTwoStageStepNonDomSet r₀ B t α Δ a_fn (pts t) (obs t), ∃ j, pts (t + 1) j = z)
    {i₀ : κ 0} (hbase : ∀ jStar : κ 0, 0 < K →
      (pts 0 jStar = pts 0 i₀ ∨ ∀ ℓ, f (pts 0 jStar) ℓ < f (pts 0 i₀) ℓ + Δ) →
        P_inv 0 (pts 0 jStar))
    (hstep : ∀ t, t + 1 < K → ∀ z_t, P_inv t z_t → ∀ jStar : κ (t + 1),
      (pts (t + 1) jStar = z_t ∨ ∀ ℓ, f (pts (t + 1) jStar) ℓ < f z_t ℓ + Δ) →
        P_inv (t + 1) (pts (t + 1) jStar)) :
    ∀ t < K, ∃ z ∈ wrTwoStageStepNonDomSet r₀ B t α Δ a_fn (pts t) (obs t), P_inv t z := by
  intro t; induction t with
  | zero => intro ht; obtain ⟨jStar, hjStar, hcase⟩ := noisy_step_dom_or_eq (hgood 0 ht) i₀
            exact ⟨pts 0 jStar, hjStar, hbase jStar ht hcase⟩
  | succ t ih =>
    intro ht; obtain ⟨z_t, hz_t, hp_t⟩ := ih (Nat.lt_of_succ_lt ht)
    obtain ⟨j_prev, hj_prev⟩ := hretain t ht z_t hz_t
    obtain ⟨jStar, hjStar, hcase⟩ := noisy_step_dom_or_eq (hgood (t + 1) ht) j_prev
    exact ⟨pts (t + 1) jStar, hjStar, hstep t ht z_t hp_t jStar (hj_prev ▸ hcase)⟩

private lemma measureReal_hit_inter_badTwoStage_le {n₁ n₂ m B r₀ t : ℕ} {Ω κ₀ κ_t : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Countable κ₀] [Fintype κ_t]
    {S L_set : Set (MixedSpace n₁ n₂)} {f : MixedSpace n₁ n₂ → Fin m → ℝ} {ℓ : Fin m}
    {pts₀ : κ₀ → Ω → MixedSpace n₁ n₂} {pts_t : κ_t → Ω → MixedSpace n₁ n₂}
    {Z_t : κ_t × ℕ → Ω → ℝ} {a_fn : MixedSpace n₁ n₂ → ℝ} {α Δ σ : ℝ}
    (hS_meas : MeasurableSet S) (hL_meas : MeasurableSet L_set)
    (hf_cont : ContinuousOn (fun x ↦ f x ℓ) S) (ha_pos : ∀ x ∈ S, 0 < a_fn x)
    (ha_meas : Measurable a_fn) (hα : α ∈ Set.Ioo 0 1) (hΔ : 0 < Δ) (hσ : 0 ≤ σ)
    (hB : 2 ≤ B) (hr₀ : 2 ≤ r₀) (hpts₀_meas : ∀ i : κ₀, Measurable (pts₀ i))
    (hpts_t_meas : ∀ j : κ_t, Measurable (pts_t j)) (hpts_t_S : ∀ ω (j : κ_t), pts_t j ω ∈ S)
    (hZ_indep : iIndepFun Z_t P) (hZ_law : ∀ p : κ_t × ℕ, HasLaw (Z_t p) (gaussianReal 0 1) P)
    (hZ_fresh : IndepFun (fun ω (p : κ_t × ℕ) ↦ Z_t p ω)
      (fun ω ↦ (fun i ↦ pts₀ i ω, fun j ↦ pts_t j ω)) P) :
    P.real ({ω | ∃ i : κ₀, pts₀ i ω ∈ L_set} ∩ {ω | ¬ ∀ j : κ_t,
      |twoStageSampleMean r₀
          (twoStageCriticalConst (Fintype.card κ_t) r₀ (alphaSchedule α B (t + 1))) Δ
          (fun i ↦ a_fn (pts_t i ω))
          (fun i r ↦ f (pts_t i ω) ℓ + √(a_fn (pts_t i ω)) * σ * Z_t (i, r) ω) j -
        f (pts_t j ω) ℓ| < Δ / 2}) ≤
      alphaSchedule α B (t + 1) * P.real {ω | ∃ i : κ₀, pts₀ i ω ∈ L_set} := by
  classical
  let X := MixedSpace n₁ n₂; let α_t := alphaSchedule α B (t + 1)
  have hB_gt1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hα_t : α_t ∈ Set.Ioo 0 1 := ⟨alphaSchedule_pos hα.1 (by omega) (t + 1), by
    change alphaSchedule α B (t + 1) < 1; rw [alphaSchedule_apply]
    exact (div_le_self hα.1.le (one_le_pow₀ hB_gt1.le)).trans_lt hα.2⟩
  let h_c := twoStageCriticalConst (Fintype.card κ_t) r₀ α_t
  let μ_fn : X → ℝ := S.piecewise (fun x ↦ f x ℓ) 0; let ζ : Ω → κ_t × ℕ → ℝ := fun ω p ↦ Z_t p ω
  have hμ_meas : Measurable μ_fn := hf_cont.measurable_piecewise continuousOn_const hS_meas
  let W : Ω → (κ₀ → X) × (κ_t → X) := fun ω ↦ (fun i ↦ pts₀ i ω, fun j ↦ pts_t j ω)
  have hW_meas : Measurable W :=
    (Measurable.of_eval hpts₀_meas).prodMk (Measurable.of_eval hpts_t_meas)
  have hζ_ae : AEMeasurable ζ P := aemeasurable_pi_iff.mpr fun p ↦ (hZ_law p).aemeasurable
  have hprod_map : P.map (fun ω ↦ (W ω, ζ ω)) = (P.map W).prod (P.map ζ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hW_meas.aemeasurable hζ_ae).mp hZ_fresh.symm
  let : IsProbabilityMeasure (P.map ζ) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hζ_ae MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let HitBox : Set (κ₀ → X) := (Set.univ.pi fun _ : κ₀ ↦ L_setᶜ)ᶜ
  have hHit_meas : MeasurableSet HitBox := (MeasurableSet.univ_pi fun _ ↦ hL_meas.compl).compl
  let SBox : Set (κ_t → X) := Set.univ.pi fun _ : κ_t ↦ S
  let err_fn : ((κ₀ → X) × (κ_t → X)) × (κ_t × ℕ → ℝ) → κ_t → ℝ := fun wz j ↦
    twoStageSampleMean r₀ h_c Δ (fun i ↦ a_fn (wz.1.2 i))
      (fun i r ↦ μ_fn (wz.1.2 i) + √(a_fn (wz.1.2 i)) * σ * wz.2 (i, r)) j - μ_fn (wz.1.2 j)
  have herr_meas : ∀ j : κ_t, Measurable (fun wz ↦ err_fn wz j) := fun j ↦ by
    have hcoord : ∀ i : κ_t,
        Measurable (fun wz : ((κ₀ → X) × (κ_t → X)) × (κ_t × ℕ → ℝ) ↦ wz.1.2 i) :=
      fun i ↦ (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    have ha_m := fun i ↦ ha_meas.comp (hcoord i); have hμ_w := fun i ↦ hμ_meas.comp (hcoord i)
    have hy_m := fun (i : κ_t) (r : ℕ) ↦
      (hμ_w i).add (((Real.continuous_sqrt.measurable.comp (ha_m i)).mul_const σ).mul
        ((measurable_pi_apply (i, r)).comp measurable_snd))
    exact (measurable_twoStageSampleMean_joint r₀ h_c Δ ha_m hy_m j).sub (hμ_w j)
  let GoodProd : Set (((κ₀ → X) × (κ_t → X)) × (κ_t × ℕ → ℝ)) :=
    ⋂ j : κ_t, {wz | |err_fn wz j| < Δ / 2}
  have hGood_meas : MeasurableSet GoodProd := MeasurableSet.iInter fun j ↦
    measurableSet_lt (continuous_abs.measurable.comp (herr_meas j)) measurable_const
  let BadProd : Set (((κ₀ → X) × (κ_t → X)) × (κ_t × ℕ → ℝ)) :=
    ((HitBox ×ˢ SBox) ×ˢ Set.univ) ∩ GoodProdᶜ
  have hBad_meas : MeasurableSet BadProd :=
    ((hHit_meas.prod (MeasurableSet.univ_pi fun _ ↦ hS_meas)).prod MeasurableSet.univ).inter
      hGood_meas.compl
  let obs_ω (ω : Ω) (i : κ_t) (r : ℕ) := f (pts_t i ω) ℓ + √(a_fn (pts_t i ω)) * σ * Z_t (i, r) ω
  have hBad_pre : (fun ω ↦ (W ω, ζ ω)) ⁻¹' BadProd = {ω | ∃ i : κ₀, pts₀ i ω ∈ L_set} ∩
      {ω | ¬ ∀ j : κ_t, |twoStageSampleMean r₀ h_c Δ (fun i ↦ a_fn (pts_t i ω)) (obs_ω ω) j -
        f (pts_t j ω) ℓ| < Δ / 2} := by
    ext ω; have hwS := hpts_t_S ω
    have hμ_eq : ∀ j : κ_t, μ_fn (pts_t j ω) = f (pts_t j ω) ℓ :=
      fun j ↦ Set.piecewise_eq_of_mem _ _ _ (hwS j)
    have hhit_iff : W ω ∈ HitBox ×ˢ SBox ↔ ∃ i : κ₀, pts₀ i ω ∈ L_set := by
      simp [W, HitBox, SBox, hwS]
    have herr_ω : ∀ j : κ_t, err_fn (W ω, ζ ω) j =
        twoStageSampleMean r₀ h_c Δ (fun i ↦ a_fn (pts_t i ω)) (obs_ω ω) j - f (pts_t j ω) ℓ :=
      fun j ↦ by simp [err_fn, W, ζ, obs_ω, hμ_eq]
    change ((W ω ∈ HitBox ×ˢ SBox ∧ True) ∧ (W ω, ζ ω) ∉ GoodProd) ↔
      (∃ i : κ₀, pts₀ i ω ∈ L_set) ∧ ¬ ∀ j : κ_t,
        |twoStageSampleMean r₀ h_c Δ (fun i ↦ a_fn (pts_t i ω)) (obs_ω ω) j -
          f (pts_t j ω) ℓ| < Δ / 2
    simp only [and_true, hhit_iff, GoodProd, Set.mem_iInter, Set.mem_ofPred_eq, herr_ω]
  have hslice_le : ∀ w : (κ₀ → X) × (κ_t → X), (P.map ζ) (Prod.mk w ⁻¹' BadProd) ≤
      (HitBox ×ˢ Set.univ).indicator (fun _ ↦ ENNReal.ofReal α_t) w := fun w ↦ by
    by_cases hw : w.1 ∈ HitBox ∧ w.2 ∈ SBox
    · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hw.1, trivial⟩)]
      have hμ_w : ∀ j : κ_t, μ_fn (w.2 j) = f (w.2 j) ℓ :=
        fun j ↦ Set.piecewise_eq_of_mem _ _ _ (hw.2 j trivial)
      rw [Measure.map_apply_of_aemeasurable hζ_ae (hBad_meas.preimage measurable_prodMk_left),
        show ζ ⁻¹' (Prod.mk w ⁻¹' BadProd) = (ζ ⁻¹' (Prod.mk w ⁻¹' GoodProd))ᶜ by
          ext ω; simp [BadProd, hw.1, hw.2]]
      have hgood_prob : 1 - α_t ≤ P.real (ζ ⁻¹' (Prod.mk w ⁻¹' GoodProd)) :=
        (measureReal_forall_abs_twoStageSampleMean_sub_lt_ge hr₀ hΔ hα_t hσ
          (fun j ↦ f (w.2 j) ℓ) (fun j ↦ a_fn (w.2 j)) (fun j ↦ ha_pos _ (hw.2 j trivial))
          hZ_indep hZ_law).trans_eq
            (congrArg P.real <| by ext ω; simp [GoodProd, err_fn, ζ, hμ_w, h_c])
      have hbad_real : P.real ((ζ ⁻¹' (Prod.mk w ⁻¹' GoodProd))ᶜ) ≤ α_t := by
        rw [measureReal_compl₀ (hζ_ae.nullMeasurable (hGood_meas.preimage measurable_prodMk_left)),
          probReal_univ]; linarith
      exact ENNReal.ofReal_toReal (measure_ne_top P _) ▸ ENNReal.ofReal_le_ofReal hbad_real
    · have hempty : Prod.mk w ⁻¹' BadProd = ∅ := by
        ext z; simp only [BadProd, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
          and_true, Set.mem_empty_iff_false, iff_false]; exact fun h ↦ hw h.1
      simp [hempty]
  have hP_le : P ((fun ω ↦ (W ω, ζ ω)) ⁻¹' BadProd) ≤
      ENNReal.ofReal α_t * P {ω | ∃ i : κ₀, pts₀ i ω ∈ L_set} := by
    rw [← Measure.map_apply_of_aemeasurable (hW_meas.aemeasurable.prodMk hζ_ae) hBad_meas,
      hprod_map, Measure.prod_apply hBad_meas]
    refine (lintegral_mono hslice_le).trans_eq ?_
    rw [lintegral_indicator_const (hHit_meas.prod MeasurableSet.univ),
      Measure.map_apply hW_meas (hHit_meas.prod MeasurableSet.univ)]
    exact congrArg (ENNReal.ofReal α_t * P ·) <| by ext ω; simp [W, HitBox]
  rw [← hBad_pre]; have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)) hP_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα_t.1.le] at hreal

section NoisyFiniteTime

variable {n₁ n₂ m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Set (MixedSpace n₁ n₂)} {f : MixedSpace n₁ n₂ → Fin m → ℝ}
  {branch : Set (MixedSpace n₁ n₂) → List (Set (MixedSpace n₁ n₂))}
  {isBranchable : Set (MixedSpace n₁ n₂) → Prop} {initActive : List (Set (MixedSpace n₁ n₂))}
  {κ : ℕ → Type*} [∀ t, Fintype (κ t)] {pts : ∀ t : ℕ, κ t → Ω → MixedSpace n₁ n₂}
  {Z : ∀ t : ℕ, Fin m → κ t × ℕ → Ω → ℝ} {a_fn : MixedSpace n₁ n₂ → ℝ} {α δ Δ σ : ℝ} {B r₀ K : ℕ}
  (hS : IsCompact S) (hνS : 0 < mixedRefMeasure n₁ n₂ S) (hf : IsContinuousOnMixedSlices S f)
  (hinit : IsSubregionPartition S initActive) (hinit_meas : ∀ τ ∈ initActive, MeasurableSet τ)
  (ha_pos : ∀ x ∈ S, 0 < a_fn x) (ha_meas : Measurable a_fn) (hα : α ∈ Set.Ioo 0 1)
  (hδ : δ ∈ Set.Ioo 0 1) (hΔ : 0 < Δ) (hσ : 0 ≤ σ) (hB : 2 ≤ B) (hr₀ : 2 ≤ r₀) (hK : 1 ≤ K)
  (hpts0_indep : iIndepFun (pts 0) P)
  (hpts0_law : ∀ τ ∈ initActive, 0 < mixedRefMeasure n₁ n₂ τ → ∃ I : Finset (κ 0),
    detSampleSize α δ B 1 ≤ I.card ∧ ∀ i ∈ I, HasLaw (pts 0 i) (uniformOnSubregion n₁ n₂ τ) P)
  (hpts_meas : ∀ t < K, ∀ j : κ t, Measurable (pts t j))
  (hZ_indep : ∀ t < K, ∀ ℓ : Fin m, iIndepFun (Z t ℓ) P)
  (hZ_law : ∀ t < K, ∀ (ℓ : Fin m) (p : κ t × ℕ), HasLaw (Z t ℓ p) (gaussianReal 0 1) P)
  (hZ_fresh : ∀ t < K, ∀ ℓ : Fin m, IndepFun (fun ω (p : κ t × ℕ) ↦ Z t ℓ p ω)
    (fun ω ↦ (fun i ↦ pts 0 i ω, fun j ↦ pts t j ω)) P)

include hS hνS hf hinit hinit_meas ha_pos ha_meas hα hδ hΔ hσ hB hr₀ hK hpts0_indep hpts0_law
  hpts_meas hZ_indep hZ_law hZ_fresh

private lemma measureReal_hit_and_all_twoStageGood_ge
    (hpts_S : ∀ ω, ∀ t < K, ∀ j : κ t, pts t j ω ∈ S) :
    (1 - α) * (1 - (m : ℝ) * α) ≤ P.real
      ({ω | ∃ i : κ 0, pts 0 i ω ∈ highQualitySet n₁ n₂ S f δ} ∩
        {ω | ∀ t < K, ∀ (ℓ : Fin m) (j : κ t),
          |wrTwoStageEstimatedObj r₀ B t α Δ a_fn (fun i ↦ pts t i ω)
            (fun ℓ' i r ↦ f (pts t i ω) ℓ' + √(a_fn (pts t i ω)) * σ * Z t ℓ' (i, r) ω) j ℓ -
            f (pts t j ω) ℓ| < Δ / 2}) := by
  by_cases hmα : 1 - (m : ℝ) * α ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith [hα.2]) hmα).trans measureReal_nonneg
  push Not at hmα; have hL_meas := measurableSet_highQualitySet hS hf δ
  let L_set := highQualitySet n₁ n₂ S f δ; let H₀ : Set Ω := {ω | ∃ i : κ 0, pts 0 i ω ∈ L_set}
  let G (t : ℕ) (ℓ : Fin m) : Set Ω := {ω | ∀ j : κ t,
    |wrTwoStageEstimatedObj r₀ B t α Δ a_fn (fun i ↦ pts t i ω)
      (fun ℓ' i r ↦ f (pts t i ω) ℓ' + √(a_fn (pts t i ω)) * σ * Z t ℓ' (i, r) ω) j ℓ -
      f (pts t j ω) ℓ| < Δ / 2}
  let G_all : Set Ω := {ω | ∀ t < K, ∀ ℓ : Fin m, ω ∈ G t ℓ}
  have hf_cont : ∀ ℓ : Fin m, ContinuousOn (fun x ↦ f x ℓ) S :=
    isContinuousObjectiveOn_iff.mp (isContinuousOnMixedSlices_iff_isContinuousObjectiveOn.mp hf)
  have hH₀_ge : 1 - α ≤ P.real H₀ :=
    (measureReal_exists_sample_mem_highQualitySet_ge hS hνS hα.1 hδ (by omega) hf hinit hinit_meas
      hpts0_indep hpts0_law).2
  have hsub : H₀ ⊆ (H₀ ∩ G_all) ∪ ⋃ t ∈ Finset.range K, ⋃ ℓ ∈ (Finset.univ : Finset (Fin m)),
      H₀ ∩ (G t ℓ)ᶜ := fun ω hω ↦ by
    by_cases hg : ω ∈ G_all; · exact Or.inl ⟨hω, hg⟩
    change ¬ ∀ t < K, ∀ ℓ : Fin m, ω ∈ G t ℓ at hg; push Not at hg; rcases hg with ⟨t, ht, ℓ, hnot⟩
    exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr ht)
      (Set.mem_biUnion (Finset.mem_univ ℓ) ⟨hω, hnot⟩))
  have hunion_le : P.real H₀ ≤ P.real (H₀ ∩ G_all) +
      ∑ t ∈ Finset.range K, ∑ ℓ : Fin m, P.real (H₀ ∩ (G t ℓ)ᶜ) := by
    have hsum_bi := (measureReal_biUnion_finset_le (Finset.range K)
      (fun t ↦ ⋃ ℓ ∈ (Finset.univ : Finset (Fin m)), H₀ ∩ (G t ℓ)ᶜ) (μ := P)).trans
        (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le Finset.univ _)
    linarith [measureReal_mono hsub (μ := P), measureReal_union_le (μ := P) (H₀ ∩ G_all)
      (⋃ t ∈ Finset.range K, ⋃ ℓ ∈ (Finset.univ : Finset (Fin m)), H₀ ∩ (G t ℓ)ᶜ)]
  have hbad_sum : (∑ t ∈ Finset.range K, ∑ ℓ : Fin m, P.real (H₀ ∩ (G t ℓ)ᶜ)) ≤
      (m : ℝ) * α * P.real H₀ := by
    have hstep : ∀ t ∈ Finset.range K, ∀ ℓ : Fin m,
        P.real (H₀ ∩ (G t ℓ)ᶜ) ≤ alphaSchedule α B (t + 1) * P.real H₀ := fun t ht ℓ ↦ by
      have htK := Finset.mem_range.mp ht
      exact measureReal_hit_inter_badTwoStage_le (ℓ := ℓ) hS.isClosed.measurableSet hL_meas
        (hf_cont ℓ) ha_pos ha_meas hα hΔ hσ hB hr₀ (hpts_meas 0 (by omega)) (hpts_meas t htK)
        (hpts_S · t htK) (hZ_indep t htK ℓ) (hZ_law t htK ℓ) (hZ_fresh t htK ℓ)
    calc (∑ t ∈ Finset.range K, ∑ ℓ : Fin m, P.real (H₀ ∩ (G t ℓ)ᶜ))
        ≤ ∑ t ∈ Finset.range K, ∑ _ : Fin m, alphaSchedule α B (t + 1) * P.real H₀ :=
          Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun ℓ _ ↦ hstep t ht ℓ
      _ = (m : ℝ) * (∑ t ∈ Finset.range K, alphaSchedule α B (t + 1)) * P.real H₀ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (m : ℝ) * α * P.real H₀ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_alphaSchedule_succ_le hα.1.le hB K) (by positivity))
          measureReal_nonneg
  change (1 - α) * (1 - (m : ℝ) * α) ≤ P.real (H₀ ∩ G_all)
  linarith [(mul_le_mul_of_nonneg_right hH₀_ge hmα.le).trans_eq
    (by ring : (P.real H₀) * (1 - (m : ℝ) * α) = P.real H₀ - (m : ℝ) * α * P.real H₀)]

section NoisyWr

variable (hbranch : IsPartitionBranching branch isBranchable)
  (hpool : ∀ ω, ∀ t < K, ∀ j : κ t, pts t j ω ∈ ⋃ τ ∈ (mopbnbWrRunRegions branch isBranchable
    initActive [] (fun s ↦ wrTwoStageStepNonDomSet r₀ B s α Δ a_fn (fun i ↦ pts s i ω)
      (fun ℓ' i r ↦ f (pts s i ω) ℓ' + √(a_fn (pts s i ω)) * σ * Z s ℓ' (i, r) ω)) t).1, τ)
  (hretain : ∀ ω, ∀ t, t + 1 < K → ∀ z ∈ wrTwoStageStepNonDomSet r₀ B t α Δ a_fn
    (fun i ↦ pts t i ω)
    (fun ℓ' i r ↦ f (pts t i ω) ℓ' + √(a_fn (pts t i ω)) * σ * Z t ℓ' (i, r) ω),
      ∃ j : κ (t + 1), pts (t + 1) j ω = z)
include hbranch hpool hretain

/-- Noisy finite-time indifference-relaxed guarantee for `MOPBnB(wr)`: with `Δ > 0`, `r₀ ≥ 2`,
`B ≥ 2`, and arbitrary `σ ≥ 0`, after `K ≥ 1` iterations the unpruned set contains `z` within
`K * Δ` of some `x₀ ∈ highQualitySet n₁ n₂ S f δ` with probability `≥ (1 - α)(1 - m α)`. -/
theorem theorem2_mopbnbWr_indifferenceRelaxed_ge :
    (1 - α) * (1 - (m : ℝ) * α) ≤ P.real {ω |
      ∃ z ∈ S \ ⋃ t < K, wrStepPrunedUnion branch isBranchable initActive
        (fun s ↦ wrTwoStageStepNonDomSet r₀ B s α Δ a_fn (fun i ↦ pts s i ω)
          (fun ℓ' i r ↦ f (pts s i ω) ℓ' + √(a_fn (pts s i ω)) * σ * Z s ℓ' (i, r) ω)) t,
      ∃ x₀ ∈ highQualitySet n₁ n₂ S f δ, ∀ ℓ : Fin m, f z ℓ ≤ f x₀ ℓ + (K : ℝ) * Δ} := by
  let S_seq (ω : Ω) (s : ℕ) := wrTwoStageStepNonDomSet r₀ B s α Δ a_fn (fun i ↦ pts s i ω)
    (fun ℓ' i r ↦ f (pts s i ω) ℓ' + √(a_fn (pts s i ω)) * σ * Z s ℓ' (i, r) ω)
  have hpts_S : ∀ ω, ∀ t < K, ∀ j : κ t, pts t j ω ∈ S := fun ω t ht j ↦ by
    have hmem := hpool ω t ht j
    rw [(mopbnbWrRunRegions_unpruned_eq_sdiff hinit hbranch (S_seq ω) t).2.2] at hmem; exact hmem.1
  refine (measureReal_hit_and_all_twoStageGood_ge hS hνS hf hinit hinit_meas ha_pos ha_meas
    hα hδ hΔ hσ hB hr₀ hK hpts0_indep hpts0_law hpts_meas hZ_indep hZ_law hZ_fresh hpts_S).trans
      (measureReal_mono fun ω ⟨⟨i₀, hi₀⟩, hgood⟩ ↦ ?_)
  obtain ⟨z, hz_nd, hle⟩ := noisy_exists_in_step
    (P_inv := fun t z ↦ ∀ ℓ, f z ℓ ≤ f (pts 0 i₀ ω) ℓ + ((t + 1 : ℕ) : ℝ) * Δ)
    hgood (hretain ω) (i₀ := i₀)
    (fun jStar _ hcase ℓ ↦ by
      simp only [Nat.zero_add, Nat.cast_one, one_mul]
      exact hcase.elim (fun heq ↦ by rw [heq]; linarith) fun hlt ↦ (hlt ℓ).le)
    (fun t _ z_t hp_t jStar hcase ℓ ↦ by
      have hp := hp_t ℓ; push_cast at hp ⊢
      exact hcase.elim (fun heq ↦ by rw [heq]; linarith) fun hlt ↦ by linarith [hlt ℓ])
    (K - 1) (by omega)
  rcases mem_wrTwoStageStepNonDomSet_iff.mp hz_nd with ⟨j_z, _, hj_z⟩
  have hK_eq : ((K - 1 + 1 : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast (show K - 1 + 1 = K by omega)
  exact ⟨z, mem_wr_unpruned_of_mem_stepNonDom hinit hbranch hK hz_nd
    (hj_z ▸ hpool ω (K - 1) (by omega) j_z), pts 0 i₀ ω, hi₀, fun ℓ ↦ hK_eq ▸ hle ℓ⟩

/-- Noisy finite-time guarantee for `MOPBnB(wr)` on `highQualitySet` when `Δ > 0` lies below the
`highQualitySet` dominance-boundary gap, uniform across all unknown `σ ≥ 0`. -/
theorem theorem2_mopbnbWr_highQualitySet_ge
    (hgap : ∀ x ∈ highQualitySet n₁ n₂ S f δ, ∀ y ∈ S,
      (∀ ℓ : Fin m, f y ℓ < f x ℓ + Δ) → y ∈ highQualitySet n₁ n₂ S f δ) :
    (1 - α) * (1 - (m : ℝ) * α) ≤ P.real {ω |
      ((S \ ⋃ t < K, wrStepPrunedUnion branch isBranchable initActive
        (fun s ↦ wrTwoStageStepNonDomSet r₀ B s α Δ a_fn (fun i ↦ pts s i ω)
          (fun ℓ' i r ↦ f (pts s i ω) ℓ' + √(a_fn (pts s i ω)) * σ * Z s ℓ' (i, r) ω)) t) ∩
        highQualitySet n₁ n₂ S f δ).Nonempty} := by
  let S_seq (ω : Ω) (s : ℕ) := wrTwoStageStepNonDomSet r₀ B s α Δ a_fn (fun i ↦ pts s i ω)
    (fun ℓ' i r ↦ f (pts s i ω) ℓ' + √(a_fn (pts s i ω)) * σ * Z s ℓ' (i, r) ω)
  have hpts_S : ∀ ω, ∀ t < K, ∀ j : κ t, pts t j ω ∈ S := fun ω t ht j ↦ by
    have hmem := hpool ω t ht j
    rw [(mopbnbWrRunRegions_unpruned_eq_sdiff hinit hbranch (S_seq ω) t).2.2] at hmem; exact hmem.1
  refine (measureReal_hit_and_all_twoStageGood_ge hS hνS hf hinit hinit_meas ha_pos ha_meas
    hα hδ hΔ hσ hB hr₀ hK hpts0_indep hpts0_law hpts_meas hZ_indep hZ_law hZ_fresh hpts_S).trans
      (measureReal_mono fun ω ⟨⟨i₀, hi₀⟩, hgood⟩ ↦ ?_)
  obtain ⟨z, hz_nd, hzL⟩ := noisy_exists_in_step
    (P_inv := fun _ z ↦ z ∈ highQualitySet n₁ n₂ S f δ) hgood (hretain ω) (i₀ := i₀)
    (fun jStar ht hcase ↦ hcase.elim (fun heq ↦ heq ▸ hi₀) (hgap _ hi₀ _ (hpts_S ω 0 ht jStar)))
    (fun t ht _ hzA jStar hcase ↦
      hcase.elim (fun heq ↦ heq ▸ hzA) (hgap _ hzA _ (hpts_S ω (t + 1) ht jStar)))
    (K - 1) (by omega)
  rcases mem_wrTwoStageStepNonDomSet_iff.mp hz_nd with ⟨j_z, _, hj_z⟩
  exact ⟨z, mem_wr_unpruned_of_mem_stepNonDom hinit hbranch hK hz_nd
    (hj_z ▸ hpool ω (K - 1) (by omega) j_z), hzL⟩

end NoisyWr
end NoisyFiniteTime

/-- Uniform positive indifference-zone margin on finite feasible sets: for any finite `S` with
`IsDominanceClosedOn S f (highQualitySet n₁ n₂ S f δ)`, some `Δ > 0` ensures every `y ∈ S` within
`< Δ` above `x ∈ highQualitySet n₁ n₂ S f δ` belongs to `highQualitySet`. -/
theorem exists_pos_delta_highQualitySet_of_finite {n₁ n₂ m : ℕ} {S : Set (MixedSpace n₁ n₂)}
    {f : MixedSpace n₁ n₂ → Fin m → ℝ} {δ : ℝ} (hS : S.Finite)
    (hcl : IsDominanceClosedOn S f (highQualitySet n₁ n₂ S f δ)) :
    ∃ Δ > 0, ∀ x ∈ highQualitySet n₁ n₂ S f δ, ∀ y ∈ S,
      (∀ ℓ : Fin m, f y ℓ < f x ℓ + Δ) → y ∈ highQualitySet n₁ n₂ S f δ := by
  classical
  let L_set := highQualitySet n₁ n₂ S f δ
  have hL_fin : L_set.Finite := hS.subset fun _ hx ↦ (mem_highQualitySet_iff.mp hx).1
  have hB_fin : (S \ L_set).Finite := hS.sdiff
  let P_fin : Finset (MixedSpace n₁ n₂ × MixedSpace n₁ n₂) := hL_fin.toFinset ×ˢ hB_fin.toFinset
  have hex_gap : ∀ p ∈ P_fin, ∃ ℓ : Fin m, 0 < f p.2 ℓ - f p.1 ℓ := fun p hp ↦ by
    rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp
    have hnot_le : ¬ f p.2 ≤ f p.1 := fun hle ↦ hp.2.2 (hcl p.1 hp.1 p.2 hp.2.1 hle)
    rw [Pi.le_def, not_forall] at hnot_le
    exact ⟨hnot_le.choose, sub_pos.mpr (lt_of_not_ge hnot_le.choose_spec)⟩
  rcases P_fin.eq_empty_or_nonempty with hE | hNE
  · refine ⟨1, one_pos, fun x hx y hy _ ↦ ?_⟩; by_contra hy_not
    have hmem : (x, y) ∈ P_fin := Finset.mem_product.mpr
      ⟨hL_fin.mem_toFinset.mpr hx, hB_fin.mem_toFinset.mpr ⟨hy, hy_not⟩⟩
    exact Finset.notMem_empty _ (hE ▸ hmem)
  · let gap : MixedSpace n₁ n₂ × MixedSpace n₁ n₂ → ℝ := fun p ↦
      if hp : p ∈ P_fin then f p.2 (hex_gap p hp).choose - f p.1 (hex_gap p hp).choose else 1
    let Δ := (P_fin.image gap).min' (hNE.image gap)
    have hΔ_pos : 0 < Δ := by
      rw [Finset.lt_min'_iff]; intro v hv; rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
      dsimp only [gap]; rw [dite_eq_left_of_eq_true (eq_true hp)]; exact (hex_gap p hp).choose_spec
    refine ⟨Δ, hΔ_pos, fun x hx y hy hlt ↦ ?_⟩; by_contra hy_not
    have hp : (x, y) ∈ P_fin := Finset.mem_product.mpr
      ⟨hL_fin.mem_toFinset.mpr hx, hB_fin.mem_toFinset.mpr ⟨hy, hy_not⟩⟩
    have hΔ_le : Δ ≤ gap (x, y) := Finset.min'_le _ _ (Finset.mem_image_of_mem gap hp)
    have hgap_eq : gap (x, y) = f y (hex_gap (x, y) hp).choose - f x (hex_gap (x, y) hp).choose :=
      by dsimp only [gap]; rw [dite_eq_left_of_eq_true (eq_true hp)]
    linarith [hlt (hex_gap (x, y) hp).choose]

private instance instDiscreteTopologyMixedSpaceZero (n₂ : ℕ) :
    DiscreteTopology (MixedSpace 0 n₂) := by
  let : DiscreteTopology (PiLp 2 (fun _ : Fin n₂ ↦ ℤ)) :=
    (PiLp.homeomorph 2 (fun _ : Fin n₂ ↦ ℤ)).symm.discreteTopology
  refine discreteTopology_iff_isOpen_singleton.mpr fun p ↦ ?_
  rw [show ({p} : Set (MixedSpace 0 n₂)) = {q | q.snd = p.snd} from Set.ext fun q ↦
    ⟨fun h ↦ (Set.mem_singleton_iff.mp h) ▸ rfl, fun h ↦ Set.mem_singleton_iff.mpr <|
      WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim q.fst p.fst) h)⟩]
  exact (isOpen_discrete ({p.snd} : Set _)).preimage
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _))

/-- Compact purely-integer specialization (`MixedSpace 0 n₂`): every compact feasible domain
`S : Set (MixedSpace 0 n₂)` with dominance-closed `highQualitySet 0 n₂ S f δ` admits `Δ₀ > 0`
valid for every `Δ ≤ Δ₀`. -/
theorem exists_pos_delta_highQualitySet_of_isCompact_intDomain {n₂ m : ℕ}
    {S : Set (MixedSpace 0 n₂)} {f : MixedSpace 0 n₂ → Fin m → ℝ} {δ : ℝ} (hS : IsCompact S)
    (hcl : IsDominanceClosedOn S f (highQualitySet 0 n₂ S f δ)) :
    ∃ Δ₀ > 0, ∀ {Δ : ℝ}, Δ ≤ Δ₀ → ∀ x ∈ highQualitySet 0 n₂ S f δ, ∀ y ∈ S,
      (∀ ℓ : Fin m, f y ℓ < f x ℓ + Δ) → y ∈ highQualitySet 0 n₂ S f δ := by
  obtain ⟨Δ₀, hΔ₀, hgap⟩ :=
    exists_pos_delta_highQualitySet_of_finite (hS.finite DiscreteTopology.isDiscrete) hcl
  exact ⟨Δ₀, hΔ₀, fun hle x hx y hy hlt ↦ hgap x hx y hy fun ℓ ↦ by linarith [hlt ℓ]⟩

/-! ### Concrete joint non-vacuity witness on mixed continuous-integer `MixedSpace 1 1` -/

/-- Joint mixed-integer witness (`n₁ = 1, n₂ = 1, m = 2, B = 2, δ = 1 / 2, α = 1 / 10, r₀ = 2`)
on `S = {p : MixedSpace 1 1 | p.fst 0 ∈ Set.Icc 0 1 ∧ (p.snd 0 = 0 ∨ p.snd 0 = 1)}` over
`uniformOnSubregion 1 1` draws and `Measure.infinitePi` standard Gaussians. -/
theorem exists_finiteTime_mopbnb_mixed_witness :
    let S : Set (MixedSpace 1 1) := {p | p.fst 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (p.snd 0 = 0 ∨ p.snd 0 = 1)}
    let σ₀ : Set (MixedSpace 1 1) := {p | p.fst 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p.snd 0 = 0}
    let σ₁ : Set (MixedSpace 1 1) := {p | p.fst 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p.snd 0 = 1}
    let initActive : List (Set (MixedSpace 1 1)) := [σ₀, σ₁]
    let branch : Set (MixedSpace 1 1) → List (Set (MixedSpace 1 1)) :=
      fun τ ↦ [{p ∈ τ | p.fst 0 ≤ 1 / 2}, {p ∈ τ | 1 / 2 < p.fst 0}]
    let f : MixedSpace 1 1 → Fin 2 → ℝ :=
      fun p ↦ ![(p.fst 0) ^ 2 + (p.snd 0 : ℝ) ^ 2, (p.fst 0 + (p.snd 0 : ℝ)) ^ 2]
    let a_fn : MixedSpace 1 1 → ℝ := fun p ↦ 1 + (p.snd 0 : ℝ) ^ 2
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (κ₀ : Type) (_ : Fintype κ₀) (pts : ℕ → κ₀ → Ω → MixedSpace 1 1)
      (Z : ℕ → Fin 2 → κ₀ × ℕ → Ω → ℝ),
      IsCompact S ∧ 0 < mixedRefMeasure 1 1 S ∧ IsContinuousOnMixedSlices S f ∧
      IsDominanceClosedOn S f (highQualitySet 1 1 S f (1 / 2)) ∧
      IsSubregionPartition S initActive ∧ IsPartitionBranching branch (fun _ ↦ True) ∧
      (∀ {K : ℕ}, 1 ≤ K →
        9 / 10 ≤ P.real {ω | ((S \ ⋃ t < K, wrStepPrunedUnion branch (fun _ ↦ True) initActive
            (fun s ↦ detStepNonDomSet f (fun j ↦ pts s j ω)) t) ∩
          highQualitySet 1 1 S f (1 / 2)).Nonempty} ∧
        9 / 10 ≤ P.real {ω | ((⋃ τ ∈ (mopbnbSoRunRegions branch (fun _ ↦ True) initActive []
            (fun s ↦ detStepNonDomSet f (fun j ↦ pts s j ω)) K).1, τ) ∩
          highQualitySet 1 1 S f (1 / 2)).Nonempty}) ∧
      (∀ (x : κ₀ → MixedSpace 1 1) {σ : ℝ}, 0 ≤ σ →
        IsCommonVarNormalNoise P f x (fun j ↦ a_fn (x j))
          (fun ℓ j r ω ↦ f (x j) ℓ + √(a_fn (x j)) * σ * Z 0 ℓ (j, r) ω)) ∧
      (∀ {Δ σ : ℝ}, 0 < Δ → 0 ≤ σ →
        18 / 25 ≤ P.real {ω | ∃ z ∈ S \ ⋃ t < 1, wrStepPrunedUnion branch (fun _ ↦ True) initActive
          (fun s ↦ wrTwoStageStepNonDomSet 2 2 s (1 / 10) Δ a_fn (fun i ↦ pts s i ω)
            (fun ℓ' i r ↦ f (pts s i ω) ℓ' + √(a_fn (pts s i ω)) * σ * Z s ℓ' (i, r) ω)) t,
          ∃ x₀ ∈ highQualitySet 1 1 S f (1 / 2), ∀ ℓ : Fin 2, f z ℓ ≤ f x₀ ℓ + (1 : ℝ) * Δ}) := by
  intro S σ₀ σ₁ initActive branch f a_fn; classical
  have hofLp := WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin 1)) (PiLp 2 fun _ : Fin 1 ↦ ℤ)
  have hcontX : Continuous (fun p : MixedSpace 1 1 ↦ p.fst 0) :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_fst.comp hofLp))
  have hcontZ : Continuous (fun p : MixedSpace 1 1 ↦ p.snd 0) :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp hofLp))
  have hcontZR : Continuous (fun p : MixedSpace 1 1 ↦ (p.snd 0 : ℝ)) :=
    continuous_of_discreteTopology.comp hcontZ
  let σ_k (k : ℤ) : Set (MixedSpace 1 1) := {p | p.fst 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p.snd 0 = k}
  have hσ_meas : ∀ k : ℤ, MeasurableSet (σ_k k) := fun k ↦
    ((isClosed_Icc.preimage hcontX).inter (isClosed_eq hcontZ continuous_const)).measurableSet
  have hinit_meas : ∀ τ ∈ initActive, MeasurableSet τ := fun τ hτ ↦ by
    rcases List.mem_cons.mp hτ with rfl | hτ; · exact hσ_meas 0
    · exact List.mem_singleton.mp hτ ▸ hσ_meas 1
  let emb : ℝ × ℤ → MixedSpace 1 1 :=
    fun xz ↦ WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ xz.1, WithLp.toLp 2 fun _ ↦ xz.2)
  have hemb_cont : Continuous emb := (WithLp.prod_continuous_toLp 2 _ _).comp
    (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_fst)).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_snd)))
  have hS : IsCompact S := by
    have himg : emb '' (Set.Icc (0 : ℝ) 1 ×ˢ ({0, 1} : Set ℤ)) = S := Set.ext fun p ↦
      ⟨fun ⟨⟨_, _⟩, h, hp⟩ ↦ hp ▸ h, fun h ↦ ⟨(p.fst 0, p.snd 0), h,
        WithLp.ofLp_injective 2 <| by ext i <;> fin_cases i <;> rfl⟩⟩
    exact himg ▸ (isCompact_Icc.prod ((Set.finite_singleton 1).insert 0).isCompact).image hemb_cont
  have hν_slice : ∀ k : ℤ, 0 < mixedRefMeasure 1 1 (σ_k k) := fun k ↦ by
    have heq : σ_k k = {p | p.fst ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} ∧
        p.snd ∈ ({WithLp.toLp 2 fun _ : Fin 1 ↦ k} : Set _)} := Set.ext fun p ↦
      and_congr_right' ⟨fun h ↦ WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i; exact h),
        fun h ↦ (Set.mem_singleton_iff.mp h) ▸ rfl⟩
    rw [heq, mixedRefMeasure_prod, Measure.count_singleton, mul_one]
    exact ((isOpen_Ioo.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))).measure_pos
      volume ⟨WithLp.toLp 2 fun _ ↦ 1 / 2, by norm_num⟩).trans_le
        (measure_mono fun _ hx ↦ Set.Ioo_subset_Icc_self hx)
  have hinit : IsSubregionPartition S initActive := isSubregionPartition_iff.mpr
    ⟨by ext p; simp [initActive, regionListUnion_def, S, σ₀, σ₁, and_or_left],
      List.pairwise_cons.mpr ⟨fun _ hτ ↦ List.mem_singleton.mp hτ ▸
        Set.disjoint_left.mpr fun _ hp0 hp1 ↦ absurd (hp0.2.symm.trans hp1.2) (by decide), by simp⟩⟩
  have hbranch : IsPartitionBranching branch (fun _ ↦ True) := isPartitionBranching_iff.mpr
    fun τ _ ↦ isSubregionPartition_iff.mpr
      ⟨Set.ext fun p ↦ by
        simp only [branch, regionListUnion_def, List.foldr, Set.union_empty, Set.mem_union,
          Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hp ↦
          (le_or_gt (p.fst 0) (1 / 2)).imp (⟨hp, ·⟩) (⟨hp, ·⟩)⟩,
        List.pairwise_cons.mpr ⟨fun _ h' ↦ List.mem_singleton.mp h' ▸
          Set.disjoint_left.mpr fun _ hle hgt ↦ not_lt_of_ge hle.2 hgt.2, by simp⟩⟩
  have hνS : 0 < mixedRefMeasure 1 1 S :=
    (hν_slice 0).trans_le (measure_mono fun _ hp ↦ ⟨hp.1, Or.inl hp.2⟩)
  have hf : IsContinuousOnMixedSlices S f :=
    isContinuousOnMixedSlices_iff_isContinuousObjectiveOn.mpr
      (isContinuousObjectiveOn_iff.mpr fun ℓ ↦ by
        fin_cases ℓ <;> [exact ((hcontX.pow 2).add (hcontZR.pow 2)).continuousOn;
          exact ((hcontX.add hcontZR).pow 2).continuousOn])
  have ha_pos : ∀ x : MixedSpace 1 1, 0 < a_fn x := fun x ↦ by dsimp [a_fn]; positivity
  have ha_meas : Measurable a_fn := (continuous_const.add (hcontZR.pow 2)).measurable
  have hcl : IsDominanceClosedOn S f (highQualitySet 1 1 S f (1 / 2)) := by
    refine isDominanceClosedOn_highQualitySet_of_ideal_point (S := S) (f := f)
      (xStar := emb (0, 0)) ⟨by simp [emb], Or.inl rfl⟩ (fun z _ ℓ ↦ ?_) (1 / 2)
    fin_cases ℓ
    · change (0 : ℝ) ^ 2 + ((0 : ℤ) : ℝ) ^ 2 ≤ (z.fst 0) ^ 2 + (z.snd 0 : ℝ) ^ 2
      norm_num; positivity
    · change ((0 : ℝ) + ((0 : ℤ) : ℝ)) ^ 2 ≤ (z.fst 0 + (z.snd 0 : ℝ)) ^ 2; norm_num; positivity
  let M_w := max (detSampleSize (1 / 10) (1 / 2) 2 1) 1; let κ₀ := Fin 2 × Fin M_w
  let i_def : κ₀ := (0, ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩)
  let σ_b (b : Fin 2) : Set (MixedSpace 1 1) := σ_k (b.val : ℤ)
  have hσ_b_sub : ∀ b : Fin 2, σ_b b ⊆ S := fun b p hp ↦
    ⟨hp.1, by fin_cases b <;> [exact Or.inl hp.2; exact Or.inr hp.2]⟩
  let μ_b (b : Fin 2) := uniformOnSubregion 1 1 (σ_b b)
  let : ∀ b : Fin 2, IsProbabilityMeasure (μ_b b) := fun b ↦
    isProbabilityMeasure_uniformOnSubregion (hν_slice _).ne'
      (((measure_mono (hσ_b_sub b)).trans_lt (mixedRefMeasure_ne_top_of_isCompact hS).lt_top).ne)
  let clamp_b (b : Fin 2) : MixedSpace 1 1 → MixedSpace 1 1 :=
    (σ_b b).piecewise id (fun _ ↦ emb (0, (b.val : ℤ)))
  have hclamp_meas : ∀ b : Fin 2, Measurable (clamp_b b) := fun b ↦
    Measurable.piecewise (hσ_meas _) measurable_id measurable_const
  have hclamp_mem : ∀ (b : Fin 2) x, clamp_b b x ∈ σ_b b := fun b x ↦ by
    by_cases hx : x ∈ σ_b b
    · simpa [clamp_b, Set.piecewise_eq_of_mem _ _ _ hx] using hx
    · simp [clamp_b, Set.piecewise_eq_of_notMem _ _ _ hx, emb, σ_b, σ_k]
  have hclamp_law : ∀ b : Fin 2, HasLaw (clamp_b b) (μ_b b) (μ_b b) := fun b ↦ by
    have hc : μ_b b (σ_b b)ᶜ = 0 := by
      rw [show μ_b b = uniformOnSubregion 1 1 (σ_b b) from rfl,
        uniformOnSubregion_apply 1 1 (hσ_meas _) (σ_b b)ᶜ, Set.inter_compl_self, measure_empty,
        mul_zero]
    refine ⟨(hclamp_meas b).aemeasurable, (Measure.map_congr ?_).trans Measure.map_id⟩
    filter_upwards [compl_mem_ae_iff.mpr hc] with x hx
    exact Set.piecewise_eq_of_mem _ _ _ (Set.notMem_compl_iff.mp hx)
  let μ_pts : κ₀ → Measure (MixedSpace 1 1) := fun q ↦ μ_b q.1
  let P_pts : Measure (κ₀ → MixedSpace 1 1) := Measure.pi μ_pts
  let P_Z : Measure (Fin 2 × (κ₀ × ℕ) → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let Ω := (κ₀ → MixedSpace 1 1) × (Fin 2 × (κ₀ × ℕ) → ℝ); let P : Measure Ω := P_pts.prod P_Z
  have hraw_law : ∀ q : κ₀, HasLaw (fun ω : Ω ↦ ω.1 q) (μ_pts q) P := fun q ↦
    (show MeasurePreserving (fun u : κ₀ → MixedSpace 1 1 ↦ u q) P_pts (μ_pts q) by
      simpa only [P_pts, ← Measure.infinitePi_eq_pi] using
        measurePreserving_eval_infinitePi μ_pts q).hasLaw.fun_comp measurePreserving_fst.hasLaw
  let pts₀ : κ₀ → Ω → MixedSpace 1 1 := fun q ω ↦ clamp_b q.1 (ω.1 q)
  have hpts0_indep : iIndepFun pts₀ P :=
    ((iIndepFun_iff_hasLaw_pi_pi hraw_law).mpr measurePreserving_fst.hasLaw).comp
      (fun q ↦ clamp_b q.1) (fun q ↦ hclamp_meas q.1)
  have hpts0_meas : ∀ q : κ₀, Measurable (pts₀ q) :=
    fun q ↦ (hclamp_meas q.1).comp ((measurable_pi_apply q).comp measurable_fst)
  have hpts0_law_b : ∀ b : Fin 2, ∃ I : Finset κ₀,
      detSampleSize (1 / 10) (1 / 2) 2 1 ≤ I.card ∧
        ∀ i ∈ I, HasLaw (pts₀ i) (uniformOnSubregion 1 1 (σ_b b)) P := fun b ↦
    ⟨Finset.univ.map ⟨fun r : Fin M_w ↦ (b, r), fun _ _ h ↦ (Prod.mk.inj h).2⟩, by simp [M_w],
      fun i hi ↦ by
        rcases Finset.mem_map.mp hi with ⟨r, _, rfl⟩
        exact (hclamp_law b).fun_comp (hraw_law (b, r))⟩
  have hpts0_law : ∀ τ ∈ initActive, 0 < mixedRefMeasure 1 1 τ → ∃ I : Finset κ₀,
      detSampleSize (1 / 10) (1 / 2) 2 1 ≤ I.card ∧
        ∀ i ∈ I, HasLaw (pts₀ i) (uniformOnSubregion 1 1 τ) P := fun τ hτ _ ↦ by
    rcases List.mem_cons.mp hτ with rfl | hτ; · exact hpts0_law_b 0
    · exact List.mem_singleton.mp hτ ▸ hpts0_law_b 1
  have hnd_ne : ∀ g : κ₀ → MixedSpace 1 1, (detStepNonDomSet f g).Nonempty := fun g ↦
    let ⟨z, hz, _⟩ := det_exists_dom_in_step f (fun _ ↦ g) (fun _ ht ↦ by omega) i_def 0
      Nat.zero_lt_one; ⟨z, hz⟩
  let nextPool (prev : κ₀ → Ω → MixedSpace 1 1) (q : κ₀) (ω : Ω) : MixedSpace 1 1 :=
    if prev q ω ∈ detStepNonDomSet f (fun j ↦ prev j ω) then prev q ω
    else (hnd_ne (fun j ↦ prev j ω)).choose
  let pts : ℕ → κ₀ → Ω → MixedSpace 1 1 := fun t ↦ Nat.rec pts₀ (fun _ prev ↦ nextPool prev) t
  have hpts_wr : ∀ ω (t : ℕ) (q : κ₀), pts t q ω ∈
      ⋃ τ ∈ (mopbnbWrRunRegions branch (fun _ ↦ True) initActive []
        (fun s ↦ detStepNonDomSet f (fun j ↦ pts s j ω)) t).1, τ := by
    intro ω t; induction t with
    | zero =>
      intro q; simp only [mopbnbWrRunRegions_zero]
      have hmem : pts 0 q ω ∈ σ_b q.1 := hclamp_mem q.1 _
      rcases q with ⟨b, _⟩; fin_cases b <;>
        [exact Set.mem_iUnion₂.mpr ⟨σ₀, List.mem_cons_self, hmem⟩;
         exact Set.mem_iUnion₂.mpr ⟨σ₁, by simp [initActive], hmem⟩]
    | succ t ih =>
      intro q; have hz_nd : pts (t + 1) q ω ∈ detStepNonDomSet f (fun j ↦ pts t j ω) := by
        change nextPool (pts t) q ω ∈ _
        rcases Classical.em (pts t q ω ∈ detStepNonDomSet f (fun j ↦ pts t j ω)) with hmem | hmem
        · rwa [show nextPool (pts t) q ω = pts t q ω from ite_eq_left hmem]
        · rw [show nextPool (pts t) q ω = (hnd_ne _).choose from ite_eq_right hmem]
          exact (hnd_ne _).choose_spec
      rcases (mem_detStepNonDomSet_iff.mp hz_nd).1 with ⟨j_z, hj_z⟩
      have hunpr := mem_wr_unpruned_of_mem_stepNonDom
        (S_seq := fun s ↦ detStepNonDomSet f (fun j ↦ pts s j ω))
        hinit hbranch (K := t + 1) (by omega) hz_nd (hj_z ▸ ih j_z)
      rwa [(mopbnbWrRunRegions_unpruned_eq_sdiff hinit hbranch _ (t + 1)).2.2]
  have hpts_S : ∀ ω (t : ℕ) (q : κ₀), pts t q ω ∈ S := fun ω t q ↦ by
    have h := hpts_wr ω t q
    rw [(mopbnbWrRunRegions_unpruned_eq_sdiff hinit hbranch _ t).2.2] at h; exact h.1
  have hretain_det : ∀ ω (t : ℕ), ∀ z ∈ detStepNonDomSet f (fun j ↦ pts t j ω),
      ∃ j : κ₀, pts (t + 1) j ω = z := fun ω t z hz ↦ by
    rcases (mem_detStepNonDomSet_iff.mp hz).1 with ⟨j, rfl⟩; exact ⟨j, ite_eq_left hz⟩
  let Z : ℕ → Fin 2 → κ₀ × ℕ → Ω → ℝ := fun _ ℓ p ω ↦ ω.2 (ℓ, p)
  have hZ_all_law : ∀ idx : Fin 2 × (κ₀ × ℕ), HasLaw (fun ω : Ω ↦ ω.2 idx) (gaussianReal 0 1) P :=
    fun idx ↦ (measurePreserving_eval_infinitePi (fun _ : Fin 2 × (κ₀ × ℕ) ↦ gaussianReal 0 1)
      idx).hasLaw.fun_comp (measurePreserving_snd (μ := P_pts) (ν := P_Z)).hasLaw
  have hZ_indep : ∀ (t : ℕ) (ℓ : Fin 2), iIndepFun (Z t ℓ) P := fun _ ℓ ↦
    ((iIndepFun_iff_hasLaw_Pi_infinitePi hZ_all_law measurable_snd.aemeasurable).mpr
      measurePreserving_snd.hasLaw).precomp fun _ _ h ↦ (Prod.mk.inj h).2
  have hZ_law : ∀ (t : ℕ) (ℓ : Fin 2) (p : κ₀ × ℕ), HasLaw (Z t ℓ p) (gaussianReal 0 1) P :=
    fun _ ℓ p ↦ hZ_all_law (ℓ, p)
  refine ⟨Ω, inferInstance, P, inferInstance, κ₀, inferInstance, pts, Z,
    hS, hνS, hf, hcl, hinit, hbranch, fun {K} hK ↦ ?_, fun x {σ} hσ ↦ ?_, fun {Δ σ} hΔ hσ ↦ ?_⟩
  · have h910 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
    have hwr := theorem1_mopbnbWr_highQualitySet_ge hS hνS (by norm_num) ⟨by norm_num, by norm_num⟩
      (by decide : 1 ≤ 2) hf hinit hinit_meas hbranch hpts0_indep hpts0_law hK
      (fun ω t _ q ↦ hpts_wr ω t q) (fun ω t _ ↦ hretain_det ω t) hcl
    have hso := theorem1_mopbnbSo_highQualitySet_ge hS hνS (by norm_num) ⟨by norm_num, by norm_num⟩
      (by decide : 1 ≤ 2) hf hinit hinit_meas hbranch hpts0_indep hpts0_law hK
      (fun ω t _ q ↦ hpts_S ω t q) (fun ω t _ ↦ hretain_det ω t) hcl
    rw [h910] at hwr hso; exact ⟨hwr, hso⟩
  · exact isCommonVarNormalNoise_of_stdGaussian (fun j ↦ ha_pos (x j)) hσ (hZ_indep 0) (hZ_law 0)
  · have h1825 : (1 - (1 / 10 : ℝ)) * (1 - ((2 : ℕ) : ℝ) * (1 / 10)) = 18 / 25 := by norm_num
    have hpts_m : ∀ t < 1, ∀ j : κ₀, Measurable (pts t j) := fun t ht j ↦ by
      cases t with
      | zero => exact hpts0_meas j
      | succ => omega
    have hpool_w : ∀ ω, ∀ t < 1, ∀ j : κ₀, pts t j ω ∈
        ⋃ τ ∈ (mopbnbWrRunRegions branch (fun _ ↦ True) initActive []
          (fun s ↦ wrTwoStageStepNonDomSet 2 2 s (1 / 10) Δ a_fn (fun i ↦ pts s i ω)
            (fun ℓ' i r ↦ f (pts s i ω) ℓ' + √(a_fn (pts s i ω)) * σ * Z s ℓ' (i, r) ω)) t).1, τ :=
      fun ω t ht j ↦ by
        cases t with
        | zero => simpa only [mopbnbWrRunRegions_zero] using hpts_wr ω 0 j
        | succ => omega
    have hg_meas : Measurable (fun (u : κ₀ → MixedSpace 1 1) (i : κ₀) ↦ clamp_b i.1 (u i)) :=
      Measurable.of_eval fun (i : κ₀) ↦ (hclamp_meas i.1).comp (measurable_pi_apply i)
    have hfresh : ∀ t < 1, ∀ ℓ : Fin 2, IndepFun (fun ω (p : κ₀ × ℕ) ↦ Z t ℓ p ω)
        (fun ω ↦ (fun i ↦ pts 0 i ω, fun j ↦ pts t j ω)) P := fun t ht ℓ ↦ by
      obtain rfl : t = 0 := by omega
      exact (indepFun_prod (hg_meas.prodMk hg_meas)
        (Measurable.of_eval fun p ↦ measurable_pi_apply (ℓ, p)) (μ := P_pts) (ν := P_Z)).symm
    simpa only [h1825, Nat.cast_one] using theorem2_mopbnbWr_indifferenceRelaxed_ge (K := 1)
      hS hνS hf hinit hinit_meas (fun x _ ↦ ha_pos x) ha_meas ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ hΔ hσ (by decide) (by decide) le_rfl hpts0_indep hpts0_law hpts_m
      (fun t _ ↦ hZ_indep t) (fun t _ ↦ hZ_law t) hfresh hbranch hpool_w (fun _ _ ht ↦ by omega)

end Papers.arxiv_2506_04554
