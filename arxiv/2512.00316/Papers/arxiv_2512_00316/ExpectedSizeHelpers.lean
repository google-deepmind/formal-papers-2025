module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onrina Chandra, Min-ge Xie, "Finite-Sample
   Valid Rank Confidence Sets for a Broad Class of Statistical and Machine Learning Models",
   arXiv:2512.00316 (v2), https://arxiv.org/abs/2512.00316. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00316.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Combinatorics.EdgeColoring.Vizing
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected-Size Auxiliary Probability and Matching Lemmas

Probability, graph-theoretic, and combinatorial lemmas supporting the expected candidate-set size
analysis for `arXiv:2512.00316v2` under standard Lean axioms.

## Source correspondence

- `\label{lemma 4}` (`arXiv:2512.00316v2`, Appendix): `prob_exists_rankVector_eq_and_lt_le`,
  `prob_exists_rankVector_eq_and_lt_le_mul`, `prob_mem_candidateRankSet_le_mul`.
- `\label{lem:good-gap-ord}` (`arXiv:2512.00316v2`, Appendix): `goodGapPairEvent`,
  `goodGapSetEvent`, `prob_compl_goodGapPairEvent_le`, `prob_compl_goodGapSetEvent_le`,
  `prob_compl_absGap_le`.
- `\label{E upperbound}` (`arXiv:2512.00316v2`, Appendix):
  `sign_flip_of_mem_mismatchSet_of_rankVector_eq`, `prob_candidate_single_le_sum_subsets`,
  `prob_candidate_single_le_sum_subsets_of_le`.
- `\label{lem:matching-bound}` (`arXiv:2512.00316v2`, Appendix): `IsOrderedEdgeSet`,
  `IsPairMatching`, `exists_matching_partition_of_orderedEdges`, `exists_matching_sq_bound`,
  `prob_mismatch_of_goodGap_le`, `prob_mismatch_prod_le`,
  `prob_mismatch_single_matching_telescoping_le`, `exists_equiv_card_mismatchSet_le`.

## Formalization Notes

None (both the `≤ c / 2` and `≤ c` subset-sum forms of `\label{E upperbound}` and both the
sign-preserving and magnitude-preserving forms of `\label{lem:good-gap-ord}` are proved).
-/

open Finset MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

public section

namespace Papers.arxiv_2512_00316

/-! ### Monte Carlo union bound -/

section UnionBound

variable {D ΩV : Type*} [MeasurableSpace ΩV]

/-- Union bound over the `V` Monte Carlo copies for the event that some copy produces rank
vector `R` while `g(R) < c / (4 K_{\mathrm{pairs}})`. -/
lemma prob_exists_rankVector_eq_and_lt_le (μV : Measure ΩV) {K V : ℕ}
    (θstar : ΩV → Fin V → Fin K → ℝ) (θhat : D → Fin K → ℝ) (d : D) (R : Fin K → ℕ)
    (c : ℝ) :
    μV.real {ωV | ∃ b : Fin V, rankVector (θstar ωV b) = R ∧
        normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} ≤
      ∑ b : Fin V, μV.real {ωV | rankVector (θstar ωV b) = R ∧
        normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} := by
  have hset :
      {ωV | ∃ b : Fin V, rankVector (θstar ωV b) = R ∧
        normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} =
        ⋃ b ∈ (Finset.univ : Finset (Fin V)),
          {ωV | rankVector (θstar ωV b) = R ∧
            normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} := by
    ext ωV; simp
  rw [hset]
  exact measureReal_biUnion_finset_le Finset.univ _

/-- Identically-distributed Monte Carlo union bound giving factor `(V : ℝ)`. -/
lemma prob_exists_rankVector_eq_and_lt_le_mul (μV : Measure ΩV) {K V : ℕ}
    (θstar : ΩV → Fin V → Fin K → ℝ) (θhat : D → Fin K → ℝ) (d : D) (R : Fin K → ℕ)
    (c : ℝ) (b₀ : Fin V)
    (hident : ∀ b : Fin V,
      μV.real {ωV | rankVector (θstar ωV b) = R ∧
        normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} =
      μV.real {ωV | rankVector (θstar ωV b₀) = R ∧
        normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))}) :
    μV.real {ωV | ∃ b : Fin V, rankVector (θstar ωV b) = R ∧
        normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} ≤
      (V : ℝ) * μV.real {ωV | rankVector (θstar ωV b₀) = R ∧
        normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} := by
  calc
    μV.real {ωV | ∃ b : Fin V, rankVector (θstar ωV b) = R ∧
        normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))}
      ≤ ∑ b : Fin V, μV.real {ωV | rankVector (θstar ωV b) = R ∧
          normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} :=
        prob_exists_rankVector_eq_and_lt_le μV θstar θhat d R c
    _ = ∑ _b : Fin V, μV.real {ωV | rankVector (θstar ωV b₀) = R ∧
          normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} :=
        Finset.sum_congr rfl fun b _ ↦ hident b
    _ = (V : ℝ) * μV.real {ωV | rankVector (θstar ωV b₀) = R ∧
          normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Union bound specialized directly to `R ∈ candidateRankSet H θhat c d (v ωV)`. -/
lemma prob_mem_candidateRankSet_le_mul {U : Type*} (μV : Measure ΩV) {K V : ℕ}
    (hK : 2 ≤ K) (H : D → U → Fin K → ℝ) (θhat : D → Fin K → ℝ) (c : ℝ) (d : D)
    (v : ΩV → Fin V → U) (R : Fin K → ℕ) (b₀ : Fin V)
    (hident : ∀ b : Fin V,
      μV.real {ωV | rankVector (H d (v ωV b)) = R ∧
        normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} =
      μV.real {ωV | rankVector (H d (v ωV b₀)) = R ∧
        normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))}) :
    μV.real {ωV | R ∈ candidateRankSet H θhat c d (v ωV)} ≤
      (V : ℝ) * μV.real {ωV | rankVector (H d (v ωV b₀)) = R ∧
        normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} := by
  have hset :
      {ωV | R ∈ candidateRankSet H θhat c d (v ωV)} =
        {ωV | ∃ b : Fin V, rankVector (H d (v ωV b)) = R ∧
          normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} := by
    ext ωV
    simp only [Set.mem_ofPred_eq, mem_candidateRankSet_iff]
    constructor
    · rintro ⟨b, rfl, hdisc⟩
      exact ⟨b, rfl, (discordanceCount_lt_iff_normalizedDiscordance_lt hK).mp hdisc⟩
    · rintro ⟨b, rfl, hnorm⟩
      exact ⟨b, rfl, (discordanceCount_lt_iff_normalizedDiscordance_lt hK).mpr hnorm⟩
  rw [hset]
  exact prob_exists_rankVector_eq_and_lt_le_mul μV (fun ωV b ↦ H d (v ωV b)) θhat d R c b₀ hident

end UnionBound

/-! ### Appendix Lemma 5: Good-gap events and sub-Gaussian tail bound -/

section GoodGap

variable {D ΩU : Type*} {K : ℕ}

/-- Good-gap pair event `G_{ij}` requiring the plug-in pair-difference estimation error
`|(θhat i - θhat j) - (θ₀ i - θ₀ j)|` to stay strictly below half the true gap
`|θ₀ i - θ₀ j| / 2`, ensuring both `|θhat i - θhat j| ≥ |θ₀ i - θ₀ j| / 2` and strict sign
agreement with `θ₀ i - θ₀ j`. -/
def goodGapPairEvent (θhat : D → Fin K → ℝ) (d : ΩU → D) (θ₀ : Fin K → ℝ) (i j : Fin K) :
    Set ΩU :=
  {ω | |(θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)| < |θ₀ i - θ₀ j| / 2}

/-- Definitional expansion of `goodGapPairEvent`. -/
lemma goodGapPairEvent_def (θhat : D → Fin K → ℝ) (d : ΩU → D) (θ₀ : Fin K → ℝ) (i j : Fin K) :
    goodGapPairEvent θhat d θ₀ i j =
      {ω | |(θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)| < |θ₀ i - θ₀ j| / 2} := by rfl

/-- Membership characterization for `goodGapPairEvent`. -/
@[simp, grind =]
lemma mem_goodGapPairEvent_iff {θhat : D → Fin K → ℝ} {d : ΩU → D} {θ₀ : Fin K → ℝ}
    {i j : Fin K} {ω : ΩU} :
    ω ∈ goodGapPairEvent θhat d θ₀ i j ↔
      |(θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)| < |θ₀ i - θ₀ j| / 2 := Iff.rfl

/-- Every sample in `goodGapPairEvent` satisfies the one-sided gap magnitude lower bound
`|θ₀ i - θ₀ j| / 2 ≤ |θhat (d ω) i - θhat (d ω) j|`. -/
lemma abs_ge_half_of_mem_goodGapPairEvent {θhat : D → Fin K → ℝ} {d : ΩU → D}
    {θ₀ : Fin K → ℝ} {i j : Fin K} {ω : ΩU}
    (hω : ω ∈ goodGapPairEvent θhat d θ₀ i j) :
    |θ₀ i - θ₀ j| / 2 ≤ |θhat (d ω) i - θhat (d ω) j| := by
  rw [mem_goodGapPairEvent_iff] at hω
  have htri := abs_sub_le (θ₀ i - θ₀ j) (θhat (d ω) i - θhat (d ω) j) 0
  rw [sub_zero, sub_zero, abs_sub_comm (θ₀ i - θ₀ j)] at htri
  linarith

private lemma mul_pos_of_abs_sub_lt {a b : ℝ} (hb : b ≠ 0) (hab : |a - b| < |b| / 2) :
    0 < a * b := by
  set ε : ℝ := a - b
  have hbsq : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hmul : |ε * b| < b ^ 2 / 2 := by
    rw [abs_mul, ← sq_abs b]
    have hbabs : 0 < |b| := abs_pos.mpr hb
    nlinarith
  have hneg : -(b ^ 2 / 2) < ε * b := by linarith [neg_abs_le (ε * b)]
  have hid : a * b = b ^ 2 + ε * b := by dsimp [ε]; ring
  linarith

/-- Whenever `θ₀ i ≠ θ₀ j`, every sample in `goodGapPairEvent` preserves the strict sign of
`θ₀ i - θ₀ j`. -/
lemma mul_pos_of_mem_goodGapPairEvent {θhat : D → Fin K → ℝ} {d : ΩU → D}
    {θ₀ : Fin K → ℝ} {i j : Fin K} {ω : ΩU} (hne : θ₀ i ≠ θ₀ j)
    (hω : ω ∈ goodGapPairEvent θhat d θ₀ i j) :
    0 < (θhat (d ω) i - θhat (d ω) j) * (θ₀ i - θ₀ j) :=
  mul_pos_of_abs_sub_lt (sub_ne_zero.mpr hne) (mem_goodGapPairEvent_iff.mp hω)

/-- Good-gap set event `G_S = ⋂ p ∈ S, G_{p.1, p.2}` across a finite set of pairs `S`. -/
def goodGapSetEvent (θhat : D → Fin K → ℝ) (d : ΩU → D) (θ₀ : Fin K → ℝ)
    (S : Finset (Fin K × Fin K)) : Set ΩU :=
  ⋂ p ∈ S, goodGapPairEvent θhat d θ₀ p.1 p.2

/-- Definitional expansion of `goodGapSetEvent`. -/
lemma goodGapSetEvent_def (θhat : D → Fin K → ℝ) (d : ΩU → D) (θ₀ : Fin K → ℝ)
    (S : Finset (Fin K × Fin K)) :
    goodGapSetEvent θhat d θ₀ S = ⋂ p ∈ S, goodGapPairEvent θhat d θ₀ p.1 p.2 := by rfl

/-- Membership characterization for `goodGapSetEvent`. -/
@[simp, grind =]
lemma mem_goodGapSetEvent_iff {θhat : D → Fin K → ℝ} {d : ΩU → D} {θ₀ : Fin K → ℝ}
    {S : Finset (Fin K × Fin K)} {ω : ΩU} :
    ω ∈ goodGapSetEvent θhat d θ₀ S ↔ ∀ p ∈ S, ω ∈ goodGapPairEvent θhat d θ₀ p.1 p.2 := by
  simp [goodGapSetEvent_def]

/-- Pairwise sub-Gaussian bound for `(goodGapPairEvent ... )ᶜ` under `(B1)`, cleanly handling
`vSq i j = 0` via `ae_eq_zero_of_hasSubgaussianMGF_zero`. -/
lemma prob_compl_goodGapPairEvent_le [MeasurableSpace ΩU] (μU : Measure ΩU)
    (θhat : D → Fin K → ℝ) (d : ΩU → D) (θ₀ : Fin K → ℝ)
    {i j : Fin K} {vSq : ℝ≥0} {vBarSq : ℝ≥0} {Δmin : ℝ} (hΔ : 0 < Δmin)
    (hgap : Δmin ≤ |θ₀ i - θ₀ j|)
    (hsub : HasSubgaussianMGF (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) vSq μU)
    (hv : vSq ≤ vBarSq) :
    μU.real (goodGapPairEvent θhat d θ₀ i j)ᶜ ≤
      2 * Real.exp (-(Δmin ^ 2) / (8 * (vBarSq : ℝ))) := by
  let X : ΩU → ℝ := fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)
  let η : ℝ := |θ₀ i - θ₀ j| / 2
  have hηpos : 0 < η := by dsimp [η]; linarith
  have hcompl : (goodGapPairEvent θhat d θ₀ i j)ᶜ = {ω | η ≤ |X ω|} := by
    ext ω; simp [mem_goodGapPairEvent_iff, X, η]
  rw [hcompl]
  by_cases hv0 : vSq = 0
  · subst hv0
    have hsub_null : {ω | η ≤ |X ω|} ⊆ {ω | X ω ≠ 0} := by
      intro ω hω hX0
      simp only [Set.mem_ofPred_eq, hX0, abs_zero] at hω
      linarith
    have hzero : μU {ω | X ω ≠ 0} = 0 := ae_iff.mp hsub.ae_eq_zero_of_hasSubgaussianMGF_zero
    rw [measureReal_def μU _, measure_mono_null hsub_null hzero, ENNReal.toReal_zero]
    positivity
  · have hvpos : (0 : ℝ) < (vSq : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
    have hvbar : (vSq : ℝ) ≤ (vBarSq : ℝ) := by exact_mod_cast hv
    have hunion : {ω | η ≤ |X ω|} = {ω | η ≤ X ω} ∪ {ω | η ≤ -X ω} := by
      ext ω; simp [le_abs]
    rw [hunion]
    have h1 : μU.real {ω | η ≤ X ω} ≤ Real.exp (-η ^ 2 / (2 * (vSq : ℝ))) :=
      hsub.measure_ge_le hηpos.le
    have h2 : μU.real {ω | η ≤ -X ω} ≤ Real.exp (-η ^ 2 / (2 * (vSq : ℝ))) :=
      hsub.neg.measure_ge_le hηpos.le
    have hexp_le :
        Real.exp (-η ^ 2 / (2 * (vSq : ℝ))) ≤
          Real.exp (-(Δmin ^ 2) / (8 * (vBarSq : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : Δmin ^ 2 ≤ |θ₀ i - θ₀ j| ^ 2 := by nlinarith [abs_nonneg (θ₀ i - θ₀ j)]
      rw [show -η ^ 2 / (2 * (vSq : ℝ)) = -(|θ₀ i - θ₀ j| ^ 2 / (8 * (vSq : ℝ))) by
          dsimp [η]; ring,
        show -(Δmin ^ 2) / (8 * (vBarSq : ℝ)) = -(Δmin ^ 2 / (8 * (vBarSq : ℝ))) by ring,
        neg_le_neg_iff]
      exact div_le_div₀ (sq_nonneg _) hsq (by positivity) (by linarith)
    calc
      μU.real ({ω | η ≤ X ω} ∪ {ω | η ≤ -X ω})
        ≤ μU.real {ω | η ≤ X ω} + μU.real {ω | η ≤ -X ω} := measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-(Δmin ^ 2) / (8 * (vBarSq : ℝ))) := by linarith

/-- Union bound for `(goodGapSetEvent ... )ᶜ` across a finite pair set `S`. -/
lemma prob_compl_goodGapSetEvent_le [MeasurableSpace ΩU] (μU : Measure ΩU)
    (θhat : D → Fin K → ℝ) (d : ΩU → D) (θ₀ : Fin K → ℝ)
    (S : Finset (Fin K × Fin K)) (vSq : Fin K → Fin K → ℝ≥0) (vBarSq : ℝ≥0) {Δmin : ℝ}
    (hΔ : 0 < Δmin) (hgap : ∀ p ∈ S, Δmin ≤ |θ₀ p.1 - θ₀ p.2|)
    (hsub : ∀ p ∈ S,
      HasSubgaussianMGF (fun ω ↦ (θhat (d ω) p.1 - θhat (d ω) p.2) - (θ₀ p.1 - θ₀ p.2))
        (vSq p.1 p.2) μU)
    (hv : ∀ p ∈ S, vSq p.1 p.2 ≤ vBarSq) :
    μU.real (goodGapSetEvent θhat d θ₀ S)ᶜ ≤
      (#S : ℝ) * (2 * Real.exp (-(Δmin ^ 2) / (8 * (vBarSq : ℝ)))) := by
  have hcompl :
      (goodGapSetEvent θhat d θ₀ S)ᶜ =
        ⋃ p ∈ S, (goodGapPairEvent θhat d θ₀ p.1 p.2)ᶜ := by
    ext ω; simp [mem_goodGapSetEvent_iff]
  rw [hcompl]
  calc
    μU.real (⋃ p ∈ S, (goodGapPairEvent θhat d θ₀ p.1 p.2)ᶜ)
      ≤ ∑ p ∈ S, μU.real (goodGapPairEvent θhat d θ₀ p.1 p.2)ᶜ :=
        measureReal_biUnion_finset_le S _
    _ ≤ ∑ _p ∈ S, (2 * Real.exp (-(Δmin ^ 2) / (8 * (vBarSq : ℝ)))) :=
        Finset.sum_le_sum fun p hp ↦
          prob_compl_goodGapPairEvent_le μU θhat d θ₀ hΔ (hgap p hp) (hsub p hp) (hv p hp)
    _ = (#S : ℝ) * (2 * Real.exp (-(Δmin ^ 2) / (8 * (vBarSq : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Variant of `prob_compl_goodGapSetEvent_le` taking a global gap assumption `∀ i ≠ j` and
`∀ p ∈ S, p.1 ≠ p.2`. -/
lemma prob_compl_goodGapSetEvent_le_of_forall_ne [MeasurableSpace ΩU] (μU : Measure ΩU)
    (θhat : D → Fin K → ℝ) (d : ΩU → D) (θ₀ : Fin K → ℝ)
    (S : Finset (Fin K × Fin K)) (hS : ∀ p ∈ S, p.1 ≠ p.2)
    (vSq : Fin K → Fin K → ℝ≥0) (vBarSq : ℝ≥0) {Δmin : ℝ} (hΔ : 0 < Δmin)
    (hgap : ∀ i j : Fin K, i ≠ j → Δmin ≤ |θ₀ i - θ₀ j|)
    (hsub : ∀ p ∈ S,
      HasSubgaussianMGF (fun ω ↦ (θhat (d ω) p.1 - θhat (d ω) p.2) - (θ₀ p.1 - θ₀ p.2))
        (vSq p.1 p.2) μU)
    (hv : ∀ p ∈ S, vSq p.1 p.2 ≤ vBarSq) :
    μU.real (goodGapSetEvent θhat d θ₀ S)ᶜ ≤
      (#S : ℝ) * (2 * Real.exp (-(Δmin ^ 2) / (8 * (vBarSq : ℝ)))) :=
  prob_compl_goodGapSetEvent_le μU θhat d θ₀ S vSq vBarSq hΔ
    (fun p hp ↦ hgap p.1 p.2 (hS p hp)) hsub hv

/-- Corresponding tail bound for the literal one-sided magnitude condition
`∀ p ∈ S, |θ₀ p.1 - θ₀ p.2| / 2 ≤ |θhat (d ω) p.1 - θhat (d ω) p.2|`. -/
lemma prob_compl_absGap_le [MeasurableSpace ΩU] (μU : Measure ΩU)
    [IsProbabilityMeasure μU] (θhat : D → Fin K → ℝ) (d : ΩU → D) (θ₀ : Fin K → ℝ)
    (S : Finset (Fin K × Fin K)) (vSq : Fin K → Fin K → ℝ≥0) (vBarSq : ℝ≥0) {Δmin : ℝ}
    (hΔ : 0 < Δmin) (hgap : ∀ p ∈ S, Δmin ≤ |θ₀ p.1 - θ₀ p.2|)
    (hsub : ∀ p ∈ S,
      HasSubgaussianMGF (fun ω ↦ (θhat (d ω) p.1 - θhat (d ω) p.2) - (θ₀ p.1 - θ₀ p.2))
        (vSq p.1 p.2) μU)
    (hv : ∀ p ∈ S, vSq p.1 p.2 ≤ vBarSq) :
    μU.real {ω | ∀ p ∈ S, |θ₀ p.1 - θ₀ p.2| / 2 ≤ |θhat (d ω) p.1 - θhat (d ω) p.2|}ᶜ ≤
      (#S : ℝ) * (2 * Real.exp (-(Δmin ^ 2) / (8 * (vBarSq : ℝ)))) := by
  have hsub_set :
      {ω | ∀ p ∈ S, |θ₀ p.1 - θ₀ p.2| / 2 ≤ |θhat (d ω) p.1 - θhat (d ω) p.2|}ᶜ ⊆
        (goodGapSetEvent θhat d θ₀ S)ᶜ := by
    intro ω hω hgood
    exact hω fun p hp ↦
      abs_ge_half_of_mem_goodGapPairEvent ((mem_goodGapSetEvent_iff.mp hgood) p hp)
  exact (measureReal_mono hsub_set).trans
    (prob_compl_goodGapSetEvent_le μU θhat d θ₀ S vSq vBarSq hΔ hgap hsub hv)

end GoodGap

/-! ### Deterministic rank-mismatch flip and subset sum bound -/

section CandidateSubsetBound

/-- Deterministic rank-mismatch implication: if `rankVector θstar = R` and
`p ∈ mismatchSet θhat d R`, then `(θstar p.1 - θstar p.2) * (θhat d p.1 - θhat d p.2) < 0`
(no tie-zero assumption needed). -/
lemma sign_flip_of_mem_mismatchSet_of_rankVector_eq {D : Type*} {K : ℕ}
    {θstar : Fin K → ℝ} {θhat : D → Fin K → ℝ} {d : D} {R : Fin K → ℕ} {p : Fin K × Fin K}
    (hR : rankVector θstar = R) (hp : p ∈ mismatchSet θhat d R) :
    (θstar p.1 - θstar p.2) * (θhat d p.1 - θhat d p.2) < 0 := by
  have hp' : p ∈ mismatchSet θhat d (rankVector θstar) := hR ▸ hp
  have hmul := (mem_mismatchSet_rankVector_iff.mp hp').2
  rwa [mul_comm] at hmul

/-- Single-copy candidate-event upper bound summed over subsets `T ⊆ mismatchSet θhat d R`
satisfying `(#T : ℝ) ≤ c / 2`. -/
lemma prob_candidate_single_le_sum_subsets {D ΩV : Type*} [MeasurableSpace ΩV]
    (μV : Measure ΩV) [IsFiniteMeasure μV] {K : ℕ} (hK : 2 ≤ K)
    (θstar : ΩV → Fin K → ℝ) (θhat : D → Fin K → ℝ) (d : D) (R : Fin K → ℕ) (c : ℝ) :
    μV.real {ωV | rankVector (θstar ωV) = R ∧
        normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} ≤
      ∑ T ∈ (mismatchSet θhat d R).powerset.filter (fun T ↦ (#T : ℝ) ≤ c / 2),
        μV.real {ωV | ∀ p ∈ mismatchSet θhat d R \ T,
          (θstar ωV p.1 - θstar ωV p.2) * (θhat d p.1 - θhat d p.2) < 0} := by
  classical
  have hppos : (0 : ℝ) < (pairCount K : ℝ) := Nat.cast_pos.mpr (pairCount_pos hK)
  by_cases hM : (#(mismatchSet θhat d R) : ℝ) < c / 2
  · have hmem :
        (∅ : Finset (Fin K × Fin K)) ∈
          (mismatchSet θhat d R).powerset.filter (fun T ↦ (#T : ℝ) ≤ c / 2) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
      have hcard_nn : (0 : ℝ) ≤ (#(mismatchSet θhat d R) : ℝ) := Nat.cast_nonneg _
      simp only [Finset.card_empty, Nat.cast_zero]
      linarith
    have hsub :
        {ωV | rankVector (θstar ωV) = R ∧
            normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} ⊆
          {ωV | ∀ p ∈ mismatchSet θhat d R \ (∅ : Finset (Fin K × Fin K)),
            (θstar ωV p.1 - θstar ωV p.2) * (θhat d p.1 - θhat d p.2) < 0} := by
      intro ωV hωV p hp
      rw [Finset.sdiff_empty] at hp
      exact sign_flip_of_mem_mismatchSet_of_rankVector_eq hωV.1 hp
    refine (measureReal_mono hsub).trans ?_
    exact Finset.single_le_sum
      (f := fun T ↦ μV.real {ωV | ∀ p ∈ mismatchSet θhat d R \ T,
        (θstar ωV p.1 - θstar ωV p.2) * (θhat d p.1 - θhat d p.2) < 0})
      (fun _ _ ↦ measureReal_nonneg) hmem
  · have hnot : ¬ (normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))) := by
      rw [normalizedDiscordance_def]
      intro hlt
      have h1 : (#(mismatchSet θhat d R) : ℝ) / (2 * (pairCount K : ℝ)) *
          (2 * (pairCount K : ℝ)) < c / (4 * (pairCount K : ℝ)) * (2 * (pairCount K : ℝ)) :=
        mul_lt_mul_of_pos_right hlt (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at h1
      have h2 : c / (4 * (pairCount K : ℝ)) * (2 * (pairCount K : ℝ)) = c / 2 := by
        field_simp; ring
      linarith
    have hempty :
        {ωV | rankVector (θstar ωV) = R ∧
            normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} = ∅ := by
      ext ωV; simp [hnot]
    rw [hempty, measureReal_empty]
    exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- Subset-sum candidate-event upper bound summed over subsets `T ⊆ mismatchSet θhat d R`
satisfying `(#T : ℝ) ≤ c`. -/
lemma prob_candidate_single_le_sum_subsets_of_le {D ΩV : Type*} [MeasurableSpace ΩV]
    (μV : Measure ΩV) [IsFiniteMeasure μV] {K : ℕ} (hK : 2 ≤ K)
    (θstar : ΩV → Fin K → ℝ) (θhat : D → Fin K → ℝ) (d : D) (R : Fin K → ℕ) (c : ℝ) :
    μV.real {ωV | rankVector (θstar ωV) = R ∧
        normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} ≤
      ∑ T ∈ (mismatchSet θhat d R).powerset.filter (fun T ↦ (#T : ℝ) ≤ c),
        μV.real {ωV | ∀ p ∈ mismatchSet θhat d R \ T,
          (θstar ωV p.1 - θstar ωV p.2) * (θhat d p.1 - θhat d p.2) < 0} := by
  classical
  by_cases hc : 0 ≤ c
  · have hsub :
        (mismatchSet θhat d R).powerset.filter (fun T ↦ (#T : ℝ) ≤ c / 2) ⊆
          (mismatchSet θhat d R).powerset.filter (fun T ↦ (#T : ℝ) ≤ c) := by
      intro T hT
      rw [Finset.mem_filter] at hT ⊢
      exact ⟨hT.1, hT.2.trans (by linarith)⟩
    exact (prob_candidate_single_le_sum_subsets μV hK θstar θhat d R c).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ measureReal_nonneg)
  · have hnot : ¬ (normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))) := by
      have hn : 0 ≤ normalizedDiscordance θhat d R := normalizedDiscordance_nonneg θhat d R
      have hp : (0 : ℝ) < 4 * (pairCount K : ℝ) := by
        have := Nat.cast_pos (α := ℝ).mpr (pairCount_pos hK)
        positivity
      have hneg : c / (4 * (pairCount K : ℝ)) < 0 := div_neg_of_neg_of_pos (lt_of_not_ge hc) hp
      linarith
    have hempty :
        {ωV | rankVector (θstar ωV) = R ∧
            normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ))} = ∅ := by
      ext ωV; simp [hnot]
    rw [hempty, measureReal_empty]
    exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

end CandidateSubsetBound

/-! ### Graph edge-coloring and matching-squares combinatorics -/

section MatchingCombinatorics

variable {K : ℕ}

/-- Predicate stating that every pair `(i, j) ∈ S` is strictly ordered `i < j`. -/
def IsOrderedEdgeSet (S : Finset (Fin K × Fin K)) : Prop :=
  ∀ p ∈ S, p.1 < p.2

/-- Definitional expansion of `IsOrderedEdgeSet`. -/
lemma isOrderedEdgeSet_def (S : Finset (Fin K × Fin K)) :
    IsOrderedEdgeSet S ↔ ∀ p ∈ S, p.1 < p.2 := Iff.rfl

/-- Characterization of `IsOrderedEdgeSet`. -/
@[simp, grind =]
lemma isOrderedEdgeSet_iff {S : Finset (Fin K × Fin K)} :
    IsOrderedEdgeSet S ↔ ∀ p ∈ S, p.1 < p.2 := Iff.rfl

/-- The empty set of pairs is ordered. -/
lemma isOrderedEdgeSet_empty : IsOrderedEdgeSet (∅ : Finset (Fin K × Fin K)) := by
  simp [isOrderedEdgeSet_iff]

/-- Every subset of an ordered edge set is ordered. -/
lemma IsOrderedEdgeSet.subset {S₁ S₂ : Finset (Fin K × Fin K)} (hsub : S₁ ⊆ S₂)
    (hS₂ : IsOrderedEdgeSet S₂) : IsOrderedEdgeSet S₁ :=
  fun p hp ↦ hS₂ p (hsub hp)

/-- Every `mismatchSet` is an ordered edge set. -/
lemma isOrderedEdgeSet_mismatchSet {D : Type*} (θhat : D → Fin K → ℝ) (d : D) (R : Fin K → ℕ) :
    IsOrderedEdgeSet (mismatchSet θhat d R) :=
  fun _ hp ↦ (mem_mismatchSet_iff.mp hp).1

/-- Predicate stating that `M` is a vertex-disjoint matching of strictly ordered pairs
`p.1 < p.2`. -/
def IsPairMatching (M : Finset (Fin K × Fin K)) : Prop :=
  IsOrderedEdgeSet M ∧
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- Definitional expansion of `IsPairMatching`. -/
lemma isPairMatching_def (M : Finset (Fin K × Fin K)) :
    IsPairMatching M ↔
      IsOrderedEdgeSet M ∧
        ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 :=
  Iff.rfl

/-- Characterization of `IsPairMatching`. -/
@[simp, grind =]
lemma isPairMatching_iff {M : Finset (Fin K × Fin K)} :
    IsPairMatching M ↔
      IsOrderedEdgeSet M ∧
        ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 :=
  Iff.rfl

/-- Every pair matching is an ordered edge set. -/
lemma IsPairMatching.isOrderedEdgeSet {M : Finset (Fin K × Fin K)} (hM : IsPairMatching M) :
    IsOrderedEdgeSet M := hM.1

/-- The empty finset is a pair matching. -/
lemma isPairMatching_empty : IsPairMatching (∅ : Finset (Fin K × Fin K)) :=
  ⟨isOrderedEdgeSet_empty, fun _ hp ↦ by simp at hp⟩

/-- A single ordered pair forms a pair matching. -/
lemma isPairMatching_singleton {p : Fin K × Fin K} (hp : p.1 < p.2) :
    IsPairMatching ({p} : Finset (Fin K × Fin K)) := by
  refine ⟨fun q hq ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · rw [Finset.mem_singleton] at hq
    exact hq ▸ hp
  · rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab

/-- Every subset of a pair matching is a pair matching. -/
lemma IsPairMatching.subset {M₁ M₂ : Finset (Fin K × Fin K)} (hsub : M₁ ⊆ M₂)
    (hM₂ : IsPairMatching M₂) : IsPairMatching M₁ :=
  ⟨hM₂.1.subset hsub, fun p hp q hq hpq ↦ hM₂.2 p (hsub hp) q (hsub hq) hpq⟩

private def orderedEdgesGraph (S : Finset (Fin K × Fin K)) (hS : IsOrderedEdgeSet S) :
    SimpleGraph (Fin K) where
  Adj i j := (i, j) ∈ S ∨ (j, i) ∈ S
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun i h ↦ by rcases h with hi | hi <;> exact (hS (i, i) hi).false⟩

private lemma matchingPartition_of_colorable {S : Finset (Fin K × Fin K)}
    (hS : IsOrderedEdgeSet S) {w : ℕ} (hw : 1 ≤ w)
    (hcol : (orderedEdgesGraph S hS).lineGraph.Colorable w) :
    ∃ M : Fin w → Finset (Fin K × Fin K),
      (∀ l, IsPairMatching (M l)) ∧ (∀ l, M l ⊆ S) ∧
      (∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (M l₁) (M l₂)) ∧ Finset.univ.biUnion M = S := by
  classical
  let G := orderedEdgesGraph S hS
  obtain ⟨c, hc⟩ := SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
  let edgeCol : Fin K × Fin K → Fin w := fun p ↦
    if hp : p ∈ S then c ⟨s(p.1, p.2), Or.inl hp⟩ else ⟨0, hw⟩
  let M : Fin w → Finset (Fin K × Fin K) := fun l ↦ S.filter fun p ↦ edgeCol p = l
  refine ⟨M, ?_, fun l ↦ Finset.filter_subset _ S, ?_, ?_⟩
  · intro l
    refine ⟨fun p hp ↦ hS p (Finset.mem_filter.mp hp).1, fun p hp q hq hpq ↦ ?_⟩
    obtain ⟨hpS, hpcol⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS, hqcol⟩ := Finset.mem_filter.mp hq
    have heq_col : c ⟨s(p.1, p.2), Or.inl hpS⟩ = c ⟨s(q.1, q.2), Or.inl hqS⟩ := by
      have h1 : c ⟨s(p.1, p.2), Or.inl hpS⟩ = l := by simpa [edgeCol, hpS] using hpcol
      have h2 : c ⟨s(q.1, q.2), Or.inl hqS⟩ = l := by simpa [edgeCol, hqS] using hqcol
      exact h1.trans h2.symm
    have he_ne : (⟨s(p.1, p.2), Or.inl hpS⟩ : G.edgeSet) ≠ ⟨s(q.1, q.2), Or.inl hqS⟩ := by
      intro heq
      have hsym : s(p.1, p.2) = s(q.1, q.2) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpq (Prod.ext h1 h2)
      · exact (h1 ▸ hS p hpS).asymm (h2 ▸ hS q hqS)
    have hnotadj : ¬ G.lineGraph.Adj ⟨s(p.1, p.2), Or.inl hpS⟩ ⟨s(q.1, q.2), Or.inl hqS⟩ :=
      fun hadj ↦ hc hadj heq_col
    rw [SimpleGraph.lineGraph_adj_iff_exists] at hnotadj
    push Not at hnotadj
    have hdisj := hnotadj he_ne
    refine ⟨fun h ↦ hdisj p.1 (Sym2.mem_mk_left _ _) (by rw [h]; exact Sym2.mem_mk_left _ _),
      fun h ↦ hdisj p.1 (Sym2.mem_mk_left _ _) (by rw [h]; exact Sym2.mem_mk_right _ _),
      fun h ↦ hdisj p.2 (Sym2.mem_mk_right _ _) (by rw [h]; exact Sym2.mem_mk_left _ _),
      fun h ↦ hdisj p.2 (Sym2.mem_mk_right _ _) (by rw [h]; exact Sym2.mem_mk_right _ _)⟩
  · intro l₁ l₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  · ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, M]
    exact ⟨fun ⟨_, hpS, _⟩ ↦ hpS, fun hpS ↦ ⟨edgeCol p, hpS, rfl⟩⟩

/-- For any ordered edge set `S` on `Fin K` (`1 ≤ K`), Vizing's edge-coloring theorem yields a
partition into `w₀ ≤ K` (`1 ≤ w₀`) pairwise disjoint matchings. -/
lemma exists_matching_partition_of_orderedEdges (hK : 1 ≤ K)
    {S : Finset (Fin K × Fin K)} (hS : IsOrderedEdgeSet S) :
    ∃ w₀ : ℕ, 1 ≤ w₀ ∧ w₀ ≤ K ∧ ∃ M : Fin w₀ → Finset (Fin K × Fin K),
      (∀ l, IsPairMatching (M l)) ∧ (∀ l, M l ⊆ S) ∧
      (∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (M l₁) (M l₂)) ∧ Finset.univ.biUnion M = S := by
  classical
  let G := orderedEdgesGraph S hS
  have hmax : G.maxDegree ≤ K - 1 := by
    refine G.maxDegree_le_of_forall_degree_le (K - 1) fun v ↦ ?_
    have hlt := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt
    omega
  let w₀ : ℕ := G.maxDegree + 1
  have hw₀_ge : 1 ≤ w₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hw₀_le : w₀ ≤ K := by dsimp [w₀]; omega
  obtain ⟨M, hM⟩ :=
    matchingPartition_of_colorable hS hw₀_ge G.colorable_lineGraph_maxDegree_add_one
  exact ⟨w₀, hw₀_ge, hw₀_le, M, hM⟩

private lemma two_mul_card_le_of_isOrderedEdgeSet {S : Finset (Fin K × Fin K)}
    (hS : IsOrderedEdgeSet S) : 2 * #S ≤ K * (K - 1) := by
  classical
  let Sopp : Finset (Fin K × Fin K) := S.image Prod.swap
  have hdisj : Disjoint S Sopp := by
    rw [Finset.disjoint_left]
    intro p hpS hpO
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hpO
    exact (hS (q.2, q.1) hpS).asymm (hS q hqS)
  have hcard_opp : #Sopp = #S := Finset.card_image_of_injective S fun p q hpq ↦
    Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
  let diag : Finset (Fin K × Fin K) := Finset.univ.image fun i : Fin K ↦ (i, i)
  have hsub : S ∪ Sopp ⊆ Finset.univ \ diag := by
    intro p hp
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ p, ?_⟩
    rw [Finset.mem_image]
    rintro ⟨i, _, hi⟩
    rw [Finset.mem_union] at hp
    rcases hp with hpS | hpO
    · have hlt := hS p hpS; rw [← hi] at hlt; exact lt_irrefl i hlt
    · obtain ⟨q, hqS, hq⟩ := Finset.mem_image.mp hpO
      have h1 : q.2 = i := congrArg Prod.fst (hq.trans hi.symm)
      have h2 : q.1 = i := congrArg Prod.snd (hq.trans hi.symm)
      have hlt := hS q hqS; rw [h1, h2] at hlt; exact lt_irrefl i hlt
  have hdiag_card : #diag = K := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  have hcard_sdiff : #(Finset.univ \ diag) = K * K - K := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, hdiag_card]
  have hcard_le := (Finset.card_le_card hsub).trans_eq hcard_sdiff
  rw [Finset.card_union_of_disjoint hdisj, hcard_opp, ← two_mul] at hcard_le
  have hmul_sub : K * K - K = K * (K - 1) := by
    cases K with
    | zero => simp
    | succ m => simp only [Nat.succ_sub_one]; ring_nf; omega
  exact hmul_sub ▸ hcard_le

/-- Matching-squares combinatorial bound: for `2 ≤ K` and any ordered edge set `S`, there is a
matching `M ⊆ S` with `(#S : ℝ) ≤ (K - 1) * ∑ p ∈ M, ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2`. -/
lemma exists_matching_sq_bound (hK : 2 ≤ K) {S : Finset (Fin K × Fin K)}
    (hS : IsOrderedEdgeSet S) :
    ∃ M ⊆ S, IsPairMatching M ∧
      (#S : ℝ) ≤ ((K : ℝ) - 1) * ∑ p ∈ M, ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2 := by
  classical
  by_cases hSne : S.Nonempty
  · by_cases hK2 : K = 2
    · subst hK2
      refine ⟨S, Finset.Subset.rfl, ⟨hS, fun p hp q hq hpq ↦ ?_⟩, ?_⟩
      · have hp12 := hS p hp; have hq12 := hS q hq
        fin_cases p <;> fin_cases q <;> simp_all
      · obtain ⟨p₀, hp₀⟩ := hSne
        have hp₀12 := hS p₀ hp₀
        have hSeq : S = {p₀} := by
          ext q
          refine ⟨fun hq ↦ ?_, fun hq ↦ (Finset.mem_singleton.mp hq) ▸ hp₀⟩
          have hq12 := hS q hq
          rw [Finset.mem_singleton]
          fin_cases p₀ <;> fin_cases q <;> simp_all
        rw [hSeq, Finset.card_singleton, Finset.sum_singleton]
        fin_cases p₀ <;> simp_all; norm_num
    · by_cases hK3 : K = 3
      · subst hK3
        let p02 : Fin 3 × Fin 3 := (0, 2)
        by_cases h02 : p02 ∈ S
        · refine ⟨{p02}, Finset.singleton_subset_iff.mpr h02,
            isPairMatching_singleton (by decide), ?_⟩
          have h2S : 2 * #S ≤ 6 := two_mul_card_le_of_isOrderedEdgeSet hS
          have hS3 : (#S : ℝ) ≤ 3 := by exact_mod_cast (by omega : #S ≤ 3)
          rw [Finset.sum_singleton]
          norm_num [p02]
          linarith
        · obtain ⟨p₀, hp₀⟩ := hSne
          refine ⟨{p₀}, Finset.singleton_subset_iff.mpr hp₀,
            isPairMatching_singleton (hS p₀ hp₀), ?_⟩
          have hsub : S ⊆ {(0, 1), (1, 2)} := by
            intro q hq
            have hq12 : q.1 < q.2 := hS q hq
            have hne02 : q ≠ p02 := fun h ↦ h02 (h ▸ hq)
            revert hq12 hne02
            fin_cases q <;> decide
          have hS2 : (#S : ℝ) ≤ 2 := by
            exact_mod_cast (Finset.card_le_card hsub).trans_eq
              (by decide : #({((0 : Fin 3), (1 : Fin 3)), (1, 2)} : Finset (Fin 3 × Fin 3)) = 2)
          have hleR : (p₀.1 : ℝ) + 1 ≤ (p₀.2 : ℝ) := by exact_mod_cast hS p₀ hp₀
          have hdiff : (1 : ℝ) ≤ (p₀.2 : ℝ) - (p₀.1 : ℝ) := by linarith
          have hsq : (1 : ℝ) ≤ ((p₀.2 : ℝ) - (p₀.1 : ℝ)) ^ 2 := by nlinarith
          rw [Finset.sum_singleton]; norm_num; linarith
      · have hK4 : 4 ≤ K := by omega
        let G : SimpleGraph (Fin K) := orderedEdgesGraph S hS
        have hmax : G.maxDegree ≤ K - 1 := by
          refine G.maxDegree_le_of_forall_degree_le (K - 1) fun v ↦ ?_
          have hlt := G.degree_lt_card_verts v
          rw [Fintype.card_fin] at hlt
          omega
        by_cases hdeg : G.maxDegree ≤ K - 2
        · have hK1pos : 1 ≤ K - 1 := by omega
          have hcol : G.lineGraph.Colorable (K - 1) := by
            have hc := G.colorable_lineGraph_add_one_of_forall_degree_le (K - 2) fun v ↦
              (G.degree_le_maxDegree v).trans hdeg
            rwa [show K - 2 + 1 = K - 1 by omega] at hc
          obtain ⟨M, hM_match, hM_sub, hM_disj, hM_union⟩ :=
            matchingPartition_of_colorable hS hK1pos hcol
          have hsum_card : ∑ l : Fin (K - 1), #(M l) = #S := by
            rw [← hM_union, Finset.card_biUnion]
            exact fun l₁ _ l₂ _ hne ↦ hM_disj l₁ l₂ hne
          have hex : ∃ l : Fin (K - 1), #S ≤ (K - 1) * #(M l) := by
            by_contra hno
            push Not at hno
            have hsum_lt :
                ∑ l : Fin (K - 1), (K - 1) * #(M l) < ∑ _l : Fin (K - 1), #S :=
              Finset.sum_lt_sum (fun l _ ↦ (hno l).le)
                ⟨⟨0, hK1pos⟩, Finset.mem_univ _, hno ⟨0, hK1pos⟩⟩
            rw [← Finset.mul_sum, hsum_card, Finset.sum_const, Finset.card_fin,
              smul_eq_mul, mul_comm (K - 1) #S] at hsum_lt
            exact (lt_irrefl _) hsum_lt
          obtain ⟨l, hl⟩ := hex
          refine ⟨M l, hM_sub l, hM_match l, ?_⟩
          have hcardR : (#S : ℝ) ≤ ((K : ℝ) - 1) * (#(M l) : ℝ) := by
            have hle' : (#S : ℝ) ≤ ((K - 1 : ℕ) : ℝ) * (#(M l) : ℝ) := by exact_mod_cast hl
            rwa [Nat.cast_sub (by omega), Nat.cast_one] at hle'
          have hsum_sq : (#(M l) : ℝ) ≤ ∑ p ∈ M l, ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2 := by
            calc
              (#(M l) : ℝ) = ∑ _p ∈ M l, (1 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ p ∈ M l, ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2 := Finset.sum_le_sum fun p hp ↦ by
                have hleR : (p.1 : ℝ) + 1 ≤ (p.2 : ℝ) := by exact_mod_cast hS p (hM_sub l hp)
                have h1 : (1 : ℝ) ≤ (p.2 : ℝ) - (p.1 : ℝ) := by linarith
                nlinarith
          have hK1nn : (0 : ℝ) ≤ (K : ℝ) - 1 := by
            have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
            linarith
          exact hcardR.trans (mul_le_mul_of_nonneg_left hsum_sq hK1nn)
        · have hmax_eq : G.maxDegree = K - 1 := by omega
          have hne_fin : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
          obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
          have hv_deg : G.degree v = K - 1 := hv.symm.trans hmax_eq
          have hsub_erase : G.neighborFinset v ⊆ Finset.univ.erase v := by
            intro w hw
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ w⟩
            intro hweq
            rw [hweq] at hw
            exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hw)
          have hcard_erase : #(Finset.univ.erase v) = K - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
          have hne_eq : G.neighborFinset v = Finset.univ.erase v :=
            Finset.eq_of_subset_of_card_le hsub_erase
              (by rw [G.card_neighborFinset_eq_degree, hv_deg, hcard_erase])
          let u : Fin K := if 2 * v.1 ≤ K - 1 then ⟨K - 1, by omega⟩ else ⟨0, by omega⟩
          have huv_ne : u ≠ v := by
            dsimp [u]
            split_ifs with hhalf
            · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
            · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          have hadj : G.Adj v u :=
            (G.mem_neighborFinset v u).mp
              (hne_eq ▸ Finset.mem_erase.mpr ⟨huv_ne, Finset.mem_univ u⟩)
          let p₀ : Fin K × Fin K := if v < u then (v, u) else (u, v)
          have hp₀_lt : p₀.1 < p₀.2 := by
            dsimp [p₀]
            split_ifs with hvu
            · exact hvu
            · exact lt_of_le_of_ne (not_lt.mp hvu) huv_ne
          have hp₀_mem : p₀ ∈ S := by
            rcases hadj with hvu | huv
            · have hlt : v < u := hS (v, u) hvu
              simpa [p₀, hlt] using hvu
            · have hlt : u < v := hS (u, v) huv
              have hnlt : ¬ v < u := not_lt.mpr hlt.le
              simpa [p₀, hnlt] using huv
          refine ⟨{p₀}, Finset.singleton_subset_iff.mpr hp₀_mem,
            isPairMatching_singleton hp₀_lt, ?_⟩
          let dNat : ℕ := p₀.2.1 - p₀.1.1
          have hd_half : K - 1 ≤ 2 * dNat := by
            by_cases hhalf : 2 * v.1 ≤ K - 1
            · have hu_eq : u = ⟨K - 1, by omega⟩ :=
                ite_eq_left_iff.mpr fun h ↦ absurd hhalf h
              have hvu : v < u := Fin.lt_def.mpr (by rw [hu_eq]; dsimp; omega)
              have hp₀_eq : p₀ = (v, u) := ite_eq_left_iff.mpr fun h ↦ absurd hvu h
              dsimp [dNat]
              rw [hp₀_eq, hu_eq]; dsimp; omega
            · have hu_eq : u = ⟨0, by omega⟩ :=
                ite_eq_right_iff.mpr fun h ↦ absurd h hhalf
              have huv : ¬ v < u :=
                not_lt.mpr (Fin.le_def.mpr (by rw [hu_eq]; dsimp; omega))
              have hp₀_eq : p₀ = (u, v) := ite_eq_right_iff.mpr fun h ↦ absurd h huv
              dsimp [dNat]
              rw [hp₀_eq, hu_eq]; dsimp; omega
          have hsq_nat : K ≤ 2 * dNat ^ 2 := by
            have h4d : (K - 1) ^ 2 ≤ 4 * dNat ^ 2 := by nlinarith
            have hK2 : 2 * K < (K - 1) ^ 2 := by zify [show 1 ≤ K by omega]; nlinarith
            omega
          have hS_nat : #S ≤ (K - 1) * dNat ^ 2 := by
            have h2S : 2 * #S ≤ K * (K - 1) := two_mul_card_le_of_isOrderedEdgeSet hS
            have hmul : 2 * #S ≤ 2 * ((K - 1) * dNat ^ 2) := by
              calc
                2 * #S ≤ K * (K - 1) := h2S
                _ ≤ (2 * dNat ^ 2) * (K - 1) := Nat.mul_le_mul_right (K - 1) hsq_nat
                _ = 2 * ((K - 1) * dNat ^ 2) := by ring
            omega
          have hS_real : (#S : ℝ) ≤ ((K : ℝ) - 1) * (dNat : ℝ) ^ 2 := by
            have h' : (#S : ℝ) ≤ ((K - 1 : ℕ) : ℝ) * (dNat : ℝ) ^ 2 := by exact_mod_cast hS_nat
            rwa [Nat.cast_sub (by omega), Nat.cast_one] at h'
          have hd_real : (dNat : ℝ) = (p₀.2 : ℝ) - (p₀.1 : ℝ) := by
            dsimp [dNat]; rw [Nat.cast_sub hp₀_lt.le]
          rw [Finset.sum_singleton, ← hd_real]
          exact hS_real
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    subst hSempty
    exact ⟨∅, Finset.Subset.rfl, isPairMatching_empty, by simp⟩

end MatchingCombinatorics

/-! ### Appendix Lemma 7, single-matching telescoping bound, and inversion bijection -/

section MatchingBounds

private lemma mul_neg_of_pos_mul {a b c : ℝ} (hab : 0 < a * b) (hca : c * a < 0) : c * b < 0 := by
  have h1 : (c * b) * a ^ 2 = (c * a) * (a * b) := by ring
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  nlinarith

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (φ : ι → ℝ)
    (hφ : ∀ i ∈ s, 1 ≤ φ i) : 1 ≤ ∏ i ∈ s, φ i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hφ a (Finset.mem_cons_self _ _))
      (ih fun i hi ↦ hφ i (Finset.mem_cons_of_mem hi))

/-- Conditional matching-partition tail bound given a fixed estimate `θhat` satisfying the
good-gap condition on `S`. -/
lemma prob_mismatch_of_goodGap_le {ΩV : Type*} [MeasurableSpace ΩV]
    (μV : Measure ΩV) [IsProbabilityMeasure μV] {K w₀ : ℕ} (hw₀ : 1 ≤ w₀)
    (θstar : ΩV → Fin K → ℝ) (θhat θ₀ : Fin K → ℝ)
    (S : Finset (Fin K × Fin K)) (M : Fin w₀ → Finset (Fin K × Fin K))
    (hM_sub : ∀ l, M l ⊆ S)
    (hM_disj : ∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (M l₁) (M l₂))
    (hM_union : Finset.univ.biUnion M = S)
    {Δmin : ℝ} (hΔ : 0 < Δmin) (hgap : ∀ p ∈ S, Δmin ≤ |θ₀ p.1 - θ₀ p.2|)
    (hgood : ∀ p ∈ S, |(θhat p.1 - θhat p.2) - (θ₀ p.1 - θ₀ p.2)| < |θ₀ p.1 - θ₀ p.2| / 2)
    (τSq : Fin K → Fin K → ℝ≥0) (τBarSq : ℝ≥0) (hτ : 0 < τBarSq)
    (hB2 : ∀ p ∈ S, HasSubgaussianMGF
      (fun ωV ↦ (θstar ωV p.1 - θstar ωV p.2) - (θ₀ p.1 - θ₀ p.2)) (τSq p.1 p.2) μV)
    (hτle : ∀ p ∈ S, τSq p.1 p.2 ≤ τBarSq)
    (hB3 : ∀ l : Fin w₀, iIndepFun
      (fun (p : M l) ωV ↦ (θstar ωV p.1.1 - θstar ωV p.1.2) - (θ₀ p.1.1 - θ₀ p.1.2)) μV) :
    μV.real {ωV | ∀ p ∈ S, (θstar ωV p.1 - θstar ωV p.2) * (θhat p.1 - θhat p.2) < 0} ≤
      Real.exp (-(Δmin ^ 2 * (#S : ℝ)) / (2 * (w₀ : ℝ) * (τBarSq : ℝ))) := by
  classical
  let δstar : ΩV → Fin K × Fin K → ℝ := fun ωV p ↦
    (θstar ωV p.1 - θstar ωV p.2) - (θ₀ p.1 - θ₀ p.2)
  let sgn : Fin K × Fin K → ℝ := fun p ↦ if 0 < θ₀ p.1 - θ₀ p.2 then 1 else -1
  have hsgn_sq : ∀ p, sgn p ^ 2 = 1 := fun p ↦ by dsimp [sgn]; split_ifs <;> norm_num
  have hgood_mul : ∀ p ∈ S, 0 < (θhat p.1 - θhat p.2) * (θ₀ p.1 - θ₀ p.2) := by
    intro p hp
    have hne : θ₀ p.1 - θ₀ p.2 ≠ 0 := abs_pos.mp (hΔ.trans_le (hgap p hp))
    exact mul_pos_of_abs_sub_lt hne (hgood p hp)
  let E : Set ΩV := {ωV | ∀ p ∈ S, (θstar ωV p.1 - θstar ωV p.2) * (θhat p.1 - θhat p.2) < 0}
  let E' : Set ΩV := {ωV | ∀ p ∈ S, sgn p * δstar ωV p ≤ -Δmin}
  have hE_sub : E ⊆ E' := by
    intro ωV hωV p hp
    have hflip := mul_neg_of_pos_mul (hgood_mul p hp) (hωV p hp)
    have hgp := hgap p hp
    dsimp [sgn, δstar]
    split_ifs with hpos
    · have hstar : θstar ωV p.1 - θstar ωV p.2 < 0 := by nlinarith
      have hΔ0 : Δmin ≤ θ₀ p.1 - θ₀ p.2 := by rwa [abs_of_pos hpos] at hgp
      linarith
    · have hneg : θ₀ p.1 - θ₀ p.2 < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) (abs_pos.mp (hΔ.trans_le hgp))
      have hstar : 0 < θstar ωV p.1 - θstar ωV p.2 := by nlinarith
      have hΔ0 : Δmin ≤ -(θ₀ p.1 - θ₀ p.2) := by rwa [abs_of_neg hneg] at hgp
      linarith
  have hE'_null : NullMeasurableSet E' μV := by
    have hset : E' = ⋂ p ∈ S, (fun ωV ↦ sgn p * δstar ωV p) ⁻¹' Set.Iic (-Δmin) := by
      ext ωV; simp [E']
    rw [hset]
    exact NullMeasurableSet.biInter (Set.to_countable (S : Set (Fin K × Fin K))) fun p hp ↦
      ((hB2 p hp).aemeasurable.const_mul (sgn p)).nullMeasurableSet_preimage measurableSet_Iic
  have hw₀_pos : (0 : ℝ) < (w₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ_pos : (0 : ℝ) < (τBarSq : ℝ) := NNReal.coe_pos.mpr hτ
  let lam : ℝ := Δmin / ((w₀ : ℝ) * (τBarSq : ℝ))
  have hlam_pos : 0 < lam := by positivity
  let f : Fin w₀ → ΩV → ℝ≥0∞ := fun l ωV ↦
    ENNReal.ofReal (∏ p ∈ M l, Real.exp (-((w₀ : ℝ) * lam) * sgn p * δstar ωV p))
  have hf_meas : ∀ l : Fin w₀, AEMeasurable (f l) μV := fun l ↦
    AEMeasurable.ennreal_ofReal (Finset.aemeasurable_fun_prod (M l) fun p hp ↦
      AEMeasurable.exp ((hB2 p (hM_sub l hp)).aemeasurable.const_mul _))
  let C : ℝ := Real.exp (-lam * Δmin * (#S : ℝ))
  have hC_nn : 0 ≤ C := (Real.exp_pos _).le
  have hf_pow : ∀ l ωV,
      (f l ωV) ^ ((1 : ℝ) / (w₀ : ℝ)) =
        ENNReal.ofReal (∏ p ∈ M l, Real.exp (-lam * sgn p * δstar ωV p)) := by
    intro l ωV
    have hprod_nn : 0 ≤ ∏ p ∈ M l, Real.exp (-lam * sgn p * δstar ωV p) :=
      Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hpow_eq :
        ∏ p ∈ M l, Real.exp (-((w₀ : ℝ) * lam) * sgn p * δstar ωV p) =
          (∏ p ∈ M l, Real.exp (-lam * sgn p * δstar ωV p)) ^ w₀ := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp [f]
    rw [hpow_eq, ENNReal.ofReal_pow hprod_nn, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have h1 : (w₀ : ℝ) * ((1 : ℝ) / (w₀ : ℝ)) = 1 := by field_simp
    rw [h1, ENNReal.rpow_one]
  have hind_le : ∀ ωV,
      E'.indicator (fun _ ↦ (1 : ℝ≥0∞)) ωV ≤
        ENNReal.ofReal C * ∏ l : Fin w₀, (f l ωV) ^ ((1 : ℝ) / (w₀ : ℝ)) := by
    intro ωV
    by_cases hωV : ωV ∈ E'
    · rw [Set.indicator_of_mem hωV]
      have hprod_exp :
          ∏ l : Fin w₀, (f l ωV) ^ ((1 : ℝ) / (w₀ : ℝ)) =
            ENNReal.ofReal (∏ p ∈ S, Real.exp (-lam * sgn p * δstar ωV p)) := by
        simp_rw [hf_pow]
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
          (Real.exp_pos _).le]
        congr 1
        rw [← hM_union, Finset.prod_biUnion]
        exact fun l₁ _ l₂ _ hne ↦ hM_disj l₁ l₂ hne
      rw [hprod_exp, ← ENNReal.ofReal_mul hC_nn, ENNReal.one_le_ofReal]
      have hexp_prod :
          C * ∏ p ∈ S, Real.exp (-lam * sgn p * δstar ωV p) =
            ∏ p ∈ S, Real.exp (-lam * (sgn p * δstar ωV p + Δmin)) := by
        have hC_eq : C = ∏ _p ∈ S, Real.exp (-lam * Δmin) := by
          dsimp [C]; rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
        rw [hC_eq, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_prod]
      refine one_le_prod_real S _ fun p hp ↦ ?_
      rw [Real.one_le_exp_iff]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hlam_pos.le) (by linarith [hωV p hp])
    · simp [Set.indicator_of_notMem hωV]
  have hlhs_le :
      μV E' ≤ ENNReal.ofReal C *
        ∏ l : Fin w₀, (∫⁻ ωV, f l ωV ∂μV) ^ ((1 : ℝ) / (w₀ : ℝ)) := by
    calc
      μV E' = ∫⁻ ωV, E'.indicator 1 ωV ∂μV := (lintegral_indicator_one₀ hE'_null).symm
      _ ≤ ∫⁻ ωV, ENNReal.ofReal C * ∏ l : Fin w₀, (f l ωV) ^ ((1 : ℝ) / (w₀ : ℝ)) ∂μV :=
          lintegral_mono hind_le
      _ = ENNReal.ofReal C * ∫⁻ ωV, ∏ l : Fin w₀, (f l ωV) ^ ((1 : ℝ) / (w₀ : ℝ)) ∂μV :=
          lintegral_const_mul'' _
            (Finset.aemeasurable_fun_prod _ fun l _ ↦ (hf_meas l).pow_const _)
      _ ≤ ENNReal.ofReal C * ∏ l : Fin w₀, (∫⁻ ωV, f l ωV ∂μV) ^ ((1 : ℝ) / (w₀ : ℝ)) := by
          gcongr
          refine ENNReal.lintegral_prod_norm_pow_le Finset.univ (fun l _ ↦ hf_meas l) ?_
            fun _ _ ↦ by positivity
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp
  have hfactor : ∀ l : Fin w₀,
      (∫⁻ ωV, f l ωV ∂μV) ^ ((1 : ℝ) / (w₀ : ℝ)) ≤
        ENNReal.ofReal
          (Real.exp ((#(M l) : ℝ) * ((τBarSq : ℝ) * (w₀ : ℝ) * lam ^ 2 / 2))) := by
    intro l
    let X : M l → ΩV → ℝ := fun p ωV ↦ δstar ωV p.1
    have hXm : ∀ p : M l, AEMeasurable (X p) μV :=
      fun p ↦ (hB2 p.1 (hM_sub l p.2)).aemeasurable
    let X' : M l → ΩV → ℝ := fun p ↦ (hXm p).mk (X p)
    have hX'_meas : ∀ p : M l, Measurable (X' p) := fun p ↦ (hXm p).measurable_mk
    have hX'_ae : ∀ p : M l, X p =ᵐ[μV] X' p := fun p ↦ (hXm p).ae_eq_mk
    have hX'_ind : iIndepFun X' μV :=
      Kernel.iIndepFun.congr' (hB3 l) (fun p ↦ by simpa using hX'_ae p)
    let g : M l → ΩV → ℝ≥0∞ := fun p ωV ↦
      ENNReal.ofReal (Real.exp (-((w₀ : ℝ) * lam) * sgn p.1 * X p ωV))
    let g' : M l → ΩV → ℝ≥0∞ := fun p ωV ↦
      ENNReal.ofReal (Real.exp (-((w₀ : ℝ) * lam) * sgn p.1 * X' p ωV))
    have hg'_ind : iIndepFun g' μV :=
      Kernel.iIndepFun.comp hX'_ind
        (fun p x ↦ ENNReal.ofReal (Real.exp (-((w₀ : ℝ) * lam) * sgn p.1 * x)))
        (fun _ ↦ by fun_prop)
    have hg'_meas : ∀ p : M l, Measurable (g' p) := fun p ↦
      Measurable.ennreal_ofReal (Measurable.exp ((hX'_meas p).const_mul _))
    have hf_ae : f l =ᵐ[μV] fun ωV ↦ ∏ p : M l, g' p ωV := by
      filter_upwards [ae_all_iff.mpr hX'_ae] with ωV hωV
      dsimp [f]
      rw [← Finset.prod_coe_sort (M l)]
      have hprod_eq :
          ∏ p : M l, Real.exp (-((w₀ : ℝ) * lam) * sgn p.1 * δstar ωV p.1) =
            ∏ p : M l, Real.exp (-((w₀ : ℝ) * lam) * sgn p.1 * X' p ωV) :=
        Finset.prod_congr rfl fun p _ ↦ by dsimp [X] at hωV; rw [hωV p]
      rw [hprod_eq, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
      dsimp only [g']
      rfl
    have hlint_eq : ∫⁻ ωV, f l ωV ∂μV = ∏ p : M l, ∫⁻ ωV, g p ωV ∂μV := by
      calc
        ∫⁻ ωV, f l ωV ∂μV
          = ∫⁻ ωV, ∏ p : M l, g' p ωV ∂μV := lintegral_congr_ae hf_ae
        _ = ∏ p : M l, ∫⁻ ωV, g' p ωV ∂μV :=
            lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ g' hg'_ind hg'_meas
        _ = ∏ p : M l, ∫⁻ ωV, g p ωV ∂μV :=
            Finset.prod_congr rfl fun p _ ↦ lintegral_congr_ae (by
              filter_upwards [hX'_ae p] with ωV hωV; dsimp [g, g']; rw [hωV])
    have hsingle : ∀ p : M l,
        ∫⁻ ωV, g p ωV ∂μV ≤
          ENNReal.ofReal (Real.exp ((τBarSq : ℝ) * ((w₀ : ℝ) * lam) ^ 2 / 2)) := by
      intro p
      let t : ℝ := -((w₀ : ℝ) * lam) * sgn p.1
      have hint : Integrable (fun ωV ↦ Real.exp (t * X p ωV)) μV :=
        (hB2 p.1 (hM_sub l p.2)).integrable_exp_mul t
      have hnn : 0 ≤ᵐ[μV] fun ωV ↦ Real.exp (t * X p ωV) :=
        Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
      have hof : ∫⁻ ωV, g p ωV ∂μV = ENNReal.ofReal (mgf (X p) μV t) := by
        change ∫⁻ ωV, ENNReal.ofReal (Real.exp (-((w₀ : ℝ) * lam) * sgn p.1 * X p ωV)) ∂μV =
          ENNReal.ofReal (∫ ωV, Real.exp (t * X p ωV) ∂μV)
        rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
      rw [hof]
      refine ENNReal.ofReal_le_ofReal ?_
      have htsq : t ^ 2 = ((w₀ : ℝ) * lam) ^ 2 := by
        dsimp [t]; rw [mul_pow, hsgn_sq p.1, mul_one, neg_sq]
      have hτp : (τSq p.1.1 p.1.2 : ℝ) ≤ (τBarSq : ℝ) := by exact_mod_cast hτle p.1 (hM_sub l p.2)
      refine (hB2 p.1 (hM_sub l p.2)).mgf_le t |>.trans (Real.exp_le_exp.mpr ?_)
      rw [htsq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hτp (sq_nonneg _)) (by norm_num)
    have hprod_le :
        ∫⁻ ωV, f l ωV ∂μV ≤
          ENNReal.ofReal
            (Real.exp ((#(M l) : ℝ) * ((τBarSq : ℝ) * ((w₀ : ℝ) * lam) ^ 2 / 2))) := by
      rw [hlint_eq]
      calc
        ∏ p : M l, ∫⁻ ωV, g p ωV ∂μV
          ≤ ∏ _p : M l, ENNReal.ofReal (Real.exp ((τBarSq : ℝ) * ((w₀ : ℝ) * lam) ^ 2 / 2)) :=
            Finset.prod_le_prod fun p _ ↦ hsingle p
        _ = ENNReal.ofReal
              (Real.exp ((#(M l) : ℝ) * ((τBarSq : ℝ) * ((w₀ : ℝ) * lam) ^ 2 / 2))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe (M l),
              ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    calc
      (∫⁻ ωV, f l ωV ∂μV) ^ ((1 : ℝ) / (w₀ : ℝ))
        ≤ (ENNReal.ofReal
            (Real.exp ((#(M l) : ℝ) * ((τBarSq : ℝ) * ((w₀ : ℝ) * lam) ^ 2 / 2)))) ^
            ((1 : ℝ) / (w₀ : ℝ)) := ENNReal.rpow_le_rpow hprod_le (by positivity)
      _ = ENNReal.ofReal
            ((Real.exp ((#(M l) : ℝ) * ((τBarSq : ℝ) * ((w₀ : ℝ) * lam) ^ 2 / 2))) ^
              ((1 : ℝ) / (w₀ : ℝ))) := ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)
      _ = ENNReal.ofReal
            (Real.exp ((#(M l) : ℝ) * ((τBarSq : ℝ) * (w₀ : ℝ) * lam ^ 2 / 2))) := by
          rw [← Real.exp_mul]; congr 2; field_simp
  have hsum_card : ∑ l : Fin w₀, (#(M l) : ℝ) = (#S : ℝ) := by
    have hnat : ∑ l : Fin w₀, #(M l) = #S := by
      rw [← hM_union, Finset.card_biUnion]
      exact fun l₁ _ l₂ _ hne ↦ hM_disj l₁ l₂ hne
    exact_mod_cast hnat
  have htotal :
      μV E' ≤
        ENNReal.ofReal (Real.exp (-(Δmin ^ 2 * (#S : ℝ)) / (2 * (w₀ : ℝ) * (τBarSq : ℝ)))) := by
    calc
      μV E'
        ≤ ENNReal.ofReal C * ∏ l : Fin w₀, (∫⁻ ωV, f l ωV ∂μV) ^ ((1 : ℝ) / (w₀ : ℝ)) := hlhs_le
      _ ≤ ENNReal.ofReal C * ∏ l : Fin w₀, ENNReal.ofReal
            (Real.exp ((#(M l) : ℝ) * ((τBarSq : ℝ) * (w₀ : ℝ) * lam ^ 2 / 2))) := by
          gcongr with l; exact hfactor l
      _ = ENNReal.ofReal C * ENNReal.ofReal
            (∏ l : Fin w₀,
              Real.exp ((#(M l) : ℝ) * ((τBarSq : ℝ) * (w₀ : ℝ) * lam ^ 2 / 2))) := by
          rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
      _ = ENNReal.ofReal
            (C * Real.exp (∑ l : Fin w₀,
              (#(M l) : ℝ) * ((τBarSq : ℝ) * (w₀ : ℝ) * lam ^ 2 / 2))) := by
          rw [← ENNReal.ofReal_mul hC_nn, Real.exp_sum]
      _ = ENNReal.ofReal
            (Real.exp (-(Δmin ^ 2 * (#S : ℝ)) / (2 * (w₀ : ℝ) * (τBarSq : ℝ)))) := by
          congr 1; dsimp [C]
          rw [← Finset.sum_mul, hsum_card, ← Real.exp_add]
          congr 1; dsimp [lam]; field_simp; ring
  calc
    μV.real E ≤ μV.real E' := measureReal_mono hE_sub
    _ = (μV E').toReal := measureReal_def μV E'
    _ ≤ (ENNReal.ofReal
          (Real.exp (-(Δmin ^ 2 * (#S : ℝ)) / (2 * (w₀ : ℝ) * (τBarSq : ℝ))))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal
    _ = Real.exp (-(Δmin ^ 2 * (#S : ℝ)) / (2 * (w₀ : ℝ) * (τBarSq : ℝ))) :=
        ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- Unconditional product-measure matching-partition tail bound combining the good-gap event
on `μU` with the matching MGF bound on `μV`. -/
lemma prob_mismatch_prod_le {D ΩU ΩV : Type*} [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    (μU : Measure ΩU) (μV : Measure ΩV) [IsProbabilityMeasure μU] [IsProbabilityMeasure μV]
    {K w₀ : ℕ} (hw₀ : 1 ≤ w₀)
    (θstar : ΩV → Fin K → ℝ) (θhat : D → Fin K → ℝ) (d : ΩU → D) (θ₀ : Fin K → ℝ)
    (S : Finset (Fin K × Fin K)) (M : Fin w₀ → Finset (Fin K × Fin K))
    (hM_sub : ∀ l, M l ⊆ S)
    (hM_disj : ∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (M l₁) (M l₂))
    (hM_union : Finset.univ.biUnion M = S)
    {Δmin : ℝ} (hΔ : 0 < Δmin) (hgap : ∀ p ∈ S, Δmin ≤ |θ₀ p.1 - θ₀ p.2|)
    (vSq : Fin K → Fin K → ℝ≥0) (vBarSq : ℝ≥0)
    (hB1 : ∀ p ∈ S, HasSubgaussianMGF
      (fun ωU ↦ (θhat (d ωU) p.1 - θhat (d ωU) p.2) - (θ₀ p.1 - θ₀ p.2)) (vSq p.1 p.2) μU)
    (hvle : ∀ p ∈ S, vSq p.1 p.2 ≤ vBarSq)
    (τSq : Fin K → Fin K → ℝ≥0) (τBarSq : ℝ≥0) (hτ : 0 < τBarSq)
    (hB2 : ∀ p ∈ S, HasSubgaussianMGF
      (fun ωV ↦ (θstar ωV p.1 - θstar ωV p.2) - (θ₀ p.1 - θ₀ p.2)) (τSq p.1 p.2) μV)
    (hτle : ∀ p ∈ S, τSq p.1 p.2 ≤ τBarSq)
    (hB3 : ∀ l : Fin w₀, iIndepFun
      (fun (p : M l) ωV ↦ (θstar ωV p.1.1 - θstar ωV p.1.2) - (θ₀ p.1.1 - θ₀ p.1.2)) μV) :
    (μU.prod μV).real {ω : ΩU × ΩV |
        ∀ p ∈ S, (θstar ω.2 p.1 - θstar ω.2 p.2) * (θhat (d ω.1) p.1 - θhat (d ω.1) p.2) < 0} ≤
      Real.exp (-(Δmin ^ 2 * (#S : ℝ)) / (2 * (w₀ : ℝ) * (τBarSq : ℝ))) +
        (#S : ℝ) * (2 * Real.exp (-(Δmin ^ 2) / (8 * (vBarSq : ℝ)))) := by
  let G : Set ΩU := goodGapSetEvent θhat d θ₀ S
  let E₀ : Set ΩV := {ωV | ∀ p ∈ S, (θstar ωV p.1 - θstar ωV p.2) * (θ₀ p.1 - θ₀ p.2) < 0}
  have hsub :
      {ω : ΩU × ΩV |
        ∀ p ∈ S, (θstar ω.2 p.1 - θstar ω.2 p.2) * (θhat (d ω.1) p.1 - θhat (d ω.1) p.2) < 0} ⊆
        (Set.univ ×ˢ E₀) ∪ (Gᶜ ×ˢ Set.univ) := by
    intro ω hω
    by_cases hG : ω.1 ∈ G
    · left
      refine ⟨Set.mem_univ _, fun p hp ↦ ?_⟩
      have hne : θ₀ p.1 ≠ θ₀ p.2 := sub_ne_zero.mp (abs_pos.mp (hΔ.trans_le (hgap p hp)))
      have hpos := mul_pos_of_mem_goodGapPairEvent hne ((mem_goodGapSetEvent_iff.mp hG) p hp)
      exact mul_neg_of_pos_mul hpos (hω p hp)
    · right; exact ⟨hG, Set.mem_univ _⟩
  have hgood₀ :
      ∀ p ∈ S, |(θ₀ p.1 - θ₀ p.2) - (θ₀ p.1 - θ₀ p.2)| < |θ₀ p.1 - θ₀ p.2| / 2 := by
    intro p hp
    have hΔpos : 0 < |θ₀ p.1 - θ₀ p.2| := hΔ.trans_le (hgap p hp)
    simp only [sub_self, abs_zero]
    linarith
  have hE₀_le := prob_mismatch_of_goodGap_le μV hw₀ θstar θ₀ θ₀ S M hM_sub hM_disj hM_union
    hΔ hgap hgood₀ τSq τBarSq hτ hB2 hτle hB3
  have hGc_le := prob_compl_goodGapSetEvent_le μU θhat d θ₀ S vSq vBarSq hΔ hgap hB1 hvle
  have hprod1 : (μU.prod μV).real (Set.univ ×ˢ E₀) = μV.real E₀ := by
    simp [measureReal_def, Measure.prod_prod]
  have hprod2 : (μU.prod μV).real (Gᶜ ×ˢ Set.univ) = μU.real Gᶜ := by
    simp [measureReal_def, Measure.prod_prod]
  calc
    (μU.prod μV).real {ω : ΩU × ΩV |
        ∀ p ∈ S, (θstar ω.2 p.1 - θstar ω.2 p.2) * (θhat (d ω.1) p.1 - θhat (d ω.1) p.2) < 0}
      ≤ (μU.prod μV).real ((Set.univ ×ˢ E₀) ∪ (Gᶜ ×ˢ Set.univ)) := measureReal_mono hsub
    _ ≤ (μU.prod μV).real (Set.univ ×ˢ E₀) + (μU.prod μV).real (Gᶜ ×ˢ Set.univ) :=
        measureReal_union_le _ _
    _ = μV.real E₀ + μU.real Gᶜ := by rw [hprod1, hprod2]
    _ ≤ Real.exp (-(Δmin ^ 2 * (#S : ℝ)) / (2 * (w₀ : ℝ) * (τBarSq : ℝ))) +
          (#S : ℝ) * (2 * Real.exp (-(Δmin ^ 2) / (8 * (vBarSq : ℝ)))) :=
        add_le_add hE₀_le hGc_le

/-- Telescoping lower bound on sorted true-parameter gaps from adjacent-step gaps. -/
lemma telescoping_gap_le_of_adj {K : ℕ} {θ₀ : Fin K → ℝ} {σ₀ : Equiv.Perm (Fin K)}
    {Δmin : ℝ} (hadj : ∀ i j : Fin K, i.1 + 1 = j.1 → Δmin ≤ θ₀ (σ₀ j) - θ₀ (σ₀ i))
    {i j : Fin K} (hij : i ≤ j) :
    ((j : ℝ) - (i : ℝ)) * Δmin ≤ θ₀ (σ₀ j) - θ₀ (σ₀ i) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (i : ℕ) ≤ (j : ℕ) from hij)
  induction d generalizing j with
  | zero =>
    have hij' : i = j := Fin.ext (by omega)
    subst hij'; simp
  | succ d ih =>
    let m : Fin K := ⟨i.1 + d, by omega⟩
    have him : i ≤ m := Fin.mk_le_mk.mpr (by omega)
    have hIH := ih him (by dsimp [m])
    have hstep : Δmin ≤ θ₀ (σ₀ j) - θ₀ (σ₀ m) := hadj m j (by dsimp [m]; omega)
    have hcast : (j : ℝ) - (i : ℝ) = ((m : ℝ) - (i : ℝ)) + 1 := by
      have hm1 : (j : ℕ) = (m : ℕ) + 1 := by dsimp [m]; omega
      rw [hm1, Nat.cast_add, Nat.cast_one]; ring
    rw [hcast]
    linarith

/-- Adjacent positive gaps imply strict monotonicity of `θ₀ ∘ σ₀`. -/
lemma strictMono_of_adj_gap {K : ℕ} {θ₀ : Fin K → ℝ} {σ₀ : Equiv.Perm (Fin K)}
    {Δmin : ℝ} (hΔ : 0 < Δmin)
    (hadj : ∀ i j : Fin K, i.1 + 1 = j.1 → Δmin ≤ θ₀ (σ₀ j) - θ₀ (σ₀ i)) :
    StrictMono (θ₀ ∘ σ₀) := by
  intro i j hij
  have hle := telescoping_gap_le_of_adj hadj hij.le
  have hdiff : 0 < (j : ℝ) - (i : ℝ) := by
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith
  have hpos : 0 < ((j : ℝ) - (i : ℝ)) * Δmin := mul_pos hdiff hΔ
  dsimp [Function.comp]
  linarith

/-- Single-matching telescoping-gap bound: on a single vertex-disjoint ordered matching `M` in the
`σ₀`-sorted basis, `(B2)` and `(B3)` yield the direct exponential bound without any Hölder
factor `w₀`. -/
lemma prob_mismatch_single_matching_telescoping_le {ΩV : Type*} [MeasurableSpace ΩV]
    (μV : Measure ΩV) [IsProbabilityMeasure μV] {K : ℕ}
    (θstar : ΩV → Fin K → ℝ) (θ₀ : Fin K → ℝ) (σ₀ : Equiv.Perm (Fin K))
    (M : Finset (Fin K × Fin K)) (hM : IsOrderedEdgeSet M)
    {Δmin : ℝ} (hΔ : 0 < Δmin)
    (hadj : ∀ i j : Fin K, i.1 + 1 = j.1 → Δmin ≤ θ₀ (σ₀ j) - θ₀ (σ₀ i))
    (τSq : Fin K → Fin K → ℝ≥0) (τBarSq : ℝ≥0) (hτ : 0 < τBarSq)
    (hB2 : ∀ p ∈ M, HasSubgaussianMGF
      (fun ωV ↦ (θstar ωV (σ₀ p.1) - θstar ωV (σ₀ p.2)) -
        (θ₀ (σ₀ p.1) - θ₀ (σ₀ p.2))) (τSq (σ₀ p.1) (σ₀ p.2)) μV)
    (hτle : ∀ p ∈ M, τSq (σ₀ p.1) (σ₀ p.2) ≤ τBarSq)
    (hB3 : iIndepFun
      (fun (p : M) ωV ↦
        (θstar ωV (σ₀ p.1.1) - θstar ωV (σ₀ p.1.2)) -
          (θ₀ (σ₀ p.1.1) - θ₀ (σ₀ p.1.2))) μV) :
    μV.real {ωV | ∀ p ∈ M,
        (θstar ωV (σ₀ p.1) - θstar ωV (σ₀ p.2)) * (θ₀ (σ₀ p.1) - θ₀ (σ₀ p.2)) < 0} ≤
      Real.exp (-(Δmin ^ 2 / (2 * (τBarSq : ℝ))) *
        ∑ p ∈ M, ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2) := by
  let δ : M → ΩV → ℝ := fun p ωV ↦
    (θstar ωV (σ₀ p.1.1) - θstar ωV (σ₀ p.1.2)) - (θ₀ (σ₀ p.1.1) - θ₀ (σ₀ p.1.2))
  let gap : M → ℝ := fun p ↦ ((p.1.2 : ℝ) - (p.1.1 : ℝ)) * Δmin
  have hgap_pos : ∀ p : M, 0 < gap p := fun p ↦
    mul_pos (sub_pos.mpr (Nat.cast_lt.mpr (hM p.1 p.2))) hΔ
  have htele : ∀ p : M, gap p ≤ θ₀ (σ₀ p.1.2) - θ₀ (σ₀ p.1.1) :=
    fun p ↦ telescoping_gap_le_of_adj hadj (hM p.1 p.2).le
  have hsub :
      {ωV | ∀ p ∈ M,
          (θstar ωV (σ₀ p.1) - θstar ωV (σ₀ p.2)) * (θ₀ (σ₀ p.1) - θ₀ (σ₀ p.2)) < 0} ⊆
        ⋂ p : M, δ p ⁻¹' Set.Ici (gap p) := by
    intro ωV hωV
    rw [Set.mem_iInter]
    intro p
    have hpflip := hωV p.1 p.2
    have hgap0 : 0 < θ₀ (σ₀ p.1.2) - θ₀ (σ₀ p.1.1) := (hgap_pos p).trans_le (htele p)
    have hstar : 0 < θstar ωV (σ₀ p.1.1) - θstar ωV (σ₀ p.1.2) := by nlinarith
    change gap p ≤ δ p ωV
    dsimp [δ]
    linarith [htele p]
  have hmeas_inter :
      μV (⋂ p : M, δ p ⁻¹' Set.Ici (gap p)) = ∏ p : M, μV (δ p ⁻¹' Set.Ici (gap p)) :=
    hB3.meas_iInter fun p ↦ ⟨Set.Ici (gap p), measurableSet_Ici, rfl⟩
  have hreal_inter :
      μV.real (⋂ p : M, δ p ⁻¹' Set.Ici (gap p)) = ∏ p : M, μV.real {ωV | gap p ≤ δ p ωV} := by
    rw [measureReal_def μV _, hmeas_inter, ENNReal.toReal_prod]
    rfl
  have hτpos : (0 : ℝ) < (τBarSq : ℝ) := NNReal.coe_pos.mpr hτ
  have hterm : ∀ p : M,
      μV.real {ωV | gap p ≤ δ p ωV} ≤ Real.exp (-(gap p) ^ 2 / (2 * (τBarSq : ℝ))) := by
    intro p
    by_cases hp0 : τSq (σ₀ p.1.1) (σ₀ p.1.2) = 0
    · have hae : δ p =ᵐ[μV] 0 := (hp0 ▸ hB2 p.1 p.2).ae_eq_zero_of_hasSubgaussianMGF_zero
      have hsub_null : {ωV | gap p ≤ δ p ωV} ⊆ {ωV | δ p ωV ≠ 0} := by
        intro ωV hωV h0
        simp only [Set.mem_ofPred_eq, h0] at hωV
        linarith [hgap_pos p]
      rw [measureReal_def μV _, measure_mono_null hsub_null (ae_iff.mp hae), ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
    · have hτp_pos : (0 : ℝ) < (τSq (σ₀ p.1.1) (σ₀ p.1.2) : ℝ) :=
        NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp0)
      have hτp_le : (τSq (σ₀ p.1.1) (σ₀ p.1.2) : ℝ) ≤ (τBarSq : ℝ) := by
        exact_mod_cast hτle p.1 p.2
      have hchern := (hB2 p.1 p.2).measure_ge_le (hgap_pos p).le
      refine hchern.trans (Real.exp_le_exp.mpr ?_)
      have hdiv :
          (gap p) ^ 2 / (2 * (τBarSq : ℝ)) ≤
            (gap p) ^ 2 / (2 * (τSq (σ₀ p.1.1) (σ₀ p.1.2) : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      rw [neg_div, neg_div]
      exact neg_le_neg hdiv
  calc
    μV.real {ωV | ∀ p ∈ M,
        (θstar ωV (σ₀ p.1) - θstar ωV (σ₀ p.2)) * (θ₀ (σ₀ p.1) - θ₀ (σ₀ p.2)) < 0}
      ≤ μV.real (⋂ p : M, δ p ⁻¹' Set.Ici (gap p)) := measureReal_mono hsub
    _ = ∏ p : M, μV.real {ωV | gap p ≤ δ p ωV} := hreal_inter
    _ ≤ ∏ p : M, Real.exp (-(gap p) ^ 2 / (2 * (τBarSq : ℝ))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun p _ ↦ hterm p
    _ = Real.exp (∑ p : M, -(gap p) ^ 2 / (2 * (τBarSq : ℝ))) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(Δmin ^ 2 / (2 * (τBarSq : ℝ))) *
          ∑ p ∈ M, ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2) := by
        congr 1
        dsimp [gap]
        have hsum_coe :
            ∑ p ∈ M.attach, -(((p.1.2 : ℝ) - (p.1.1 : ℝ)) * Δmin) ^ 2 / (2 * (τBarSq : ℝ)) =
              ∑ p ∈ M, -(((p.2 : ℝ) - (p.1 : ℝ)) * Δmin) ^ 2 / (2 * (τBarSq : ℝ)) :=
          Finset.sum_attach M fun p ↦ -(((p.2 : ℝ) - (p.1 : ℝ)) * Δmin) ^ 2 / (2 * (τBarSq : ℝ))
        rw [hsum_coe, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        ring

end MatchingBounds

/-! ### Permutation mismatch and inversion bijection -/

section InversionBijection

/-- True-parameter inversion set `{(i, j) | i < j ∧ (θ₀ i - θ₀ j) * (R i - R j) < 0}`. -/
noncomputable def inversionSet {K : ℕ} (θ₀ : Fin K → ℝ) (R : Fin K → ℕ) :
    Finset (Fin K × Fin K) :=
  @Finset.filter (Fin K × Fin K)
    (fun p : Fin K × Fin K ↦ p.1 < p.2 ∧ (θ₀ p.1 - θ₀ p.2) * ((R p.1 : ℝ) - R p.2) < 0)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `inversionSet`. -/
lemma inversionSet_def {K : ℕ} (θ₀ : Fin K → ℝ) (R : Fin K → ℕ)
    [DecidablePred fun p : Fin K × Fin K ↦
      p.1 < p.2 ∧ (θ₀ p.1 - θ₀ p.2) * ((R p.1 : ℝ) - R p.2) < 0] :
    inversionSet θ₀ R =
      Finset.univ.filter fun p : Fin K × Fin K ↦
        p.1 < p.2 ∧ (θ₀ p.1 - θ₀ p.2) * ((R p.1 : ℝ) - R p.2) < 0 :=
  congrArg (fun inst ↦ @Finset.filter _ _ inst Finset.univ)
    (funext fun _ ↦ Subsingleton.elim _ _)

/-- Membership characterization for `inversionSet`. -/
@[simp, grind =]
lemma mem_inversionSet_iff {K : ℕ} {θ₀ : Fin K → ℝ} {R : Fin K → ℕ} {p : Fin K × Fin K} :
    p ∈ inversionSet θ₀ R ↔
      p.1 < p.2 ∧ (θ₀ p.1 - θ₀ p.2) * ((R p.1 : ℝ) - R p.2) < 0 := by
  classical
  simp [inversionSet_def]

/-- Every `inversionSet` is an ordered edge set. -/
lemma isOrderedEdgeSet_inversionSet {K : ℕ} (θ₀ : Fin K → ℝ) (R : Fin K → ℕ) :
    IsOrderedEdgeSet (inversionSet θ₀ R) :=
  fun _ hp ↦ (mem_inversionSet_iff.mp hp).1

/-- Inversion set of `R` in the sorted basis `σ₀`: `{(i, j) | i < j ∧ R (σ₀ j) < R (σ₀ i)}`. -/
def sortedInversionSet {K : ℕ} (σ₀ : Equiv.Perm (Fin K)) (R : Fin K → ℕ) :
    Finset (Fin K × Fin K) :=
  Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2 ∧ R (σ₀ p.2) < R (σ₀ p.1)

/-- Definitional expansion of `sortedInversionSet`. -/
lemma sortedInversionSet_def {K : ℕ} (σ₀ : Equiv.Perm (Fin K)) (R : Fin K → ℕ) :
    sortedInversionSet σ₀ R =
      Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2 ∧ R (σ₀ p.2) < R (σ₀ p.1) := by rfl

/-- Membership characterization for `sortedInversionSet`. -/
@[simp, grind =]
lemma mem_sortedInversionSet_iff {K : ℕ} {σ₀ : Equiv.Perm (Fin K)} {R : Fin K → ℕ}
    {p : Fin K × Fin K} :
    p ∈ sortedInversionSet σ₀ R ↔ p.1 < p.2 ∧ R (σ₀ p.2) < R (σ₀ p.1) := by
  simp [sortedInversionSet_def]

/-- Every `sortedInversionSet` is an ordered edge set. -/
lemma isOrderedEdgeSet_sortedInversionSet {K : ℕ} (σ₀ : Equiv.Perm (Fin K)) (R : Fin K → ℕ) :
    IsOrderedEdgeSet (sortedInversionSet σ₀ R) :=
  fun _ hp ↦ (mem_sortedInversionSet_iff.mp hp).1

private lemma injOn_unordered_pair_map {K : ℕ} (τ : Fin K → Fin K) (hτ : Function.Injective τ)
    {S : Set (Fin K × Fin K)} (hS : ∀ p ∈ S, p.1 < p.2) :
    Set.InjOn
      (fun p : Fin K × Fin K ↦ if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1)) S := by
  intro p hp q hq heq
  dsimp only at heq
  split_ifs at heq with hp' hq'
  · exact Prod.ext (hτ (congrArg Prod.fst heq)) (hτ (congrArg Prod.snd heq))
  · have h1 : p.1 = q.2 := hτ (congrArg Prod.fst heq)
    have h2 : p.2 = q.1 := hτ (congrArg Prod.snd heq)
    exact False.elim ((h1 ▸ hS p hp).asymm (h2 ▸ hS q hq))
  · have h1 : p.2 = q.1 := hτ (congrArg Prod.fst heq)
    have h2 : p.1 = q.2 := hτ (congrArg Prod.snd heq)
    exact False.elim ((h1 ▸ hS p hp).asymm (h2 ▸ hS q hq))
  · exact Prod.ext (hτ (congrArg Prod.snd heq)) (hτ (congrArg Prod.fst heq))

/-- Whenever `θ₀ ∘ σ₀` is strictly monotone, `#(inversionSet θ₀ R) = #(sortedInversionSet σ₀ R)`.
-/
lemma card_inversionSet_eq_card_sortedInversionSet {K : ℕ} (θ₀ : Fin K → ℝ)
    (σ₀ : Equiv.Perm (Fin K)) (hσ₀ : StrictMono (θ₀ ∘ σ₀)) (R : Fin K → ℕ) :
    #(inversionSet θ₀ R) = #(sortedInversionSet σ₀ R) := by
  classical
  symm
  let f : Fin K × Fin K → Fin K × Fin K := fun p ↦
    if σ₀ p.1 < σ₀ p.2 then (σ₀ p.1, σ₀ p.2) else (σ₀ p.2, σ₀ p.1)
  have hinj := injOn_unordered_pair_map σ₀ σ₀.injective
    (fun p (hp : p ∈ (sortedInversionSet σ₀ R : Set (Fin K × Fin K))) ↦
      (mem_sortedInversionSet_iff.mp hp).1)
  refine Finset.card_bij (fun p _ ↦ f p) ?_ (fun p hp q hq heq ↦ hinj hp hq heq) ?_
  · intro p hp
    rw [mem_sortedInversionSet_iff] at hp
    have hmul : (θ₀ (σ₀ p.1) - θ₀ (σ₀ p.2)) * ((R (σ₀ p.1) : ℝ) - R (σ₀ p.2)) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr (hσ₀ hp.1)) (sub_pos.mpr (Nat.cast_lt.mpr hp.2))
    have hne : σ₀ p.1 ≠ σ₀ p.2 := fun heq ↦ hp.1.ne (σ₀.injective heq)
    rw [mem_inversionSet_iff]
    dsimp [f]
    split_ifs with hlt
    · exact ⟨hlt, hmul⟩
    · refine ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, ?_⟩
      have hswap :
          (θ₀ (σ₀ p.2) - θ₀ (σ₀ p.1)) * ((R (σ₀ p.2) : ℝ) - R (σ₀ p.1)) =
            (θ₀ (σ₀ p.1) - θ₀ (σ₀ p.2)) * ((R (σ₀ p.1) : ℝ) - R (σ₀ p.2)) := by ring
      rwa [hswap]
  · intro q hq
    rw [mem_inversionSet_iff] at hq
    let i : Fin K := σ₀.symm q.1
    let j : Fin K := σ₀.symm q.2
    have hij_ne : i ≠ j := fun heq ↦ hq.1.ne (by simpa [i, j] using congrArg σ₀ heq)
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · have hθ : θ₀ q.1 < θ₀ q.2 := by simpa [i, j] using hσ₀ hij
      have hR : R q.2 < R q.1 := by exact_mod_cast (by nlinarith [hq.2] : (R q.2 : ℝ) < R q.1)
      refine ⟨(i, j), mem_sortedInversionSet_iff.mpr ⟨hij, by simpa [i, j] using hR⟩, ?_⟩
      dsimp [f, i, j]; simp [hq.1]
    · have hθ : θ₀ q.2 < θ₀ q.1 := by simpa [i, j] using hσ₀ hji
      have hR : R q.1 < R q.2 := by exact_mod_cast (by nlinarith [hq.2] : (R q.1 : ℝ) < R q.2)
      refine ⟨(j, i), mem_sortedInversionSet_iff.mpr ⟨hji, by simpa [i, j] using hR⟩, ?_⟩
      dsimp [f, i, j]
      have hnlt : ¬ q.2 < q.1 := not_lt.mpr hq.1.le
      simp [hnlt]

private lemma card_pairFilter_le_of_monotone_strictMono {K : ℕ}
    {θ₁ θ₂ : Fin K → ℝ} {σ₁ σ₂ : Equiv.Perm (Fin K)}
    (h₁ : Monotone (θ₁ ∘ σ₁)) (h₂ : StrictMono (θ₂ ∘ σ₂))
    {R₁ R₂ : Fin K → ℕ} (hR : ∀ k, R₁ (σ₁ k) = R₂ (σ₂ k)) :
    #(Finset.univ.filter fun p : Fin K × Fin K ↦
        p.1 < p.2 ∧ (θ₁ p.1 - θ₁ p.2) * ((R₁ p.1 : ℝ) - R₁ p.2) < 0) ≤
      #(Finset.univ.filter fun q : Fin K × Fin K ↦
        q.1 < q.2 ∧ (θ₂ q.1 - θ₂ q.2) * ((R₂ q.1 : ℝ) - R₂ q.2) < 0) := by
  classical
  let τ : Fin K → Fin K := fun k ↦ σ₂ (σ₁.symm k)
  have hτ_inj : Function.Injective τ := σ₂.injective.comp σ₁.symm.injective
  let f : Fin K × Fin K → Fin K × Fin K := fun p ↦
    if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    let i₀ := σ₁.symm p.1
    let j₀ := σ₁.symm p.2
    let u := τ p.1
    let v := τ p.2
    have hij_ne : i₀ ≠ j₀ := fun heq ↦ hp.1.ne (by simpa [i₀, j₀] using congrArg σ₁ heq)
    have huv_ne : u ≠ v := fun heq ↦ hp.1.ne (hτ_inj heq)
    have hmul₁ : (θ₁ (σ₁ i₀) - θ₁ (σ₁ j₀)) * ((R₂ u : ℝ) - R₂ v) < 0 := by
      have hRu : R₁ p.1 = R₂ u := by simpa [i₀, u, τ] using hR i₀
      have hRv : R₁ p.2 = R₂ v := by simpa [j₀, v, τ] using hR j₀
      simpa [i₀, j₀, hRu, hRv] using hp.2
    have hmul₂ : (θ₂ u - θ₂ v) * ((R₂ u : ℝ) - R₂ v) < 0 := by
      rcases lt_or_gt_of_ne hij_ne with hij | hji
      · have hlt₁ : θ₁ (σ₁ i₀) < θ₁ (σ₁ j₀) := lt_of_le_of_ne (h₁ hij.le) fun heq ↦ by
          rw [heq, sub_self, zero_mul] at hmul₁; exact lt_irrefl 0 hmul₁
        have hR' : (R₂ v : ℝ) < (R₂ u : ℝ) := by nlinarith
        exact mul_neg_of_neg_of_pos (sub_neg.mpr (h₂ hij)) (sub_pos.mpr hR')
      · have hlt₁ : θ₁ (σ₁ j₀) < θ₁ (σ₁ i₀) := lt_of_le_of_ne (h₁ hji.le) fun heq ↦ by
          rw [heq, sub_self, zero_mul] at hmul₁; exact lt_irrefl 0 hmul₁
        have hR' : (R₂ u : ℝ) < (R₂ v : ℝ) := by nlinarith
        exact mul_neg_of_pos_of_neg (sub_pos.mpr (h₂ hji)) (sub_neg.mpr hR')
    dsimp [f, u, v]
    split_ifs with huv
    · exact ⟨huv, hmul₂⟩
    · refine ⟨lt_of_le_of_ne (not_lt.mp huv) huv_ne.symm, ?_⟩
      have hswap : (θ₂ v - θ₂ u) * ((R₂ v : ℝ) - R₂ u) = (θ₂ u - θ₂ v) * ((R₂ u : ℝ) - R₂ v) := by
        ring
      rwa [hswap]
  · exact injOn_unordered_pair_map τ hτ_inj
      (fun p (hp : p ∈ _) ↦ (Finset.mem_filter.mp hp).2.1)

/-- Permutation mismatch/inversion bijection for `rankPermFinset K`: given `θ₀` sorted strictly
monotonically by `σ₀` and any `θhat d`, there is a bijection `e : (Fin K → ℕ) ≃ (Fin K → ℕ)`
preserving `rankPermFinset K` such that `#(mismatchSet θhat d (e R)) ≤ #(inversionSet θ₀ R)`
(with equality when `θhat d` is injective). -/
lemma exists_equiv_card_mismatchSet_le_of_strictMono {D : Type*} {K : ℕ}
    (θ₀ : Fin K → ℝ) (σ₀ : Equiv.Perm (Fin K)) (hσ₀ : StrictMono (θ₀ ∘ σ₀))
    (θhat : D → Fin K → ℝ) (d : D) :
    ∃ e : (Fin K → ℕ) ≃ (Fin K → ℕ),
      (∀ R, e R ∈ rankPermFinset K ↔ R ∈ rankPermFinset K) ∧
      (∀ R, #(mismatchSet θhat d (e R)) ≤ #(inversionSet θ₀ R)) ∧
      (Function.Injective (θhat d) →
        ∀ R, #(mismatchSet θhat d (e R)) = #(inversionSet θ₀ R)) := by
  classical
  let σhat : Equiv.Perm (Fin K) := Tuple.sort (θhat d)
  have hmono : Monotone (θhat d ∘ σhat) := Tuple.monotone_sort (θhat d)
  let e : (Fin K → ℕ) ≃ (Fin K → ℕ) :=
    { toFun := fun R k ↦ R (σ₀ (σhat.symm k))
      invFun := fun R k ↦ R (σhat (σ₀.symm k))
      left_inv := fun R ↦ by ext k; simp
      right_inv := fun R ↦ by ext k; simp }
  have hR_rel : ∀ R k, (e R) (σhat k) = R (σ₀ k) := fun R k ↦ by simp [e]
  have hle_fn : ∀ R, #(mismatchSet θhat d (e R)) ≤ #(inversionSet θ₀ R) := fun R ↦ by
    rw [mismatchSet_def, inversionSet_def]
    exact card_pairFilter_le_of_monotone_strictMono hmono hσ₀ (hR_rel R)
  refine ⟨e, ?_, hle_fn, ?_⟩
  · intro R
    simp only [mem_rankPermFinset_iff, isRankPerm_iff]
    constructor
    · rintro ⟨π, hπ⟩
      refine ⟨σ₀.symm.trans (σhat.trans π), fun k ↦ ?_⟩
      simpa [e] using hπ (σhat (σ₀.symm k))
    · rintro ⟨π, hπ⟩
      refine ⟨σhat.symm.trans (σ₀.trans π), fun k ↦ ?_⟩
      simpa [e] using hπ (σ₀ (σhat.symm k))
  · intro hinj R
    have hstrict_hat : StrictMono (θhat d ∘ σhat) :=
      hmono.strictMono_of_injective (hinj.comp σhat.injective)
    have hge : #(inversionSet θ₀ R) ≤ #(mismatchSet θhat d (e R)) := by
      rw [mismatchSet_def, inversionSet_def]
      exact card_pairFilter_le_of_monotone_strictMono hσ₀.monotone hstrict_hat
        (fun k ↦ (hR_rel R k).symm)
    exact le_antisymm (hle_fn R) hge

/-- Permutation mismatch/inversion bijection for any injective score vector `θ₀`. -/
lemma exists_equiv_card_mismatchSet_le {D : Type*} {K : ℕ}
    (θ₀ : Fin K → ℝ) (hinj : Function.Injective θ₀) (θhat : D → Fin K → ℝ) (d : D) :
    ∃ e : (Fin K → ℕ) ≃ (Fin K → ℕ),
      (∀ R, e R ∈ rankPermFinset K ↔ R ∈ rankPermFinset K) ∧
      (∀ R, #(mismatchSet θhat d (e R)) ≤ #(inversionSet θ₀ R)) ∧
      (Function.Injective (θhat d) →
        ∀ R, #(mismatchSet θhat d (e R)) = #(inversionSet θ₀ R)) := by
  classical
  let σ₀ : Equiv.Perm (Fin K) := Tuple.sort θ₀
  have hσ₀ : StrictMono (θ₀ ∘ σ₀) :=
    (Tuple.monotone_sort θ₀).strictMono_of_injective (hinj.comp σ₀.injective)
  exact exists_equiv_card_mismatchSet_le_of_strictMono θ₀ σ₀ hσ₀ θhat d

end InversionBijection

end Papers.arxiv_2512_00316
