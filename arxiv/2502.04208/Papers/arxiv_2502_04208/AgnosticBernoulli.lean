module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Grünwald, Wouter M. Koolen,
   "Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient",
   arXiv:2502.04208, https://arxiv.org/abs/2502.04208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04208.AgnosticBernoulliMLR
public import Mathlib.Probability.ProductMeasure

/-!
# Label-Agnostic Bernoulli Sequential Test Supermartingales

This module completes Appendix B.3 ("Label Agnostic Bernoulli", Eq. (13))
of Grünwald and Koolen (`arXiv:2502.04208v2`) under standard Lean axioms, building on the
coarsening, mixed partial derivative, and monotone likelihood ratio results in
`Papers.arxiv_2502_04208.AgnosticBernoulliMLR`:

1. **Sequential coarsened Bernoulli model and likelihood ratio**: `bernoulliBoolMeasure`,
   `bernoulliSeqMeasure`, `agnosticStepMeasure`, `agnosticStepSupp`, `agnosticCondPMF`,
   `agnosticLikelihoodRatio`, and `jointLR_agnosticCondPMF_succ`.
2. **Sufficiency and coordinate density law**: `hasElementaryCondDensities_agnosticBernoulli`,
   `hasNeymanFisherSufficiency_agnosticBernoulli`, `hasCoordinateDensityLaw_agnosticBernoulli`,
   and their reversed-parameter counterparts under `η = 1 - θ`.
3. **One-sided test supermartingales in both directions**: application of `MainTheorem` (together
   with boundary extensions at `θ = 1`) for both `1 / 2 ≤ θ ≤ θ₀ ≤ θPlus ≤ 1` and
   `1 / 2 ≤ θPlus ≤ θ₀ ≤ θ ≤ 1`.

## Main declarations

- `Papers.arxiv_2502_04208.bernoulliBoolMeasure`,
  `Papers.arxiv_2502_04208.bernoulliSeqMeasure`,
  `Papers.arxiv_2502_04208.agnosticStepMeasure`,
  `Papers.arxiv_2502_04208.agnosticStepSupp`,
  `Papers.arxiv_2502_04208.agnosticCondPMF`,
  `Papers.arxiv_2502_04208.agnosticLikelihoodRatio`.
- `Papers.arxiv_2502_04208.jointLR_agnosticCondPMF_succ`,
  `Papers.arxiv_2502_04208.hasElementaryCondDensities_agnosticBernoulli`,
  `Papers.arxiv_2502_04208.hasNeymanFisherSufficiency_agnosticBernoulli`,
  `Papers.arxiv_2502_04208.hasCoordinateDensityLaw_agnosticBernoulli`,
  `Papers.arxiv_2502_04208.hasCoordinateDensityLaw_agnosticBernoulli_one_sub`,
  `Papers.arxiv_2502_04208.isTestSupermartingale_jointLRProcess_agnosticBernoulli_of_le`,
  `Papers.arxiv_2502_04208.isTestSupermartingale_prodCondStatLRProcess_agnosticBernoulli_of_le`,
  `Papers.arxiv_2502_04208.isTestSupermartingale_jointLRProcess_agnosticBernoulli_of_ge`,
  `Papers.arxiv_2502_04208.isTestSupermartingale_prodCondStatLRProcess_agnosticBernoulli_of_ge`.

## Source correspondence

From `arxivsubmission.tex` (`arXiv:2502.04208v2`, Appendix B.3):

- Likelihood ratio Eq. (13) (`\label{eq:agnostic.bernoulli}`): `agnosticLikelihoodRatio`,
  `jointLR_agnosticCondPMF_succ`.
- One-sided supermartingale conclusions for `1 / 2 ≤ θ ≤ θ₀ ≤ θPlus ≤ 1` and
  `1 / 2 ≤ θPlus ≤ θ₀ ≤ θ ≤ 1`:
  `isTestSupermartingale_jointLRProcess_agnosticBernoulli_of_le`,
  `isTestSupermartingale_prodCondStatLRProcess_agnosticBernoulli_of_le`,
  `isTestSupermartingale_jointLRProcess_agnosticBernoulli_of_ge`,
  `isTestSupermartingale_prodCondStatLRProcess_agnosticBernoulli_of_ge`.
-/

public section

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_04208

section SequentialModelAndSupermartingales

/-- Single-coordinate `Bernoulli(θ)` probability measure on `Bool` for `θ ∈ [0, 1]`. -/
@[expose] noncomputable def bernoulliBoolMeasure (θ : ℝ) : Measure Bool :=
  ENNReal.ofReal θ • Measure.dirac true + ENNReal.ofReal (1 - θ) • Measure.dirac false

lemma isProbabilityMeasure_bernoulliBoolMeasure {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure θ) :=
  ⟨by simp [bernoulliBoolMeasure, add_apply, smul_apply,
    ← ENNReal.ofReal_add hθ.1 (sub_nonneg.2 hθ.2)]⟩

lemma bernoulliBoolMeasure_singleton (θ : ℝ) (b : Bool) :
    bernoulliBoolMeasure θ {b} = ENNReal.ofReal (if b then θ else 1 - θ) := by
  rw [bernoulliBoolMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul, smul_eq_mul]
  cases b <;> simp

/-- Infinite i.i.d. `Bernoulli(θ)` product measure on `ℕ → Bool`. -/
@[expose] noncomputable def bernoulliSeqMeasure (θ : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliBoolMeasure θ

lemma isProbabilityMeasure_bernoulliSeqMeasure {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliSeqMeasure θ) := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure θ) :=
    isProbabilityMeasure_bernoulliBoolMeasure hθ
  unfold bernoulliSeqMeasure; infer_instance

/-- Stepwise counting reference measure on `Bool`. -/
@[expose] noncomputable def agnosticStepMeasure (_ : ℕ) : Measure Bool := Measure.count

/-- One-step conditional support forcing `U_0 = true` and allowing any `U_{n+1} ∈ {false, true}`
thereafter. -/
@[expose] def agnosticStepSupp : ∀ n, (∀ _i : Fin n, Bool) → Set Bool
  | 0 => fun _ ↦ {true}
  | _ + 1 => fun _ ↦ univ

/-- Elementary conditional PMF `fCond θ n uPrev uNext` of the coarsened Bernoulli process. -/
@[expose] noncomputable def agnosticCondPMF (θ : ℝ) :
    ∀ n, (∀ _i : Fin n, Bool) → Bool → ℝ
  | 0 => fun _ b ↦ if b then 1 else 0
  | n + 1 => fun uPrev b ↦
    if uPrev 0 = true then
      agnosticJointPMF (n + 1) θ (Fin.snoc uPrev b) / agnosticJointPMF n θ uPrev
    else 0

/-- Direct joint likelihood ratio `p_{θPlus}(u^{n+1}) = f_{θPlus}(u^{n+1}) / f_{θ₀}(u^{n+1})`
from `\label{eq:agnostic.bernoulli}` of Appendix B.3. -/
@[expose] noncomputable def agnosticLikelihoodRatio (θ₀ θPlus : ℝ) (n : ℕ)
    (u : Fin (n + 1) → Bool) : ℝ :=
  agnosticJointPMF n θPlus u / agnosticJointPMF n θ₀ u

lemma agnosticLikelihoodRatio_def (θ₀ θPlus : ℝ) (n : ℕ) (u : Fin (n + 1) → Bool) :
    agnosticLikelihoodRatio θ₀ θPlus n u =
      agnosticJointPMF n θPlus u / agnosticJointPMF n θ₀ u := rfl

private abbrev agnosticU : ℕ → (ℕ → Bool) → Bool := fun i Y ↦ agnosticObs Y i

private noncomputable abbrev agnosticFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  prefixFiltration (E := fun _ ↦ Bool) agnosticU measurable_agnosticObs

private lemma agnosticMajCount_allTrue (k : ℕ) {u : Fin (k + 1) → Bool}
    (hall : ∀ i : Fin (k + 1), u i = true) : agnosticMajCount k u = k + 1 := by
  have ht : agnosticTrueCount k u = k + 1 := by simp [agnosticTrueCount_def, hall]
  rw [agnosticMajCount_def, ht]; omega

private lemma agnosticJointPMF_allTrue (n : ℕ) (θ : ℝ) :
    agnosticJointPMF n θ (fun _ : Fin (n + 1) ↦ true) = θ ^ (n + 1) + (1 - θ) ^ (n + 1) := by
  rw [agnosticJointPMF_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    agnosticMajCount_allTrue n fun _ ↦ rfl]
  simp

private lemma agnosticMajCount_lt_of_not_allTrue (k : ℕ) {u : Fin (k + 1) → Bool}
    (hu0 : u 0 = true) (hnot : ¬∀ i : Fin (k + 1), u i = true) :
    agnosticMajCount k u < k + 1 := by
  by_contra hge
  have heq_maj : agnosticMajCount k u = k + 1 :=
    le_antisymm (agnosticMajCount_le k u) (not_lt.1 hge)
  have htrue_or : agnosticTrueCount k u = k + 1 ∨ (k + 1) - agnosticTrueCount k u = k + 1 := by
    rw [agnosticMajCount_def] at heq_maj
    exact (max_eq_iff.1 heq_maj).imp And.left And.left
  rcases htrue_or with ht1 | ht2
  · apply hnot; intro i; by_contra hni
    have hsum_er :=
      Finset.add_sum_erase Finset.univ (fun j : Fin (k + 1) ↦ if u j = true then 1 else 0)
        (Finset.mem_univ i)
    rw [← agnosticTrueCount_def, add_comm] at hsum_er
    have hle_sum : agnosticTrueCount k u ≤ k := by
      calc
        agnosticTrueCount k u =
            ∑ j ∈ Finset.univ.erase i, (if u j = true then 1 else 0) +
              (if u i = true then 1 else 0) := hsum_er.symm
        _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
          rw [ite_eq_right_iff.mpr fun h ↦ (hni h).elim, add_zero]
          exact Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
        _ = k := by simp
    omega
  · have htc0 : agnosticTrueCount k u = 0 := by have := agnosticTrueCount_le k u; omega
    have h1_le : 1 ≤ agnosticTrueCount k u :=
      calc
        1 = if u 0 = true then 1 else 0 := by simp [hu0]
        _ ≤ agnosticTrueCount k u :=
          Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ if u j = true then 1 else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    omega

lemma suppJoint_agnosticStepSupp_succ :
    ∀ (n : ℕ) (u : Fin (n + 1) → Bool),
      u ∈ suppJoint (E := fun _ ↦ Bool) agnosticStepSupp (n + 1) ↔ u 0 = true
  | 0, u => by rw [mem_suppJoint_succ, suppJoint_zero]; simp [agnosticStepSupp, Fin.last]
  | n + 1, u => by
    rw [mem_suppJoint_succ, suppJoint_agnosticStepSupp_succ n (Fin.init u)]
    simp [agnosticStepSupp, Fin.init]

lemma fJoint_agnosticCondPMF_succ {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∀ (n : ℕ) (u : Fin (n + 1) → Bool),
      fJoint (E := fun _ ↦ Bool) agnosticCondPMF θ (n + 1) u = agnosticJointPMF n θ u
  | 0, u => by
    rw [fJoint_succ, fJoint_zero, one_mul]
    change (if u 0 then (1 : ℝ) else 0) = _
    rw [agnosticJointPMF_def]; split_ifs <;> [simp; rfl]
  | n + 1, u => by
    rw [fJoint_succ, fJoint_agnosticCondPMF_succ hθ n (Fin.init u)]
    change agnosticJointPMF n θ (Fin.init u) *
        (if (Fin.init u) 0 = true then
          agnosticJointPMF (n + 1) θ (Fin.snoc (Fin.init u) (u (Fin.last (n + 1)))) /
            agnosticJointPMF n θ (Fin.init u)
        else 0) = agnosticJointPMF (n + 1) θ u
    have hinit0 : (Fin.init u) 0 = u 0 := rfl
    rw [hinit0, Fin.snoc_init_self]
    by_cases hu0 : u 0 = true
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hu0).elim,
        mul_div_cancel₀ (agnosticJointPMF (n + 1) θ u)
          (agnosticJointPMF_pos (n := n) hθ (hu0 : (Fin.init u) 0 = true)).ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ (hu0 h).elim, mul_zero, agnosticJointPMF_def,
        ite_eq_right_iff.mpr fun h ↦ (hu0 h).elim]

lemma fJoint_agnosticCondPMF_one :
    ∀ (m : ℕ) (u : Fin m → Bool),
      fJoint (E := fun _ ↦ Bool) agnosticCondPMF 1 m u =
        if ∀ i : Fin m, u i = true then 1 else 0
  | 0, _ => by simp
  | 1, u => by
    rw [fJoint_succ, fJoint_zero, one_mul]
    change (if u 0 then (1 : ℝ) else 0) = _
    by_cases hu0 : u 0 = true
    · have hall : ∀ i : Fin 1, u i = true := fun i ↦ by fin_cases i; exact hu0
      simp [hu0, hall]
    · have hnot : ¬∀ i : Fin 1, u i = true := fun h ↦ hu0 (h 0)
      simp [hu0, hnot]
  | n + 2, u => by
    rw [fJoint_succ, fJoint_agnosticCondPMF_one (n + 1) (Fin.init u)]
    change (if ∀ i : Fin (n + 1), Fin.init u i = true then (1 : ℝ) else 0) *
        (if (Fin.init u) 0 = true then
          agnosticJointPMF (n + 1) 1 (Fin.snoc (Fin.init u) (u (Fin.last (n + 1)))) /
            agnosticJointPMF n 1 (Fin.init u)
        else 0) = if ∀ i : Fin (n + 2), u i = true then 1 else 0
    rw [Fin.snoc_init_self]
    by_cases hall_init : ∀ i : Fin (n + 1), Fin.init u i = true
    · have hu0 : (Fin.init u) 0 = true := hall_init 0
      have hden1 : agnosticJointPMF n 1 (Fin.init u) = 1 := by
        rw [agnosticJointPMF_def, ite_eq_left_iff.mpr fun h ↦ (h hu0).elim,
          agnosticMajCount_allTrue n hall_init]; simp
      rw [ite_eq_left_iff.mpr fun h ↦ (h hall_init).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hu0).elim, hden1, div_one, one_mul]
      by_cases hlast : u (Fin.last (n + 1)) = true
      · have hall_u : ∀ i : Fin (n + 2), u i = true := fun i ↦ i.lastCases hlast hall_init
        rw [ite_eq_left_iff.mpr fun h ↦ (h hall_u).elim, agnosticJointPMF_def,
          ite_eq_left_iff.mpr fun h ↦ (h (hall_u 0)).elim,
          agnosticMajCount_allTrue (n + 1) hall_u]; simp
      · have hnot_u : ¬∀ i : Fin (n + 2), u i = true := fun h ↦ hlast (h (Fin.last (n + 1)))
        have hall_cast : ∀ i : Fin (n + 1), u i.castSucc = true := hall_init
        have hmaj_u : agnosticMajCount (n + 1) u = n + 1 := by
          have htrue : agnosticTrueCount (n + 1) u = n + 1 := by
            rw [agnosticTrueCount_def, Fin.sum_univ_castSucc]
            have hcast : (∑ i : Fin (n + 1), if u i.castSucc = true then 1 else 0) = n + 1 := by
              simp [hall_cast]
            rw [hcast, ite_eq_right_iff.mpr fun h ↦ (hlast h).elim, add_zero]
          rw [agnosticMajCount_def, htrue]; omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot_u h).elim]
        change (if (Fin.init u) 0 = true then _ else 0) = 0
        rw [ite_eq_left_iff.mpr fun h ↦ (h hu0).elim, hmaj_u]; simp
    · have hnot_u : ¬∀ i : Fin (n + 2), u i = true := fun h ↦ hall_init fun i ↦ h i.castSucc
      rw [ite_eq_right_iff.mpr fun h ↦ (hall_init h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnot_u h).elim, zero_mul]

/-- Exact equality between `jointLR agnosticCondPMF` and the Appendix B.3 likelihood ratio
`\label{eq:agnostic.bernoulli}` (`agnosticLikelihoodRatio`) on `(0, 1)`. -/
theorem jointLR_agnosticCondPMF_succ {θ₀ θPlus : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hθPlus : θPlus ∈ Ioo (0 : ℝ) 1)
    (n : ℕ) (u : Fin (n + 1) → Bool) :
    jointLR (E := fun _ ↦ Bool) agnosticCondPMF θ₀ θPlus (n + 1) u =
      agnosticLikelihoodRatio θ₀ θPlus n u := by
  rw [jointLR_def, fJoint_agnosticCondPMF_succ hθPlus, fJoint_agnosticCondPMF_succ hθ₀,
    agnosticLikelihoodRatio_def]

lemma hasElementaryCondDensities_agnosticBernoulli :
    HasElementaryCondDensities (E := fun _ ↦ Bool)
      (Ico (1 / 2 : ℝ) 1) agnosticStepSupp agnosticCondPMF := by
  refine ⟨fun n ↦ (Set.toFinite _).measurableSet, fun _ _ _ ↦ measurable_of_countable _,
    fun θ hθ n uPrev uNext ↦ ?_, fun θ hθ n uPrev huPrev uNext huNext ↦ ?_,
    fun θ _ n uPrev _ uNext huNext ↦ ?_⟩
  · have hθ01 : θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2.le⟩
    cases n with
    | zero => change 0 ≤ if uNext then (1 : ℝ) else 0; split_ifs <;> norm_num
    | succ n =>
      change 0 ≤ if uPrev 0 = true then
        agnosticJointPMF (n + 1) θ (Fin.snoc uPrev uNext) / agnosticJointPMF n θ uPrev else 0
      split_ifs
      · exact div_nonneg (agnosticJointPMF_nonneg hθ01 _) (agnosticJointPMF_nonneg hθ01 _)
      · exact le_rfl
  · have hθ01 : θ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
    cases n with
    | zero =>
      rw [agnosticStepSupp, mem_singleton_iff] at huNext; subst huNext; simp [agnosticCondPMF]
    | succ n =>
      rw [suppJoint_agnosticStepSupp_succ] at huPrev
      change 0 < if uPrev 0 = true then
        agnosticJointPMF (n + 1) θ (Fin.snoc uPrev uNext) / agnosticJointPMF n θ uPrev else 0
      rw [ite_eq_left_iff.mpr fun h ↦ (h huPrev).elim]
      exact div_pos (agnosticJointPMF_pos hθ01 huPrev) (agnosticJointPMF_pos hθ01 huPrev)
  · cases n with
    | zero =>
      rw [agnosticStepSupp, mem_singleton_iff] at huNext
      change (if uNext then (1 : ℝ) else 0) = 0
      exact ite_eq_right_iff.mpr fun h ↦ (huNext h).elim
    | succ n => simp [agnosticStepSupp] at huNext

lemma hasElementaryCondDensities_agnosticBernoulli_one_sub :
    HasElementaryCondDensities (E := fun _ ↦ Bool) (Ioc (0 : ℝ) (1 / 2)) agnosticStepSupp
      (fun η ↦ agnosticCondPMF (1 - η)) := by
  have hc := hasElementaryCondDensities_agnosticBernoulli
  refine ⟨hc.1, fun η hη ↦ hc.2.1 (1 - η) ⟨by linarith [hη.2], by linarith [hη.1]⟩,
    fun η hη ↦ hc.2.2.1 (1 - η) ⟨by linarith [hη.2], by linarith [hη.1]⟩,
    fun η hη ↦ hc.2.2.2.1 (1 - η) ⟨by linarith [hη.2], by linarith [hη.1]⟩,
    fun η hη ↦ hc.2.2.2.2 (1 - η) ⟨by linarith [hη.2], by linarith [hη.1]⟩⟩

lemma hasNeymanFisherSufficiency_agnosticBernoulli :
    HasNeymanFisherSufficiency (E := fun _ ↦ Bool) (Ico (1 / 2 : ℝ) 1) agnosticStepSupp
      agnosticCondPMF agnosticStat agnosticStatSupp agnosticStatMeasure agnosticStatDensity
      (fun _ _ ↦ 1) := by
  refine ⟨fun _ ↦ measurable_of_countable _, fun n ↦ hasMLRProperty_agnosticStatDensity n,
    fun _ _ _ ↦ zero_lt_one, fun θ hθ n u hu ↦ ?_⟩
  rw [suppJoint_agnosticStepSupp_succ] at hu
  have hθ01 : θ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
  rw [fJoint_agnosticCondPMF_succ hθ01 n u, mul_one,
    agnosticStatDensity_of_mem (agnosticStat_mem_agnosticStatSupp n u),
    agnosticJointPMF_def, ite_eq_left_iff.mpr fun h ↦ (h hu).elim,
    agnosticStat_def, agnosticStatPMF_natCast (n + 1) (agnosticMajCount n u)
      (agnosticMajCount_le n u) θ]

private lemma fJoint_one_sub (fCond : ℝ → ∀ n, (∀ _i : Fin n, Bool) → Bool → ℝ) (η : ℝ) :
    ∀ (m : ℕ) (u : Fin m → Bool),
      fJoint (E := fun _ ↦ Bool) (fun r ↦ fCond (1 - r)) η m u =
        fJoint (E := fun _ ↦ Bool) fCond (1 - η) m u
  | 0, _ => by simp
  | k + 1, u => by simp [fJoint_succ, fJoint_one_sub fCond η k (Fin.init u)]

lemma hasNeymanFisherSufficiency_agnosticBernoulli_one_sub :
    HasNeymanFisherSufficiency (E := fun _ ↦ Bool) (Ioc (0 : ℝ) (1 / 2)) agnosticStepSupp
      (fun η ↦ agnosticCondPMF (1 - η)) agnosticNegStat agnosticNegStatSupp agnosticNegStatMeasure
      agnosticNegStatDensity (fun _ _ ↦ 1) := by
  have hnf := hasNeymanFisherSufficiency_agnosticBernoulli
  refine ⟨fun _ ↦ measurable_of_countable _, fun n ↦ hasMLRProperty_agnosticNegStatDensity n,
    hnf.2.2.1, fun η hη n u hu ↦ ?_⟩
  rw [fJoint_one_sub]
  simpa only [agnosticNegStatDensity_apply, agnosticNegStat_apply, neg_neg] using
    hnf.2.2.2 (1 - η) ⟨by linarith [hη.2], by linarith [hη.1]⟩ n u hu

private def rangeEquivFin (n : ℕ) : (Finset.range (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun f i := f ⟨i.val, Finset.mem_range.2 i.isLt⟩
  invFun y j := y ⟨j.val, Finset.mem_range.1 j.2⟩
  left_inv _ := by ext ⟨_, _⟩; rfl
  right_inv _ := by ext ⟨_, _⟩; rfl

private lemma measure_finset_eq_sum {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) (s : Finset α) : μ s = ∑ x ∈ s, μ {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      measure_union (Set.disjoint_singleton_left.2 (Finset.mem_coe.not.2 ha))
        (Finset.measurableSet s),
      Finset.sum_insert ha, ih]

private lemma bernoulliSeqMeasure_map_prefixObs_singleton {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (y : Fin (n + 1) → Bool) :
    (bernoulliSeqMeasure θ).map
        (prefixObs (E := fun _ ↦ Bool) (fun i (Y : ℕ → Bool) ↦ Y i) (n + 1)) {y} =
      ENNReal.ofReal (∏ i : Fin (n + 1), if y i then θ else 1 - θ) := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure θ) :=
    isProbabilityMeasure_bernoulliBoolMeasure hθ
  have hcomp :
      prefixObs (E := fun _ ↦ Bool) (fun i (Y : ℕ → Bool) ↦ Y i) (n + 1) =
        (rangeEquivFin n) ∘ (Finset.range (n + 1)).restrict := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_countable _)
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.val)]
  have hres :
      (bernoulliSeqMeasure θ).map (Finset.range (n + 1)).restrict =
        Measure.pi fun _ : Finset.range (n + 1) ↦ bernoulliBoolMeasure θ :=
    Measure.infinitePi_map_restrict (fun _ : ℕ ↦ bernoulliBoolMeasure θ)
  rw [hres, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre :
      (rangeEquivFin n) ⁻¹' {y} =
        Set.univ.pi fun j : Finset.range (n + 1) ↦ {(rangeEquivFin n).symm y j} := by
    ext f; simp only [mem_preimage, mem_singleton_iff, mem_univ_pi]
    exact ⟨fun h j ↦ by rw [← h]; exact Equiv.symm_apply_apply (rangeEquivFin n) f ▸ rfl,
      fun h ↦ (Equiv.eq_symm_apply (rangeEquivFin n)).1 (funext h)⟩
  rw [hpre, Measure.pi_pi (fun _ : Finset.range (n + 1) ↦ bernoulliBoolMeasure θ) _]
  have hprod_eq :
      (∏ j : Finset.range (n + 1), bernoulliBoolMeasure θ {(rangeEquivFin n).symm y j}) =
        ∏ i : Fin (n + 1), ENNReal.ofReal (if y i then θ else 1 - θ) := by
    refine Finset.prod_bij
      (fun (j : Finset.range (n + 1)) _ ↦ (⟨j.val, Finset.mem_range.1 j.2⟩ : Fin (n + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
      (fun i _ ↦ ⟨⟨i.val, Finset.mem_range.2 i.isLt⟩, Finset.mem_univ _, rfl⟩)
      fun j _ ↦ ?_
    rw [bernoulliBoolMeasure_singleton]; rfl
  rw [hprod_eq, ENNReal.ofReal_prod_of_nonneg]
  exact fun i _ ↦ by split_ifs <;> linarith [hθ.1, hθ.2]

private lemma bernoulliSeqMeasure_map_agnosticPrefixObs_singleton {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (u : Fin (n + 1) → Bool) :
    (bernoulliSeqMeasure θ).map (prefixObs (E := fun _ ↦ Bool) agnosticU (n + 1)) {u} =
      ENNReal.ofReal (agnosticJointPMF n θ u) := by
  have hcomp :
      prefixObs (E := fun _ ↦ Bool) agnosticU (n + 1) =
        agnosticPrefixObs n ∘
          prefixObs (E := fun _ ↦ Bool) (fun i (Y : ℕ → Bool) ↦ Y i) (n + 1) := rfl
  have hpre : agnosticPrefixObs n ⁻¹' {u} =
      ↑(Finset.univ.filter fun y : Fin (n + 1) → Bool ↦ agnosticPrefixObs n y = u) := by
    ext y; simp
  rw [hcomp, ← Measure.map_map (measurable_of_countable _)
    (measurable_prefixObs (E := fun _ ↦ Bool) (fun i ↦ measurable_pi_apply i) (n + 1)),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    hpre, measure_finset_eq_sum]
  by_cases hu0 : u 0 = true
  · have hpair :
        (Finset.univ.filter fun y : Fin (n + 1) → Bool ↦ agnosticPrefixObs n y = u) =
          {u, fun i ↦ !(u i)} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hy ↦ ?_, ?_⟩
      · cases hy0 : y 0
        · right; ext i; have hi := congrFun hy i; simp only [agnosticPrefixObs_apply, hy0] at hi
          cases hxi : y i <;> cases hui : u i <;> simp [hxi, hui] at hi ⊢
        · left; ext i; have hi := congrFun hy i; simp only [agnosticPrefixObs_apply, hy0] at hi
          cases hxi : y i <;> cases hui : u i <;> simp [hxi, hui] at hi ⊢
      · rintro (rfl | rfl)
        · ext i; simp [agnosticPrefixObs_apply, hu0]
        · ext i; simp only [agnosticPrefixObs_apply, Bool.not_eq_eq_eq_not, Bool.not_not, hu0]
          cases u i <;> rfl
    have hne : u ≠ fun i ↦ !(u i) := fun h ↦ by have h0 := congrFun h 0; simp [hu0] at h0
    rw [hpair, Finset.sum_pair hne, bernoulliSeqMeasure_map_prefixObs_singleton hθ n u,
      bernoulliSeqMeasure_map_prefixObs_singleton hθ n (fun i ↦ !(u i)),
      agnosticJointPMF_eq_bernoulli_pair n θ hu0,
      ENNReal.ofReal_add
        (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith [hθ.1, hθ.2])
        (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith [hθ.1, hθ.2])]
  · have hempty :
        (Finset.univ.filter fun y : Fin (n + 1) → Bool ↦ agnosticPrefixObs n y = u) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hy
      have h0 := congrFun hy 0
      simp only [agnosticPrefixObs_apply, decide_true] at h0
      exact hu0 h0.symm
    rw [hempty, Finset.sum_empty, agnosticJointPMF_def,
      ite_eq_right_iff.mpr fun h ↦ (hu0 h).elim, ENNReal.ofReal_zero]

private lemma map_agnosticPrefixObs_eq_withDensity {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    (bernoulliSeqMeasure θ).map (prefixObs (E := fun _ ↦ Bool) agnosticU m) =
      (Measure.pi fun _ : Fin m ↦ agnosticStepMeasure 0).withDensity
        fun u ↦ ENNReal.ofReal (fJoint (E := fun _ ↦ Bool) agnosticCondPMF θ m u) := by
  have : IsProbabilityMeasure (bernoulliSeqMeasure θ) :=
    isProbabilityMeasure_bernoulliSeqMeasure ⟨hθ.1.le, hθ.2.le⟩
  have : SigmaFinite (agnosticStepMeasure 0) := by dsimp [agnosticStepMeasure]; infer_instance
  refine Measure.ext_of_singleton fun u ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac,
    Measure.pi_singleton (fun _ : Fin m ↦ agnosticStepMeasure 0) u]
  have hpi1 : (∏ _i : Fin m, agnosticStepMeasure 0 {u _i}) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by change Measure.count {u i} = 1; rw [Measure.count_singleton]
  rw [hpi1, one_smul]
  cases m with
  | zero =>
    have huniv : ({u} : Set (Fin 0 → Bool)) = univ := by ext x; simp [Subsingleton.elim x u]
    rw [huniv, Measure.map_apply
        (measurable_prefixObs (E := fun _ ↦ Bool) measurable_agnosticObs 0) MeasurableSet.univ,
      preimage_univ, measure_univ, fJoint_zero, ENNReal.ofReal_one]
  | succ n =>
    rw [bernoulliSeqMeasure_map_agnosticPrefixObs_singleton ⟨hθ.1.le, hθ.2.le⟩ n u,
      fJoint_agnosticCondPMF_succ hθ n u]

private lemma sum_agnosticJointPMF_fiber {θ : ℝ} (hθ01 : θ ∈ Ioo (0 : ℝ) 1) (n : ℕ)
    (B : Set ℝ) :
    (∑ u : Fin (n + 1) → Bool,
      if u 0 = true then B.indicator (agnosticStatDensity n θ) (agnosticStat n u) else 0) =
    ∑ u : Fin (n + 1) → Bool,
      (agnosticStat n ⁻¹' B).indicator
        (fun a ↦ fJoint (E := fun _ ↦ Bool) agnosticCondPMF θ (n + 1) a) u := by
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hmem : agnosticStat n u ∈ B
  · have hmem' : u ∈ agnosticStat n ⁻¹' B := hmem
    rw [indicator_of_mem hmem, indicator_of_mem hmem', fJoint_agnosticCondPMF_succ hθ01 n u]
    by_cases hu0 : u 0 = true
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hu0).elim,
        agnosticStatDensity_of_mem (agnosticStat_mem_agnosticStatSupp n u),
        agnosticJointPMF_def, ite_eq_left_iff.mpr fun h ↦ (h hu0).elim,
        agnosticStat_def, agnosticStatPMF_natCast (n + 1) (agnosticMajCount n u)
          (agnosticMajCount_le n u) θ]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hu0 h).elim, agnosticJointPMF_def,
        ite_eq_right_iff.mpr fun h ↦ (hu0 h).elim]
  · have hmem' : u ∉ agnosticStat n ⁻¹' B := hmem
    rw [indicator_of_notMem hmem, indicator_of_notMem hmem', ite_self]

private lemma map_agnosticStat_eq_withDensity {θ : ℝ} (hθ01 : θ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (bernoulliSeqMeasure θ).map
        (fun Y : ℕ → Bool ↦ agnosticStat n (prefixObs (E := fun _ ↦ Bool) agnosticU (n + 1) Y)) =
      (agnosticStatMeasure n).withDensity fun t ↦ ENNReal.ofReal (agnosticStatDensity n θ t) := by
  have : IsProbabilityMeasure (bernoulliSeqMeasure θ) :=
    isProbabilityMeasure_bernoulliSeqMeasure ⟨hθ01.1.le, hθ01.2.le⟩
  have : SigmaFinite (agnosticStepMeasure 0) := by dsimp [agnosticStepMeasure]; infer_instance
  have hcomp :
      (fun Y : ℕ → Bool ↦ agnosticStat n (prefixObs (E := fun _ ↦ Bool) agnosticU (n + 1) Y)) =
        agnosticStat n ∘ prefixObs (E := fun _ ↦ Bool) agnosticU (n + 1) := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_countable _)
      (measurable_prefixObs (E := fun _ ↦ Bool) measurable_agnosticObs (n + 1)),
    map_agnosticPrefixObs_eq_withDensity hθ01 (n + 1)]
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) hB,
    withDensity_apply _ ((measurable_of_countable _) hB), withDensity_apply _ hB,
    ← lintegral_indicator ((measurable_of_countable _) hB) _, ← lintegral_indicator hB _]
  have hpi_count :
      (Measure.pi fun _ : Fin (n + 1) ↦ agnosticStepMeasure 0) = Measure.count := by
    refine Measure.ext_of_singleton fun u ↦ ?_
    rw [Measure.pi_singleton (fun _ : Fin (n + 1) ↦ agnosticStepMeasure 0) u,
      Measure.count_singleton]
    exact Finset.prod_eq_one fun i _ ↦ by
      change Measure.count {u i} = 1; rw [Measure.count_singleton]
  have hind_eq :
      (fun a : ℝ ↦ B.indicator (fun t ↦ ENNReal.ofReal (agnosticStatDensity n θ t)) a) =
        fun a ↦ ENNReal.ofReal (B.indicator (agnosticStatDensity n θ) a) := by
    ext a; by_cases ha : a ∈ B <;> simp [ha]
  have hind_pre :
      (agnosticStat n ⁻¹' B).indicator
          (fun a ↦ ENNReal.ofReal (fJoint (E := fun _ ↦ Bool) agnosticCondPMF θ (n + 1) a)) =
        fun a ↦ ENNReal.ofReal
          ((agnosticStat n ⁻¹' B).indicator
            (fun b ↦ fJoint (E := fun _ ↦ Bool) agnosticCondPMF θ (n + 1) b) a) := by
    ext a; by_cases ha : a ∈ agnosticStat n ⁻¹' B <;> simp [ha]
  rw [hpi_count, lintegral_count, hind_eq, hind_pre,
    lintegral_agnosticStatMeasure_eq_sum n
      (fun _ ↦ indicator_nonneg (fun _ _ ↦ agnosticStatDensity_nonneg ⟨hθ01.1.le, hθ01.2.le⟩ _) _)
      ((measurable_agnosticStatDensity n θ).indicator hB),
    tsum_fintype,
    ← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ by
      by_cases hu : u ∈ agnosticStat n ⁻¹' B
      · rw [indicator_of_mem hu, fJoint_agnosticCondPMF_succ hθ01 n u]
        exact agnosticJointPMF_nonneg ⟨hθ01.1.le, hθ01.2.le⟩ u
      · rw [indicator_of_notMem hu]]
  exact congrArg ENNReal.ofReal (sum_agnosticJointPMF_fiber hθ01 n B).symm

lemma hasCoordinateDensityLaw_agnosticBernoulli :
    HasCoordinateDensityLaw (E := fun _ ↦ Bool) bernoulliSeqMeasure (Ico (1 / 2 : ℝ) 1)
      (fun i (Y : ℕ → Bool) ↦ agnosticObs Y i) agnosticStepMeasure agnosticCondPMF
      agnosticStat agnosticStatMeasure agnosticStatDensity :=
  ⟨measurable_agnosticObs,
    fun θ hθ ↦ isProbabilityMeasure_bernoulliSeqMeasure ⟨by linarith [hθ.1], hθ.2.le⟩,
    fun θ hθ m ↦ map_agnosticPrefixObs_eq_withDensity ⟨by linarith [hθ.1], hθ.2⟩ m,
    fun θ hθ n ↦ map_agnosticStat_eq_withDensity ⟨by linarith [hθ.1], hθ.2⟩ n⟩

lemma hasCoordinateDensityLaw_agnosticBernoulli_one_sub :
    HasCoordinateDensityLaw (E := fun _ ↦ Bool) (fun η ↦ bernoulliSeqMeasure (1 - η))
      (Ioc (0 : ℝ) (1 / 2)) (fun i (Y : ℕ → Bool) ↦ agnosticObs Y i) agnosticStepMeasure
      (fun η ↦ agnosticCondPMF (1 - η)) agnosticNegStat agnosticNegStatMeasure
      agnosticNegStatDensity := by
  have hlaw := hasCoordinateDensityLaw_agnosticBernoulli
  refine ⟨hlaw.1, fun η hη ↦ hlaw.2.1 (1 - η) ⟨by linarith [hη.2], by linarith [hη.1]⟩,
    fun η hη m ↦ hlaw.2.2.1 (1 - η) ⟨by linarith [hη.2], by linarith [hη.1]⟩ m,
    fun η hη n ↦ ?_⟩
  dsimp only
  have hcomp :
      (fun Y : ℕ → Bool ↦
          agnosticNegStat n
            (prefixObs (E := fun _ ↦ Bool) (fun i Z ↦ agnosticObs Z i) (n + 1) Y)) =
        Neg.neg ∘
          (agnosticStat n ∘
            prefixObs (E := fun _ ↦ Bool) (fun i Z ↦ agnosticObs Z i) (n + 1)) := by
    ext Y; rfl
  rw [hcomp, ← Measure.map_map measurable_neg
      ((measurable_of_countable _).comp
        (measurable_prefixObs (E := fun _ ↦ Bool) measurable_agnosticObs (n + 1)))]
  dsimp only [Function.comp_def]
  rw [map_agnosticStat_eq_withDensity ⟨by linarith [hη.2], by linarith [hη.1]⟩ n]
  refine Measure.ext fun B hB ↦ ?_
  have hmeas : Measurable fun a : ℝ ↦ ENNReal.ofReal (agnosticNegStatDensity n η a) :=
    ((measurable_agnosticStatDensity n (1 - η)).comp measurable_neg).ennreal_ofReal
  rw [Measure.map_apply measurable_neg hB,
    withDensity_apply _ (hB.preimage measurable_neg), withDensity_apply _ hB,
    agnosticNegStatMeasure_def, setLIntegral_map hB hmeas measurable_neg]
  simp only [agnosticNegStatDensity_apply, neg_neg]

private lemma bernoulliSeqMeasure_one_ae_prefixObs (m : ℕ) :
    ∀ᵐ Y ∂bernoulliSeqMeasure 1,
      prefixObs (E := fun _ ↦ Bool) agnosticU m Y = fun _ : Fin m ↦ true := by
  have hbool1 : bernoulliBoolMeasure 1 = Measure.dirac true := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [bernoulliBoolMeasure_singleton 1 b, Measure.dirac_apply' _ (measurableSet_singleton _)]
    cases b <;> simp
  have hseq1 : bernoulliSeqMeasure 1 = Measure.dirac (fun _ : ℕ ↦ true) := by
    rw [bernoulliSeqMeasure]; simp_rw [hbool1]; exact Measure.infinitePi_dirac _
  have hmeas : MeasurableSet
      {Y : ℕ → Bool | prefixObs (E := fun _ ↦ Bool) agnosticU m Y = fun _ : Fin m ↦ true} :=
    (measurableSet_singleton _).preimage
      (measurable_prefixObs (E := fun _ ↦ Bool) measurable_agnosticObs m)
  rw [hseq1, ae_dirac_iff hmeas]; rfl

private lemma poly_ratio_step_le {a b : ℝ} (ha : a ∈ Icc (1 / 2 : ℝ) 1) (hb : b ∈ Icc (1 / 2 : ℝ) 1)
    (hab : a ≤ b) (n : ℕ) :
    (a ^ (n + 1) + (1 - a) ^ (n + 1)) * (b ^ n + (1 - b) ^ n) ≤
      (a ^ n + (1 - a) ^ n) * (b ^ (n + 1) + (1 - b) ^ (n + 1)) := by
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have hb0 : 0 ≤ b := by linarith [hb.1]
  have h1a : 0 ≤ 1 - a := sub_nonneg.2 ha.2
  have h1b : 0 ≤ 1 - b := sub_nonneg.2 hb.2
  have hpow1 : ((1 - a) * (1 - b)) ^ n ≤ (a * b) ^ n :=
    pow_le_pow_left₀ (mul_nonneg h1a h1b) (by nlinarith [ha.1, hb.1]) n
  have hpow2 : (a * (1 - b)) ^ n ≤ ((1 - a) * b) ^ n :=
    pow_le_pow_left₀ (mul_nonneg ha0 h1b) (by nlinarith) n
  have hid :
      (a ^ n + (1 - a) ^ n) * (b ^ (n + 1) + (1 - b) ^ (n + 1)) -
        (a ^ (n + 1) + (1 - a) ^ (n + 1)) * (b ^ n + (1 - b) ^ n) =
      (b - a) * ((a * b) ^ n - ((1 - a) * (1 - b)) ^ n) +
        (a + b - 1) * (((1 - a) * b) ^ n - (a * (1 - b)) ^ n) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_succ, pow_succ, pow_succ, pow_succ]; ring
  have hterm1 : 0 ≤ (b - a) * ((a * b) ^ n - ((1 - a) * (1 - b)) ^ n) :=
    mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hpow1)
  have hterm2 : 0 ≤ (a + b - 1) * (((1 - a) * b) ^ n - (a * (1 - b)) ^ n) :=
    mul_nonneg (by linarith [ha.1, hb.1]) (sub_nonneg.2 hpow2)
  linarith

private lemma isTestSupermartingale_of_dirac_true {M : ℕ → (ℕ → Bool) → ℝ}
    (hadp : StronglyAdapted agnosticFiltration M)
    (h0 : M 0 (fun _ ↦ true) = 1) (hnonneg : ∀ n, 0 ≤ M n (fun _ ↦ true))
    (hdec : ∀ n, M (n + 1) (fun _ ↦ true) ≤ M n (fun _ ↦ true)) :
    IsTestSupermartingale M agnosticFiltration (bernoulliSeqMeasure 1) := by
  have : IsProbabilityMeasure (bernoulliSeqMeasure 1) :=
    isProbabilityMeasure_bernoulliSeqMeasure ⟨zero_le_one, le_rfl⟩
  have hae_const : ∀ n, M n =ᵐ[bernoulliSeqMeasure 1] fun _ ↦ M n (fun _ ↦ true) := by
    intro n; filter_upwards [bernoulliSeqMeasure_one_ae_prefixObs n] with Y hY
    have hm0 : Measurable[prefixFiltration (E := fun _ ↦ Bool) agnosticU measurable_agnosticObs n]
        (M n) := (hadp n).measurable
    rw [prefixFiltration_apply] at hm0
    obtain ⟨g, _, hg⟩ := hm0.exists_eq_measurable_comp
    have hY0 := congrFun hg Y
    have h10 := congrFun hg (fun _ : ℕ ↦ true)
    dsimp only [Function.comp_apply] at hY0 h10
    have h1_pref : prefixObs (E := fun _ ↦ Bool) agnosticU n (fun _ : ℕ ↦ true) = fun _ ↦ true := by
      ext; rfl
    rw [hY0, h10, hY, h1_pref]
  have hint : ∀ n, Integrable (M n) (bernoulliSeqMeasure 1) :=
    fun n ↦ (integrable_const (M n (fun _ ↦ true))).congr (hae_const n).symm
  refine ⟨supermartingale_of_setIntegral_succ_le hadp hint fun n A hA ↦ ?_,
    fun n ↦ by filter_upwards [hae_const n] with Y hY; rw [hY]; exact hnonneg n, ?_⟩
  · conv_lhs =>
      rw [setIntegral_congr_ae
        (agnosticFiltration.le (n + 1) A (agnosticFiltration.mono n.le_succ A hA))
        (by filter_upwards [hae_const (n + 1)] with Y hY; intro _; exact hY)]
    conv_rhs =>
      rw [setIntegral_congr_ae (agnosticFiltration.le n A hA)
        (by filter_upwards [hae_const n] with Y hY; intro _; exact hY)]
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hdec n) ENNReal.toReal_nonneg
  · rw [integral_congr_ae (hae_const 0), integral_const, probReal_univ, one_smul, h0]

private lemma isTestSupermartingale_of_ae_eq {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    {M₁ M₂ : ℕ → (ℕ → Bool) → ℝ} (hadp₂ : StronglyAdapted agnosticFiltration M₂)
    (hM₁ : IsTestSupermartingale M₁ agnosticFiltration P)
    (hae : ∀ m, M₁ m =ᵐ[P] M₂ m) : IsTestSupermartingale M₂ agnosticFiltration P := by
  have hint₂ : ∀ m, Integrable (M₂ m) P := fun m ↦ (hM₁.integrable m).congr (hae m)
  refine ⟨supermartingale_of_setIntegral_succ_le hadp₂ hint₂ fun n A hA ↦ ?_,
    fun n ↦ by filter_upwards [hM₁.ae_nonneg n, hae n] with Y h0 heq; rw [← heq]; exact h0,
    (integral_congr_ae (hae 0)).symm.trans_le hM₁.integral_zero_le_one⟩
  have hle := hM₁.supermartingale.setIntegral_le n.le_succ hA
  conv_lhs at hle =>
    rw [setIntegral_congr_ae
      (agnosticFiltration.le (n + 1) A (agnosticFiltration.mono n.le_succ A hA))
      (by filter_upwards [hae (n + 1)] with Y hY; intro _; exact hY)]
  conv_rhs at hle =>
    rw [setIntegral_congr_ae (agnosticFiltration.le n A hA)
      (by filter_upwards [hae n] with Y hY; intro _; exact hY)]
  exact hle

private lemma stronglyAdapted_jointLRProcess_agnosticBernoulli (θ₀ θPlus : ℝ) :
    StronglyAdapted agnosticFiltration
      (jointLRProcess (E := fun _ ↦ Bool) agnosticU agnosticCondPMF θ₀ θPlus) := by
  intro n
  rw [prefixFiltration_apply]
  let g : (Fin n → Bool) → ℝ := fun u ↦ jointLR (E := fun _ ↦ Bool) agnosticCondPMF θ₀ θPlus n u
  have heq : jointLRProcess (E := fun _ ↦ Bool) agnosticU agnosticCondPMF θ₀ θPlus n =
      g ∘ prefixObs (E := fun _ ↦ Bool) agnosticU n := rfl
  rw [heq]
  exact ((measurable_of_countable g).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable

private lemma stronglyAdapted_prodCondStatLRProcess_agnosticBernoulli (θ₀ θPlus : ℝ) :
    StronglyAdapted agnosticFiltration
      (prodCondStatLRProcess (E := fun _ ↦ Bool) agnosticU
        agnosticCondPMF agnosticStat agnosticStatDensity agnosticStatSupp θ₀ θPlus) := by
  intro n
  rw [prefixFiltration_apply]
  let g : (Fin n → Bool) → ℝ := fun u ↦
    ∏ i : Fin n, condStatLR (E := fun _ ↦ Bool) agnosticCondPMF agnosticStatDensity
      agnosticStatSupp θ₀ θPlus i.val (fun j : Fin i.val ↦ u (Fin.castLE i.isLt.le j))
      (agnosticStat i.val
        (fun j : Fin (i.val + 1) ↦ u (Fin.castLE (Nat.succ_le_of_lt i.isLt) j)))
  have heq : prodCondStatLRProcess (E := fun _ ↦ Bool) agnosticU
      agnosticCondPMF agnosticStat agnosticStatDensity agnosticStatSupp θ₀ θPlus n =
      g ∘ prefixObs (E := fun _ ↦ Bool) agnosticU n := rfl
  rw [heq]
  exact ((measurable_of_countable g).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable

private def allTrueEvent (m : ℕ) : Set (ℕ → Bool) :=
  {Y | ∀ i : Fin m, agnosticObs Y i.val = true}

private lemma measurableSet_allTrueEvent (m : ℕ) : MeasurableSet (allTrueEvent m) := by
  have heq : allTrueEvent m =
      (prefixObs (E := fun _ ↦ Bool) agnosticU m) ⁻¹' {fun _ : Fin m ↦ true} := by
    ext Y; simp only [allTrueEvent, mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff,
      prefixObs_apply]
  rw [heq]
  exact (measurableSet_singleton _).preimage
    (measurable_prefixObs (E := fun _ ↦ Bool) measurable_agnosticObs m)

private lemma bernoulliSeqMeasure_real_allTrueEvent_succ {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (n : ℕ) :
    (bernoulliSeqMeasure θ).real (allTrueEvent (n + 1)) = θ ^ (n + 1) + (1 - θ) ^ (n + 1) := by
  have heq : allTrueEvent (n + 1) =
      (prefixObs (E := fun _ ↦ Bool) agnosticU (n + 1)) ⁻¹' {fun _ : Fin (n + 1) ↦ true} := by
    ext Y; simp only [allTrueEvent, mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff,
      prefixObs_apply]
  rw [Measure.real, heq,
    ← Measure.map_apply
      (measurable_prefixObs (E := fun _ ↦ Bool) measurable_agnosticObs (n + 1))
      (measurableSet_singleton _),
    bernoulliSeqMeasure_map_agnosticPrefixObs_singleton hθ n, agnosticJointPMF_allTrue]
  exact ENNReal.toReal_ofReal (by positivity [hθ.1, sub_nonneg.2 hθ.2])

private lemma jointLRProcess_one_succ_eq_indicator {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    jointLRProcess (E := fun _ ↦ Bool) agnosticU agnosticCondPMF θ₀ 1 (n + 1) =
      (allTrueEvent (n + 1)).indicator fun _ ↦ 1 / (θ₀ ^ (n + 1) + (1 - θ₀) ^ (n + 1)) := by
  ext Y
  simp only [jointLRProcess_def, jointLR_def, fJoint_agnosticCondPMF_one,
    fJoint_agnosticCondPMF_succ hθ₀]
  by_cases hY : ∀ i : Fin (n + 1), agnosticObs Y i.val = true
  · have hmem : Y ∈ allTrueEvent (n + 1) := hY
    have hY' : ∀ i : Fin (n + 1), prefixObs (E := fun _ ↦ Bool) agnosticU (n + 1) Y i = true := hY
    have hpref : prefixObs (E := fun _ ↦ Bool) agnosticU (n + 1) Y = fun _ ↦ true := funext hY
    rw [indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ (h hY').elim, hpref]
    simp [agnosticJointPMF_allTrue]
  · have hnot : Y ∉ allTrueEvent (n + 1) := hY
    have hY' : ¬∀ i : Fin (n + 1), prefixObs (E := fun _ ↦ Bool) agnosticU (n + 1) Y i = true := hY
    rw [indicator_of_notMem hnot, ite_eq_right_iff.mpr fun h ↦ (hY' h).elim, zero_div]

private lemma isTestSupermartingale_allTrueIndicator {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {M : ℕ → (ℕ → Bool) → ℝ} (hadp : StronglyAdapted agnosticFiltration M)
    (c : ℕ → ℝ) (hM0 : M 0 = fun _ ↦ 1)
    (hMsucc : ∀ k, M (k + 1) = (allTrueEvent (k + 1)).indicator fun _ ↦ c (k + 1))
    (hc_nonneg : ∀ k, 0 ≤ c (k + 1)) (hc_one : c 1 * (θ ^ 1 + (1 - θ) ^ 1) ≤ 1)
    (hc_step : ∀ k,
      c (k + 2) * (θ ^ (k + 2) + (1 - θ) ^ (k + 2)) ≤
        c (k + 1) * (θ ^ (k + 1) + (1 - θ) ^ (k + 1))) :
    IsTestSupermartingale M agnosticFiltration (bernoulliSeqMeasure θ) := by
  have : IsProbabilityMeasure (bernoulliSeqMeasure θ) :=
    isProbabilityMeasure_bernoulliSeqMeasure hθ
  have hint : ∀ m, Integrable (M m) (bernoulliSeqMeasure θ) := fun m ↦ by
    cases m with
    | zero => rw [hM0]; exact integrable_const 1
    | succ k =>
      rw [hMsucc k]
      exact (integrable_const _).indicator (measurableSet_allTrueEvent (k + 1))
  refine ⟨supermartingale_of_setIntegral_succ_le hadp hint fun n A hA ↦ ?_,
    fun n ↦ Eventually.of_forall fun Y ↦ by
      cases n with
      | zero => simp [hM0]
      | succ k => rw [hMsucc k]; exact indicator_nonneg (fun _ _ ↦ hc_nonneg k) Y,
    by rw [hM0, integral_const, probReal_univ, one_smul]⟩
  have hA' : MeasurableSet[prefixFiltration (E := fun _ ↦ Bool) agnosticU measurable_agnosticObs n]
      A := hA
  rw [prefixFiltration_apply] at hA'
  obtain ⟨B, _, rfl⟩ := hA'
  cases n with
  | zero =>
    by_cases hB : (fun _ : Fin 0 ↦ true) ∈ B
    · have huniv : (prefixObs (E := fun _ ↦ Bool) agnosticU 0) ⁻¹' B = univ := by
        ext Y; simp only [mem_preimage, mem_univ, iff_true]; convert hB
      rw [huniv, setIntegral_univ, setIntegral_univ, hMsucc 0, hM0,
        integral_indicator (measurableSet_allTrueEvent 1), setIntegral_const, smul_eq_mul,
        bernoulliSeqMeasure_real_allTrueEvent_succ hθ 0,
        integral_const, probReal_univ, one_smul, mul_comm]
      exact hc_one
    · have hemp : (prefixObs (E := fun _ ↦ Bool) agnosticU 0) ⁻¹' B = ∅ := by
        ext Y; simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun hmem ↦ hB (Subsingleton.elim (fun _ : Fin 0 ↦ true) _ ▸ hmem)
      rw [hemp, setIntegral_empty, setIntegral_empty]
  | succ k =>
    rw [hMsucc (k + 1), hMsucc k,
      setIntegral_indicator (measurableSet_allTrueEvent (k + 2)),
      setIntegral_indicator (measurableSet_allTrueEvent (k + 1)),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    by_cases hB : (fun _ : Fin (k + 1) ↦ true) ∈ B
    · have hinter1 :
          ((prefixObs (E := fun _ ↦ Bool) agnosticU (k + 1)) ⁻¹' B) ∩ allTrueEvent (k + 1) =
            allTrueEvent (k + 1) :=
        inter_eq_right.2 fun Y hY ↦ by
          have hp : prefixObs (E := fun _ ↦ Bool) agnosticU (k + 1) Y = fun _ ↦ true := funext hY
          rw [mem_preimage, hp]; exact hB
      have hinter2 :
          ((prefixObs (E := fun _ ↦ Bool) agnosticU (k + 1)) ⁻¹' B) ∩ allTrueEvent (k + 2) =
            allTrueEvent (k + 2) :=
        inter_eq_right.2 fun Y hY ↦ by
          have hp : prefixObs (E := fun _ ↦ Bool) agnosticU (k + 1) Y = fun _ ↦ true :=
            funext fun i ↦ hY i.castSucc
          rw [mem_preimage, hp]; exact hB
      rw [hinter2, hinter1, bernoulliSeqMeasure_real_allTrueEvent_succ hθ (k + 1),
        bernoulliSeqMeasure_real_allTrueEvent_succ hθ k, mul_comm, mul_comm _ (c (k + 1))]
      exact hc_step k
    · have hdisj1 :
          ((prefixObs (E := fun _ ↦ Bool) agnosticU (k + 1)) ⁻¹' B) ∩ allTrueEvent (k + 1) = ∅ := by
        ext Y; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
        intro hmem hY
        have hp : prefixObs (E := fun _ ↦ Bool) agnosticU (k + 1) Y = fun _ ↦ true := funext hY
        rw [hp] at hmem; exact hB hmem
      have hdisj2 :
          ((prefixObs (E := fun _ ↦ Bool) agnosticU (k + 1)) ⁻¹' B) ∩ allTrueEvent (k + 2) = ∅ := by
        ext Y; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
        intro hmem hY
        have hp : prefixObs (E := fun _ ↦ Bool) agnosticU (k + 1) Y = fun _ ↦ true :=
          funext fun i ↦ hY i.castSucc
        rw [hp] at hmem; exact hB hmem
      rw [hdisj2, hdisj1]; simp

private lemma prodCondStatLR_eq_jointLR_of_one_right {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc (1 / 2 : ℝ) 1) :
    ∀ (m : ℕ) (u : Fin m → Bool),
      (∀ h : 0 < m, u ⟨0, h⟩ = true) →
      (∏ i : Fin m, condStatLR (E := fun _ ↦ Bool) agnosticCondPMF agnosticStatDensity
        agnosticStatSupp θ₀ 1 i.val (fun j : Fin i.val ↦ u (Fin.castLE i.isLt.le j))
        (agnosticStat i.val
          (fun j : Fin (i.val + 1) ↦ u (Fin.castLE (Nat.succ_le_of_lt i.isLt) j)))) =
        jointLR (E := fun _ ↦ Bool) agnosticCondPMF θ₀ 1 m u
  | 0, _, _ => by simp
  | k + 1, u, hu0 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    change (∏ i : Fin k, condStatLR (E := fun _ ↦ Bool) agnosticCondPMF agnosticStatDensity
        agnosticStatSupp θ₀ 1 i.val (fun j : Fin i.val ↦ (Fin.init u) (Fin.castLE i.isLt.le j))
        (agnosticStat i.val
          (fun j : Fin (i.val + 1) ↦ (Fin.init u) (Fin.castLE (Nat.succ_le_of_lt i.isLt) j)))) *
      condStatLR (E := fun _ ↦ Bool) agnosticCondPMF agnosticStatDensity agnosticStatSupp
        θ₀ 1 k (fun j : Fin k ↦ u (Fin.castLE (Fin.last k).isLt.le j))
        (agnosticStat k
          (fun j : Fin (k + 1) ↦ u (Fin.castLE (Nat.succ_le_of_lt (Fin.last k).isLt) j))) =
      jointLR (E := fun _ ↦ Bool) agnosticCondPMF θ₀ 1 (k + 1) u
    rw [prodCondStatLR_eq_jointLR_of_one_right hθ₀ k (Fin.init u)
      (fun h ↦ hu0 (Nat.lt_succ_of_lt h)), jointLR_succ]
    have hinit_eq : (fun j : Fin k ↦ u (Fin.castLE (Fin.last k).isLt.le j)) = Fin.init u := rfl
    have hcur_eq :
        (fun j : Fin (k + 1) ↦ u (Fin.castLE (Nat.succ_le_of_lt (Fin.last k).isLt) j)) = u := by
      ext; simp
    rw [hinit_eq, hcur_eq, condStatLR_def]
    congr 1
    by_cases hall : ∀ i : Fin (k + 1), u i = true
    · have hall_prev : ∀ i : Fin k, Fin.init u i = true := fun i ↦ hall i.castSucc
      have hstat1 :
          statLR (agnosticStatDensity k) (agnosticStatSupp k) θ₀ 1 (agnosticStat k u) =
            1 / (θ₀ ^ (k + 1) + (1 - θ₀) ^ (k + 1)) := by
        rw [statLR_of_mem (agnosticStat_mem_agnosticStatSupp k u),
          agnosticStatDensity_of_mem (agnosticStat_mem_agnosticStatSupp k u),
          agnosticStatDensity_of_mem (agnosticStat_mem_agnosticStatSupp k u),
          agnosticStat_def, agnosticMajCount_allTrue k hall,
          agnosticStatPMF_natCast (k + 1) (k + 1) le_rfl 1,
          agnosticStatPMF_natCast (k + 1) (k + 1) le_rfl θ₀]
        simp
      have hjlr_prev :
          jointLR (E := fun _ ↦ Bool) agnosticCondPMF θ₀ 1 k (Fin.init u) =
            1 / fJoint (E := fun _ ↦ Bool) agnosticCondPMF θ₀ k (Fin.init u) := by
        rw [jointLR_def, fJoint_agnosticCondPMF_one,
          ite_eq_left_iff.mpr fun h ↦ (h hall_prev).elim]
      have hcond_num : agnosticCondPMF 1 k (Fin.init u) (u (Fin.last k)) = 1 := by
        cases k with
        | zero => simp [agnosticCondPMF, hall 0]
        | succ r =>
          have hp0 : (Fin.init u) 0 = true := hall_prev 0
          change (if (Fin.init u) 0 = true then
              agnosticJointPMF (r + 1) 1 (Fin.snoc (Fin.init u) (u (Fin.last (r + 1)))) /
                agnosticJointPMF r 1 (Fin.init u) else 0) = 1
          rw [ite_eq_left_iff.mpr fun h ↦ (h hp0).elim, Fin.snoc_init_self,
            agnosticJointPMF_def, ite_eq_left_iff.mpr fun h ↦ (h (hall 0)).elim,
            agnosticMajCount_allTrue (r + 1) hall,
            agnosticJointPMF_def, ite_eq_left_iff.mpr fun h ↦ (h hp0).elim,
            agnosticMajCount_allTrue r hall_prev]
          simp
      have hfjoint_succ :
          fJoint (E := fun _ ↦ Bool) agnosticCondPMF θ₀ (k + 1) u =
            θ₀ ^ (k + 1) + (1 - θ₀) ^ (k + 1) := by
        rcases eq_or_lt_of_le hθ₀.2 with rfl | h₀_lt
        · rw [fJoint_agnosticCondPMF_one, ite_eq_left_iff.mpr fun h ↦ (h hall).elim]; simp
        · rw [fJoint_agnosticCondPMF_succ ⟨by linarith [hθ₀.1], h₀_lt⟩ k u,
            agnosticJointPMF_def, ite_eq_left_iff.mpr fun h ↦ (h (hall 0)).elim,
            agnosticMajCount_allTrue k hall]; simp
      have hpos1 : 0 < fJoint (E := fun _ ↦ Bool) agnosticCondPMF θ₀ k (Fin.init u) := by
        have hθ₀_pos : 0 < θ₀ := by linarith [hθ₀.1]
        have h1m_nonneg : 0 ≤ 1 - θ₀ := sub_nonneg.2 hθ₀.2
        cases k with
        | zero => rw [fJoint_zero]; exact zero_lt_one
        | succ r =>
          rcases eq_or_lt_of_le hθ₀.2 with rfl | h₀_lt
          · rw [fJoint_agnosticCondPMF_one, ite_eq_left_iff.mpr fun h ↦ (h hall_prev).elim]
            exact zero_lt_one
          · rw [fJoint_agnosticCondPMF_succ ⟨hθ₀_pos, h₀_lt⟩ r (Fin.init u),
              agnosticJointPMF_def, ite_eq_left_iff.mpr fun h ↦ (h (hall_prev 0)).elim]
            positivity
      rw [hstat1, hjlr_prev, condLR_def, hcond_num, ← hfjoint_succ, fJoint_succ,
        div_div_eq_mul_div, div_one, one_div_mul_eq_div, div_mul_eq_div_div, div_self hpos1.ne']
    · have hlt_maj := agnosticMajCount_lt_of_not_allTrue k (hu0 (Nat.zero_lt_succ k)) hall
      have hstat0 :
          statLR (agnosticStatDensity k) (agnosticStatSupp k) θ₀ 1 (agnosticStat k u) = 0 := by
        rw [statLR_of_mem (agnosticStat_mem_agnosticStatSupp k u), agnosticStat_def,
          agnosticStatDensity_one_eq_zero_of_lt (agnosticMajCount_le k u)
            (two_mul_agnosticMajCount_ge k u) hlt_maj, zero_div]
      have hcond0 :
          condLR (E := fun _ ↦ Bool) agnosticCondPMF θ₀ 1 k (Fin.init u) (u (Fin.last k)) = 0 := by
        rw [condLR_def]
        cases k with
        | zero =>
          have hl : u (Fin.last 0) = false := by
            by_contra ht; apply hall; intro i; fin_cases i
            exact Bool.eq_true_of_not_eq_false ht
          rw [agnosticCondPMF, hl]; simp
        | succ r =>
          change (if (Fin.init u) 0 = true then
              agnosticJointPMF (r + 1) 1 (Fin.snoc (Fin.init u) (u (Fin.last (r + 1)))) /
                agnosticJointPMF r 1 (Fin.init u) else 0) / _ = 0
          rw [Fin.snoc_init_self]
          split_ifs with hp0
          · have hpos1 : 0 < agnosticMajCount (r + 1) u := by
              have := two_mul_agnosticMajCount_ge (r + 1) u; omega
            have hpos2 : 0 < r + 2 - agnosticMajCount (r + 1) u := by omega
            have hnum0 : agnosticJointPMF (r + 1) 1 u = 0 := by
              change (if (Fin.init u) 0 = true then _ else 0) = 0
              rw [ite_eq_left_iff.mpr fun h ↦ (h hp0).elim]
              simp [zero_pow hpos1.ne', zero_pow hpos2.ne']
            rw [hnum0, zero_div, zero_div]
          · exact zero_div _
      rw [hstat0, zero_div, hcond0]

private lemma prodCondStatLR_eq_jointLR_allTrue {θ₀ θPlus : ℝ}
    (hθ₀ : θ₀ ∈ Icc (1 / 2 : ℝ) 1) (hθPlus : θPlus ∈ Icc (1 / 2 : ℝ) 1) (hle : θPlus ≤ θ₀) :
    ∀ m : ℕ,
      (∏ i : Fin m, condStatLR (E := fun _ ↦ Bool) agnosticCondPMF agnosticStatDensity
        agnosticStatSupp θ₀ θPlus i.val (fun _ : Fin i.val ↦ true)
        (agnosticStat i.val (fun _ : Fin (i.val + 1) ↦ true))) =
        jointLR (E := fun _ ↦ Bool) agnosticCondPMF θ₀ θPlus m (fun _ : Fin m ↦ true)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prodCondStatLR_eq_jointLR_allTrue hθ₀ hθPlus hle k, jointLR_succ]
    change (jointLR (E := fun _ ↦ Bool) agnosticCondPMF θ₀ θPlus k (fun _ : Fin k ↦ true)) *
        condStatLR (E := fun _ ↦ Bool) agnosticCondPMF agnosticStatDensity agnosticStatSupp
          θ₀ θPlus k (fun _ : Fin k ↦ true) (agnosticStat k (fun _ : Fin (k + 1) ↦ true)) =
      (jointLR (E := fun _ ↦ Bool) agnosticCondPMF θ₀ θPlus k (fun _ : Fin k ↦ true)) *
        condLR (E := fun _ ↦ Bool) agnosticCondPMF θ₀ θPlus k (fun _ : Fin k ↦ true) true
    rw [condStatLR_def]
    congr 1
    rcases eq_or_lt_of_le hθ₀.2 with rfl | h₀_lt
    · rcases eq_or_lt_of_le hle with rfl | hPlus_lt
      · rw [condLR_def, jointLR_def, fJoint_agnosticCondPMF_one,
          ite_eq_left_iff.mpr fun h ↦ (h fun _ ↦ rfl).elim, div_one,
          statLR_of_mem (agnosticStat_mem_agnosticStatSupp k _),
          agnosticStatDensity_of_mem (agnosticStat_mem_agnosticStatSupp k _),
          agnosticStat_def, agnosticMajCount_allTrue k fun _ ↦ rfl,
          agnosticStatPMF_natCast (k + 1) (k + 1) le_rfl 1]
        have hc1 : agnosticCondPMF 1 k (fun _ : Fin k ↦ true) true = 1 := by
          cases k with
          | zero => simp [agnosticCondPMF]
          | succ r =>
            have hsnoc : Fin.snoc (fun _ : Fin (r + 1) ↦ true) true =
                fun _ : Fin (r + 2) ↦ true := by ext j; cases j using Fin.lastCases <;> simp
            change (if (fun _ : Fin (r + 1) ↦ true) 0 = true then
                agnosticJointPMF (r + 1) 1 (Fin.snoc _ true) / agnosticJointPMF r 1 _ else 0) = 1
            rw [hsnoc, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
              agnosticJointPMF_allTrue, agnosticJointPMF_allTrue]; simp
        rw [hc1]; simp
      · have hθPlus01 : θPlus ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθPlus.1], hPlus_lt⟩
        rw [condLR_def, jointLR_def, fJoint_agnosticCondPMF_one,
          ite_eq_left_iff.mpr fun h ↦ (h fun _ ↦ rfl).elim, div_one,
          statLR_of_mem (agnosticStat_mem_agnosticStatSupp k _),
          agnosticStatDensity_of_mem (agnosticStat_mem_agnosticStatSupp k _),
          agnosticStatDensity_of_mem (agnosticStat_mem_agnosticStatSupp k _),
          agnosticStat_def, agnosticMajCount_allTrue k fun _ ↦ rfl,
          agnosticStatPMF_natCast (k + 1) (k + 1) le_rfl 1,
          agnosticStatPMF_natCast (k + 1) (k + 1) le_rfl θPlus]
        simp only [Nat.sub_self, pow_zero, mul_one, one_pow]
        cases k with
        | zero => simp [agnosticCondPMF]
        | succ r =>
          have hsnoc : Fin.snoc (fun _ : Fin (r + 1) ↦ true) true =
              fun _ : Fin (r + 2) ↦ true := by ext j; cases j using Fin.lastCases <;> simp
          rw [fJoint_agnosticCondPMF_succ hθPlus01 r _, agnosticJointPMF_allTrue]
          dsimp only [agnosticCondPMF]
          rw [hsnoc, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
            agnosticJointPMF_allTrue, agnosticJointPMF_allTrue,
            agnosticJointPMF_allTrue, agnosticJointPMF_allTrue]
          simp only [sub_self, zero_pow (Nat.succ_ne_zero _), add_zero, ↓reduceIte, one_pow,
            div_one]
    · have hsnoc : Fin.snoc (fun _ : Fin k ↦ true) true = fun _ : Fin (k + 1) ↦ true := by
        ext j; cases j using Fin.lastCases <;> simp
      have hsupp : Fin.snoc (fun _ : Fin k ↦ true) true ∈
          suppJoint (E := fun _ ↦ Bool) agnosticStepSupp (k + 1) := by
        rw [hsnoc, suppJoint_agnosticStepSupp_succ]
      have heq_both := condLR_eq_condStatLR (E := fun _ ↦ Bool)
        hasElementaryCondDensities_agnosticBernoulli
        hasNeymanFisherSufficiency_agnosticBernoulli
        ⟨hθ₀.1, h₀_lt⟩ ⟨hθPlus.1, lt_of_le_of_lt hle h₀_lt⟩ hsupp
      rw [condStatLR_def, hsnoc] at heq_both
      exact heq_both.symm

/-- **Appendix B.3 Supermartingale Theorem (`jointLRProcess`, lower-null direction)**:
for all `1 / 2 ≤ θ ≤ θ₀ ≤ θPlus ≤ 1`, the label-agnostic Bernoulli likelihood ratio process
`\label{eq:agnostic.bernoulli}` (`jointLRProcess`) is a test supermartingale on the coarsened
filtration under `bernoulliSeqMeasure θ`. -/
theorem isTestSupermartingale_jointLRProcess_agnosticBernoulli_of_le
    {θ θ₀ θPlus : ℝ} (hθ : θ ∈ Icc (1 / 2 : ℝ) 1)
    (hθ₀ : θ₀ ∈ Icc (1 / 2 : ℝ) 1) (hθPlus : θPlus ∈ Icc (1 / 2 : ℝ) 1)
    (hle₀ : θ ≤ θ₀) (hlePlus : θ₀ ≤ θPlus) :
    IsTestSupermartingale
      (jointLRProcess (E := fun _ ↦ Bool) (fun i (Y : ℕ → Bool) ↦ agnosticObs Y i)
        agnosticCondPMF θ₀ θPlus)
      (prefixFiltration (E := fun _ ↦ Bool) (fun i (Y : ℕ → Bool) ↦ agnosticObs Y i)
        measurable_agnosticObs)
      (bernoulliSeqMeasure θ) := by
  have hθ01 : θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
  rcases eq_or_lt_of_le hθPlus.2 with rfl | hPlus_lt
  · rcases eq_or_lt_of_le hlePlus with rfl | h₀_lt
    · refine isTestSupermartingale_allTrueIndicator hθ01
        (stronglyAdapted_jointLRProcess_agnosticBernoulli 1 1)
        (fun _ ↦ 1) (by ext Y; simp [jointLRProcess_def])
        (fun k ↦ by
          ext Y; simp only [jointLRProcess_def, jointLR_def, fJoint_agnosticCondPMF_one]
          by_cases hY : ∀ i : Fin (k + 1), agnosticObs Y i.val = true
          · have hm : Y ∈ allTrueEvent (k + 1) := hY
            have hY' : ∀ i : Fin (k + 1),
                prefixObs (E := fun _ ↦ Bool) agnosticU (k + 1) Y i = true := hY
            rw [indicator_of_mem hm, ite_eq_left_iff.mpr fun h ↦ (h hY').elim]; simp
          · have hn : Y ∉ allTrueEvent (k + 1) := hY
            have hY' : ¬∀ i : Fin (k + 1),
                prefixObs (E := fun _ ↦ Bool) agnosticU (k + 1) Y i = true := hY
            rw [indicator_of_notMem hn, ite_eq_right_iff.mpr fun h ↦ (hY' h).elim, zero_div])
        (fun _ ↦ zero_le_one) (by linarith [hθ01.1, hθ01.2])
        (fun k ↦ by
          have hp := poly_ratio_step_le hθ ⟨by norm_num, le_rfl⟩ hθ.2 (k + 1)
          simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero _), add_zero] at hp
          simpa only [one_mul, mul_one] using hp)
    · have hθ₀01 : θ₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ₀.1], h₀_lt⟩
      refine isTestSupermartingale_allTrueIndicator hθ01
        (stronglyAdapted_jointLRProcess_agnosticBernoulli θ₀ 1)
        (fun m ↦ 1 / (θ₀ ^ m + (1 - θ₀) ^ m)) (by ext Y; simp [jointLRProcess_def])
        (fun k ↦ jointLRProcess_one_succ_eq_indicator hθ₀01 k)
        (fun k ↦ by positivity [hθ₀01.1])
        (by simp only [pow_one]; ring_nf; exact le_rfl)
        (fun k ↦ by
          have hden2 : 0 < θ₀ ^ (k + 2) + (1 - θ₀) ^ (k + 2) := by positivity [hθ₀01.1]
          have hden1 : 0 < θ₀ ^ (k + 1) + (1 - θ₀) ^ (k + 1) := by positivity [hθ₀01.1]
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hden2 hden1]
          exact poly_ratio_step_le hθ hθ₀ hle₀ (k + 1))
  · exact isTestSupermartingale_jointLRProcess_of_sufficient_mlr (E := fun _ ↦ Bool)
      hasElementaryCondDensities_agnosticBernoulli hasNeymanFisherSufficiency_agnosticBernoulli
      hasCoordinateDensityLaw_agnosticBernoulli
      ⟨hθ.1, lt_of_le_of_lt (le_trans hle₀ hlePlus) hPlus_lt⟩
      ⟨hθ₀.1, lt_of_le_of_lt hlePlus hPlus_lt⟩ ⟨hθPlus.1, hPlus_lt⟩ hle₀ hlePlus

/-- **Appendix B.3 Supermartingale Theorem (`prodCondStatLRProcess`, lower-null direction)**:
for all `1 / 2 ≤ θ ≤ θ₀ ≤ θPlus ≤ 1`, the product of conditional sufficient-statistic likelihood
ratios (`prodCondStatLRProcess`) is a test supermartingale on the coarsened filtration under
`bernoulliSeqMeasure θ`. -/
theorem isTestSupermartingale_prodCondStatLRProcess_agnosticBernoulli_of_le
    {θ θ₀ θPlus : ℝ} (hθ : θ ∈ Icc (1 / 2 : ℝ) 1)
    (hθ₀ : θ₀ ∈ Icc (1 / 2 : ℝ) 1) (hθPlus : θPlus ∈ Icc (1 / 2 : ℝ) 1)
    (hle₀ : θ ≤ θ₀) (hlePlus : θ₀ ≤ θPlus) :
    IsTestSupermartingale
      (prodCondStatLRProcess (E := fun _ ↦ Bool) (fun i (Y : ℕ → Bool) ↦ agnosticObs Y i)
        agnosticCondPMF agnosticStat agnosticStatDensity agnosticStatSupp θ₀ θPlus)
      (prefixFiltration (E := fun _ ↦ Bool) (fun i (Y : ℕ → Bool) ↦ agnosticObs Y i)
        measurable_agnosticObs)
      (bernoulliSeqMeasure θ) := by
  rcases eq_or_lt_of_le hθPlus.2 with rfl | hPlus_lt
  · have : IsProbabilityMeasure (bernoulliSeqMeasure θ) :=
      isProbabilityMeasure_bernoulliSeqMeasure ⟨by linarith [hθ.1], hθ.2⟩
    exact isTestSupermartingale_of_ae_eq
      (stronglyAdapted_prodCondStatLRProcess_agnosticBernoulli θ₀ 1)
      (isTestSupermartingale_jointLRProcess_agnosticBernoulli_of_le hθ hθ₀ hθPlus hle₀ hlePlus)
      fun m ↦ Eventually.of_forall fun _ ↦
        (prodCondStatLR_eq_jointLR_of_one_right hθ₀ m _ fun _ ↦ by simp).symm
  · exact isTestSupermartingale_prodCondStatLRProcess_of_sufficient_mlr (E := fun _ ↦ Bool)
      hasElementaryCondDensities_agnosticBernoulli hasNeymanFisherSufficiency_agnosticBernoulli
      hasCoordinateDensityLaw_agnosticBernoulli
      ⟨hθ.1, lt_of_le_of_lt (le_trans hle₀ hlePlus) hPlus_lt⟩
      ⟨hθ₀.1, lt_of_le_of_lt hlePlus hPlus_lt⟩ ⟨hθPlus.1, hPlus_lt⟩ hle₀ hlePlus

private lemma jointLR_one_sub (θ₀ θPlus : ℝ) (m : ℕ) (u : Fin m → Bool) :
    jointLR (E := fun _ ↦ Bool) (fun r ↦ agnosticCondPMF (1 - r)) (1 - θ₀) (1 - θPlus) m u =
      jointLR (E := fun _ ↦ Bool) agnosticCondPMF θ₀ θPlus m u := by
  simp only [jointLR_def, fJoint_one_sub, sub_sub_cancel]

private lemma statLR_neg (θ₀ θPlus : ℝ) (k : ℕ) (t : ℝ) :
    statLR (agnosticNegStatDensity k) (agnosticNegStatSupp k) (1 - θ₀) (1 - θPlus) (-t) =
      statLR (agnosticStatDensity k) (agnosticStatSupp k) θ₀ θPlus t := by
  by_cases ht : t ∈ agnosticStatSupp k
  · have hneg : -t ∈ agnosticNegStatSupp k := ⟨t, ht, rfl⟩
    rw [statLR_of_mem hneg, statLR_of_mem ht]
    simp only [agnosticNegStatDensity_apply, neg_neg, sub_sub_cancel]
  · have hneg : -t ∉ agnosticNegStatSupp k := by
      rintro ⟨s, hs, heq⟩; exact ht (neg_injective heq ▸ hs)
    rw [statLR_of_notMem hneg, statLR_of_notMem ht]

/-- **Appendix B.3 Supermartingale Theorem (`jointLRProcess`, upper-null direction)**:
symmetrically, for all `1 / 2 ≤ θPlus ≤ θ₀ ≤ θ ≤ 1`, the label-agnostic Bernoulli likelihood ratio
process `\label{eq:agnostic.bernoulli}` (`jointLRProcess`) is a test supermartingale on the
coarsened filtration under `bernoulliSeqMeasure θ`. -/
theorem isTestSupermartingale_jointLRProcess_agnosticBernoulli_of_ge
    {θ θ₀ θPlus : ℝ} (hθ : θ ∈ Icc (1 / 2 : ℝ) 1)
    (hθ₀ : θ₀ ∈ Icc (1 / 2 : ℝ) 1) (hθPlus : θPlus ∈ Icc (1 / 2 : ℝ) 1)
    (hlePlus : θPlus ≤ θ₀) (hle₀ : θ₀ ≤ θ) :
    IsTestSupermartingale
      (jointLRProcess (E := fun _ ↦ Bool) (fun i (Y : ℕ → Bool) ↦ agnosticObs Y i)
        agnosticCondPMF θ₀ θPlus)
      (prefixFiltration (E := fun _ ↦ Bool) (fun i (Y : ℕ → Bool) ↦ agnosticObs Y i)
        measurable_agnosticObs)
      (bernoulliSeqMeasure θ) := by
  have hpref_true : ∀ m,
      prefixObs (E := fun _ ↦ Bool) agnosticU m (fun _ : ℕ ↦ true) = fun _ : Fin m ↦ true :=
    fun _ ↦ by ext; rfl
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
  · refine isTestSupermartingale_of_dirac_true
      (stronglyAdapted_jointLRProcess_agnosticBernoulli θ₀ θPlus)
      (by simp [jointLRProcess_def])
      (fun m ↦ ?_) (fun m ↦ ?_)
    · cases m with
      | zero => simp [jointLRProcess_def]
      | succ k =>
        rcases eq_or_lt_of_le hθ₀.2 with rfl | h₀_lt
        · rw [jointLRProcess_def, jointLR_def, fJoint_agnosticCondPMF_one]
          refine div_nonneg ?_ (by split_ifs <;> norm_num)
          rcases eq_or_lt_of_le hθPlus.2 with rfl | hPlus_lt
          · rw [fJoint_agnosticCondPMF_one]; split_ifs <;> norm_num
          · rw [fJoint_agnosticCondPMF_succ ⟨by linarith [hθPlus.1], hPlus_lt⟩]
            exact agnosticJointPMF_nonneg ⟨by linarith [hθPlus.1], hPlus_lt.le⟩ _
        · have hθ₀01 : θ₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ₀.1], h₀_lt⟩
          have hθPlus01 : θPlus ∈ Ioo (0 : ℝ) 1 :=
            ⟨by linarith [hθPlus.1], lt_of_le_of_lt hlePlus h₀_lt⟩
          simp only [jointLRProcess_def, jointLR_def,
            fJoint_agnosticCondPMF_succ hθPlus01, fJoint_agnosticCondPMF_succ hθ₀01]
          exact div_nonneg (agnosticJointPMF_nonneg ⟨hθPlus01.1.le, hθPlus01.2.le⟩ _)
            (agnosticJointPMF_nonneg ⟨hθ₀01.1.le, hθ₀01.2.le⟩ _)
    · rcases eq_or_lt_of_le hθ₀.2 with rfl | h₀_lt
      · rcases eq_or_lt_of_le hlePlus with rfl | hPlus_lt
        · cases m with
          | zero => simp [jointLRProcess_def, condLR_def, agnosticCondPMF]
          | succ k =>
            simp only [jointLRProcess_def, jointLR_def, fJoint_agnosticCondPMF_one, hpref_true]
            simp
        · have hθPlus01 : θPlus ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθPlus.1], hPlus_lt⟩
          cases m with
          | zero =>
            simp only [jointLRProcess_def, jointLR_def,
              fJoint_agnosticCondPMF_succ hθPlus01, fJoint_agnosticCondPMF_one, fJoint_zero,
              hpref_true]
            rw [ite_eq_left_iff.mpr fun h ↦ (h fun _ ↦ trivial).elim, div_one, div_one,
              ← sum_agnosticJointPMF_eq_one 0 θPlus]
            exact Finset.single_le_sum
              (fun v _ ↦ agnosticJointPMF_nonneg ⟨hθPlus01.1.le, hθPlus01.2.le⟩ v)
              (Finset.mem_univ _)
          | succ k =>
            simp only [jointLRProcess_def, jointLR_def,
              fJoint_agnosticCondPMF_succ hθPlus01, fJoint_agnosticCondPMF_one, hpref_true,
              agnosticJointPMF_allTrue]
            rw [ite_eq_left_iff.mpr fun h ↦ (h fun _ ↦ trivial).elim,
              ite_eq_left_iff.mpr fun h ↦ (h fun _ ↦ trivial).elim, div_one, div_one]
            have hpoly := poly_ratio_step_le hθPlus hθ₀ hlePlus (k + 1)
            simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero _), add_zero, mul_one] at hpoly
            exact hpoly
      · have hθ₀01 : θ₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ₀.1], h₀_lt⟩
        have hθPlus01 : θPlus ∈ Ioo (0 : ℝ) 1 :=
          ⟨by linarith [hθPlus.1], lt_of_le_of_lt hlePlus h₀_lt⟩
        cases m with
        | zero =>
          simp only [jointLRProcess_def, jointLR_def,
            fJoint_agnosticCondPMF_succ hθPlus01, fJoint_agnosticCondPMF_succ hθ₀01, fJoint_zero,
            hpref_true, agnosticJointPMF_allTrue]
          ring_nf; exact le_rfl
        | succ k =>
          simp only [jointLRProcess_def, jointLR_def,
            fJoint_agnosticCondPMF_succ hθPlus01, fJoint_agnosticCondPMF_succ hθ₀01, hpref_true,
            agnosticJointPMF_allTrue]
          have hden1 : 0 < θ₀ ^ (k + 2) + (1 - θ₀) ^ (k + 2) := by positivity [hθ₀01.1]
          have hden0 : 0 < θ₀ ^ (k + 1) + (1 - θ₀) ^ (k + 1) := by positivity [hθ₀01.1]
          rw [div_le_div_iff₀ hden1 hden0]
          exact poly_ratio_step_le hθPlus hθ₀ hlePlus (k + 1)
  · have hsub := isTestSupermartingale_jointLRProcess_of_sufficient_mlr (E := fun _ ↦ Bool)
      hasElementaryCondDensities_agnosticBernoulli_one_sub
      hasNeymanFisherSufficiency_agnosticBernoulli_one_sub
      hasCoordinateDensityLaw_agnosticBernoulli_one_sub
      (δ := 1 - θ) (δ₀ := 1 - θ₀) (δPlus := 1 - θPlus)
      ⟨by linarith, by linarith [hθ.1]⟩
      ⟨by linarith [lt_of_le_of_lt hle₀ hθ_lt], by linarith [hθ₀.1]⟩
      ⟨by linarith [lt_of_le_of_lt (le_trans hlePlus hle₀) hθ_lt], by linarith [hθPlus.1]⟩
      (by linarith) (by linarith)
    have hproc_eq :
        jointLRProcess (E := fun _ ↦ Bool) agnosticU
          (fun η ↦ agnosticCondPMF (1 - η)) (1 - θ₀) (1 - θPlus) =
        jointLRProcess (E := fun _ ↦ Bool) agnosticU agnosticCondPMF θ₀ θPlus := by
      ext m Y; simp only [jointLRProcess_def, jointLR_one_sub]
    rw [hproc_eq, sub_sub_cancel] at hsub
    exact hsub

/-- **Appendix B.3 Supermartingale Theorem (`prodCondStatLRProcess`, upper-null direction)**:
symmetrically, for all `1 / 2 ≤ θPlus ≤ θ₀ ≤ θ ≤ 1`, the product of conditional
sufficient-statistic likelihood ratios (`prodCondStatLRProcess`) is a test supermartingale on the
coarsened filtration under `bernoulliSeqMeasure θ`. -/
theorem isTestSupermartingale_prodCondStatLRProcess_agnosticBernoulli_of_ge
    {θ θ₀ θPlus : ℝ} (hθ : θ ∈ Icc (1 / 2 : ℝ) 1)
    (hθ₀ : θ₀ ∈ Icc (1 / 2 : ℝ) 1) (hθPlus : θPlus ∈ Icc (1 / 2 : ℝ) 1)
    (hlePlus : θPlus ≤ θ₀) (hle₀ : θ₀ ≤ θ) :
    IsTestSupermartingale
      (prodCondStatLRProcess (E := fun _ ↦ Bool) (fun i (Y : ℕ → Bool) ↦ agnosticObs Y i)
        agnosticCondPMF agnosticStat agnosticStatDensity agnosticStatSupp θ₀ θPlus)
      (prefixFiltration (E := fun _ ↦ Bool) (fun i (Y : ℕ → Bool) ↦ agnosticObs Y i)
        measurable_agnosticObs)
      (bernoulliSeqMeasure θ) := by
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
  · have : IsProbabilityMeasure (bernoulliSeqMeasure 1) :=
      isProbabilityMeasure_bernoulliSeqMeasure ⟨zero_le_one, le_rfl⟩
    refine isTestSupermartingale_of_ae_eq
      (stronglyAdapted_prodCondStatLRProcess_agnosticBernoulli θ₀ θPlus)
      (isTestSupermartingale_jointLRProcess_agnosticBernoulli_of_ge
        ⟨by norm_num, le_rfl⟩ hθ₀ hθPlus hlePlus hle₀) fun m ↦ ?_
    filter_upwards [bernoulliSeqMeasure_one_ae_prefixObs m] with Y hY
    simp only [jointLRProcess_def, prodCondStatLRProcess_def, hY]
    have hprod :
        (∏ i : Fin m, condStatLR (E := fun _ ↦ Bool) agnosticCondPMF agnosticStatDensity
          agnosticStatSupp θ₀ θPlus i.val (prefixObs (E := fun _ ↦ Bool) agnosticU i.val Y)
          (agnosticStat i.val (prefixObs (E := fun _ ↦ Bool) agnosticU (i.val + 1) Y))) =
        ∏ i : Fin m, condStatLR (E := fun _ ↦ Bool) agnosticCondPMF agnosticStatDensity
          agnosticStatSupp θ₀ θPlus i.val (fun _ : Fin i.val ↦ true)
          (agnosticStat i.val (fun _ : Fin (i.val + 1) ↦ true)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi1 : prefixObs (E := fun _ ↦ Bool) agnosticU i.val Y = fun _ : Fin i.val ↦ true := by
        ext j; exact congrFun hY ⟨j.val, lt_trans j.isLt i.isLt⟩
      have hi2 : prefixObs (E := fun _ ↦ Bool) agnosticU (i.val + 1) Y =
          fun _ : Fin (i.val + 1) ↦ true := by
        ext j; exact congrFun hY ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt i.isLt)⟩
      rw [hi1, hi2]
    rw [hprod]
    exact (prodCondStatLR_eq_jointLR_allTrue hθ₀ hθPlus hlePlus m).symm
  · have hsub := isTestSupermartingale_prodCondStatLRProcess_of_sufficient_mlr (E := fun _ ↦ Bool)
      hasElementaryCondDensities_agnosticBernoulli_one_sub
      hasNeymanFisherSufficiency_agnosticBernoulli_one_sub
      hasCoordinateDensityLaw_agnosticBernoulli_one_sub
      (δ := 1 - θ) (δ₀ := 1 - θ₀) (δPlus := 1 - θPlus)
      ⟨by linarith, by linarith [hθ.1]⟩
      ⟨by linarith [lt_of_le_of_lt hle₀ hθ_lt], by linarith [hθ₀.1]⟩
      ⟨by linarith [lt_of_le_of_lt (le_trans hlePlus hle₀) hθ_lt], by linarith [hθPlus.1]⟩
      (by linarith) (by linarith)
    have hproc_eq :
        prodCondStatLRProcess (E := fun _ ↦ Bool) agnosticU
          (fun η ↦ agnosticCondPMF (1 - η)) agnosticNegStat agnosticNegStatDensity
          agnosticNegStatSupp (1 - θ₀) (1 - θPlus) =
        prodCondStatLRProcess (E := fun _ ↦ Bool) agnosticU agnosticCondPMF agnosticStat
          agnosticStatDensity agnosticStatSupp θ₀ θPlus := by
      ext m Y
      simp only [prodCondStatLRProcess_def, condStatLR_def, agnosticNegStat_apply, statLR_neg,
        jointLR_one_sub]
    rw [hproc_eq, sub_sub_cancel] at hsub
    exact hsub

end SequentialModelAndSupermartingales

end Papers.arxiv_2502_04208

end
