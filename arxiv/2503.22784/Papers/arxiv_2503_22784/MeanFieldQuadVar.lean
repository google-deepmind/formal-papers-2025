module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Lambert, Emmanuel Schertzer, Yannic
   Wenzel, "Geometry and stability of species complexes: larger species speciate less often",
   arXiv:2503.22784 (v3), https://arxiv.org/abs/2503.22784. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.MarkovProcess.RateEvolution
public import PaperLib.Probability.SkorokhodSpace.HalfLine
public import Papers.arxiv_2503_22784.DynkinMartingale
public import Papers.arxiv_2503_22784.Partitions
public import Papers.arxiv_2503_22784.UniformizedCtmc

import Papers.arxiv_2503_22784.DynkinStopping
import TauCeti.Analysis.ODE.Gronwall

/-!
# Canonical $L$-Locus CTMC, Martingale Quadratic Variation, and Grönwall Coupling

Constructs the canonical uniformization-rate-free $L$-locus allelic partition continuous-time
Markov chain $(\vec{\Pi}^{(L)}_t)_{t \ge 0}$, establishes the Dynkin martingale quadratic
variation bound $\langle M^L_\pi \rangle_t = O(1/L)$, and proves a pathwise Grönwall
$L^2$-supremum coupling of the empirical partition frequency process to the deterministic
nonlinear Kolmogorov ODE flow. All results depend only on standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.22784».singleLocusRateBound`,
  `Papers.«arxiv-2503.22784».canonicalLocusUnifRate`,
  `Papers.«arxiv-2503.22784».LocusSample`, `Papers.«arxiv-2503.22784».locusMeasure`,
  `Papers.«arxiv-2503.22784».locusProcess`, `Papers.«arxiv-2503.22784».empiricalFreqVec`,
  `Papers.«arxiv-2503.22784».empiricalFreqProcess`,
  `Papers.«arxiv-2503.22784».empiricalFreqSkorokhod`,
  `Papers.«arxiv-2503.22784».blockProbCLM`,
  `Papers.«arxiv-2503.22784».empiricalProximityProcess`,
  `Papers.«arxiv-2503.22784».empiricalProximitySkorokhod`.
* `Papers.«arxiv-2503.22784».kolmogorovPartitionDrift`,
  `Papers.«arxiv-2503.22784».empiricalFreqMartingale`,
  `Papers.«arxiv-2503.22784».empiricalFreqQuadVar`,
  `Papers.«arxiv-2503.22784».empiricalFreqMartingale_eq_sub_drift`,
  `Papers.«arxiv-2503.22784».martingale_empiricalFreqMartingale`,
  `Papers.«arxiv-2503.22784».empiricalFreqQuadVar_le_bell`,
  `Papers.«arxiv-2503.22784».integral_sq_empiricalFreqMartingale_le_bell`,
  `Papers.«arxiv-2503.22784».integral_sq_sup_empiricalFreqMartingale_le_bell`.
* `Papers.«arxiv-2503.22784».kolmogorovSimplexFlow`,
  `Papers.«arxiv-2503.22784».norm_kolmogorovSimplexFlow_sub_le`,
  `Papers.«arxiv-2503.22784».norm_empiricalFreqProcess_sub_flow_le`,
  `Papers.«arxiv-2503.22784».integral_sq_sup_empiricalFreqProcess_sub_flow_le`,
  `Papers.«arxiv-2503.22784».measure_exists_dist_empiricalFreqProcess_flow_ge_le`.

## Source correspondence

- `main.tex` (`arXiv:2503.22784v3`):
  - SI Section `\label{chap:master_eq_part}` (lines 1458–1507): canonical $L$-locus CTMC,
    `\eqref{DefXL}`, empirical frequency and genetic proximity processes in Skorokhod space.
  - SI Section `\label{chap:master_eq_part}` (lines 1533–1564): Lemma `\ref{ConvQuadVar}`,
    `\eqref{GenMtg}`, and `\eqref{MajGen}` (`empiricalFreqMartingale_eq_sub_drift`,
    `empiricalFreqQuadVar_le_bell`, `tendsto_empiricalFreqQuadVar_atTop`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2503_22784

/-! ### 1. Canonical $L$-Locus CTMC Construction -/

section CanonicalLocusCTMC

/-- Single-locus uniform rate upper bound
`1 + N |μ| + (∑ i j, |M i j|) * sup_{x ∈ [0, 1]} |h x|`. -/
noncomputable def singleLocusRateBound (N : ℕ) (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) : ℝ :=
  1 + (N : ℝ) * |μ| +
    (∑ i : Fin N, ∑ j : Fin N, |M i j|) * sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `singleLocusRateBound`. -/
theorem singleLocusRateBound_def (N : ℕ) (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) :
    singleLocusRateBound N μ M h = 1 + (N : ℝ) * |μ| +
      (∑ i : Fin N, ∑ j : Fin N, |M i j|) *
        sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1) := by rfl

/-- Strict positivity of `singleLocusRateBound`. -/
theorem singleLocusRateBound_pos (N : ℕ) (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) :
    0 < singleLocusRateBound N μ M h := by
  rw [singleLocusRateBound_def]
  have hs : 0 ≤ sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1) :=
    Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _
  have h1 : 0 ≤ (N : ℝ) * |μ| := mul_nonneg (Nat.cast_nonneg N) (abs_nonneg μ)
  have h2 : 0 ≤ (∑ i : Fin N, ∑ j : Fin N, |M i j|) *
      sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hs
  linarith

/-- Canonical uniformization rate `max 1 (L * singleLocusRateBound N μ M h)` for the $L$-locus
allelic partition CTMC. -/
noncomputable def canonicalLocusUnifRate (N L : ℕ) (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) : ℝ :=
  max 1 ((L : ℝ) * singleLocusRateBound N μ M h)

/-- Definitional expansion of `canonicalLocusUnifRate`. -/
theorem canonicalLocusUnifRate_def (N L : ℕ) (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) :
    canonicalLocusUnifRate N L μ M h = max 1 ((L : ℝ) * singleLocusRateBound N μ M h) := by rfl

/-- Strict positivity of `canonicalLocusUnifRate`. -/
theorem canonicalLocusUnifRate_pos (N L : ℕ) (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) :
    0 < canonicalLocusUnifRate N L μ M h :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- A function continuous on `[0, 1]` has `|h|` bounded above on `[0, 1]`. -/
theorem bddAbove_abs_image_Icc_of_continuousOn {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hh)).bddAbove

/-- A function Lipschitz on `[0, 1]` has `|h|` bounded above on `[0, 1]`. -/
theorem bddAbove_abs_image_Icc_of_lipschitzOnWith {h : ℝ → ℝ} {K : ℝ≥0}
    (hh : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) :
    BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1) :=
  bddAbove_abs_image_Icc_of_continuousOn hh.continuousOn

/-- Off-diagonal nonnegativity of `locusJumpRate μ M h`. -/
theorem hasNonnegOffDiag_locusJumpRate {N L : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j) (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x) :
    ProbabilityTheory.HasNonnegOffDiag (locusJumpRate (N := N) (L := L) μ M h) :=
  fun _ _ _ ↦ locusJumpRate_nonneg hμ hM hh _ _

/-- Departure rate of `locusJumpRate μ M h` bounded by `canonicalLocusUnifRate N L μ M h`. -/
theorem sum_erase_locusJumpRate_le_canonicalLocusUnifRate {N L : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)) (σ : LocusPartitions N L) :
    ∑ σ' ∈ Finset.univ.erase σ, locusJumpRate μ M h σ σ' ≤
      canonicalLocusUnifRate N L μ M h := by
  let C_h : ℝ := sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)
  have hbp (i j : Fin N) : blockProb (empiricalPartitionFreq σ) i j ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← empiricalProximity_eq_blockProb]; exact empiricalProximity_mem_Icc σ i j
  have hh_le (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : h x ≤ C_h :=
    (le_abs_self (h x)).trans (le_csSup hh_bdd ⟨x, hx, rfl⟩)
  have h_all : ∑ σ' : LocusPartitions N L, locusJumpRate μ M h σ σ' ≤
      (L : ℝ) * singleLocusRateBound N μ M h := by
    simp only [locusJumpRate_def]; rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun K _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    let F : AllelicPartition N → ℝ := fun π' ↦
      if π' ≠ σ K then partitionOffDiagRate μ M h (empiricalPartitionFreq σ) (σ K) π' else 0
    have hterm (σ' : LocusPartitions N L) :
        (if Function.update σ K (σ' K) = σ' ∧ σ' K ≠ σ K then
          partitionOffDiagRate μ M h (empiricalPartitionFreq σ) (σ K) (σ' K) else 0) =
        ∑ π' : AllelicPartition N, if σ' = Function.update σ K π' then F π' else 0 := by
      by_cases hupd : Function.update σ K (σ' K) = σ'
      · have hiff (π' : AllelicPartition N) : (σ' = Function.update σ K π') ↔ π' = σ' K :=
          ⟨fun heq ↦ by simpa using (congrFun heq K).symm, fun heq ↦ heq ▸ hupd.symm⟩
        have hsum : (∑ π' : AllelicPartition N, if σ' = Function.update σ K π' then F π' else 0) =
            ∑ π' : AllelicPartition N, if π' = σ' K then F π' else 0 :=
          Finset.sum_congr rfl fun π' _ ↦ by
            by_cases hp : π' = σ' K
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hiff π').2 hp) h),
                ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hiff π').1 h) hp),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
        rw [hsum, Finset.sum_ite_eq' Finset.univ (σ' K)]
        simp only [Finset.mem_univ, ite_true, hupd, true_and, F]
      · rw [Finset.sum_eq_zero (fun π' _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by
            have hk : σ' K = π' := by simpa only [Function.update_self] using congrFun heq K
            rw [hk]; exact heq.symm) hupd),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hupd)]
    simp_rw [hterm]; rw [Finset.sum_comm]
    have hsumF : (∑ π' : AllelicPartition N, ∑ σ' : LocusPartitions N L,
          if σ' = Function.update σ K π' then F π' else 0) = ∑ π' : AllelicPartition N, F π' :=
      Finset.sum_congr rfl fun π' _ ↦ by
        rw [Finset.sum_ite_eq' Finset.univ (Function.update σ K π')]; simp
    rw [hsumF]
    have hF_le : ∑ π' : AllelicPartition N, F π' ≤ ∑ π' : AllelicPartition N,
          partitionOffDiagRate μ M h (empiricalPartitionFreq σ) (σ K) π' :=
      Finset.sum_le_sum fun π' _ ↦ by
        dsimp only [F]; split_ifs
        · exact le_rfl
        · exact partitionOffDiagRate_nonneg hμ hM (fun i j ↦ hh_nn _ (hbp i j)) _ _
    refine hF_le.trans ((sum_partitionOffDiagRate_row_le hM hbp hh_le (σ K)).trans ?_)
    rw [singleLocusRateBound_def, abs_of_nonneg hμ]
    have hM_abs : (∑ i : Fin N, ∑ j : Fin N, |M i j|) = ∑ i : Fin N, ∑ j : Fin N, M i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hM i j)
    rw [hM_abs]; linarith
  rw [canonicalLocusUnifRate_def]
  exact (Finset.sum_le_univ_sum_of_nonneg (locusJumpRate_nonneg hμ hM hh_nn σ)).trans
    (h_all.trans (le_max_right _ _))

/-- Canonical probability sample space for the $L$-locus allelic partition CTMC. -/
abbrev LocusSample (N L : ℕ) : Type := CtmcSample (Fintype.card (LocusPartitions N L))

/-- Canonical probability measure on `LocusSample N L` for the $L$-locus allelic partition CTMC
with initial distribution `ν`, mutation rate `μ`, migration matrix `M`, and feedback `h`, using
the canonical uniformization rate `canonicalLocusUnifRate N L μ M h`. -/
noncomputable def locusMeasure {N L : ℕ} (ν : LocusPartitions N L → ℝ) (hν_nn : ∀ σ, 0 ≤ ν σ)
    (hν_sum : ∑ σ, ν σ = 1) (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)) : Measure (LocusSample N L) :=
  ctmcMeasure ν hν_nn hν_sum (locusJumpRate μ M h)
    (hasNonnegOffDiag_locusJumpRate hμ hM hh_nn) (canonicalLocusUnifRate_pos N L μ M h)
    (sum_erase_locusJumpRate_le_canonicalLocusUnifRate hμ hM hh_nn hh_bdd)

/-- Definitional expansion of `locusMeasure` as a `ctmcMeasure`. -/
theorem locusMeasure_def {N L : ℕ} (ν : LocusPartitions N L → ℝ) (hν_nn : ∀ σ, 0 ≤ ν σ)
    (hν_sum : ∑ σ, ν σ = 1) (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)) :
    locusMeasure ν hν_nn hν_sum μ M h hμ hM hh_nn hh_bdd =
      ctmcMeasure ν hν_nn hν_sum (locusJumpRate μ M h)
        (hasNonnegOffDiag_locusJumpRate hμ hM hh_nn) (canonicalLocusUnifRate_pos N L μ M h)
        (sum_erase_locusJumpRate_le_canonicalLocusUnifRate hμ hM hh_nn hh_bdd) := by rfl

instance isProbabilityMeasure_locusMeasure {N L : ℕ} (ν : LocusPartitions N L → ℝ)
    (hν_nn : ∀ σ, 0 ≤ ν σ) (hν_sum : ∑ σ, ν σ = 1) (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)) :
    IsProbabilityMeasure (locusMeasure ν hν_nn hν_sum μ M h hμ hM hh_nn hh_bdd) := by
  rw [locusMeasure_def]; exact isProbabilityMeasure_ctmcMeasure _ _ _ _ _ _ _

/-- The $L$-locus allelic partition process `t ↦ Π^{(L)}_t(ω) ∈ 𝒫_N^L`. -/
noncomputable def locusProcess (N L : ℕ) (t : ℝ≥0) (ω : LocusSample N L) : LocusPartitions N L :=
  ctmcPath (LocusPartitions N L) t ω

/-- Definitional expansion of `locusProcess`. -/
theorem locusProcess_def (N L : ℕ) (t : ℝ≥0) (ω : LocusSample N L) :
    locusProcess N L t ω = ctmcPath (LocusPartitions N L) t ω := by rfl

/-- Euclidean-space embedding of the empirical partition frequency vector of `σ`. -/
noncomputable def empiricalFreqVec {N L : ℕ} (σ : LocusPartitions N L) :
    EuclideanSpace ℝ (AllelicPartition N) :=
  WithLp.toLp 2 (empiricalPartitionFreq σ)

/-- Definitional expansion of `empiricalFreqVec`. -/
theorem empiricalFreqVec_def {N L : ℕ} (σ : LocusPartitions N L) :
    empiricalFreqVec σ = WithLp.toLp 2 (empiricalPartitionFreq σ) := by rfl

/-- Coordinate evaluation of `empiricalFreqVec`. -/
@[simp, grind =] theorem empiricalFreqVec_apply {N L : ℕ} (σ : LocusPartitions N L)
    (π : AllelicPartition N) : empiricalFreqVec σ π = empiricalPartitionFreq σ π := by rfl

/-- For `0 < L`, `empiricalFreqVec σ` lies in the probability simplex on `AllelicPartition N`. -/
theorem empiricalFreqVec_mem_simplex {N L : ℕ} (hL : 0 < L) (σ : LocusPartitions N L) :
    (∀ π, 0 ≤ empiricalFreqVec σ π) ∧ ∑ π, empiricalFreqVec σ π = 1 :=
  ⟨empiricalPartitionFreq_nonneg σ, sum_empiricalPartitionFreq hL σ⟩

/-- Empirical partition frequency process `X^L_t(ω) ∈ EuclideanSpace ℝ (AllelicPartition N)`. -/
noncomputable def empiricalFreqProcess (N L : ℕ) (t : ℝ≥0) (ω : LocusSample N L) :
    EuclideanSpace ℝ (AllelicPartition N) :=
  empiricalFreqVec (locusProcess N L t ω)

/-- Definitional expansion of `empiricalFreqProcess`. -/
theorem empiricalFreqProcess_def (N L : ℕ) (t : ℝ≥0) (ω : LocusSample N L) :
    empiricalFreqProcess N L t ω = empiricalFreqVec (locusProcess N L t ω) := by rfl

/-- Coordinate evaluation of `empiricalFreqProcess`. -/
@[simp, grind =] theorem empiricalFreqProcess_apply (N L : ℕ) (t : ℝ≥0) (ω : LocusSample N L)
    (π : AllelicPartition N) :
    empiricalFreqProcess N L t ω π = empiricalPartitionFreq (locusProcess N L t ω) π := by rfl

/-- Skorokhod-space realization `X^L(ω) ∈ SkorokhodSpace (EuclideanSpace ℝ (AllelicPartition N))`
of the empirical partition frequency process. -/
noncomputable def empiricalFreqSkorokhod (N L : ℕ) (ω : LocusSample N L) :
    SkorokhodSpace (EuclideanSpace ℝ (AllelicPartition N)) :=
  ctmcSkorokhodPath (S := LocusPartitions N L) empiricalFreqVec ω

/-- Definitional expansion of `empiricalFreqSkorokhod`. -/
theorem empiricalFreqSkorokhod_def (N L : ℕ) (ω : LocusSample N L) :
    empiricalFreqSkorokhod N L ω =
      ctmcSkorokhodPath (S := LocusPartitions N L) empiricalFreqVec ω := by rfl

/-- Time evaluation of `empiricalFreqSkorokhod`. -/
@[simp, grind =] theorem empiricalFreqSkorokhod_apply (N L : ℕ) (ω : LocusSample N L) (t : ℝ≥0) :
    empiricalFreqSkorokhod N L ω t = empiricalFreqProcess N L t ω := by rfl

/-- Continuous linear map projecting a partition frequency vector `η` to the pairwise block
probability matrix `(i, j) ↦ blockProb η i j`. -/
noncomputable def blockProbCLM (N : ℕ) :
    EuclideanSpace ℝ (AllelicPartition N) →L[ℝ] (Fin N → Fin N → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun η i j ↦ blockProb (fun π ↦ η π) i j
      map_add' := fun η₁ η₂ ↦ by
        ext i j; simp only [blockProb_def, Pi.add_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun π _ ↦ by split_ifs <;> ring
      map_smul' := fun c η ↦ by
        ext i j; simp only [blockProb_def, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun π _ ↦ by split_ifs <;> ring }
    (Nat.bell N : ℝ) fun η ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
      change |blockProb (fun π ↦ η π) i j| ≤ (Nat.bell N : ℝ) * ‖η‖; rw [blockProb_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ : AllelicPartition N ↦ ‖η‖) fun π _ ↦ ?_).trans_eq ?_)
      · split_ifs
        · simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le η π
        · simp
      · rw [Finset.sum_const, Finset.card_univ, card_allelicPartition, nsmul_eq_mul]

/-- Entry evaluation of `blockProbCLM`. -/
@[simp, grind =] theorem blockProbCLM_apply (N : ℕ)
    (η : EuclideanSpace ℝ (AllelicPartition N)) (i j : Fin N) :
    blockProbCLM N η i j = blockProb (fun π ↦ η π) i j := by rfl

/-- Empirical genetic proximity process `P^L_t(ω) : Fin N → Fin N → ℝ`. -/
noncomputable def empiricalProximityProcess (N L : ℕ) (t : ℝ≥0) (ω : LocusSample N L) :
    Fin N → Fin N → ℝ :=
  empiricalProximity (locusProcess N L t ω)

/-- Definitional expansion of `empiricalProximityProcess`. -/
theorem empiricalProximityProcess_def (N L : ℕ) (t : ℝ≥0) (ω : LocusSample N L) :
    empiricalProximityProcess N L t ω = empiricalProximity (locusProcess N L t ω) := by rfl

/-- Skorokhod-space realization `P^L(ω) ∈ SkorokhodSpace (Fin N → Fin N → ℝ)` of the empirical
genetic proximity process. -/
noncomputable def empiricalProximitySkorokhod (N L : ℕ) (ω : LocusSample N L) :
    SkorokhodSpace (Fin N → Fin N → ℝ) :=
  ctmcSkorokhodPath (S := LocusPartitions N L) empiricalProximity ω

/-- Definitional expansion of `empiricalProximitySkorokhod`. -/
theorem empiricalProximitySkorokhod_def (N L : ℕ) (ω : LocusSample N L) :
    empiricalProximitySkorokhod N L ω =
      ctmcSkorokhodPath (S := LocusPartitions N L) empiricalProximity ω := by rfl

/-- Time evaluation of `empiricalProximitySkorokhod`. -/
@[simp, grind =] theorem empiricalProximitySkorokhod_apply (N L : ℕ) (ω : LocusSample N L)
    (t : ℝ≥0) : empiricalProximitySkorokhod N L ω t = empiricalProximityProcess N L t ω := by rfl

/-- The empirical genetic proximity trajectory equals the continuous linear Skorokhod pushforward
`SkorokhodSpace.mapCLM (blockProbCLM N)` of the empirical partition frequency trajectory. -/
theorem empiricalProximitySkorokhod_eq_mapCLM (N L : ℕ) (ω : LocusSample N L) :
    empiricalProximitySkorokhod N L ω =
      SkorokhodSpace.mapCLM (blockProbCLM N) (empiricalFreqSkorokhod N L ω) := by
  ext t i j
  simp only [empiricalProximitySkorokhod_apply, empiricalProximityProcess_def,
    SkorokhodSpace.mapCLM_apply, empiricalFreqSkorokhod_apply, blockProbCLM_apply,
    empiricalFreqProcess_apply]
  exact empiricalProximity_eq_blockProb (locusProcess N L t ω) i j

/-- Almost-everywhere Borel measurability of `empiricalFreqSkorokhod` under `locusMeasure`. -/
theorem aemeasurable_empiricalFreqSkorokhod {N L : ℕ} (ν : LocusPartitions N L → ℝ)
    (hν_nn : ∀ σ, 0 ≤ ν σ) (hν_sum : ∑ σ, ν σ = 1) (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)) :
    AEMeasurable (empiricalFreqSkorokhod N L)
      (locusMeasure ν hν_nn hν_sum μ M h hμ hM hh_nn hh_bdd) := by
  rw [locusMeasure_def]; exact aemeasurable_ctmcSkorokhodPath _ _ _ _ _ _ _ _

/-- Almost-everywhere Borel measurability of `empiricalProximitySkorokhod` under
`locusMeasure`. -/
theorem aemeasurable_empiricalProximitySkorokhod {N L : ℕ} (ν : LocusPartitions N L → ℝ)
    (hν_nn : ∀ σ, 0 ≤ ν σ) (hν_sum : ∑ σ, ν σ = 1) (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)) :
    AEMeasurable (empiricalProximitySkorokhod N L)
      (locusMeasure ν hν_nn hν_sum μ M h hμ hM hh_nn hh_bdd) := by
  rw [locusMeasure_def]; exact aemeasurable_ctmcSkorokhodPath _ _ _ _ _ _ _ _

end CanonicalLocusCTMC

/-! ### 2. Empirical Frequency Martingale and $O(1/L)$ Quadratic Variation -/

section QuadraticVariation

/-- Nonlinear Kolmogorov drift vector field `η ↦ η A(η)` on
`EuclideanSpace ℝ (AllelicPartition N)`. -/
noncomputable def kolmogorovPartitionDrift {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η : EuclideanSpace ℝ (AllelicPartition N)) :
    EuclideanSpace ℝ (AllelicPartition N) :=
  Matrix.kolmogorovDrift (fun ξ ↦ partitionRateMatrix μ M h (fun π ↦ ξ π)) η

/-- Definitional expansion of `kolmogorovPartitionDrift`. -/
theorem kolmogorovPartitionDrift_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η : EuclideanSpace ℝ (AllelicPartition N)) :
    kolmogorovPartitionDrift μ M h η =
      Matrix.kolmogorovDrift (fun ξ ↦ partitionRateMatrix μ M h (fun π ↦ ξ π)) η := by
  rfl

/-- Coordinate evaluation of `kolmogorovPartitionDrift`. -/
@[simp, grind =] theorem kolmogorovPartitionDrift_apply {N : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (η : EuclideanSpace ℝ (AllelicPartition N))
    (π : AllelicPartition N) :
    kolmogorovPartitionDrift μ M h η π =
      ∑ π' : AllelicPartition N, η π' * partitionRateMatrix μ M h (fun p ↦ η p) π' π := by
  rw [kolmogorovPartitionDrift_def, Matrix.kolmogorovDrift_apply]

/-- Compensated empirical frequency martingale
`M^L_π(t) = f_π(Π_t) - f_π(Π_0) - ∫_0^t (Q^L f_π)(Π_u) du`. -/
noncomputable def empiricalFreqMartingale {N L : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (π : AllelicPartition N) (t : ℝ≥0) (ω : LocusSample N L) : ℝ :=
  dynkinMartingale (locusJumpRate μ M h) (fun σ ↦ empiricalPartitionFreq σ π) t ω

/-- Definitional expansion of `empiricalFreqMartingale`. -/
theorem empiricalFreqMartingale_def {N L : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (π : AllelicPartition N) (t : ℝ≥0) (ω : LocusSample N L) :
    empiricalFreqMartingale μ M h π t ω =
      dynkinMartingale (locusJumpRate μ M h) (fun σ ↦ empiricalPartitionFreq σ π) t ω := by
  rfl

/-- Predictable quadratic variation `⟨M^L_π⟩_t` of `empiricalFreqMartingale`. -/
noncomputable def empiricalFreqQuadVar {N L : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (π : AllelicPartition N) (t : ℝ≥0) (ω : LocusSample N L) : ℝ :=
  dynkinQuadVar (locusJumpRate μ M h) (fun σ ↦ empiricalPartitionFreq σ π) t ω

/-- Definitional expansion of `empiricalFreqQuadVar`. -/
theorem empiricalFreqQuadVar_def {N L : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (π : AllelicPartition N) (t : ℝ≥0) (ω : LocusSample N L) :
    empiricalFreqQuadVar μ M h π t ω =
      dynkinQuadVar (locusJumpRate μ M h) (fun σ ↦ empiricalPartitionFreq σ π) t ω := by
  rfl

/-- Martingale decomposition identity expressing `empiricalFreqMartingale` via the nonlinear
Kolmogorov drift: `M^L_π(t) = X^L_π(t) - X^L_π(0) - ∫_0^t (G(X^L_u))_π du`. -/
theorem empiricalFreqMartingale_eq_sub_drift {N L : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (π : AllelicPartition N) (t : ℝ≥0) (ω : LocusSample N L) :
    empiricalFreqMartingale μ M h π t ω =
      empiricalFreqProcess N L t ω π - empiricalFreqProcess N L 0 ω π -
        ∫ u in (0 : ℝ)..(t : ℝ),
          kolmogorovPartitionDrift μ M h (empiricalFreqProcess N L u.toNNReal ω) π := by
  rw [empiricalFreqMartingale_def, dynkinMartingale_def]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [kolmogorovPartitionDrift_def, empiricalFreqProcess_def, empiricalFreqVec, locusProcess_def]
  exact locusGenerator_empiricalPartitionFreq_eq_kolmogorovDrift μ M h
    (ctmcPath (LocusPartitions N L) u.toNNReal ω) π

/-- `empiricalFreqMartingale` is a martingale with respect to `ctmcFiltration` under
`locusMeasure`. -/
theorem martingale_empiricalFreqMartingale {N L : ℕ} (ν : LocusPartitions N L → ℝ)
    (hν_nn : ∀ σ, 0 ≤ ν σ) (hν_sum : ∑ σ, ν σ = 1) (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)) (π : AllelicPartition N) :
    Martingale (empiricalFreqMartingale (N := N) (L := L) μ M h π)
      (ctmcFiltration (Fintype.card (LocusPartitions N L)))
      (locusMeasure ν hν_nn hν_sum μ M h hμ hM hh_nn hh_bdd) := by
  rw [locusMeasure_def]
  exact martingale_dynkinMartingale _ _ _ _ _ _ _ _

/-- Pathwise nonnegativity of `empiricalFreqQuadVar`. -/
theorem empiricalFreqQuadVar_nonneg {N L : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ}
    (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (π : AllelicPartition N) (t : ℝ≥0) (ω : LocusSample N L) :
    0 ≤ empiricalFreqQuadVar μ M h π t ω := by
  rw [empiricalFreqQuadVar_def, dynkinQuadVar_def]
  exact intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun u _ ↦
    Finset.sum_nonneg fun σ' _ ↦ mul_nonneg (locusJumpRate_nonneg hμ hM hh_nn _ _) (sq_nonneg _)

/-- Sharp pathwise $O(1/L)$ upper bound on `empiricalFreqQuadVar`. -/
theorem empiricalFreqQuadVar_le {N L : ℕ} (hL : 0 < L) {μ C_h : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h)
    (π : AllelicPartition N) (t : ℝ≥0) (ω : LocusSample N L) :
    empiricalFreqQuadVar μ M h π t ω ≤
      (t : ℝ) * (((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h) / L) := by
  let B : ℝ := ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h) / L
  rw [empiricalFreqQuadVar_def, dynkinQuadVar_def]
  have hint := intervalIntegrable_comp_ctmcPath
    (fun σ : LocusPartitions N L ↦ ∑ σ' : LocusPartitions N L,
      locusJumpRate μ M h σ σ' * (empiricalPartitionFreq σ' π - empiricalPartitionFreq σ π) ^ 2)
    (0 : ℝ) (t : ℝ) ω
  calc ∫ u in (0 : ℝ)..(t : ℝ), ∑ σ' : LocusPartitions N L,
        locusJumpRate μ M h (ctmcPath (LocusPartitions N L) u.toNNReal ω) σ' *
          (empiricalPartitionFreq σ' π -
            empiricalPartitionFreq (ctmcPath (LocusPartitions N L) u.toNNReal ω) π) ^ 2
      ≤ ∫ _u in (0 : ℝ)..(t : ℝ), B :=
        intervalIntegral.integral_mono_on (NNReal.coe_nonneg t) hint intervalIntegrable_const
          fun u _ ↦ locusQuadVarIntegrand_le hL hμ hM hh _ π
    _ = (t : ℝ) * B := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Pathwise quadratic variation bound with Bell-number factor `B_N`:
`⟨M^L_π⟩_t ≤ t * B_N * τ_max / L`. -/
theorem empiricalFreqQuadVar_le_bell {N L : ℕ} (hL : 0 < L) {μ C_h : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h)
    (π : AllelicPartition N) (t : ℝ≥0) (ω : LocusSample N L) :
    empiricalFreqQuadVar μ M h π t ω ≤
      (t : ℝ) *
        ((Nat.bell N : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L := by
  have h1 : (1 : ℝ) ≤ (Nat.bell N : ℝ) := by
    rw [← card_allelicPartition N]; exact_mod_cast (Fintype.card_pos (α := AllelicPartition N))
  have hC_nn : 0 ≤ C_h := (hh 0 ⟨le_rfl, zero_le_one⟩).1.trans (hh 0 ⟨le_rfl, zero_le_one⟩).2
  have hτ_nn : 0 ≤ (N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg N) hμ)
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hM _ _) hC_nn)
  refine (empiricalFreqQuadVar_le hL hμ hM hh π t ω).trans ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (α := ℝ) L)
  have hmul : (N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h ≤
      (Nat.bell N : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hτ_nn
  exact mul_le_mul_of_nonneg_left hmul (NNReal.coe_nonneg t)

/-- Uniform $O(1/L)$ asymptotic decay of the quadratic variation upper bound as `L → ∞`. -/
theorem tendsto_empiricalFreqQuadVar_atTop (N : ℕ) {μ C_h : ℝ} (M : Matrix (Fin N) (Fin N) ℝ)
    (t : ℝ≥0) :
    Tendsto (fun L : ℕ ↦ (t : ℝ) *
        ((Nat.bell N : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / (L : ℝ))
      atTop (𝓝 0) := by
  let c : ℝ := (t : ℝ) *
    ((Nat.bell N : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h))
  have h0 : Tendsto (fun L : ℕ ↦ c * (L : ℝ)⁻¹) atTop (𝓝 (c * 0)) :=
    (tendsto_const_nhds (x := c)).mul
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
  simpa only [c, mul_zero, ← div_eq_mul_inv] using h0

/-- Second-moment $O(1/L)$ bound `𝔼[(M^L_π(t))^2] ≤ t * B_N * τ_max / L`. -/
theorem integral_sq_empiricalFreqMartingale_le_bell {N L : ℕ} (hL : 0 < L)
    (ν : LocusPartitions N L → ℝ) (hν_nn : ∀ σ, 0 ≤ ν σ) (hν_sum : ∑ σ, ν σ = 1)
    {μ C_h : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1))
    (π : AllelicPartition N) (t : ℝ≥0) :
    ∫ ω, (empiricalFreqMartingale μ M h π t ω) ^ 2
        ∂(locusMeasure ν hν_nn hν_sum μ M h hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd) ≤
      (t : ℝ) *
        ((Nat.bell N : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L := by
  let P := locusMeasure ν hν_nn hν_sum μ M h hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd
  have hA_int : Integrable (empiricalFreqQuadVar (N := N) (L := L) μ M h π t) P := by
    let V : LocusPartitions N L → ℝ := fun σ ↦ ∑ σ' : LocusPartitions N L,
      locusJumpRate μ M h σ σ' * (empiricalPartitionFreq σ' π - empiricalPartitionFreq σ π) ^ 2
    refine (integrable_const ((t : ℝ) * ∑ σ, |V σ|)).mono'
      ((stronglyAdapted_dynkinQuadVar (locusJumpRate μ M h)
        (fun σ ↦ empiricalPartitionFreq σ π) t).mono
        ((ctmcFiltration _).le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, empiricalFreqQuadVar_def, dynkinQuadVar_def]
    simpa only [sub_zero] using abs_integral_comp_ctmcPath_le V (NNReal.coe_nonneg t) ω
  calc ∫ ω, (empiricalFreqMartingale μ M h π t ω) ^ 2 ∂P
      = ∫ ω, empiricalFreqQuadVar μ M h π t ω ∂P := by
        simp only [P, locusMeasure_def, empiricalFreqMartingale_def, empiricalFreqQuadVar_def]
        exact integral_sq_dynkinMartingale_eq_integral_dynkinQuadVar _ _ _ _ _ _ _ _ t
    _ ≤ ∫ _ω, ((t : ℝ) *
          ((Nat.bell N : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L) ∂P :=
        integral_mono hA_int (integrable_const _) (empiricalFreqQuadVar_le_bell hL hμ hM hh π t)
    _ = (t : ℝ) *
          ((Nat.bell N : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L := by
        simp [P]

/-- Doob $L^2$ maximal $O(1/L)$ bound `𝔼[(sup_{s ≤ T} |M^L_π(s)|)^2] ≤ 4 T B_N τ_max / L`. -/
theorem integral_sq_sup_empiricalFreqMartingale_le_bell {N L : ℕ} (hL : 0 < L)
    (ν : LocusPartitions N L → ℝ) (hν_nn : ∀ σ, 0 ≤ ν σ) (hν_sum : ∑ σ, ν σ = 1)
    {μ C_h : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1))
    (π : AllelicPartition N) (T : ℝ≥0) :
    ∫ ω, (⨆ s : Iic T, |empiricalFreqMartingale μ M h π s.1 ω|) ^ 2
        ∂(locusMeasure ν hν_nn hν_sum μ M h hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd) ≤
      4 * ((T : ℝ) *
        ((Nat.bell N : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L) := by
  let P := locusMeasure ν hν_nn hν_sum μ M h hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd
  have hdoob : ∫ ω, (⨆ s : Iic T, |empiricalFreqMartingale μ M h π s.1 ω|) ^ 2 ∂P ≤
      4 * ∫ ω, empiricalFreqQuadVar μ M h π T ω ∂P := by
    simp only [P, locusMeasure_def, empiricalFreqMartingale_def, empiricalFreqQuadVar_def]
    exact integral_sq_sup_dynkinMartingale_le ν hν_nn hν_sum (locusJumpRate μ M h)
      (hasNonnegOffDiag_locusJumpRate hμ hM (fun x hx ↦ (hh x hx).1))
      (canonicalLocusUnifRate_pos N L μ M h)
      (sum_erase_locusJumpRate_le_canonicalLocusUnifRate hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd)
      (fun σ ↦ empiricalPartitionFreq σ π) T
  have hqv : ∫ ω, empiricalFreqQuadVar μ M h π T ω ∂P ≤
      (T : ℝ) *
        ((Nat.bell N : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L := by
    have heq : ∫ ω, (empiricalFreqMartingale μ M h π T ω) ^ 2 ∂P =
        ∫ ω, empiricalFreqQuadVar μ M h π T ω ∂P := by
      simp only [P, locusMeasure_def, empiricalFreqMartingale_def, empiricalFreqQuadVar_def]
      exact integral_sq_dynkinMartingale_eq_integral_dynkinQuadVar _ _ _ _ _ _ _ _ T
    rw [← heq]
    exact integral_sq_empiricalFreqMartingale_le_bell hL ν hν_nn hν_sum hμ hM hh hh_bdd π T
  exact hdoob.trans (mul_le_mul_of_nonneg_left hqv (by norm_num))

end QuadraticVariation

/-! ### 3. Pathwise Grönwall $L^2$-Supremum Coupling to the Nonlinear Kolmogorov ODE -/

section GronwallCoupling

/-- Every probability simplex vector in `EuclideanSpace ℝ S` has Euclidean norm at most `1`. -/
theorem norm_le_one_of_mem_simplex {S : Type*} [Fintype S] {η : EuclideanSpace ℝ S}
    (hη : (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1) : ‖η‖ ≤ 1 := by
  refine nonneg_le_nonneg_of_sq_le_sq zero_le_one ?_
  rw [← sq, EuclideanSpace.real_norm_sq_eq, one_mul]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hη.2
  have hle1 : η i ≤ 1 := hη.2 ▸ Finset.single_le_sum (fun j _ ↦ hη.1 j) (Finset.mem_univ i)
  rw [sq]; exact mul_le_of_le_one_right (hη.1 i) hle1

/-- The deterministic nonlinear Kolmogorov ODE flow `t ↦ η(t)` on
`EuclideanSpace ℝ (AllelicPartition N)` solving `η'(t) = η(t) A(η(t))`, `η(0) = η₀`. -/
noncomputable def kolmogorovSimplexFlow {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) :
    EuclideanSpace ℝ (AllelicPartition N) :=
  Matrix.nonlinearMarkovFlow (fun ξ ↦ partitionRateMatrix μ M h (fun π ↦ ξ π)) η₀ t

/-- Definitional expansion of `kolmogorovSimplexFlow`. -/
theorem kolmogorovSimplexFlow_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) :
    kolmogorovSimplexFlow μ M h η₀ t =
      Matrix.nonlinearMarkovFlow (fun ξ ↦ partitionRateMatrix μ M h (fun π ↦ ξ π)) η₀ t := by
  rfl

/-- Initial condition `kolmogorovSimplexFlow μ M h η₀ 0 = η₀`. -/
@[simp, grind =] theorem kolmogorovSimplexFlow_zero {N : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) :
    kolmogorovSimplexFlow μ M h η₀ 0 = η₀ := by
  rw [kolmogorovSimplexFlow_def]; exact Matrix.nonlinearMarkovFlow_zero _ η₀

/-- Simplex viability for `kolmogorovSimplexFlow` on `[0, ∞)`. -/
theorem kolmogorovSimplexFlow_mem_simplex {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {L_drift : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hLip : LipschitzOnWith L_drift (kolmogorovPartitionDrift μ M h)
      {η : EuclideanSpace ℝ (AllelicPartition N) | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1})
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ π, 0 ≤ kolmogorovSimplexFlow μ M h η₀ t π) ∧
      ∑ π, kolmogorovSimplexFlow μ M h η₀ t π = 1 :=
  Matrix.nonlinearMarkovFlow_mem_simplex
    (fun _ hξ ↦ isMarkovGenerator_partitionRateMatrix_of_simplex hμ hM hh_nn hξ.1 hξ.2)
    hLip hη₀ ht

/-- Differentiability (`HasDerivAt`) of `kolmogorovSimplexFlow` on `[0, ∞)`. -/
theorem hasDerivAt_kolmogorovSimplexFlow {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {L_drift : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hLip : LipschitzOnWith L_drift (kolmogorovPartitionDrift μ M h)
      {η : EuclideanSpace ℝ (AllelicPartition N) | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1})
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (kolmogorovSimplexFlow μ M h η₀)
      (kolmogorovPartitionDrift μ M h (kolmogorovSimplexFlow μ M h η₀ t)) t :=
  Matrix.hasDerivAt_nonlinearMarkovFlow
    (fun _ hξ ↦ isMarkovGenerator_partitionRateMatrix_of_simplex hμ hM hh_nn hξ.1 hξ.2)
    hLip hη₀ ht

/-- Continuity of `t : ℝ≥0 ↦ kolmogorovSimplexFlow μ M h η₀ t`. -/
theorem continuous_kolmogorovSimplexFlow_nnreal {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {L_drift : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hLip : LipschitzOnWith L_drift (kolmogorovPartitionDrift μ M h)
      {η : EuclideanSpace ℝ (AllelicPartition N) | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1})
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1) :
    Continuous (fun t : ℝ≥0 ↦ kolmogorovSimplexFlow μ M h η₀ (t : ℝ)) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_kolmogorovSimplexFlow hμ hM hh_nn hLip hη₀ t.2).continuousAt.comp
      NNReal.continuous_coe.continuousAt

/-- Grönwall continuous dependence of `kolmogorovSimplexFlow` on its initial simplex state. -/
theorem norm_kolmogorovSimplexFlow_sub_le {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {L_drift : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hLip : LipschitzOnWith L_drift (kolmogorovPartitionDrift μ M h)
      {η : EuclideanSpace ℝ (AllelicPartition N) | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1})
    {η₁ η₂ : EuclideanSpace ℝ (AllelicPartition N)}
    (hη₁ : (∀ π, 0 ≤ η₁ π) ∧ ∑ π, η₁ π = 1) (hη₂ : (∀ π, 0 ≤ η₂ π) ∧ ∑ π, η₂ π = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖kolmogorovSimplexFlow μ M h η₁ t - kolmogorovSimplexFlow μ M h η₂ t‖ ≤
      ‖η₁ - η₂‖ * Real.exp ((L_drift : ℝ) * t) := by
  let Y₁ := kolmogorovSimplexFlow μ M h η₁
  let Y₂ := kolmogorovSimplexFlow μ M h η₂
  let G := kolmogorovPartitionDrift μ M h
  have hG_gen : ∀ ξ : EuclideanSpace ℝ (AllelicPartition N), (∀ π, 0 ≤ ξ π) ∧ ∑ π, ξ π = 1 →
      (partitionRateMatrix μ M h (fun π ↦ ξ π)).IsMarkovGenerator :=
    fun _ hξ ↦ isMarkovGenerator_partitionRateMatrix_of_simplex hμ hM hh_nn hξ.1 hξ.2
  have hY₁_cont : ContinuousOn Y₁ (Icc 0 t) := fun s hs ↦
    (hasDerivAt_kolmogorovSimplexFlow hμ hM hh_nn hLip hη₁ hs.1).continuousAt.continuousWithinAt
  have hY₂_cont : ContinuousOn Y₂ (Icc 0 t) := fun s hs ↦
    (hasDerivAt_kolmogorovSimplexFlow hμ hM hh_nn hLip hη₂ hs.1).continuousAt.continuousWithinAt
  let φ : ℝ → ℝ := fun s ↦ ‖Y₁ s - Y₂ s‖
  have hφ_cont : ContinuousOn φ (Icc 0 t) := (hY₁_cont.sub hY₂_cont).norm
  have hgr : ∀ s ∈ Icc (0 : ℝ) t, φ s ≤ ‖η₁ - η₂‖ + (L_drift : ℝ) * ∫ u in (0 : ℝ)..s, φ u := by
    intro s hs
    have h1 : Y₁ s = η₁ + ∫ u in (0 : ℝ)..s, G (Y₁ u) :=
      Matrix.nonlinearMarkovFlow_eq_add_integral hG_gen hLip hη₁ hs.1
    have h2 : Y₂ s = η₂ + ∫ u in (0 : ℝ)..s, G (Y₂ u) :=
      Matrix.nonlinearMarkovFlow_eq_add_integral hG_gen hLip hη₂ hs.1
    have hi1 : IntervalIntegrable (fun u ↦ G (Y₁ u)) volume 0 s :=
      (hLip.continuousOn.comp (hY₁_cont.mono (Icc_subset_Icc_right hs.2)) fun u hu ↦
        kolmogorovSimplexFlow_mem_simplex hμ hM hh_nn hLip hη₁
          hu.1).intervalIntegrable_of_Icc hs.1
    have hi2 : IntervalIntegrable (fun u ↦ G (Y₂ u)) volume 0 s :=
      (hLip.continuousOn.comp (hY₂_cont.mono (Icc_subset_Icc_right hs.2)) fun u hu ↦
        kolmogorovSimplexFlow_mem_simplex hμ hM hh_nn hLip hη₂
          hu.1).intervalIntegrable_of_Icc hs.1
    have hsub : Y₁ s - Y₂ s = (η₁ - η₂) + ∫ u in (0 : ℝ)..s, (G (Y₁ u) - G (Y₂ u)) := by
      rw [h1, h2, intervalIntegral.integral_sub hi1 hi2]; abel
    have hlip_u : ∀ u ∈ Icc (0 : ℝ) s, ‖G (Y₁ u) - G (Y₂ u)‖ ≤ (L_drift : ℝ) * φ u :=
      fun u hu ↦ by
        simpa only [dist_eq_norm, φ] using hLip.dist_le_mul (Y₁ u)
          (kolmogorovSimplexFlow_mem_simplex hμ hM hh_nn hLip hη₁ hu.1) (Y₂ u)
          (kolmogorovSimplexFlow_mem_simplex hμ hM hh_nn hLip hη₂ hu.1)
    calc φ s = ‖(η₁ - η₂) + ∫ u in (0 : ℝ)..s, (G (Y₁ u) - G (Y₂ u))‖ := by rw [← hsub]
      _ ≤ ‖η₁ - η₂‖ + ‖∫ u in (0 : ℝ)..s, (G (Y₁ u) - G (Y₂ u))‖ := norm_add_le _ _
      _ ≤ ‖η₁ - η₂‖ + ∫ u in (0 : ℝ)..s, ‖G (Y₁ u) - G (Y₂ u)‖ :=
          add_le_add_right (intervalIntegral.norm_integral_le_integral_norm hs.1) _
      _ ≤ ‖η₁ - η₂‖ + ∫ u in (0 : ℝ)..s, (L_drift : ℝ) * φ u :=
          add_le_add_right (intervalIntegral.integral_mono_on hs.1 (hi1.sub hi2).norm
            (((hφ_cont.mono (Icc_subset_Icc_right hs.2)).const_mul _).intervalIntegrable_of_Icc
              hs.1) hlip_u) _
      _ = ‖η₁ - η₂‖ + (L_drift : ℝ) * ∫ u in (0 : ℝ)..s, φ u := by
          rw [intervalIntegral.integral_const_mul]
  simpa only [φ, sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont
    (NNReal.coe_nonneg L_drift) hgr t ⟨ht, le_rfl⟩

private lemma intervalIntegrable_kolmogorovPartitionDrift_empiricalFreq {N L : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (a b : ℝ) (ω : LocusSample N L) :
    IntervalIntegrable
      (fun u : ℝ ↦ kolmogorovPartitionDrift μ M h (empiricalFreqProcess N L u.toNNReal ω))
      volume a b := by
  let g : LocusPartitions N L → EuclideanSpace ℝ (AllelicPartition N) :=
    fun σ ↦ kolmogorovPartitionDrift μ M h (empiricalFreqVec σ)
  have hm : Measurable (fun u : ℝ ↦ g (ctmcPath (LocusPartitions N L) u.toNNReal ω)) :=
    (stronglyMeasurable_of_isRightContinuous
      (isCadlag_comp_ctmcPath g ω).isRightContinuous).measurable.comp
      continuous_real_toNNReal.measurable
  refine IntervalIntegrable.mono_fun'
    (intervalIntegrable_const (c := ∑ σ : LocusPartitions N L, ‖g σ‖))
    hm.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  exact Finset.single_le_sum (fun σ _ ↦ norm_nonneg (g σ)) (Finset.mem_univ _)

private lemma euclidean_intervalIntegral_apply {S : Type*} [Fintype S]
    {f : ℝ → EuclideanSpace ℝ S} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (i : S) :
    (∫ u in a..b, f u) i = ∫ u in a..b, f u i :=
  ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : S ↦ ℝ) i).intervalIntegral_comp_comm hf).symm

private lemma euclidean_intervalIntegrable_apply {S : Type*} [Fintype S]
    {f : ℝ → EuclideanSpace ℝ S} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (i : S) :
    IntervalIntegrable (fun u ↦ f u i) volume a b :=
  ⟨(PiLp.proj 2 (𝕜 := ℝ) (fun _ : S ↦ ℝ) i).integrable_comp hf.1,
   (PiLp.proj 2 (𝕜 := ℝ) (fun _ : S ↦ ℝ) i).integrable_comp hf.2⟩

/-- Pathwise Grönwall inequality comparing the empirical frequency process `X^L_t(ω)` to the
deterministic nonlinear Kolmogorov flow `Y^L_t(ω)` started from `X^L_0(ω)`. -/
theorem norm_empiricalFreqProcess_sub_flow_le {N L : ℕ} (hL : 0 < L) {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {L_drift : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hLip : LipschitzOnWith L_drift (kolmogorovPartitionDrift μ M h)
      {η : EuclideanSpace ℝ (AllelicPartition N) | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1})
    (T : ℝ≥0) (ω : LocusSample N L) {t : ℝ≥0} (ht : t ≤ T) :
    ‖empiricalFreqProcess N L t ω -
        kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t : ℝ)‖ ≤
      (1 + (L_drift : ℝ) * (T : ℝ) * Real.exp ((L_drift : ℝ) * (T : ℝ))) *
        Real.sqrt (∑ π : AllelicPartition N,
          (⨆ s : Iic T, |empiricalFreqMartingale μ M h π s.1 ω|) ^ 2) := by
  let X (s : ℝ≥0) := empiricalFreqProcess N L s ω
  let Y (r : ℝ) := kolmogorovSimplexFlow μ M h (X 0) r
  let G := kolmogorovPartitionDrift μ M h
  let M_sup : ℝ := Real.sqrt (∑ π : AllelicPartition N,
    (⨆ s : Iic T, |empiricalFreqMartingale μ M h π s.1 ω|) ^ 2)
  have hX_mem (s : ℝ≥0) := empiricalFreqVec_mem_simplex hL (locusProcess N L s ω)
  have hG_gen : ∀ ξ : EuclideanSpace ℝ (AllelicPartition N),
      (∀ π, 0 ≤ ξ π) ∧ ∑ π, ξ π = 1 →
        (partitionRateMatrix μ M h (fun π ↦ ξ π)).IsMarkovGenerator :=
    fun _ hξ ↦ isMarkovGenerator_partitionRateMatrix_of_simplex hμ hM hh_nn hξ.1 hξ.2
  have hY_cont : ContinuousOn Y (Icc (0 : ℝ) (T : ℝ)) := fun s hs ↦
    (hasDerivAt_kolmogorovSimplexFlow hμ hM hh_nn hLip (hX_mem 0)
      hs.1).continuousAt.continuousWithinAt
  have hGX_int : IntervalIntegrable (fun u : ℝ ↦ G (X u.toNNReal)) volume (0 : ℝ) (T : ℝ) :=
    intervalIntegrable_kolmogorovPartitionDrift_empiricalFreq μ M h 0 T ω
  have hGY_int : IntervalIntegrable (fun u : ℝ ↦ G (Y u)) volume (0 : ℝ) (T : ℝ) :=
    (hLip.continuousOn.comp hY_cont fun u hu ↦
      kolmogorovSimplexFlow_mem_simplex hμ hM hh_nn hLip (hX_mem 0)
        hu.1).intervalIntegrable_of_Icc (NNReal.coe_nonneg T)
  have hdiff_int : IntervalIntegrable (fun u : ℝ ↦ ‖G (X u.toNNReal) - G (Y u)‖) volume 0 T :=
    (hGX_int.sub hGY_int).norm
  let φ : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, ‖G (X u.toNNReal) - G (Y u)‖
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) (T : ℝ)) := by
    have hint_uIcc : IntegrableOn (fun u : ℝ ↦ ‖G (X u.toNNReal) - G (Y u)‖)
        (uIcc (0 : ℝ) (T : ℝ)) volume := by
      rw [uIcc_of_le (NNReal.coe_nonneg T)]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg T)).mp hdiff_int
    simpa only [uIcc_of_le (NNReal.coe_nonneg T)] using
      intervalIntegral.continuousOn_primitive_interval hint_uIcc
  have hM_bound (s : ℝ≥0) (hs : s ≤ T) :
      ‖WithLp.toLp 2 (fun π ↦ empiricalFreqMartingale μ M h π s ω)‖ ≤ M_sup := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun π _ ↦ ?_
    rw [← sq_abs]
    have hbdd : BddAbove (Set.range fun r : Iic T ↦ |empiricalFreqMartingale μ M h π r.1 ω|) :=
      ⟨2 * (∑ σ : LocusPartitions N L, |empiricalPartitionFreq σ π|) +
          (T : ℝ) * ∑ σ : LocusPartitions N L,
            |ProbabilityTheory.jumpGenerator (locusJumpRate μ M h)
              (fun σ' ↦ empiricalPartitionFreq σ' π) σ|, by
        rintro _ ⟨r, rfl⟩
        exact (abs_dynkinMartingale_le _ _ r.1 ω).trans (add_le_add_right
          (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr r.2)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) _)⟩
    exact pow_le_pow_left₀ (abs_nonneg _) (le_ciSup hbdd ⟨s, hs⟩) 2
  have hdecomp (s : ℝ≥0) (hs : s ≤ T) : ‖X s - Y (s : ℝ)‖ ≤ M_sup + φ (s : ℝ) := by
    have hGX_s : IntervalIntegrable (fun u : ℝ ↦ G (X u.toNNReal)) volume 0 (s : ℝ) :=
      hGX_int.mono_set (by
        rw [uIcc_of_le (NNReal.coe_nonneg s), uIcc_of_le (NNReal.coe_nonneg T)]
        exact Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hs))
    have hGY_s : IntervalIntegrable (fun u : ℝ ↦ G (Y u)) volume 0 (s : ℝ) :=
      hGY_int.mono_set (by
        rw [uIcc_of_le (NNReal.coe_nonneg s), uIcc_of_le (NNReal.coe_nonneg T)]
        exact Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hs))
    have hY_eq : Y (s : ℝ) = X 0 + ∫ u in (0 : ℝ)..(s : ℝ), G (Y u) :=
      Matrix.nonlinearMarkovFlow_eq_add_integral hG_gen hLip (hX_mem 0) (NNReal.coe_nonneg s)
    have hsub_vec : X s - Y (s : ℝ) =
        WithLp.toLp 2 (fun π ↦ empiricalFreqMartingale μ M h π s ω) +
          ∫ u in (0 : ℝ)..(s : ℝ), (G (X u.toNNReal) - G (Y u)) := by
      ext π
      have hY_π : Y (s : ℝ) π = X 0 π + ∫ u in (0 : ℝ)..(s : ℝ), G (Y u) π := by
        rw [hY_eq, PiLp.add_apply, euclidean_intervalIntegral_apply hGY_s π]
      have hM_eq := empiricalFreqMartingale_eq_sub_drift μ M h π s ω
      have hp_sub := euclidean_intervalIntegral_apply (hGX_s.sub hGY_s) π
      have hint_sub := intervalIntegral.integral_sub
        (euclidean_intervalIntegrable_apply hGX_s π) (euclidean_intervalIntegrable_apply hGY_s π)
      simp only [PiLp.sub_apply, PiLp.add_apply, hp_sub, hint_sub, hY_π, hM_eq]
      dsimp only [X, G]
      ring
    calc ‖X s - Y (s : ℝ)‖
        = ‖WithLp.toLp 2 (fun π ↦ empiricalFreqMartingale μ M h π s ω) +
            ∫ u in (0 : ℝ)..(s : ℝ), (G (X u.toNNReal) - G (Y u))‖ := by rw [hsub_vec]
      _ ≤ ‖WithLp.toLp 2 (fun π ↦ empiricalFreqMartingale μ M h π s ω)‖ +
            ‖∫ u in (0 : ℝ)..(s : ℝ), (G (X u.toNNReal) - G (Y u))‖ := norm_add_le _ _
      _ ≤ M_sup + φ (s : ℝ) := add_le_add (hM_bound s hs)
            (intervalIntegral.norm_integral_le_integral_norm (NNReal.coe_nonneg s))
  have hgr : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
      φ r ≤ (L_drift : ℝ) * (T : ℝ) * M_sup + (L_drift : ℝ) * ∫ u in (0 : ℝ)..r, φ u := by
    intro r hr
    have hr_int : IntervalIntegrable (fun u : ℝ ↦ ‖G (X u.toNNReal) - G (Y u)‖) volume 0 r :=
      hdiff_int.mono_set (by
        rw [uIcc_of_le hr.1, uIcc_of_le (NNReal.coe_nonneg T)]
        exact Icc_subset_Icc_right hr.2)
    have hφ_int : IntervalIntegrable φ volume 0 r :=
      (hφ_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    have hpt : ∀ u ∈ Icc (0 : ℝ) r,
        ‖G (X u.toNNReal) - G (Y u)‖ ≤ (L_drift : ℝ) * (M_sup + φ u) := fun u hu ↦ by
      have huT : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans hr.2)
      have hlip_u : ‖G (X u.toNNReal) - G (Y u)‖ ≤ (L_drift : ℝ) * ‖X u.toNNReal - Y u‖ := by
        simpa only [dist_eq_norm] using hLip.dist_le_mul (X u.toNNReal) (hX_mem u.toNNReal)
          (Y u) (kolmogorovSimplexFlow_mem_simplex hμ hM hh_nn hLip (hX_mem 0) hu.1)
      have hdu := hdecomp u.toNNReal huT
      rw [Real.coe_toNNReal u hu.1] at hdu
      exact hlip_u.trans (mul_le_mul_of_nonneg_left hdu (NNReal.coe_nonneg L_drift))
    have h1 : φ r ≤ ∫ u in (0 : ℝ)..r, (L_drift : ℝ) * (M_sup + φ u) :=
      intervalIntegral.integral_mono_on hr.1 hr_int
        ((intervalIntegrable_const.add hφ_int).const_mul _) hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const hφ_int,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_add] at h1
    have h2 : (L_drift : ℝ) * (r * M_sup) ≤ (L_drift : ℝ) * (T : ℝ) * M_sup := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr.2 (NNReal.coe_nonneg L_drift)) (Real.sqrt_nonneg _)
    linarith
  have hφ_le := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (NNReal.coe_nonneg L_drift) hgr
    (t : ℝ) ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
  rw [sub_zero] at hφ_le
  have hexp_le : Real.exp ((L_drift : ℝ) * (t : ℝ)) ≤ Real.exp ((L_drift : ℝ) * (T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht)
      (NNReal.coe_nonneg L_drift))
  have hφ_T : φ (t : ℝ) ≤
      (L_drift : ℝ) * (T : ℝ) * Real.exp ((L_drift : ℝ) * (T : ℝ)) * M_sup := by
    calc φ (t : ℝ)
        ≤ (L_drift : ℝ) * (T : ℝ) * M_sup * Real.exp ((L_drift : ℝ) * (t : ℝ)) := hφ_le
      _ ≤ (L_drift : ℝ) * (T : ℝ) * M_sup * Real.exp ((L_drift : ℝ) * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (L_drift : ℝ) * (T : ℝ) * Real.exp ((L_drift : ℝ) * (T : ℝ)) * M_sup := by ring
  calc ‖X t - Y (t : ℝ)‖ ≤ M_sup + φ (t : ℝ) := hdecomp t ht
    _ ≤ M_sup + (L_drift : ℝ) * (T : ℝ) * Real.exp ((L_drift : ℝ) * (T : ℝ)) * M_sup :=
        add_le_add_right hφ_T _
    _ = (1 + (L_drift : ℝ) * (T : ℝ) * Real.exp ((L_drift : ℝ) * (T : ℝ))) * M_sup := by ring

private lemma norm_empiricalFreqProcess_sub_flow_le_two {N L : ℕ} (hL : 0 < L) {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {L_drift : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hLip : LipschitzOnWith L_drift (kolmogorovPartitionDrift μ M h)
      {η : EuclideanSpace ℝ (AllelicPartition N) | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1})
    (t : ℝ≥0) (ω : LocusSample N L) :
    ‖empiricalFreqProcess N L t ω -
        kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t : ℝ)‖ ≤ 2 := by
  have h1 : ‖empiricalFreqProcess N L t ω‖ ≤ 1 :=
    norm_le_one_of_mem_simplex (empiricalFreqVec_mem_simplex hL (locusProcess N L t ω))
  have h2 : ‖kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t : ℝ)‖ ≤ 1 :=
    norm_le_one_of_mem_simplex (kolmogorovSimplexFlow_mem_simplex hμ hM hh_nn hLip
      (empiricalFreqVec_mem_simplex hL (locusProcess N L 0 ω)) t.2)
  exact (norm_sub_le _ _).trans (by linarith)

private lemma stronglyMeasurable_sup_norm_empiricalFreqProcess_sub_flow {N L : ℕ} (hL : 0 < L)
    {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {L_drift : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hLip : LipschitzOnWith L_drift (kolmogorovPartitionDrift μ M h)
      {η : EuclideanSpace ℝ (AllelicPartition N) | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1})
    (T : ℝ≥0) :
    StronglyMeasurable (fun ω : LocusSample N L ↦ ⨆ t : Iic T,
      ‖empiricalFreqProcess N L t.1 ω -
        kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t.1 : ℝ)‖) := by
  let g (t : ℝ≥0) (ω : LocusSample N L) : ℝ :=
    ‖empiricalFreqProcess N L t ω -
      kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t : ℝ)‖
  let pt (n k : ℕ) : ℝ≥0 := min T ((k : ℝ≥0) * T / (2 : ℝ≥0) ^ n)
  let S_n (n : ℕ) (ω : LocusSample N L) : ℝ := partialSups (fun k ω' ↦ g (pt n k) ω') (2 ^ n) ω
  have hg_sm (t : ℝ≥0) : StronglyMeasurable (g t) := by
    let F : LocusPartitions N L × LocusPartitions N L → ℝ := fun p ↦
      ‖empiricalFreqVec p.1 - kolmogorovSimplexFlow μ M h (empiricalFreqVec p.2) (t : ℝ)‖
    have hcomp : g t = F ∘ fun ω ↦ (locusProcess N L t ω, locusProcess N L 0 ω) := rfl
    rw [hcomp]
    let _ : MeasurableSpace (LocusPartitions N L) := ⊤
    exact ((measurable_of_countable F).comp
      ((measurable_ctmcPath t).prodMk (measurable_ctmcPath 0))).stronglyMeasurable
  refine stronglyMeasurable_of_tendsto atTop (f := S_n) (fun n ↦ ?_)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  · change StronglyMeasurable (partialSups (fun k ω' ↦ g (pt n k) ω') (2 ^ n))
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg) fun k _ ↦ hg_sm (pt n k)
  · have hbdd : BddAbove (Set.range fun t : Iic T ↦ g t.1 ω) :=
      ⟨2, by
        rintro _ ⟨t, rfl⟩
        exact norm_empiricalFreqProcess_sub_flow_le_two hL hμ hM hh_nn hLip t.1 ω⟩
    let fn (n : ℕ) : ℝ := partialSups (fun k ↦ g (pt n k) ω) (2 ^ n)
    have hmono : Monotone fn := monotone_nat_of_le_succ fun n ↦
      partialSups_le _ _ _ fun k _ ↦ by
        rw [show pt n k = pt (n + 1) (2 * k) by
          dsimp only [pt]; congr 1
          rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ', mul_assoc,
            mul_div_mul_left _ _ (by norm_num : (2 : ℝ≥0) ≠ 0)]]
        exact le_partialSups_of_le (fun j ↦ g (pt (n + 1) j) ω) (by rw [pow_succ']; omega)
    have hle_sup (n : ℕ) : fn n ≤ ⨆ t : Iic T, g t.1 ω :=
      partialSups_le _ _ _ fun k _ ↦ le_ciSup hbdd ⟨pt n k, min_le_left _ _⟩
    have hsup_eq : (⨆ n : ℕ, fn n) = ⨆ t : Iic T, g t.1 ω := by
      refine le_antisymm (ciSup_le hle_sup) (ciSup_le fun ⟨t, ht⟩ ↦ ?_)
      have hbdd_n : BddAbove (Set.range fn) := ⟨_, by rintro _ ⟨n, rfl⟩; exact hle_sup n⟩
      rcases eq_or_lt_of_le (zero_le (a := T)) with hT0 | hT_pos
      · have ht0 : t = 0 := le_antisymm (show t ≤ 0 from hT0 ▸ ht) zero_le
        refine le_trans ?_ (le_ciSup hbdd_n 0)
        simpa only [fn, pt, ht0, Nat.cast_zero, zero_mul, zero_div, min_eq_right zero_le] using
          le_partialSups_of_le (fun j ↦ g (pt 0 j) ω) (Nat.zero_le (2 ^ 0))
      · let k_n (n : ℕ) : ℕ := ⌈t * (2 : ℝ≥0) ^ n / T⌉₊
        have hkn_le (n : ℕ) : k_n n ≤ 2 ^ n := Nat.ceil_le.mpr (by
          rw [div_le_iff₀ hT_pos, Nat.cast_pow, Nat.cast_ofNat, mul_comm ((2 : ℝ≥0) ^ n)]
          exact mul_le_mul_of_nonneg_right ht zero_le)
        have hge (n : ℕ) : t ≤ pt n (k_n n) :=
          le_min ht ((le_div_iff₀ (pow_pos (by norm_num) n)).mpr
            ((div_le_iff₀ hT_pos).mp (Nat.le_ceil _)))
        have hle_add (n : ℕ) : pt n (k_n n) ≤ t + T / (2 : ℝ≥0) ^ n := by
          refine (min_le_right _ _).trans ?_
          rw [div_le_iff₀ (pow_pos (by norm_num) n), add_mul,
            div_mul_cancel₀ T (pow_ne_zero n (by norm_num))]
          have h2 := mul_le_mul_of_nonneg_right
            (Nat.ceil_lt_add_one (zero_le (a := t * (2 : ℝ≥0) ^ n / T))).le (zero_le (a := T))
          rwa [add_mul, one_mul, div_mul_cancel₀ _ hT_pos.ne'] at h2
        have hup : Tendsto (fun n : ℕ ↦ t + T / (2 : ℝ≥0) ^ n) atTop (𝓝 t) := by
          simpa [div_eq_mul_inv, inv_pow] using tendsto_const_nhds.add
            (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
              (by norm_num : (0 : ℝ≥0) ≤ 2⁻¹) (by norm_num : (2 : ℝ≥0)⁻¹ < 1)))
        have hgrid_tend : Tendsto (fun n : ℕ ↦ pt n (k_n n)) atTop (𝓝[≥] t) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hge hle_add)
            (Eventually.of_forall hge)
        have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ g s ω) (Ici t) t := by
          have h1 : ContinuousWithinAt (fun s : ℝ≥0 ↦ empiricalFreqProcess N L s ω) (Ici t) t :=
            continuousWithinAt_Ioi_iff_Ici.mp
              ((isCadlag_comp_ctmcPath (S := LocusPartitions N L)
                empiricalFreqVec ω).isRightContinuous t)
          have h2 : ContinuousWithinAt
              (fun s : ℝ≥0 ↦ kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (s : ℝ))
              (Ici t) t :=
            (continuous_kolmogorovSimplexFlow_nnreal hμ hM hh_nn hLip
              (empiricalFreqVec_mem_simplex hL (locusProcess N L 0 ω))).continuousWithinAt
          exact (h1.sub h2).norm
        exact le_of_tendsto (hrc.tendsto.comp hgrid_tend) (Eventually.of_forall fun n ↦
          (le_partialSups_of_le (fun j ↦ g (pt n j) ω) (hkn_le n)).trans (le_ciSup hbdd_n n))
    have hpi : (fun n : ℕ ↦ S_n n ω) = fn := by
      ext n; dsimp only [S_n, fn]
      rw [partialSups_apply, partialSups_apply]; simp [Finset.sup'_apply]
    rw [hpi, ← hsup_eq]
    exact tendsto_atTop_ciSup hmono ⟨_, by rintro _ ⟨n, rfl⟩; exact hle_sup n⟩

/-- Uniform-in-initial-distribution $L^2$-supremum coupling bound
`𝔼[(sup_{t ≤ T} ‖X^L_t - Y^L_t‖)^2] ≤ C_2 / L`. -/
theorem integral_sq_sup_empiricalFreqProcess_sub_flow_le {N L : ℕ} (hL : 0 < L)
    (ν : LocusPartitions N L → ℝ) (hν_nn : ∀ σ, 0 ≤ ν σ) (hν_sum : ∑ σ, ν σ = 1)
    {μ C_h : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {L_drift : ℝ≥0}
    (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j) (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1))
    (hLip : LipschitzOnWith L_drift (kolmogorovPartitionDrift μ M h)
      {η : EuclideanSpace ℝ (AllelicPartition N) | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1})
    (T : ℝ≥0) :
    ∫ ω, (⨆ t : Iic T, ‖empiricalFreqProcess N L t.1 ω -
          kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t.1 : ℝ)‖) ^ 2
        ∂(locusMeasure ν hν_nn hν_sum μ M h hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd) ≤
      (1 + (L_drift : ℝ) * (T : ℝ) * Real.exp ((L_drift : ℝ) * (T : ℝ))) ^ 2 *
        (4 * (T : ℝ) * ((Nat.bell N : ℝ) ^ 2 *
          ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L) := by
  let P := locusMeasure ν hν_nn hν_sum μ M h hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd
  let C_gr : ℝ := 1 + (L_drift : ℝ) * (T : ℝ) * Real.exp ((L_drift : ℝ) * (T : ℝ))
  have hsup_int : Integrable (fun ω : LocusSample N L ↦ (⨆ t : Iic T,
      ‖empiricalFreqProcess N L t.1 ω -
        kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t.1 : ℝ)‖) ^ 2) P := by
    refine (integrable_const (4 : ℝ)).mono'
      ((stronglyMeasurable_sup_norm_empiricalFreqProcess_sub_flow hL hμ hM
        (fun x hx ↦ (hh x hx).1) hLip T).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle2 : (⨆ t : Iic T, ‖empiricalFreqProcess N L t.1 ω -
        kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t.1 : ℝ)‖) ≤ 2 :=
      ciSup_le fun t ↦
        norm_empiricalFreqProcess_sub_flow_le_two hL hμ hM (fun x hx ↦ (hh x hx).1) hLip t.1 ω
    exact (pow_le_pow_left₀ (Real.iSup_nonneg fun _ ↦ norm_nonneg _) hle2 2).trans_eq
      (by norm_num)
  have hM_int (π : AllelicPartition N) :
      Integrable (fun ω : LocusSample N L ↦
        (⨆ s : Iic T, |empiricalFreqMartingale μ M h π s.1 ω|) ^ 2) P := by
    let B : ℝ := 2 * (∑ σ : LocusPartitions N L, |empiricalPartitionFreq σ π|) +
      (T : ℝ) * ∑ σ : LocusPartitions N L,
        |ProbabilityTheory.jumpGenerator (locusJumpRate μ M h)
          (fun σ' ↦ empiricalPartitionFreq σ' π) σ|
    refine (integrable_const (B ^ 2)).mono'
      (((stronglyMeasurable_sup_abs_dynkinMartingale (locusJumpRate μ M h)
        (fun σ ↦ empiricalPartitionFreq σ π) T).mono ((ctmcFiltration _).le T)).pow
          2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hleB : (⨆ s : Iic T, |empiricalFreqMartingale μ M h π s.1 ω|) ≤ B :=
      ciSup_le fun s ↦ (abs_dynkinMartingale_le (locusJumpRate μ M h)
        (fun σ ↦ empiricalPartitionFreq σ π) s.1 ω).trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr s.2)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) _)
    exact pow_le_pow_left₀ (Real.iSup_nonneg fun _ ↦ abs_nonneg _) hleB 2
  have hpt (ω : LocusSample N L) :
      (⨆ t : Iic T, ‖empiricalFreqProcess N L t.1 ω -
        kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t.1 : ℝ)‖) ^ 2 ≤
      C_gr ^ 2 * ∑ π : AllelicPartition N,
        (⨆ s : Iic T, |empiricalFreqMartingale μ M h π s.1 ω|) ^ 2 := by
    have hsup_le : (⨆ t : Iic T, ‖empiricalFreqProcess N L t.1 ω -
        kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t.1 : ℝ)‖) ≤
        C_gr * Real.sqrt (∑ π : AllelicPartition N,
          (⨆ s : Iic T, |empiricalFreqMartingale μ M h π s.1 ω|) ^ 2) :=
      ciSup_le fun t ↦ norm_empiricalFreqProcess_sub_flow_le hL hμ hM
        (fun x hx ↦ (hh x hx).1) hLip T ω t.2
    calc (⨆ t : Iic T, ‖empiricalFreqProcess N L t.1 ω -
            kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t.1 : ℝ)‖) ^ 2
        ≤ (C_gr * Real.sqrt (∑ π : AllelicPartition N,
            (⨆ s : Iic T, |empiricalFreqMartingale μ M h π s.1 ω|) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (Real.iSup_nonneg fun _ ↦ norm_nonneg _) hsup_le 2
      _ = C_gr ^ 2 * ∑ π : AllelicPartition N,
            (⨆ s : Iic T, |empiricalFreqMartingale μ M h π s.1 ω|) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc ∫ ω, (⨆ t : Iic T, ‖empiricalFreqProcess N L t.1 ω -
          kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t.1 : ℝ)‖) ^ 2 ∂P
      ≤ ∫ ω, (C_gr ^ 2 * ∑ π : AllelicPartition N,
          (⨆ s : Iic T, |empiricalFreqMartingale μ M h π s.1 ω|) ^ 2) ∂P :=
        integral_mono hsup_int ((integrable_finsetSum Finset.univ fun π _ ↦ hM_int π).const_mul _)
          hpt
    _ = C_gr ^ 2 * ∑ π : AllelicPartition N,
          ∫ ω, (⨆ s : Iic T, |empiricalFreqMartingale μ M h π s.1 ω|) ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun π _ ↦ hM_int π]
    _ ≤ C_gr ^ 2 * ∑ _π : AllelicPartition N,
          4 * ((T : ℝ) * ((Nat.bell N : ℝ) *
            ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ ↦
          integral_sq_sup_empiricalFreqMartingale_le_bell hL ν hν_nn hν_sum hμ hM hh hh_bdd π T)
          (sq_nonneg _)
    _ = C_gr ^ 2 * (4 * (T : ℝ) * ((Nat.bell N : ℝ) ^ 2 *
          ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L) := by
        rw [Finset.sum_const, Finset.card_univ, card_allelicPartition, nsmul_eq_mul]; ring

/-- Uniform-in-initial-distribution Markov/Chebyshev tail bound for the supremum coupling distance
on `[0, T]`: `ℙ_L(∃ t ≤ T, ε ≤ dist(X^L_t, Y^L_t)) ≤ C_2 / (ε^2 * L)`. -/
theorem measure_exists_dist_empiricalFreqProcess_flow_ge_le {N L : ℕ} (hL : 0 < L)
    (ν : LocusPartitions N L → ℝ) (hν_nn : ∀ σ, 0 ≤ ν σ) (hν_sum : ∑ σ, ν σ = 1)
    {μ C_h : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {L_drift : ℝ≥0}
    (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j) (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1))
    (hLip : LipschitzOnWith L_drift (kolmogorovPartitionDrift μ M h)
      {η : EuclideanSpace ℝ (AllelicPartition N) | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1})
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    locusMeasure ν hν_nn hν_sum μ M h hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd
        {ω : LocusSample N L | ∃ t ≤ T, ε ≤ dist (empiricalFreqProcess N L t ω)
          (kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t : ℝ))} ≤
      ENNReal.ofReal
        ((1 + (L_drift : ℝ) * (T : ℝ) * Real.exp ((L_drift : ℝ) * (T : ℝ))) ^ 2 *
          (4 * (T : ℝ) * ((Nat.bell N : ℝ) ^ 2 *
            ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L) / ε ^ 2) := by
  let P := locusMeasure ν hν_nn hν_sum μ M h hμ hM (fun x hx ↦ (hh x hx).1) hh_bdd
  let Z (ω : LocusSample N L) : ℝ := (⨆ t : Iic T, ‖empiricalFreqProcess N L t.1 ω -
    kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t.1 : ℝ)‖) ^ 2
  let K2 : ℝ := (1 + (L_drift : ℝ) * (T : ℝ) * Real.exp ((L_drift : ℝ) * (T : ℝ))) ^ 2 *
    (4 * (T : ℝ) * ((Nat.bell N : ℝ) ^ 2 *
      ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L)
  have hZ_sm : StronglyMeasurable Z :=
    (stronglyMeasurable_sup_norm_empiricalFreqProcess_sub_flow hL hμ hM
      (fun x hx ↦ (hh x hx).1) hLip T).pow 2
  have hZ_int : Integrable Z P := by
    refine (integrable_const (4 : ℝ)).mono' hZ_sm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle2 : (⨆ t : Iic T, ‖empiricalFreqProcess N L t.1 ω -
        kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t.1 : ℝ)‖) ≤ 2 :=
      ciSup_le fun t ↦
        norm_empiricalFreqProcess_sub_flow_le_two hL hμ hM (fun x hx ↦ (hh x hx).1) hLip t.1 ω
    exact (pow_le_pow_left₀ (Real.iSup_nonneg fun _ ↦ norm_nonneg _) hle2 2).trans_eq
      (by norm_num)
  have hsub : {ω : LocusSample N L | ∃ t ≤ T, ε ≤ dist (empiricalFreqProcess N L t ω)
      (kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t : ℝ))} ⊆
      {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (Z ω)} := by
    rintro ω ⟨t, ht, hdist⟩
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm] at hdist
    have hbdd : BddAbove (Set.range fun s : Iic T ↦ ‖empiricalFreqProcess N L s.1 ω -
        kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (s.1 : ℝ)‖) :=
      ⟨2, by rintro _ ⟨s, rfl⟩
             exact norm_empiricalFreqProcess_sub_flow_le_two hL hμ hM
               (fun x hx ↦ (hh x hx).1) hLip s.1 ω⟩
    exact pow_le_pow_left₀ hε.le (hdist.trans (le_ciSup hbdd ⟨t, ht⟩)) 2
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P)
    (ENNReal.continuous_ofReal.measurable.comp hZ_sm.measurable).aemeasurable
    (ENNReal.ofReal (ε ^ 2))
  have hlint : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) ≤ ENNReal.ofReal K2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hZ_int (Eventually.of_forall fun ω ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (integral_sq_sup_empiricalFreqProcess_sub_flow_le hL ν hν_nn hν_sum hμ hM hh hh_bdd hLip T)
  have hε2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
  calc P {ω | ∃ t ≤ T, ε ≤ dist (empiricalFreqProcess N L t ω)
          (kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t : ℝ))}
      ≤ P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (Z ω)} := measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) / ENNReal.ofReal (ε ^ 2) :=
        ENNReal.le_div_iff_mul_le (Or.inl hε2_pos.ne') (Or.inl ENNReal.ofReal_ne_top) |>.mpr
          (by rwa [mul_comm])
    _ ≤ ENNReal.ofReal K2 / ENNReal.ofReal (ε ^ 2) :=
        ENNReal.div_le_div_right hlint _
    _ = ENNReal.ofReal (K2 / ε ^ 2) := (ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε)).symm

end GronwallCoupling

end Papers.arxiv_2503_22784
