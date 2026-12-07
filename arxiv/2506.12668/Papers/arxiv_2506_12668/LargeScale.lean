module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sibo Zhang, Bruno Clerckx, David Vargas,
"SIC-Free Rate-Splitting Multiple Access: Constellation-Constrained Optimization and Application
to Large-Scale Systems", arXiv:2506.12668 (v2), https://arxiv.org/abs/2506.12668v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_12668.Defs
public import Papers.arxiv_2506_12668.WSROptimization
public import Papers.arxiv_2506_12668.MMFOptimization
public import PaperLib.Analysis.InnerProductSpace.CosineSimilarity
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Scale RSMA: Grouping, Nulling, LSP, SVD Reduction, and Modes (`arXiv:2506.12668v2`)

Formalization of Section V, Section VI, and Appendix C of Sibo Zhang,
Bruno Clerckx, and David Vargas, *SIC-Free Rate-Splitting Multiple Access:
Constellation-Constrained Optimization and Application to Large-Scale Systems*
(`arXiv:2506.12668v2`, `main.tex`), using standard Lean axioms.

## Main declarations

- Section V ($\mathcal{P}_7$): `rxSignal_eq_intraGroup_of_nulling`,
  `groupedRSMAPrecoder_nulling_nonvacuity_witness`, `avgLogSumExp`,
  `avgLogSumExp_prod_fst`, `logSumExp_prod_const_cancel`.
- Section V-A (Algorithm 5): `channelCosineSim`, `abs_realCosineSimilarity_le_channelCosineSim`,
  `similarityMatrixEntry`, `greedyUserGrouping`, `greedyUserGrouping_card_memberSet`,
  `greedyUserGrouping_maximality`, `greedyUserGrouping_fin4_witness`.
- Section V-B (Stage-1 EVD, Prop. 3 LSP, Stage-2 SVD): `threeStagePrecoder`,
  `exists_stage1NullSpaceBasis`, `channelSubspace`, `projectChannelSubspace`,
  `RSMAPrecoder.projectChannelSubspace`, `misoInner_projectChannelSubspace`,
  `frobNormSq_eq_projectChannelSubspace_add_orth`, `frobNormSq_projectChannelSubspace_lt`,
  `clarke_stationary_mem_channelSubspace`, `wsr_clarke_stationary_mem_channelSubspace`,
  `mmf_clarke_stationary_mem_channelSubspace`, `lsp_nonvacuity_witness`,
  `lsp_clarke_stationary_nonvacuity_witness`, `secondStageMatrix`,
  `exists_secondStageReducedSVD`, `exists_threeStage_of_mem_channelSubspace_and_nulling`.
- Section V-C (Complexity): `card_piConstellation_univ_sq`, `card_piConstellation_pair_sq`,
  `grouped_constellation_factor_lt`, `grouped_rate_eval_complexity_le`,
  `grouped_complexity_printed_exponent_counterexample`.
- Section VI & Appendix C: `ricianChannel`, `rician_weights_sum_sq`, `ricianULASteeringVec`,
  `ricianULASteeringVec_normSq_eq_one`, `txModeDict2UE6Bits`–`txModeDict3UE9Bits`,
  `exists_optimal_txMode_of_nonempty`, `sdma_le_adaptiveModulation_opt`.
-/

public section

open scoped BigOperators Matrix ComplexConjugate InnerProductSpace
open Finset

namespace Papers.arxiv_2506_12668

/-! ### Section V: Inter-Group Interference Nulling and Constellation Cancellation -/

section InterGroupNulling

/-- Under inter-group interference nulling, user `m`'s noiseless received signal reduces
identically to the intra-group common stream and intra-group private streams ($\mathcal{P}_7$). -/
theorem rxSignal_eq_intraGroup_of_nulling {nT K G : ℕ} {grp : Fin K → Fin G}
    {h : Fin K → Fin nT → ℂ} {P : GroupedRSMAPrecoder nT K G}
    (hPriv : HasPrivateInterGroupNulling grp h P)
    (hComm : HasCommonInterGroupNulling grp h P)
    (sc : Fin G → ℂ) (s : Fin K → ℂ) (m : Fin K) :
    (∑ g : Fin G, misoInner (h m) (P.pGroup g) * sc g) +
      (∑ k : Fin K, misoInner (h m) (P.pPriv k) * s k) =
    misoInner (h m) (P.pGroup (grp m)) * sc (grp m) +
      ∑ k ∈ memberSet grp (grp m), misoInner (h m) (P.pPriv k) * s k := by
  rw [hasCommonInterGroupNulling_def] at hComm
  rw [hasPrivateInterGroupNulling_def] at hPriv
  congr 1
  · rw [Finset.sum_eq_single (grp m)]
    · intro g _ hg; rw [hComm m g hg.symm, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ (grp m)) hm
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ grp k = grp m)]
    have hzero : (∑ k ∈ Finset.univ.filter (fun k ↦ ¬grp k = grp m),
        misoInner (h m) (P.pPriv k) * s k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hPriv m k (Ne.symm (Finset.mem_filter.mp hk).2), zero_mul]
    rw [hzero, add_zero, memberSet_def]

/-- Unconditional non-degenerate joint-hypothesis witness for `GroupedRSMAPrecoder`,
`HasPrivateInterGroupNulling`, and `HasCommonInterGroupNulling` on a four-antenna, four-user,
two-group system: the user-grouping map is surjective with two users per group, every intra-group
common and private effective signal is strictly nonzero, and all inter-group interference terms
vanish identically. -/
theorem groupedRSMAPrecoder_nulling_nonvacuity_witness :
    ∃ (groupOf : Fin 4 → Fin 2) (h : Fin 4 → Fin 4 → ℂ) (P : GroupedRSMAPrecoder 4 4 2),
      Function.Surjective groupOf ∧
        HasPrivateInterGroupNulling groupOf h P ∧
        HasCommonInterGroupNulling groupOf h P ∧
        0 < P.frobNormSq ∧
        (∀ k : Fin 4, misoInner (h k) (P.pGroup (groupOf k)) ≠ 0) ∧
        (∀ k : Fin 4, misoInner (h k) (P.pPriv k) ≠ 0) := by
  let groupOf : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let h : Fin 4 → Fin 4 → ℂ :=
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  let P : GroupedRSMAPrecoder 4 4 2 :=
    ⟨![![1, 1, 0, 0], ![0, 0, 1, 1]],
      ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]⟩
  refine ⟨groupOf, h, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g; fin_cases g
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  · rw [hasPrivateInterGroupNulling_def]
    intro m k hne
    fin_cases m <;> fin_cases k <;>
      simp [groupOf, h, P, misoInner_def, Fin.sum_univ_four] at hne ⊢
  · rw [hasCommonInterGroupNulling_def]
    intro m g hne
    fin_cases m <;> fin_cases g <;>
      simp [groupOf, h, P, misoInner_def, Fin.sum_univ_four] at hne ⊢
  · rw [GroupedRSMAPrecoder.frobNormSq_def]
    simp [P, vecNormSq_def, Fin.sum_univ_two, Fin.sum_univ_four]
    norm_num
  · intro k; fin_cases k <;>
      simp [groupOf, h, P, misoInner_def, Fin.sum_univ_four]
  · intro k; fin_cases k <;>
      simp [h, P, misoInner_def, Fin.sum_univ_four]

/-- Average log-sum-exp functional over a finite constellation `S` with pairwise kernel `w`. -/
noncomputable def avgLogSumExp {α : Type*} (S : Finset α) (w : α → α → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ m ∈ S, Real.logb 2 (∑ l ∈ S, w m l)

/-- Definitional expansion of `avgLogSumExp`. -/
theorem avgLogSumExp_def {α : Type*} (S : Finset α) (w : α → α → ℝ) :
    avgLogSumExp S w = (S.card : ℝ)⁻¹ * ∑ m ∈ S, Real.logb 2 (∑ l ∈ S, w m l) := by rfl

/-- When a pairwise kernel on $A \times B$ depends only on the intra-group factor $A$,
`avgLogSumExp (A ×ˢ B)` splits into $\log_2 |B| + \mathrm{avgLogSumExp}(A, w)$. -/
theorem avgLogSumExp_prod_fst {α β : Type*} {A : Finset α} {B : Finset β}
    (hA : A.Nonempty) (hB : B.Nonempty) {w : α → α → ℝ}
    (hw : ∀ a₁ a₂ : α, 0 < w a₁ a₂) :
    avgLogSumExp (A ×ˢ B) (fun x y ↦ w x.1 y.1) =
      Real.logb 2 (B.card : ℝ) + avgLogSumExp A w := by
  rw [avgLogSumExp_def, avgLogSumExp_def, Finset.card_product, Nat.cast_mul, mul_inv]
  have hAcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_ne_zero
  have hBcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_ne_zero
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hinner : ∀ x ∈ A ×ˢ B, Real.logb 2 (∑ y ∈ A ×ˢ B, w x.1 y.1) =
      Real.logb 2 (B.card : ℝ) + Real.logb 2 (∑ a₂ ∈ A, w x.1 a₂) := fun x _ ↦ by
    have hprod : (∑ y ∈ A ×ˢ B, w x.1 y.1) = (B.card : ℝ) * ∑ a₂ ∈ A, w x.1 a₂ := by
      rw [Finset.sum_product]; simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hprod]
    exact Real.logb_mul hBpos.ne' (Finset.sum_pos (fun a₂ _ ↦ hw x.1 a₂) hA).ne'
  have houter : (∑ x ∈ A ×ˢ B, Real.logb 2 (∑ y ∈ A ×ˢ B, w x.1 y.1)) =
      (A.card : ℝ) * (B.card : ℝ) * Real.logb 2 (B.card : ℝ) +
        (B.card : ℝ) * ∑ a₁ ∈ A, Real.logb 2 (∑ a₂ ∈ A, w a₁ a₂) := by
    rw [Finset.sum_congr rfl hinner, Finset.sum_product]
    simp_rw [Finset.sum_const, nsmul_eq_mul, mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  rw [houter]; field_simp [hAcard, hBcard]

/-- Out-of-group constellation factor $\log_2 |B|$ cancels identically in conditional-entropy
differences. -/
theorem logSumExp_prod_const_cancel {α₁ α₂ β : Type*}
    {A₁ : Finset α₁} {A₂ : Finset α₂} {B : Finset β}
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hB : B.Nonempty)
    {w₁ : α₁ → α₁ → ℝ} {w₂ : α₂ → α₂ → ℝ}
    (hw₁ : ∀ x y : α₁, 0 < w₁ x y) (hw₂ : ∀ x y : α₂, 0 < w₂ x y) :
    avgLogSumExp (A₂ ×ˢ B) (fun x y ↦ w₂ x.1 y.1) -
      avgLogSumExp (A₁ ×ˢ B) (fun x y ↦ w₁ x.1 y.1) =
    avgLogSumExp A₂ w₂ - avgLogSumExp A₁ w₁ := by
  rw [avgLogSumExp_prod_fst hA₁ hB hw₁, avgLogSumExp_prod_fst hA₂ hB hw₂]; ring

end InterGroupNulling

/-! ### Section V-A: Channel Cosine Similarity and Constructive Algorithm 5 -/

section ChannelSimilarityAndGrouping

/-- Channel cosine similarity $q(\mathbf{h}_m, \mathbf{h}_n) =
|\mathbf{h}_m^H \mathbf{h}_n| / (\|\mathbf{h}_m\| \|\mathbf{h}_n\|)$ (Eq. (35)). -/
noncomputable def channelCosineSim {nT : ℕ} (hm hn : Fin nT → ℂ) : ℝ :=
  ‖misoInner hm hn‖ / (Real.sqrt (vecNormSq hm) * Real.sqrt (vecNormSq hn))

/-- Definitional expansion of `channelCosineSim`. -/
theorem channelCosineSim_def {nT : ℕ} (hm hn : Fin nT → ℂ) :
    channelCosineSim hm hn =
      ‖misoInner hm hn‖ / (Real.sqrt (vecNormSq hm) * Real.sqrt (vecNormSq hn)) := by rfl

/-- Channel cosine similarity is non-negative. -/
theorem channelCosineSim_nonneg {nT : ℕ} (hm hn : Fin nT → ℂ) :
    0 ≤ channelCosineSim hm hn := by rw [channelCosineSim_def]; positivity

/-- Channel cosine similarity is symmetric. -/
theorem channelCosineSim_symm {nT : ℕ} (hm hn : Fin nT → ℂ) :
    channelCosineSim hm hn = channelCosineSim hn hm := by
  rw [channelCosineSim_def, channelCosineSim_def]
  have hnum : ‖misoInner hm hn‖ = ‖misoInner hn hm‖ := by
    rw [misoInner_def, misoInner_def, ← norm_star, star_sum]
    exact congrArg norm (Finset.sum_congr rfl fun i _ ↦ by rw [star_mul', star_star, mul_comm])
  rw [hnum, mul_comm (Real.sqrt (vecNormSq hm))]

/-- Channel cosine similarity of any non-zero channel vector with itself equals `1`. -/
theorem channelCosineSim_self {nT : ℕ} {hm : Fin nT → ℂ} (h : ∃ i, hm i ≠ 0) :
    channelCosineSim hm hm = 1 := by
  rw [channelCosineSim_def]; rcases h with ⟨i₀, hi₀⟩
  have hpos : 0 < vecNormSq hm := by
    rw [vecNormSq_def]
    exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hsum : misoInner hm hm = ((vecNormSq hm : ℝ) : ℂ) := by
    rw [misoInner_def, vecNormSq_def]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    Real.mul_self_sqrt hpos.le, div_self hpos.ne']

/-- Cauchy–Schwarz upper bound: $q(\mathbf{h}_m, \mathbf{h}_n) \le 1$. -/
theorem channelCosineSim_le_one {nT : ℕ} (hm hn : Fin nT → ℂ) :
    channelCosineSim hm hn ≤ 1 := by
  rw [channelCosineSim_def]
  by_cases hdenom : Real.sqrt (vecNormSq hm) * Real.sqrt (vecNormSq hn) = 0
  · rw [hdenom, div_zero]; exact zero_le_one
  · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hdenom))]
    have h1 : ‖misoInner hm hn‖ ≤ ∑ i : Fin nT, ‖hm i‖ * ‖hn i‖ := by
      rw [misoInner_def]
      calc ‖∑ i : Fin nT, star (hm i) * hn i‖
          ≤ ∑ i : Fin nT, ‖star (hm i) * hn i‖ := norm_sum_le _ _
        _ = ∑ i : Fin nT, ‖hm i‖ * ‖hn i‖ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_star]
    have hcs : (∑ i : Fin nT, ‖hm i‖ * ‖hn i‖) ^ 2 ≤ vecNormSq hm * vecNormSq hn := by
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖hm i‖) (fun i ↦ ‖hn i‖)
      have heqm : (∑ i : Fin nT, ‖hm i‖ ^ 2) = vecNormSq hm := by
        rw [vecNormSq_def]; exact Finset.sum_congr rfl fun i _ ↦ (Complex.normSq_eq_norm_sq _).symm
      have heqn : (∑ i : Fin nT, ‖hn i‖ ^ 2) = vecNormSq hn := by
        rw [vecNormSq_def]; exact Finset.sum_congr rfl fun i _ ↦ (Complex.normSq_eq_norm_sq _).symm
      rwa [heqm, heqn] at h2
    exact h1.trans (by rw [← Real.sqrt_mul (vecNormSq_nonneg hm)]; exact Real.le_sqrt_of_sq_le hcs)

private lemma euclideanSpace_norm_eq_sqrt_vecNormSq {nT : ℕ} (v : Fin nT → ℂ) :
    ‖(EuclideanSpace.equiv (Fin nT) ℂ).symm v‖ = Real.sqrt (vecNormSq v) := by
  have hsq : ‖(EuclideanSpace.equiv (Fin nT) ℂ).symm v‖ ^ 2 = vecNormSq v := by
    rw [EuclideanSpace.norm_sq_eq, vecNormSq_def]
    exact Finset.sum_congr rfl fun i _ ↦ (Complex.normSq_eq_norm_sq (v i)).symm
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma euclideanSpace_complex_inner_eq_misoInner {nT : ℕ} (hm hn : Fin nT → ℂ) :
    ⟪(EuclideanSpace.equiv (Fin nT) ℂ).symm hm,
      (EuclideanSpace.equiv (Fin nT) ℂ).symm hn⟫_ℂ = misoInner hm hn := by
  rw [PiLp.inner_apply, misoInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (hn i) (star (hm i))

private lemma euclideanSpace_real_inner_eq_re_misoInner {nT : ℕ} (hm hn : Fin nT → ℂ) :
    ⟪(EuclideanSpace.equiv (Fin nT) ℂ).symm hm,
      (EuclideanSpace.equiv (Fin nT) ℂ).symm hn⟫_ℝ = (misoInner hm hn).re := by
  rw [PiLp.inner_apply, misoInner_def, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change (hn i * star (hm i)).re = (star (hm i) * hn i).re; rw [mul_comm]

/-- Canonical bridge to `InnerProductSpace.cosineSimilarity`: on `EuclideanSpace ℂ (Fin nT)` with
its real inner product, `|InnerProductSpace.cosineSimilarity em en| ≤ channelCosineSim hm hn`. -/
theorem abs_realCosineSimilarity_le_channelCosineSim {nT : ℕ} (hm hn : Fin nT → ℂ) :
    let em := (EuclideanSpace.equiv (Fin nT) ℂ).symm hm
    let en := (EuclideanSpace.equiv (Fin nT) ℂ).symm hn
    |InnerProductSpace.cosineSimilarity em en| ≤ channelCosineSim hm hn := by
  intro em en
  rw [InnerProductSpace.cosineSimilarity_def, channelCosineSim_def,
    euclideanSpace_real_inner_eq_re_misoInner, euclideanSpace_norm_eq_sqrt_vecNormSq,
    euclideanSpace_norm_eq_sqrt_vecNormSq, abs_div,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Exact equality `|InnerProductSpace.cosineSimilarity em en| = channelCosineSim hm hn` when both
channel vectors have real entries. -/
theorem abs_realCosineSimilarity_eq_channelCosineSim_of_real {nT : ℕ} (rm rn : Fin nT → ℝ) :
    let hm : Fin nT → ℂ := fun i ↦ (rm i : ℂ)
    let hn : Fin nT → ℂ := fun i ↦ (rn i : ℂ)
    let em := (EuclideanSpace.equiv (Fin nT) ℂ).symm hm
    let en := (EuclideanSpace.equiv (Fin nT) ℂ).symm hn
    |InnerProductSpace.cosineSimilarity em en| = channelCosineSim hm hn := by
  intro hm hn em en
  rw [InnerProductSpace.cosineSimilarity_def, channelCosineSim_def,
    euclideanSpace_real_inner_eq_re_misoInner, euclideanSpace_norm_eq_sqrt_vecNormSq,
    euclideanSpace_norm_eq_sqrt_vecNormSq, abs_div,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  congr 1
  have him : (misoInner hm hn).im = 0 := by
    rw [misoInner_def, Complex.im_sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hm, hn]
  have hreal : misoInner hm hn = ((misoInner hm hn).re : ℂ) := Complex.ext rfl (by simp [him])
  conv_rhs => rw [hreal, Complex.norm_real, Real.norm_eq_abs]

/-- Initial entry $[\mathbf{Q}]_{m,n}$ of the Algorithm 5 similarity matrix: `channelCosineSim`
for `m < n`, and `-1` for `m ≥ n`. -/
noncomputable def similarityMatrixEntry {K nT : ℕ} (h : Fin K → Fin nT → ℂ) (m n : Fin K) : ℝ :=
  if m < n then channelCosineSim (h m) (h n) else -1

/-- Definitional expansion of `similarityMatrixEntry`. -/
theorem similarityMatrixEntry_def {K nT : ℕ} (h : Fin K → Fin nT → ℂ) (m n : Fin K) :
    similarityMatrixEntry h m n = if m < n then channelCosineSim (h m) (h n) else -1 := by rfl

/-- Lower-triangular and diagonal entries (`n ≤ m`) of the similarity matrix equal `-1`. -/
@[simp, grind =]
theorem similarityMatrixEntry_eq_neg_one_of_ge {K nT : ℕ} (h : Fin K → Fin nT → ℂ)
    {m n : Fin K} (hmn : n ≤ m) : similarityMatrixEntry h m n = -1 := by
  simp [similarityMatrixEntry, not_lt_of_ge hmn]

/-- Lower-triangular and diagonal entries (`n ≤ m`) of the similarity matrix are negative. -/
theorem similarityMatrixEntry_lt_zero_of_ge {K nT : ℕ} (h : Fin K → Fin nT → ℂ)
    {m n : Fin K} (hmn : n ≤ m) : similarityMatrixEntry h m n < 0 := by
  rw [similarityMatrixEntry_eq_neg_one_of_ge h hmn]; norm_num

/-- Strictly upper-triangular entries (`m < n`) of the similarity matrix are non-negative. -/
theorem similarityMatrixEntry_nonneg_of_lt {K nT : ℕ} (h : Fin K → Fin nT → ℂ)
    {m n : Fin K} (hmn : m < n) : 0 ≤ similarityMatrixEntry h m n := by
  simp only [similarityMatrixEntry, hmn, ↓reduceIte]; exact channelCosineSim_nonneg (h m) (h n)

/-! #### Constructive Algorithm 5 -/

/-- Set of strictly ordered distinct pairs `(a, b)` with `a < b` drawn from a pool `rem`. -/
def orderedPairs {K : ℕ} (rem : Finset (Fin K)) : Finset (Fin K × Fin K) :=
  (rem ×ˢ rem).filter fun p ↦ p.1 < p.2

/-- Definitional expansion of `orderedPairs`. -/
theorem orderedPairs_def {K : ℕ} (rem : Finset (Fin K)) :
    orderedPairs rem = (rem ×ˢ rem).filter fun p ↦ p.1 < p.2 := by rfl

@[simp, grind =]
theorem mem_orderedPairs {K : ℕ} {rem : Finset (Fin K)} {p : Fin K × Fin K} :
    p ∈ orderedPairs rem ↔ p.1 ∈ rem ∧ p.2 ∈ rem ∧ p.1 < p.2 := by
  simp [orderedPairs, and_assoc]

private lemma orderedPairs_nonempty_of_two_le {K : ℕ} {rem : Finset (Fin K)}
    (hcard : 2 ≤ rem.card) : (orderedPairs rem).Nonempty := by
  rcases Finset.one_lt_card.mp (by omega : 1 < rem.card) with ⟨a, ha, b, hb, hab⟩
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨(a, b), mem_orderedPairs.mpr ⟨ha, hb, h⟩⟩
  · exact ⟨(b, a), mem_orderedPairs.mpr ⟨hb, ha, h⟩⟩

/-- Pair `(a, b) ∈ orderedPairs rem` maximizing `channelCosineSim (h a) (h b)`. -/
noncomputable def greedyBestPair {nT K : ℕ} (h : Fin K → Fin nT → ℂ)
    (rem : Finset (Fin K)) (hcard : 2 ≤ rem.card) : Fin K × Fin K :=
  Classical.choose (Finset.exists_max_image (orderedPairs rem)
    (fun p ↦ channelCosineSim (h p.1) (h p.2)) (orderedPairs_nonempty_of_two_le hcard))

private lemma greedyBestPair_spec {nT K : ℕ} (h : Fin K → Fin nT → ℂ)
    (rem : Finset (Fin K)) (hcard : 2 ≤ rem.card) :
    greedyBestPair h rem hcard ∈ orderedPairs rem ∧
      ∀ q ∈ orderedPairs rem, channelCosineSim (h q.1) (h q.2) ≤
        channelCosineSim (h (greedyBestPair h rem hcard).1)
          (h (greedyBestPair h rem hcard).2) :=
  Classical.choose_spec (Finset.exists_max_image (orderedPairs rem)
    (fun p ↦ channelCosineSim (h p.1) (h p.2)) (orderedPairs_nonempty_of_two_le hcard))

/-- Pool of unmatched users remaining after `t` rounds of Algorithm 5 on `2 * G` users. -/
noncomputable def greedyRemaining {nT G : ℕ} (h : Fin (2 * G) → Fin nT → ℂ) :
    ℕ → Finset (Fin (2 * G))
  | 0 => Finset.univ
  | t + 1 =>
      let rem := greedyRemaining h t
      if hcard : 2 ≤ rem.card then
        let p := greedyBestPair h rem hcard
        (rem.erase p.1).erase p.2
      else rem

theorem greedyRemaining_zero {nT G : ℕ} (h : Fin (2 * G) → Fin nT → ℂ) :
    greedyRemaining h 0 = Finset.univ := by rfl

private lemma card_greedyRemaining {nT G : ℕ} (h : Fin (2 * G) → Fin nT → ℂ) :
    ∀ t ≤ G, (greedyRemaining h t).card = 2 * (G - t) := by
  intro t; induction t with
  | zero => intro _; simp [greedyRemaining]
  | succ t ih =>
    intro ht
    have hcard_t := ih (by omega)
    have h2 : 2 ≤ (greedyRemaining h t).card := by omega
    simp only [greedyRemaining, h2, ↓reduceDIte]
    set p := greedyBestPair h (greedyRemaining h t) h2
    have hp := mem_orderedPairs.mp (greedyBestPair_spec h (greedyRemaining h t) h2).1
    have hp2 : p.2 ∈ (greedyRemaining h t).erase p.1 :=
      Finset.mem_erase.mpr ⟨ne_of_gt hp.2.2, hp.2.1⟩
    rw [Finset.card_erase_of_mem hp2, Finset.card_erase_of_mem hp.1, hcard_t]; omega

/-- Strictly ordered pair `(a, b)` selected by Algorithm 5 at round `g : Fin G`. -/
noncomputable def greedyPair {nT G : ℕ} (h : Fin (2 * G) → Fin nT → ℂ) (g : Fin G) :
    Fin (2 * G) × Fin (2 * G) :=
  greedyBestPair h (greedyRemaining h g.val)
    (by have := card_greedyRemaining h g.val (Nat.le_of_lt g.isLt); omega)

private lemma greedyRemaining_step_eq {nT G : ℕ} (h : Fin (2 * G) → Fin nT → ℂ) (g : Fin G) :
    greedyRemaining h (g.val + 1) =
      ((greedyRemaining h g.val).erase (greedyPair h g).1).erase (greedyPair h g).2 := by
  have h2 : 2 ≤ (greedyRemaining h g.val).card := by
    have := card_greedyRemaining h g.val (Nat.le_of_lt g.isLt); omega
  simp only [greedyRemaining, h2, ↓reduceDIte, greedyPair]

private lemma greedyRemaining_antitone {nT G : ℕ} (h : Fin (2 * G) → Fin nT → ℂ) :
    Antitone (greedyRemaining h) :=
  antitone_nat_of_succ_le fun t ↦ by
    dsimp only [greedyRemaining]; split_ifs with h2
    · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    · exact Finset.Subset.rfl

private lemma greedyPair_mem_and_lt {nT G : ℕ} (h : Fin (2 * G) → Fin nT → ℂ) (g : Fin G) :
    (greedyPair h g).1 ∈ greedyRemaining h g.val ∧
      (greedyPair h g).2 ∈ greedyRemaining h g.val ∧
      (greedyPair h g).1 < (greedyPair h g).2 :=
  mem_orderedPairs.mp (greedyBestPair_spec h (greedyRemaining h g.val) _).1

private noncomputable def greedyPairSet {nT G : ℕ} (h : Fin (2 * G) → Fin nT → ℂ) (g : Fin G) :
    Finset (Fin (2 * G)) := {(greedyPair h g).1, (greedyPair h g).2}

private lemma disjoint_greedyPairSet {nT G : ℕ} (h : Fin (2 * G) → Fin nT → ℂ)
    {g₁ g₂ : Fin G} (hne : g₁ ≠ g₂) : Disjoint (greedyPairSet h g₁) (greedyPairSet h g₂) := by
  suffices ∀ a b : Fin G, a < b → Disjoint (greedyPairSet h a) (greedyPairSet h b) by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact this g₁ g₂ hlt
    · exact (this g₂ g₁ hgt).symm
  intro a b hab; rw [Finset.disjoint_left]; intro k hka hkb
  have hkb_rem : k ∈ greedyRemaining h b.val := by
    simp only [greedyPairSet, Finset.mem_insert, Finset.mem_singleton] at hkb
    rcases hkb with rfl | rfl
    · exact (greedyPair_mem_and_lt h b).1
    · exact (greedyPair_mem_and_lt h b).2.1
  have hk_next : k ∈ greedyRemaining h (a.val + 1) :=
    greedyRemaining_antitone h (Nat.succ_le_of_lt hab) hkb_rem
  rw [greedyRemaining_step_eq] at hk_next
  simp only [greedyPairSet, Finset.mem_insert, Finset.mem_singleton] at hka
  rcases hka with rfl | rfl
  · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hk_next).2).1 rfl
  · exact (Finset.mem_erase.mp hk_next).1 rfl

private lemma exists_unique_greedyPair {nT G : ℕ} (h : Fin (2 * G) → Fin nT → ℂ)
    (k : Fin (2 * G)) : ∃! g : Fin G, k ∈ greedyPairSet h g := by
  have huniv : Finset.univ.biUnion (greedyPairSet h) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion fun g₁ _ g₂ _ hne ↦ disjoint_greedyPairSet h hne]
    simp [greedyPairSet, Finset.card_pair (ne_of_lt (greedyPair_mem_and_lt h _).2.2), mul_comm]
  have hk : k ∈ Finset.univ.biUnion (greedyPairSet h) := huniv ▸ Finset.mem_univ k
  rcases Finset.mem_biUnion.mp hk with ⟨g, _, hkg⟩
  exact ⟨g, hkg, fun g' hkg' ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (disjoint_greedyPairSet h hne) hkg' hkg⟩

/-- Constructive Algorithm 5: greedily partitions `2 * G` users
into `G` disjoint pairs maximizing channel cosine similarity at each round. -/
noncomputable def greedyUserGrouping {nT G : ℕ} (h : Fin (2 * G) → Fin nT → ℂ) :
    UserGrouping (2 * G) G where
  groupOf k := Classical.choose (exists_unique_greedyPair h k).exists

private lemma memberSet_greedyUserGrouping {nT G : ℕ} (h : Fin (2 * G) → Fin nT → ℂ) (g : Fin G) :
    memberSet (greedyUserGrouping h).groupOf g = greedyPairSet h g := by
  ext k; rw [mem_memberSet]
  have hspec := Classical.choose_spec (exists_unique_greedyPair h k).exists
  exact ⟨fun hgrp ↦ hgrp ▸ hspec, fun hkg ↦ (exists_unique_greedyPair h k).unique hspec hkg⟩

/-- Every group produced by Algorithm 5 (`greedyUserGrouping h`) has exact cardinality `2`. -/
theorem greedyUserGrouping_card_memberSet {nT G : ℕ} (h : Fin (2 * G) → Fin nT → ℂ) (g : Fin G) :
    (memberSet (greedyUserGrouping h).groupOf g).card = 2 := by
  rw [memberSet_greedyUserGrouping, greedyPairSet]
  exact Finset.card_pair (ne_of_lt (greedyPair_mem_and_lt h g).2.2)

/-- Greedy maximality of Algorithm 5: at each round `g : Fin G`, the selected pair `(a, b)` forms
`memberSet ... g = {a, b}` with `a < b` and maximizes `channelCosineSim` over all distinct pairs
remaining in `greedyRemaining h g.val`. -/
theorem greedyUserGrouping_maximality {nT G : ℕ} (h : Fin (2 * G) → Fin nT → ℂ) (g : Fin G) :
    let p := greedyPair h g
    memberSet (greedyUserGrouping h).groupOf g = {p.1, p.2} ∧ p.1 < p.2 ∧
      ∀ a ∈ greedyRemaining h g.val, ∀ b ∈ greedyRemaining h g.val, a ≠ b →
        channelCosineSim (h a) (h b) ≤ channelCosineSim (h p.1) (h p.2) := by
  intro p
  refine ⟨memberSet_greedyUserGrouping h g, (greedyPair_mem_and_lt h g).2.2,
    fun a ha b hb hab ↦ ?_⟩
  have hmax := (greedyBestPair_spec h (greedyRemaining h g.val)
    (by have := card_greedyRemaining h g.val (Nat.le_of_lt g.isLt); omega)).2
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hmax (a, b) (mem_orderedPairs.mpr ⟨ha, hb, hlt⟩)
  · rw [channelCosineSim_symm]; exact hmax (b, a) (mem_orderedPairs.mpr ⟨hb, ha, hgt⟩)

/-- Concrete 4-user witness for Algorithm 5: on `e₀, e₀, e₁, e₁` in `ℂ²`, `greedyUserGrouping`
pairs `{0, 1}` and `{2, 3}` with cosine similarity `1`. -/
theorem greedyUserGrouping_fin4_witness :
    let e0 : Fin 2 → ℂ := ![1, 0]
    let e1 : Fin 2 → ℂ := ![0, 1]
    let h : Fin (2 * 2) → Fin 2 → ℂ := ![e0, e0, e1, e1]
    let grp := (greedyUserGrouping h).groupOf
    grp 0 = grp 1 ∧ grp 2 = grp 3 ∧ grp 0 ≠ grp 2 ∧
      channelCosineSim (h 0) (h 1) = 1 ∧ channelCosineSim (h 2) (h 3) = 1 := by
  intro e0 e1 h grp
  have hsim01 : channelCosineSim (h 0) (h 1) = 1 := channelCosineSim_self ⟨0, by simp [h, e0]⟩
  have hsim23 : channelCosineSim (h 2) (h 3) = 1 := channelCosineSim_self ⟨1, by simp [h, e1]⟩
  have hsim02 : channelCosineSim (h 0) (h 2) = 0 := by
    rw [channelCosineSim_def, misoInner_def]; simp [h, e0, e1, Fin.sum_univ_two]
  have hcross : ∀ a b : Fin (2 * 2), (a = 0 ∨ a = 1) → (b = 2 ∨ b = 3) →
      channelCosineSim (h a) (h b) = 0 := fun a b ha hb ↦ by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact hsim02
  have hp0_max := greedyUserGrouping_maximality h 0
  have hp0_ge1 : (1 : ℝ) ≤ channelCosineSim (h (greedyPair h 0).1) (h (greedyPair h 0).2) := by
    rw [← hsim01]
    exact hp0_max.2.2 0 (by simp [greedyRemaining]) 1 (by simp [greedyRemaining]) (by decide)
  have hp0_cases : greedyPair h 0 = (0, 1) ∨ greedyPair h 0 = (2, 3) := by
    suffices ∀ a b : Fin (2 * 2), a < b → 1 ≤ channelCosineSim (h a) (h b) →
        (a, b) = (0, 1) ∨ (a, b) = (2, 3) from this _ _ hp0_max.2.1 hp0_ge1
    intro a b hlt hge; fin_cases a <;> fin_cases b <;> dsimp only at hlt hge
    all_goals try (exfalso; revert hlt; decide)
    · left; rfl
    · exfalso; change 1 ≤ channelCosineSim (h 0) (h 2) at hge
      linarith [hcross 0 2 (Or.inl rfl) (Or.inl rfl)]
    · exfalso; change 1 ≤ channelCosineSim (h 0) (h 3) at hge
      linarith [hcross 0 3 (Or.inl rfl) (Or.inr rfl)]
    · exfalso; change 1 ≤ channelCosineSim (h 1) (h 2) at hge
      linarith [hcross 1 2 (Or.inr rfl) (Or.inl rfl)]
    · exfalso; change 1 ≤ channelCosineSim (h 1) (h 3) at hge
      linarith [hcross 1 3 (Or.inr rfl) (Or.inr rfl)]
    · right; rfl
  have hgrp_eq : ∀ g : Fin 2, ∀ k ∈ greedyPairSet h g, grp k = g := fun g k hk ↦
    (mem_memberSet grp g k).mp ((memberSet_greedyUserGrouping h g).symm ▸ hk)
  have hfinish : ∀ (p0 p1 : Fin (2 * 2) × Fin (2 * 2)),
      greedyPair h 0 = p0 → greedyRemaining h 1 = {p1.1, p1.2} → p1.1 < p1.2 →
      greedyPair h 1 = p1 := fun p0 p1 _ hrem1 hlt1 ↦ by
    have hm := greedyPair_mem_and_lt h 1
    simp only [Fin.val_one, hrem1, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hp1_eq : greedyPair h 1 with ⟨a, b⟩; rw [hp1_eq] at hm
    rcases hm with ⟨rfl | rfl, rfl | rfl, hlt⟩ <;> simp_all [lt_asymm hlt1]
  rcases hp0_cases with h01 | h23
  · have hrem1 : greedyRemaining h 1 = {2, 3} := by
      have hs := greedyRemaining_step_eq h 0
      simp only [Fin.val_zero, zero_add, greedyRemaining_zero, h01] at hs
      ext x; rw [hs]; fin_cases x <;> decide
    have hp1 : greedyPair h 1 = (2, 3) := hfinish (0, 1) (2, 3) h01 hrem1 (by decide)
    have hg0 := hgrp_eq 0 0 (by simp [greedyPairSet, h01])
    have hg1 := hgrp_eq 0 1 (by simp [greedyPairSet, h01])
    have hg2 := hgrp_eq 1 2 (by simp [greedyPairSet, hp1])
    have hg3 := hgrp_eq 1 3 (by simp [greedyPairSet, hp1])
    exact ⟨hg0.trans hg1.symm, hg2.trans hg3.symm, by rw [hg0, hg2]; decide, hsim01, hsim23⟩
  · have hrem1 : greedyRemaining h 1 = {0, 1} := by
      have hs := greedyRemaining_step_eq h 0
      simp only [Fin.val_zero, zero_add, greedyRemaining_zero, h23] at hs
      ext x; rw [hs]; fin_cases x <;> decide
    have hp1 : greedyPair h 1 = (0, 1) := hfinish (2, 3) (0, 1) h23 hrem1 (by decide)
    have hg0 := hgrp_eq 1 0 (by simp [greedyPairSet, hp1])
    have hg1 := hgrp_eq 1 1 (by simp [greedyPairSet, hp1])
    have hg2 := hgrp_eq 0 2 (by simp [greedyPairSet, h23])
    have hg3 := hgrp_eq 0 3 (by simp [greedyPairSet, h23])
    exact ⟨hg0.trans hg1.symm, hg2.trans hg3.symm, by rw [hg0, hg2]; decide, hsim01, hsim23⟩

end ChannelSimilarityAndGrouping

/-! ### Section V-B: Three-Stage Precoding, Stage-1 EVD, LSP (Prop. 3), and Stage-2 SVD -/

section ThreeStagePrecoding

/-- Three-stage precoder decomposition $\mathbf{p} = \mathbf{F} \mathbf{G} \mathbf{v}$
(Eqs. (36)–(37)). -/
def threeStagePrecoder {nT dNull dSub : ℕ}
    (F : Matrix (Fin nT) (Fin dNull) ℂ) (Gmat : Matrix (Fin dNull) (Fin dSub) ℂ)
    (v : Fin dSub → ℂ) : Fin nT → ℂ := F.mulVec (Gmat.mulVec v)

/-- Definitional expansion of `threeStagePrecoder`. -/
theorem threeStagePrecoder_def {nT dNull dSub : ℕ}
    (F : Matrix (Fin nT) (Fin dNull) ℂ) (Gmat : Matrix (Fin dNull) (Fin dSub) ℂ)
    (v : Fin dSub → ℂ) : threeStagePrecoder F Gmat v = F.mulVec (Gmat.mulVec v) := by rfl

@[simp, grind =]
theorem threeStagePrecoder_apply {nT dNull dSub : ℕ}
    (F : Matrix (Fin nT) (Fin dNull) ℂ) (Gmat : Matrix (Fin dNull) (Fin dSub) ℂ)
    (v : Fin dSub → ℂ) (i : Fin nT) :
    threeStagePrecoder F Gmat v i = F.mulVec (Gmat.mulVec v) i := by rfl

/-- Associativity: $\mathbf{F}(\mathbf{G}\mathbf{v}) = (\mathbf{F}\mathbf{G})\mathbf{v}$. -/
theorem threeStagePrecoder_eq_mul_mulVec {nT dNull dSub : ℕ}
    (F : Matrix (Fin nT) (Fin dNull) ℂ) (Gmat : Matrix (Fin dNull) (Fin dSub) ℂ)
    (v : Fin dSub → ℂ) : threeStagePrecoder F Gmat v = (F * Gmat).mulVec v := by
  rw [threeStagePrecoder, Matrix.mulVec_mulVec]

/-- First-stage null-space projection eliminates interference at any channel orthogonal to `F`. -/
theorem misoInner_threeStagePrecoder_eq_zero {nT dNull dSub : ℕ}
    {hm : Fin nT → ℂ} {F : Matrix (Fin nT) (Fin dNull) ℂ}
    (hNull : ∀ j : Fin dNull, misoInner hm (fun i ↦ F i j) = 0)
    (Gmat : Matrix (Fin dNull) (Fin dSub) ℂ) (v : Fin dSub → ℂ) :
    misoInner hm (threeStagePrecoder F Gmat v) = 0 := by
  simp only [misoInner_def, threeStagePrecoder, Matrix.mulVec, dotProduct]
  calc ∑ i : Fin nT, star (hm i) * ∑ j : Fin dNull, F i j * ∑ l : Fin dSub, Gmat j l * v l
      = ∑ j : Fin dNull, (∑ i : Fin nT, star (hm i) * F i j) * ∑ l : Fin dSub, Gmat j l * v l := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [← misoInner_def, hNull j, zero_mul]

/-- EVD characterization of the inter-group null space:
$\mathbf{w} \in \ker(\mathbf{H}\mathbf{H}^H) \iff \mathbf{w} \in \ker(\mathbf{H}^H)$. -/
theorem mul_conjTranspose_mulVec_eq_zero_iff {nT M : ℕ}
    (Hbar : Matrix (Fin nT) (Fin M) ℂ) (w : Fin nT → ℂ) :
    (Hbar * Hbarᴴ).mulVec w = 0 ↔ Hbarᴴ.mulVec w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]⟩
  have hquad : (∑ j : Fin M, Complex.normSq (Hbarᴴ.mulVec w j) : ℝ) = 0 := by
    have h1 : (∑ i : Fin nT, star (w i) * (Hbar * Hbarᴴ).mulVec w i) = 0 := by rw [h]; simp
    have h2 : (∑ i : Fin nT, star (w i) * (Hbar * Hbarᴴ).mulVec w i) =
        ∑ j : Fin M, ((Complex.normSq (Hbarᴴ.mulVec w j) : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec]
      simp_rw [show ∀ z : ℂ, ((Complex.normSq z : ℝ) : ℂ) = star z * z from
        fun z ↦ by rw [Complex.star_def, mul_comm, Complex.mul_conj]]
      dsimp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [star_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [star_mul', star_star]; ring
    have h3 := congrArg Complex.re (h1 ▸ h2).symm
    rw [Complex.zero_re] at h3
    simpa only [Complex.re_sum, Complex.ofReal_re] using h3
  ext j
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ ↦ Complex.normSq_nonneg _)).mp hquad j (Finset.mem_univ j))

/-- Stage-1 EVD Null-Space Basis Existence (Eq. (39), Algorithm 6
lines 1–3): the zero-eigenvectors of $\mathbf{H}_{\bar{\mathcal{K}}_i}
\mathbf{H}_{\bar{\mathcal{K}}_i}^H$ form an orthonormal-column matrix
$\mathbf{F} \in \mathbb{C}^{n_{\mathrm{T}} \times d_{\mathrm{Null}}}$ spanning
$\ker(\mathbf{H}_{\bar{\mathcal{K}}_i}^H)$ with $n_{\mathrm{T}} \le d_{\mathrm{Null}} + M$. -/
theorem exists_stage1NullSpaceBasis {nT M : ℕ} (Hbar : Matrix (Fin nT) (Fin M) ℂ) :
    ∃ (dNull : ℕ) (F : Matrix (Fin nT) (Fin dNull) ℂ),
      Fᴴ * F = 1 ∧
      (∀ w : Fin dNull → ℂ, Hbarᴴ.mulVec (F.mulVec w) = 0) ∧
      LinearMap.range F.mulVecLin = LinearMap.ker Hbarᴴ.mulVecLin ∧
      nT ≤ dNull + M := by
  let A : Matrix (Fin nT) (Fin nT) ℂ := Hbar * Hbarᴴ
  have hA : A.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Hbar
  let zeroIdx : Finset (Fin nT) := Finset.univ.filter fun i ↦ hA.eigenvalues i = 0
  let dNull : ℕ := zeroIdx.card
  let e : Fin dNull ≃ {i : Fin nT // i ∈ zeroIdx} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe zeroIdx)).symm
  let F : Matrix (Fin nT) (Fin dNull) ℂ := Matrix.of fun r j ↦ hA.eigenvectorBasis (e j).1 r
  have hF_iso : Fᴴ * F = 1 := by
    ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : (∑ r : Fin nT, Fᴴ j₁ r * F r j₂) =
        ⟪hA.eigenvectorBasis (e j₁).1, hA.eigenvectorBasis (e j₂).1⟫_ℂ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal]
    simp [show (e j₁).1 = (e j₂).1 ↔ j₁ = j₂ from
      ⟨fun h ↦ e.injective (Subtype.ext h), fun h ↦ by rw [h]⟩]
  have hcol_null : ∀ j : Fin dNull, Hbarᴴ.mulVec (fun r ↦ F r j) = 0 := fun j ↦ by
    rw [← mul_conjTranspose_mulVec_eq_zero_iff]
    have hzero : hA.eigenvalues (e j).1 = 0 := (Finset.mem_filter.mp (e j).2).2
    simpa [A, F, hzero] using hA.mulVec_eigenvectorBasis (e j).1
  have hF_null : ∀ w : Fin dNull → ℂ, Hbarᴴ.mulVec (F.mulVec w) = 0 := fun w ↦ by
    have hmul : F.mulVec w = ∑ j : Fin dNull, w j • (fun r ↦ F r j) := by
      ext r; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hmul, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [Matrix.mulVec_smul, hcol_null j, smul_zero]
  have hF_range : LinearMap.range F.mulVecLin = LinearMap.ker Hbarᴴ.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩; exact hF_null w
    · intro x hx
      have hAx : A.mulVec x = 0 := (mul_conjTranspose_mulVec_eq_zero_iff Hbar x).mpr hx
      let xE : EuclideanSpace ℂ (Fin nT) := (EuclideanSpace.equiv (Fin nT) ℂ).symm x
      have hcoeff_zero : ∀ i : Fin nT, i ∉ zeroIdx → ⟪hA.eigenvectorBasis i, xE⟫_ℂ = 0 := by
        intro i hi
        have hlam_ne : (hA.eigenvalues i : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by simpa [zeroIdx] using hi)
        have hdot0 : ⟪(hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i, xE⟫_ℂ = 0 := by
          have hbe : (hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i =
              (EuclideanSpace.equiv (Fin nT) ℂ).symm (A.mulVec (hA.eigenvectorBasis i)) := by
            ext r; simpa [A] using (congrFun (hA.mulVec_eigenvectorBasis i) r).symm
          rw [hbe, euclideanSpace_complex_inner_eq_misoInner]
          have hsym : misoInner (A.mulVec (hA.eigenvectorBasis i)) x =
              misoInner (hA.eigenvectorBasis i) (A.mulVec x) := by
            simp only [misoInner_def, Matrix.mulVec, dotProduct, star_sum, star_mul',
              Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            have hH : star (A c r) = A r c := congrFun (congrFun hA r) c
            rw [hH]; ring
          rw [hsym, hAx, misoInner_zero_right]
        rw [inner_smul_left, Complex.conj_ofReal] at hdot0
        exact (mul_eq_zero.mp hdot0).resolve_left hlam_ne
      refine ⟨fun j ↦ ⟪hA.eigenvectorBasis (e j).1, xE⟫_ℂ, ?_⟩
      ext r
      have hr := congrArg (fun v : EuclideanSpace ℂ (Fin nT) ↦ v r)
        (hA.eigenvectorBasis.sum_repr' xE)
      change (F.mulVec (fun j ↦ ⟪hA.eigenvectorBasis (e j).1, xE⟫_ℂ)) r = xE r
      rw [← hr]
      have hsum_filt : (∑ i : Fin nT, ⟪hA.eigenvectorBasis i, xE⟫_ℂ • hA.eigenvectorBasis i) =
          ∑ i ∈ zeroIdx, ⟪hA.eigenvectorBasis i, xE⟫_ℂ • hA.eigenvectorBasis i :=
        (Finset.sum_subset (Finset.subset_univ zeroIdx) fun i _ hi ↦ by
          rw [hcoeff_zero i hi, zero_smul]).symm
      have hbij : (∑ j : Fin dNull, ⟪hA.eigenvectorBasis (e j).1, xE⟫_ℂ •
            hA.eigenvectorBasis (e j).1) =
          ∑ i ∈ zeroIdx, ⟪hA.eigenvectorBasis i, xE⟫_ℂ • hA.eigenvectorBasis i := by
        rw [← Finset.sum_coe_sort zeroIdx]; exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      rw [hsum_filt, ← hbij]; simp [Matrix.mulVec, dotProduct, F, mul_comm]
  have hdim : nT ≤ dNull + M := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Hbarᴴ.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    have h1 : Module.finrank ℂ (LinearMap.range Hbarᴴ.mulVecLin) ≤ M := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range Hbarᴴ.mulVecLin)
    have h2 : Module.finrank ℂ (LinearMap.ker Hbarᴴ.mulVecLin) ≤ dNull := by
      rw [← hF_range]; simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_le F.mulVecLin
    omega
  exact ⟨dNull, F, hF_iso, hF_null, hF_range, hdim⟩

/-! #### Proposition 3: Low-Dimensional Subspace Property -/

/-- Componentwise subtraction on `RSMAPrecoder nT K`. -/
instance instSubRSMAPrecoder {nT K : ℕ} : Sub (RSMAPrecoder nT K) where
  sub P Q := ⟨P.pc - Q.pc, fun k ↦ P.p k - Q.p k⟩

@[simp, grind =]
theorem RSMAPrecoder.sub_pc {nT K : ℕ} (P Q : RSMAPrecoder nT K) :
    (P - Q).pc = P.pc - Q.pc := by rfl

@[simp, grind =]
theorem RSMAPrecoder.sub_p {nT K : ℕ} (P Q : RSMAPrecoder nT K) (k : Fin K) :
    (P - Q).p k = P.p k - Q.p k := by rfl

/-- The multi-user channel subspace $\mathrm{span}_{\mathbb{C}}\{\mathbf{h}_1, \dots,
\mathbf{h}_K\} \subseteq \mathbb{C}^{n_{\mathrm{T}}}$. -/
def channelSubspace {nT K : ℕ} (h : Fin K → Fin nT → ℂ) : Submodule ℂ (Fin nT → ℂ) :=
  Submodule.span ℂ (Set.range h)

/-- Definitional expansion of `channelSubspace`. -/
theorem channelSubspace_def {nT K : ℕ} (h : Fin K → Fin nT → ℂ) :
    channelSubspace h = Submodule.span ℂ (Set.range h) := by rfl

/-- Every user's channel vector `h k` belongs to `channelSubspace h`. -/
theorem mem_channelSubspace {nT K : ℕ} (h : Fin K → Fin nT → ℂ) (k : Fin K) :
    h k ∈ channelSubspace h := Submodule.subset_span ⟨k, rfl⟩

/-- Euclidean counterpart of `channelSubspace h` in `EuclideanSpace ℂ (Fin nT)`. -/
noncomputable def channelSubspaceEuclid {nT K : ℕ} (h : Fin K → Fin nT → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin nT)) :=
  Submodule.span ℂ (Set.range fun k ↦ (EuclideanSpace.equiv (Fin nT) ℂ).symm (h k))

/-- Definitional expansion of `channelSubspaceEuclid`. -/
theorem channelSubspaceEuclid_def {nT K : ℕ} (h : Fin K → Fin nT → ℂ) :
    channelSubspaceEuclid h =
      Submodule.span ℂ (Set.range fun k ↦ (EuclideanSpace.equiv (Fin nT) ℂ).symm (h k)) := by rfl

private lemma mem_channelSubspaceEuclid_iff {nT K : ℕ} (h : Fin K → Fin nT → ℂ)
    (v : EuclideanSpace ℂ (Fin nT)) :
    v ∈ channelSubspaceEuclid h ↔ EuclideanSpace.equiv (Fin nT) ℂ v ∈ channelSubspace h := by
  let e := (EuclideanSpace.equiv (Fin nT) ℂ).toLinearEquiv
  have hmap : Submodule.map e.toLinearMap (channelSubspaceEuclid h) = channelSubspace h := by
    rw [channelSubspaceEuclid_def, channelSubspace_def, LinearMap.map_span]
    congr 1; ext x; simp only [Set.mem_image, Set.mem_range, e]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨(EuclideanSpace.equiv (Fin nT) ℂ).symm (h k), ⟨k, rfl⟩, rfl⟩
  rw [← hmap]; exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, hwe⟩ ↦ (e.injective hwe) ▸ hw⟩

/-- Orthogonal projection of `p : Fin nT → ℂ` onto `channelSubspace h` via
`Submodule.starProjection`. -/
noncomputable def projectChannelSubspace {nT K : ℕ} (h : Fin K → Fin nT → ℂ)
    (p : Fin nT → ℂ) : Fin nT → ℂ :=
  EuclideanSpace.equiv (Fin nT) ℂ
    ((channelSubspaceEuclid h).starProjection ((EuclideanSpace.equiv (Fin nT) ℂ).symm p))

/-- Definitional expansion of `projectChannelSubspace`. -/
theorem projectChannelSubspace_def {nT K : ℕ} (h : Fin K → Fin nT → ℂ) (p : Fin nT → ℂ) :
    projectChannelSubspace h p = EuclideanSpace.equiv (Fin nT) ℂ
      ((channelSubspaceEuclid h).starProjection ((EuclideanSpace.equiv (Fin nT) ℂ).symm p)) := by
        rfl

/-- Column-wise orthogonal projection of an `RSMAPrecoder nT K` onto `channelSubspace h`. -/
noncomputable def RSMAPrecoder.projectChannelSubspace {nT K : ℕ} (h : Fin K → Fin nT → ℂ)
    (P : RSMAPrecoder nT K) : RSMAPrecoder nT K where
  pc := Papers.arxiv_2506_12668.projectChannelSubspace h P.pc
  p k := Papers.arxiv_2506_12668.projectChannelSubspace h (P.p k)

/-- Proposition 3 (Part 1): `projectChannelSubspace h p` lies in `channelSubspace h`. -/
theorem projectChannelSubspace_mem {nT K : ℕ} (h : Fin K → Fin nT → ℂ) (p : Fin nT → ℂ) :
    projectChannelSubspace h p ∈ channelSubspace h :=
  (mem_channelSubspaceEuclid_iff h _).mp (Submodule.starProjection_apply_mem _ _)

/-- Proposition 3 (Part 1, precoder): every column of `P.projectChannelSubspace h` lies in
`channelSubspace h`. -/
theorem RSMAPrecoder.projectChannelSubspace_mem {nT K : ℕ} (h : Fin K → Fin nT → ℂ)
    (P : RSMAPrecoder nT K) :
    (P.projectChannelSubspace h).pc ∈ channelSubspace h ∧
      ∀ k : Fin K, (P.projectChannelSubspace h).p k ∈ channelSubspace h :=
  ⟨Papers.arxiv_2506_12668.projectChannelSubspace_mem h P.pc,
    fun k ↦ Papers.arxiv_2506_12668.projectChannelSubspace_mem h (P.p k)⟩

/-- Proposition 3 (Part 2): orthogonal projection onto `channelSubspace h` preserves every channel
inner product `misoInner (h k) p`. -/
theorem misoInner_projectChannelSubspace {nT K : ℕ} (h : Fin K → Fin nT → ℂ)
    (p : Fin nT → ℂ) (k : Fin K) :
    misoInner (h k) (projectChannelSubspace h p) = misoInner (h k) p := by
  let S := channelSubspaceEuclid h
  let ek := (EuclideanSpace.equiv (Fin nT) ℂ).symm (h k)
  let ep := (EuclideanSpace.equiv (Fin nT) ℂ).symm p
  have hzero : ⟪ek, ep - S.starProjection ep⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal S _).mp (Submodule.sub_starProjection_mem_orthogonal ep) ek
      (Submodule.subset_span ⟨k, rfl⟩)
  rw [inner_sub_right, sub_eq_zero] at hzero
  rw [← euclideanSpace_complex_inner_eq_misoInner (h k) (projectChannelSubspace h p),
    ← euclideanSpace_complex_inner_eq_misoInner (h k) p]
  have hsymm : (EuclideanSpace.equiv (Fin nT) ℂ).symm (projectChannelSubspace h p) =
      S.starProjection ep := by rw [projectChannelSubspace_def]; simp [S, ep]
  rw [hsymm]; exact hzero.symm

/-- Proposition 3 (Part 2, private signals): `privateEffSignal` is invariant under projection. -/
theorem privateEffSignal_projectChannelSubspace {nT K : ℕ} (h : Fin K → Fin nT → ℂ)
    (P : RSMAPrecoder nT K) (M : Finset (Fin K)) (k : Fin K) (s : Fin K → ℂ) :
    privateEffSignal (P.projectChannelSubspace h) h M k s = privateEffSignal P h M k s := by
  simp only [privateEffSignal_def, RSMAPrecoder.projectChannelSubspace,
    misoInner_projectChannelSubspace]

/-- Proposition 3 (Part 2, joint signals): `jointEffSignal` is invariant under projection. -/
theorem jointEffSignal_projectChannelSubspace {nT K : ℕ} (h : Fin K → Fin nT → ℂ)
    (P : RSMAPrecoder nT K) (M : Finset (Fin K)) (k : Fin K) (x : ℂ × (Fin K → ℂ)) :
    jointEffSignal (P.projectChannelSubspace h) h M k x = jointEffSignal P h M k x := by
  simp only [jointEffSignal_def, RSMAPrecoder.projectChannelSubspace,
    misoInner_projectChannelSubspace, privateEffSignal_def]

private lemma vecNormSq_eq_projectChannelSubspace_add_orth {nT K : ℕ}
    (h : Fin K → Fin nT → ℂ) (p : Fin nT → ℂ) :
    vecNormSq p =
      vecNormSq (projectChannelSubspace h p) + vecNormSq (p - projectChannelSubspace h p) := by
  let S := channelSubspaceEuclid h
  let ep := (EuclideanSpace.equiv (Fin nT) ℂ).symm p
  have horth : ⟪S.starProjection ep, ep - S.starProjection ep⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal S _).mp (Submodule.sub_starProjection_mem_orthogonal ep)
      (S.starProjection ep) (Submodule.starProjection_apply_mem S ep)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (S.starProjection ep) (ep - S.starProjection ep) horth
  rw [add_sub_cancel] at hpyth
  simp_rw [← sq] at hpyth
  have hnorm_sq : ∀ v : Fin nT → ℂ, ‖(EuclideanSpace.equiv (Fin nT) ℂ).symm v‖ ^ 2 =
      vecNormSq v := fun v ↦ by
    rw [euclideanSpace_norm_eq_sqrt_vecNormSq, Real.sq_sqrt (vecNormSq_nonneg v)]
  have hsub : ep - S.starProjection ep =
      (EuclideanSpace.equiv (Fin nT) ℂ).symm (p - projectChannelSubspace h p) := by ext i; rfl
  have hproj : S.starProjection ep =
      (EuclideanSpace.equiv (Fin nT) ℂ).symm (projectChannelSubspace h p) := by ext i; rfl
  rw [hsub, hproj, hnorm_sq, hnorm_sq, hnorm_sq] at hpyth
  exact hpyth

/-- Proposition 3 (Part 3, Pythagorean decomposition):
`P.frobNormSq =
  (P.projectChannelSubspace h).frobNormSq + (P - P.projectChannelSubspace h).frobNormSq`. -/
theorem frobNormSq_eq_projectChannelSubspace_add_orth {nT K : ℕ}
    (h : Fin K → Fin nT → ℂ) (P : RSMAPrecoder nT K) :
    P.frobNormSq =
      (P.projectChannelSubspace h).frobNormSq + (P - P.projectChannelSubspace h).frobNormSq := by
  simp only [RSMAPrecoder.frobNormSq_def, RSMAPrecoder.sub_pc, RSMAPrecoder.sub_p,
    RSMAPrecoder.projectChannelSubspace]
  rw [vecNormSq_eq_projectChannelSubspace_add_orth h P.pc]
  simp_rw [vecNormSq_eq_projectChannelSubspace_add_orth h (P.p _), Finset.sum_add_distrib]; ring

/-- Proposition 3 (Part 3, strict power reduction): projecting onto `channelSubspace h` strictly
reduces transmit power whenever any column of `P` has a nonzero orthogonal component. -/
theorem frobNormSq_projectChannelSubspace_lt {nT K : ℕ}
    (h : Fin K → Fin nT → ℂ) {P : RSMAPrecoder nT K}
    (hnot : P.pc ∉ channelSubspace h ∨ ∃ k : Fin K, P.p k ∉ channelSubspace h) :
    (P.projectChannelSubspace h).frobNormSq < P.frobNormSq := by
  rw [frobNormSq_eq_projectChannelSubspace_add_orth h P]
  suffices hpos : 0 < (P - P.projectChannelSubspace h).frobNormSq by linarith
  have hvec_pos : ∀ v : Fin nT → ℂ, v ∉ channelSubspace h →
      0 < vecNormSq (v - projectChannelSubspace h v) := fun v hv ↦ by
    have hne : v - projectChannelSubspace h v ≠ 0 := fun h0 ↦
      hv ((sub_eq_zero.mp h0) ▸ projectChannelSubspace_mem h v)
    exact lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm (mt vecNormSq_eq_zero_iff.mp hne))
  rw [RSMAPrecoder.frobNormSq_def]
  rcases hnot with hpc | ⟨k, hpk⟩
  · exact add_pos_of_pos_of_nonneg (hvec_pos P.pc hpc)
      (Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (vecNormSq_nonneg _)
      (Finset.sum_pos' (fun _ _ ↦ vecNormSq_nonneg _) ⟨k, Finset.mem_univ k, hvec_pos _ hpk⟩)

/-- Every column of user `k`'s approximate conditional entropy gradient `approxCondEntropyGrad`
lies in `channelSubspace h`. -/
theorem approxCondEntropyGrad_col_mem_channelSubspace
    {nT K M S : ℕ} (h : Fin K → Fin nT → ℂ) (k : Fin K)
    (P : Matrix (Fin nT) (Fin S) ℂ) (d : Fin M → Fin M → Fin S → ℂ) (σSq : ℝ) (b : Fin S) :
    (fun a : Fin nT ↦ approxCondEntropyGrad (h k) P d σSq a b) ∈ channelSubspace h :=
  Submodule.span_mono (Set.singleton_subset_iff.mpr (⟨k, rfl⟩ : h k ∈ Set.range h))
    (rsmaCondEntropyGrad_col_mem_span_channel (h k) P d σSq b)

/-- Proposition 3 (Part 4, approximate entropy gradient stationarity): any column satisfying
`c • p = ∑ k, w k • approxCondEntropyGrad (h k) P (d k) (σSq k) · b` with `c ≠ 0` lies in
`channelSubspace h`. -/
theorem stationary_point_of_approxCondEntropyGrad_mem_channelSubspace
    {nT K M S : ℕ} (h : Fin K → Fin nT → ℂ) {p : Fin nT → ℂ} {c : ℂ} (hc : c ≠ 0)
    (w : Fin K → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (d : Fin K → Fin M → Fin M → Fin S → ℂ) (σSq : Fin K → ℝ) (b : Fin S)
    (hStat : c • p =
      ∑ k : Fin K, w k • (fun a : Fin nT ↦ approxCondEntropyGrad (h k) P (d k) (σSq k) a b)) :
    p ∈ channelSubspace h := by
  have hp : p = c⁻¹ • ∑ k : Fin K,
      w k • (fun a : Fin nT ↦ approxCondEntropyGrad (h k) P (d k) (σSq k) a b) := by
    rw [← hStat, inv_smul_smul₀ hc]
  rw [hp]
  refine (channelSubspace h).smul_mem c⁻¹ ((channelSubspace h).sum_mem fun k _ ↦ ?_)
  exact (channelSubspace h).smul_mem (w k)
    (approxCondEntropyGrad_col_mem_channelSubspace h k P (d k) (σSq k) b)

/-- Real submodule of `EuclideanSpace ℂ (Fin nT × Option (Fin K))` whose common and private
columns all lie in `channelSubspace h`. -/
def precoderChannelSubspaceEuclid {nT K : ℕ} (h : Fin K → Fin nT → ℂ) :
    Submodule ℝ (EuclideanSpace ℂ (Fin nT × Option (Fin K))) where
  carrier := {x | (RSMAPrecoder.ofEuclidean x).pc ∈ channelSubspace h ∧
    ∀ k : Fin K, (RSMAPrecoder.ofEuclidean x).p k ∈ channelSubspace h}
  add_mem' {x y} hx hy := by
    have hpc : (RSMAPrecoder.ofEuclidean (x + y)).pc =
        (RSMAPrecoder.ofEuclidean x).pc + (RSMAPrecoder.ofEuclidean y).pc := by
      ext i; simp [RSMAPrecoder.ofEuclidean_pc]
    have hp : ∀ k, (RSMAPrecoder.ofEuclidean (x + y)).p k =
        (RSMAPrecoder.ofEuclidean x).p k + (RSMAPrecoder.ofEuclidean y).p k := fun k ↦ by
      ext i; simp [RSMAPrecoder.ofEuclidean_p]
    exact ⟨hpc ▸ (channelSubspace h).add_mem hx.1 hy.1,
      fun k ↦ hp k ▸ (channelSubspace h).add_mem (hx.2 k) (hy.2 k)⟩
  zero_mem' := by
    have hpc : (RSMAPrecoder.ofEuclidean (0 : EuclideanSpace ℂ (Fin nT × Option (Fin K)))).pc =
        0 := by ext i; simp [RSMAPrecoder.ofEuclidean_pc]
    have hp : ∀ k, (RSMAPrecoder.ofEuclidean (0 : EuclideanSpace ℂ (Fin nT × Option (Fin K)))).p k =
        0 := fun k ↦ by ext i; simp [RSMAPrecoder.ofEuclidean_p]
    exact ⟨hpc ▸ (channelSubspace h).zero_mem, fun k ↦ hp k ▸ (channelSubspace h).zero_mem⟩
  smul_mem' c {x} hx := by
    have hpc : (RSMAPrecoder.ofEuclidean (c • x)).pc =
        (c : ℂ) • (RSMAPrecoder.ofEuclidean x).pc := by
      ext i; simp [RSMAPrecoder.ofEuclidean_pc, Complex.real_smul]
    have hp : ∀ k, (RSMAPrecoder.ofEuclidean (c • x)).p k =
        (c : ℂ) • (RSMAPrecoder.ofEuclidean x).p k := fun k ↦ by
      ext i; simp [RSMAPrecoder.ofEuclidean_p, Complex.real_smul]
    exact ⟨hpc ▸ (channelSubspace h).smul_mem (c : ℂ) hx.1,
      fun k ↦ hp k ▸ (channelSubspace h).smul_mem (c : ℂ) (hx.2 k)⟩

@[simp]
theorem mem_precoderChannelSubspaceEuclid {nT K : ℕ} (h : Fin K → Fin nT → ℂ)
    (x : EuclideanSpace ℂ (Fin nT × Option (Fin K))) :
    x ∈ precoderChannelSubspaceEuclid h ↔
      (RSMAPrecoder.ofEuclidean x).pc ∈ channelSubspace h ∧
        ∀ k : Fin K, (RSMAPrecoder.ofEuclidean x).p k ∈ channelSubspace h := Iff.rfl

/-- Proposition 3 (Part 4, general Clarke/KKT stationarity): if
`VariationalAnalysis.clarkeGradSubdiff f Pstar.toEuclidean ⊆ precoderChannelSubspaceEuclid h`,
then any non-trivial Clarke KKT point
`μ • Pstar.toEuclidean ∈ clarkeGradSubdiff f Pstar.toEuclidean`
with `μ ≠ 0` has all columns in `channelSubspace h`. -/
theorem clarke_stationary_mem_channelSubspace {nT K : ℕ} (h : Fin K → Fin nT → ℂ)
    {f : EuclideanSpace ℂ (Fin nT × Option (Fin K)) → ℝ}
    {Pstar : RSMAPrecoder nT K} {μ : ℝ} (hμ : μ ≠ 0)
    (hsub : VariationalAnalysis.clarkeGradSubdiff f Pstar.toEuclidean ⊆
      (precoderChannelSubspaceEuclid h : Set _))
    (hstat : μ • Pstar.toEuclidean ∈ VariationalAnalysis.clarkeGradSubdiff f Pstar.toEuclidean) :
    Pstar.pc ∈ channelSubspace h ∧ ∀ k : Fin K, Pstar.p k ∈ channelSubspace h := by
  have hPmem := (precoderChannelSubspaceEuclid h).smul_mem μ⁻¹ (hsub hstat)
  rw [inv_smul_smul₀ hμ] at hPmem
  simpa [RSMAPrecoder.ofEuclidean_toEuclidean] using hPmem

/-- Proposition 3 (Part 4, WSR Clarke KKT specialization via
`clarkeGradSubdiff_reducedWSR_eq_convexHull`). -/
theorem wsr_clarke_stationary_mem_channelSubspace {nT K : ℕ} [NeZero K]
    (h : Fin K → Fin nT → ℂ) {u : Fin K → ℝ} {kPrime : Fin K} (hu : 0 < u kPrime)
    {RcUser Rp : Fin K → EuclideanSpace ℂ (Fin nT × Option (Fin K)) → ℝ}
    {gRc gRp : Fin K → EuclideanSpace ℂ (Fin nT × Option (Fin K))}
    {Pstar : RSMAPrecoder nT K} {μ : ℝ} (hμ : μ ≠ 0)
    (hRc : ∀ j : Fin K, HasStrictFDerivAt (RcUser j) (innerSL ℝ (gRc j)) Pstar.toEuclidean)
    (hRp : ∀ k : Fin K, HasStrictFDerivAt (Rp k) (innerSL ℝ (gRp k)) Pstar.toEuclidean)
    (hgRc : ∀ j : Fin K, gRc j ∈ precoderChannelSubspaceEuclid h)
    (hgRp : ∀ k : Fin K, gRp k ∈ precoderChannelSubspaceEuclid h)
    (hstat : μ • Pstar.toEuclidean ∈ VariationalAnalysis.clarkeGradSubdiff
      (fun Q ↦ reducedWSRObj u kPrime
        (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j Q)) (fun k ↦ Rp k Q))
      Pstar.toEuclidean) :
    Pstar.pc ∈ channelSubspace h ∧ ∀ k : Fin K, Pstar.p k ∈ channelSubspace h := by
  refine clarke_stationary_mem_channelSubspace h hμ ?_ hstat
  rw [clarkeGradSubdiff_reducedWSR_eq_convexHull hu hRc hRp]
  refine convexHull_min ?_ (precoderChannelSubspaceEuclid h).convex
  intro v hv; simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hv
  rcases hv with ⟨kCirc, _, rfl⟩; exact wsrSubgradient_mem hgRc hgRp

/-- Proposition 3 (Part 4, MMF LSE KKT specialization via `mmfLSESubgradient_mem`). -/
theorem mmf_clarke_stationary_mem_channelSubspace {nT K : ℕ}
    (h : Fin K → Fin nT → ℂ) {γ μ : ℝ} (hμ : μ ≠ 0)
    {R c : Fin K → ℝ} {kCirc : Fin K}
    {gRc gRp : Fin K → EuclideanSpace ℂ (Fin nT × Option (Fin K))}
    {Pstar : RSMAPrecoder nT K}
    (hgRc : ∀ j : Fin K, gRc j ∈ precoderChannelSubspaceEuclid h)
    (hgRp : ∀ k : Fin K, gRp k ∈ precoderChannelSubspaceEuclid h)
    (hstat : μ • Pstar.toEuclidean = mmfLSESubgradient γ R c kCirc gRc gRp) :
    Pstar.pc ∈ channelSubspace h ∧ ∀ k : Fin K, Pstar.p k ∈ channelSubspace h := by
  have hPmem := (precoderChannelSubspaceEuclid h).smul_mem μ⁻¹
    (hstat ▸ mmfLSESubgradient_mem hgRc hgRp)
  rw [inv_smul_smul₀ hμ] at hPmem
  simpa [RSMAPrecoder.ofEuclidean_toEuclidean] using hPmem

/-- Non-vacuity witness for Proposition 3: on `h 0 = (1, 0)` and a precoder with
orthogonal component `(0, 1)`, projection preserves channel inner products and strictly lowers
transmit power. -/
theorem lsp_nonvacuity_witness :
    let h : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, 0]
    let P : RSMAPrecoder 2 1 := ⟨![1, 1], fun _ ↦ ![2, 1]⟩
    P.pc ∉ channelSubspace h ∧
      misoInner (h 0) (P.projectChannelSubspace h).pc = misoInner (h 0) P.pc ∧
      misoInner (h 0) ((P.projectChannelSubspace h).p 0) = misoInner (h 0) (P.p 0) ∧
      (P.projectChannelSubspace h).frobNormSq < P.frobNormSq := by
  intro h P
  have hnot : P.pc ∉ channelSubspace h := by
    intro hmem
    have hrange : Set.range h = {![(1 : ℂ), 0]} := by ext v; simp [h]
    rw [channelSubspace_def, hrange, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩; have h1 := congrFun hc 1; simp [P] at h1
  exact ⟨hnot, misoInner_projectChannelSubspace h P.pc 0,
    misoInner_projectChannelSubspace h (P.p 0) 0,
    frobNormSq_projectChannelSubspace_lt h (Or.inl hnot)⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Proposition 3 (Part 4,
`wsr_clarke_stationary_mem_channelSubspace`) on a three-antenna, two-user system with a proper
channel subspace (`channelSubspace h ≠ ⊤`), strictly positive unequal weights `u`, nonzero
multiplier `μ`, smooth user rate maps, and a nonzero Clarke-stationary precoder `Pstar`. -/
theorem lsp_clarke_stationary_nonvacuity_witness :
    ∃ (h : Fin 2 → Fin 3 → ℂ) (u : Fin 2 → ℝ) (kPrime : Fin 2)
      (RcUser Rp : Fin 2 → EuclideanSpace ℂ (Fin 3 × Option (Fin 2)) → ℝ)
      (gRc gRp : Fin 2 → EuclideanSpace ℂ (Fin 3 × Option (Fin 2)))
      (Pstar : RSMAPrecoder 3 2) (μ : ℝ),
      channelSubspace h ≠ ⊤ ∧
        0 < Pstar.frobNormSq ∧
        0 < u kPrime ∧
        μ ≠ 0 ∧
        (∀ j : Fin 2, HasStrictFDerivAt (RcUser j) (innerSL ℝ (gRc j)) Pstar.toEuclidean) ∧
        (∀ k : Fin 2, HasStrictFDerivAt (Rp k) (innerSL ℝ (gRp k)) Pstar.toEuclidean) ∧
        (∀ j : Fin 2, gRc j ∈ precoderChannelSubspaceEuclid h) ∧
        (∀ k : Fin 2, gRp k ∈ precoderChannelSubspaceEuclid h) ∧
        (μ • Pstar.toEuclidean ∈ VariationalAnalysis.clarkeGradSubdiff
          (fun Q ↦ reducedWSRObj u kPrime
            (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j Q)) (fun k ↦ Rp k Q))
          Pstar.toEuclidean) ∧
        (Pstar.pc ∈ channelSubspace h ∧ ∀ k : Fin 2, Pstar.p k ∈ channelSubspace h) := by
  let h : Fin 2 → Fin 3 → ℂ := ![![1, 0, 0], ![0, 1, 0]]
  let u : Fin 2 → ℝ := ![2, 1]
  let Pstar : RSMAPrecoder 3 2 := ⟨![1, 1, 0], ![![1, 0, 0], ![0, 1, 0]]⟩
  let v : EuclideanSpace ℂ (Fin 3 × Option (Fin 2)) := Pstar.toEuclidean
  let gRc : Fin 2 → EuclideanSpace ℂ (Fin 3 × Option (Fin 2)) :=
    ![(1 / 4 : ℝ) • v, (1 / 2 : ℝ) • v]
  let gRp : Fin 2 → EuclideanSpace ℂ (Fin 3 × Option (Fin 2)) :=
    ![(1 / 8 : ℝ) • v, (1 / 4 : ℝ) • v]
  let RcUser : Fin 2 → EuclideanSpace ℂ (Fin 3 × Option (Fin 2)) → ℝ :=
    fun j Q ↦ innerSL ℝ (gRc j) Q
  let Rp : Fin 2 → EuclideanSpace ℂ (Fin 3 × Option (Fin 2)) → ℝ :=
    fun k Q ↦ innerSL ℝ (gRp k) Q
  have hne_top : channelSubspace h ≠ ⊤ := by
    intro htop
    have hmem : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) ∈ channelSubspace h := htop ▸ Submodule.mem_top
    have hzero : ∀ w ∈ channelSubspace h, w 2 = 0 := by
      intro w hw
      rw [channelSubspace_def] at hw
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
        (fun a _ _ hx ↦ by simp [hx]) hw
      rintro _ ⟨k, rfl⟩
      fin_cases k <;> simp [h]
    have h1 := hzero _ hmem
    simp at h1
  have hPstar_pos : 0 < Pstar.frobNormSq := by
    rw [RSMAPrecoder.frobNormSq_def]
    simp [Pstar, vecNormSq_def, Fin.sum_univ_two, Fin.sum_univ_three]
  have hu0 : 0 < u 0 := by norm_num [u]
  have hμ : (1 : ℝ) ≠ 0 := one_ne_zero
  have hRc : ∀ j : Fin 2, HasStrictFDerivAt (RcUser j) (innerSL ℝ (gRc j)) Pstar.toEuclidean :=
    fun j ↦ (innerSL ℝ (gRc j)).hasStrictFDerivAt
  have hRp : ∀ k : Fin 2, HasStrictFDerivAt (Rp k) (innerSL ℝ (gRp k)) Pstar.toEuclidean :=
    fun k ↦ (innerSL ℝ (gRp k)).hasStrictFDerivAt
  have hv_mem : v ∈ precoderChannelSubspaceEuclid h := by
    rw [mem_precoderChannelSubspaceEuclid, RSMAPrecoder.ofEuclidean_toEuclidean]
    have hh0 : h 0 ∈ channelSubspace h := Submodule.subset_span ⟨0, rfl⟩
    have hh1 : h 1 ∈ channelSubspace h := Submodule.subset_span ⟨1, rfl⟩
    have hpc_eq : Pstar.pc = h 0 + h 1 := by
      ext i; fin_cases i <;> simp [Pstar, h]
    refine ⟨hpc_eq ▸ (channelSubspace h).add_mem hh0 hh1, fun k ↦ ?_⟩
    fin_cases k
    · exact hh0
    · exact hh1
  have hgRc : ∀ j : Fin 2, gRc j ∈ precoderChannelSubspaceEuclid h := fun j ↦ by
    fin_cases j <;> exact (precoderChannelSubspaceEuclid h).smul_mem _ hv_mem
  have hgRp : ∀ k : Fin 2, gRp k ∈ precoderChannelSubspaceEuclid h := fun k ↦ by
    fin_cases k <;> exact (precoderChannelSubspaceEuclid h).smul_mem _ hv_mem
  have hact : RcUser 0 Pstar.toEuclidean =
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 2 ↦ RcUser j Pstar.toEuclidean) := by
    have hle : RcUser 0 v ≤ RcUser 1 v := by
      simp only [RcUser, gRc, innerSL_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, real_inner_smul_left]
      linarith [real_inner_self_nonneg (x := v)]
    symm
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2)))
      (Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> [exact le_rfl; exact hle])
  have hsubgrad : (1 : ℝ) • Pstar.toEuclidean = wsrSubgradient u 0 0 gRc gRp := by
    rw [wsrSubgradient_def, Fin.sum_univ_two]
    simp only [u, gRc, gRp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_smul, ← add_smul]
    norm_num
    rfl
  have hstat : (1 : ℝ) • Pstar.toEuclidean ∈ VariationalAnalysis.clarkeGradSubdiff
      (fun Q ↦ reducedWSRObj u 0
        (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j Q)) (fun k ↦ Rp k Q))
      Pstar.toEuclidean := by
    rw [hsubgrad]
    exact mem_clarkeGradSubdiff_reducedWSR (kPrime := 0) (kCirc := 0) hu0.le hRc hRp hact
  exact ⟨h, u, 0, RcUser, Rp, gRc, gRp, Pstar, 1, hne_top, hPstar_pos, hu0, hμ,
    hRc, hRp, hgRc, hgRp, hstat,
    wsr_clarke_stationary_mem_channelSubspace h hu0 hμ hRc hRp hgRc hgRp hstat⟩

/-! #### Stage-2 Compact SVD Dimensionality Reduction (`\label{2nd_stage_precoder}`,
  Eqs. (40)–(41)) -/

/-- Second-stage dimensionality-reduction matrix $\mathbf{G}_{\mathcal{K}_i} =
\mathbf{U}_{\mathcal{K}_i} \mathbf{V}_{\mathcal{K}_i}^H$ (Eq. (41)). -/
def secondStageMatrix {dNull dSub : ℕ}
    (U : Matrix (Fin dNull) (Fin dSub) ℂ) (V : Matrix (Fin dSub) (Fin dSub) ℂ) :
    Matrix (Fin dNull) (Fin dSub) ℂ := U * Vᴴ

/-- Definitional expansion of `secondStageMatrix`. -/
theorem secondStageMatrix_def {dNull dSub : ℕ}
    (U : Matrix (Fin dNull) (Fin dSub) ℂ) (V : Matrix (Fin dSub) (Fin dSub) ℂ) :
    secondStageMatrix U V = U * Vᴴ := by rfl

/-- If `Uᴴ * U = 1` and `Vᴴ * V = 1`, then
`(secondStageMatrix U V)ᴴ * secondStageMatrix U V = 1`. -/
theorem secondStageMatrix_isometry {dNull dSub : ℕ}
    {U : Matrix (Fin dNull) (Fin dSub) ℂ} {V : Matrix (Fin dSub) (Fin dSub) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (secondStageMatrix U V)ᴴ * secondStageMatrix U V = 1 := by
  rw [secondStageMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc V * Uᴴ * (U * Vᴴ) = V * (Uᴴ * U) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * Vᴴ := by rw [hU, Matrix.mul_one]
    _ = 1 := mul_eq_one_comm.mp hV

/-- Any orthonormal-column matrix `A` (`Aᴴ * A = 1`) preserves `vecNormSq`. -/
theorem isometry_mulVec_normSq_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : Aᴴ * A = 1) (v : Fin n → ℂ) :
    vecNormSq (A.mulVec v) = vecNormSq v := by
  simp only [vecNormSq_def]
  have h1 : (∑ i : Fin m, ((Complex.normSq (A.mulVec v i) : ℝ) : ℂ)) =
      ∑ j : Fin n, ((Complex.normSq (v j) : ℝ) : ℂ) := by
    simp_rw [show ∀ z : ℂ, ((Complex.normSq z : ℝ) : ℂ) = star z * z from
      fun z ↦ by rw [Complex.star_def, mul_comm, Complex.mul_conj]]
    calc ∑ i : Fin m, star (A.mulVec v i) * A.mulVec v i
        = ∑ j : Fin n, ∑ l : Fin n, star (v j) * ((Aᴴ * A) j l) * v l := by
          dsimp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
          simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : Fin n, star (v j) * v j := by
          rw [hA]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; simp [Matrix.one_apply_ne' hlj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
  simpa using congrArg Complex.re h1

/-- Isometric norm preservation for three-stage precoding (Footnote 6):
$\|\mathbf{F}\mathbf{G}\mathbf{v}\|^2 = \|\mathbf{v}\|^2$. -/
theorem threeStagePrecoder_normSq_eq {nT dNull dSub : ℕ}
    {F : Matrix (Fin nT) (Fin dNull) ℂ} {Gmat : Matrix (Fin dNull) (Fin dSub) ℂ}
    (hF : Fᴴ * F = 1) (hG : Gmatᴴ * Gmat = 1) (v : Fin dSub → ℂ) :
    vecNormSq (threeStagePrecoder F Gmat v) = vecNormSq v := by
  rw [threeStagePrecoder_def, isometry_mulVec_normSq_eq hF, isometry_mulVec_normSq_eq hG]

/-- Stage-2 Compact SVD Existence (`\label{2nd_stage_precoder}`, Eqs. (40)–(41), Algorithm 6
lines 4–5) via `Matrix.exists_unitary_reduced_svd`. -/
theorem exists_secondStageReducedSVD {nT dNull gSize : ℕ}
    (F : Matrix (Fin nT) (Fin dNull) ℂ) (hF : Fᴴ * F = 1)
    (H_Ki : Matrix (Fin nT) (Fin gSize) ℂ) :
    let B : Matrix (Fin dNull) (Fin gSize) ℂ := Fᴴ * H_Ki
    ∃ (U₁ : Matrix (Fin dNull) (Fin B.rank) ℂ)
      (V₁ : Matrix (Fin gSize) (Fin B.rank) ℂ) (σ₁ : Fin B.rank → ℝ),
      Matrix.IsUnitaryReducedSVD B U₁ σ₁ V₁ ∧ B.rank ≤ gSize ∧
      LinearMap.range U₁.mulVecLin = LinearMap.range B.mulVecLin ∧
      (∀ hrank : B.rank = gSize,
        let U₁' : Matrix (Fin dNull) (Fin gSize) ℂ := U₁.submatrix id (Fin.cast hrank.symm)
        let V₁' : Matrix (Fin gSize) (Fin gSize) ℂ := V₁.submatrix id (Fin.cast hrank.symm)
        let G : Matrix (Fin dNull) (Fin gSize) ℂ := secondStageMatrix U₁' V₁'
        Gᴴ * G = 1 ∧ LinearMap.range G.mulVecLin = LinearMap.range B.mulVecLin ∧
          ∀ v : Fin gSize → ℂ, vecNormSq (threeStagePrecoder F G v) = vecNormSq v) := by
  intro B
  rcases Matrix.exists_unitary_reduced_svd B with ⟨U₁, V₁, σ₁, hsvd, _⟩
  have hrank_le : B.rank ≤ gSize := by
    simpa [Matrix.rank, Module.finrank_fin_fun] using LinearMap.finrank_range_le B.mulVecLin
  have hrangeU : LinearMap.range U₁.mulVecLin = LinearMap.range B.mulVecLin :=
    Matrix.range_U_eq_range_of_isUnitaryReducedSVD hsvd
  refine ⟨U₁, V₁, σ₁, hsvd, hrank_le, hrangeU, fun hrank ↦ ?_⟩
  intro U₁' V₁' G
  have hsvd_parts := (Matrix.isUnitaryReducedSVD_iff).mp hsvd
  have hU' : U₁'ᴴ * U₁' = 1 := by
    ext i j
    have h := congrFun (congrFun hsvd_parts.1 (Fin.cast hrank.symm i)) (Fin.cast hrank.symm j)
    simpa [U₁', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.ext_iff] using h
  have hV' : V₁'ᴴ * V₁' = 1 := by
    ext i j
    have h := congrFun (congrFun hsvd_parts.2.1 (Fin.cast hrank.symm i)) (Fin.cast hrank.symm j)
    simpa [V₁', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.ext_iff] using h
  have hG_iso : Gᴴ * G = 1 := secondStageMatrix_isometry hU' hV'
  have hrangeG : LinearMap.range G.mulVecLin = LinearMap.range B.mulVecLin := by
    rw [← hrangeU]; apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨fun j ↦ (V₁'ᴴ.mulVec v) (Fin.cast hrank j), ?_⟩
      ext r; change (U₁.mulVec (fun j ↦ (V₁'ᴴ.mulVec v) (Fin.cast hrank j))) r =
        ((U₁' * V₁'ᴴ).mulVec v) r
      rw [← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, U₁', Matrix.submatrix_apply, id_eq]
      exact Fintype.sum_equiv (Fin.castOrderIso hrank).toEquiv _ _ fun j ↦ by simp
    · rintro _ ⟨u, rfl⟩
      refine ⟨V₁'.mulVec (fun j ↦ u (Fin.cast hrank.symm j)), ?_⟩
      change (U₁' * V₁'ᴴ).mulVec (V₁'.mulVec (fun j ↦ u (Fin.cast hrank.symm j))) = U₁.mulVec u
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hV', Matrix.mul_one]
      ext r; simp only [Matrix.mulVec, dotProduct, U₁', Matrix.submatrix_apply, id_eq]
      exact Fintype.sum_equiv (Fin.castOrderIso hrank.symm).toEquiv _ _ fun j ↦ by simp
  exact ⟨hG_iso, hrangeG, fun v ↦ threeStagePrecoder_normSq_eq hF hG_iso v⟩

/-- No-loss LSP + Inter-Group Nulling Representation Theorem: any vector `w ∈ channelSubspace h`
satisfying inter-group nulling (`Hbarᴴ.mulVec w = 0`) lies in `LinearMap.range (F * U₁).mulVecLin`,
so dimensionality reduction from `nT` to `dNull` to `r ≤ gSize` loses zero optimal stationary
points. -/
theorem exists_threeStage_of_mem_channelSubspace_and_nulling
    {nT K dNull gSize M r : ℕ} {h : Fin K → Fin nT → ℂ}
    {H_Ki : Matrix (Fin nT) (Fin gSize) ℂ} {Hbar : Matrix (Fin nT) (Fin M) ℂ}
    {F : Matrix (Fin nT) (Fin dNull) ℂ} {U₁ : Matrix (Fin dNull) (Fin r) ℂ}
    {σ₁ : Fin r → ℝ} {V₁ : Matrix (Fin gSize) (Fin r) ℂ}
    (hpart : ∀ k : Fin K, h k ∈ LinearMap.range H_Ki.mulVecLin ⊔ LinearMap.range Hbar.mulVecLin)
    (hF_iso : Fᴴ * F = 1) (hF_range : LinearMap.range F.mulVecLin = LinearMap.ker Hbarᴴ.mulVecLin)
    (hsvd : Matrix.IsUnitaryReducedSVD (Fᴴ * H_Ki) U₁ σ₁ V₁)
    {w : Fin nT → ℂ} (hw_sub : w ∈ channelSubspace h) (hw_null : Hbarᴴ.mulVec w = 0) :
    w ∈ LinearMap.range (F * U₁).mulVecLin := by
  have hker : w ∈ LinearMap.range F.mulVecLin := by rw [hF_range]; exact hw_null
  rcases hker with ⟨y, hy⟩
  have hy' : F.mulVec y = w := hy
  have hy_eq : Fᴴ.mulVec w = y := by rw [← hy', Matrix.mulVec_mulVec, hF_iso, Matrix.one_mulVec]
  have hw_sup : w ∈ LinearMap.range H_Ki.mulVecLin ⊔ LinearMap.range Hbar.mulVecLin :=
    (by rw [channelSubspace_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hpart k :
      channelSubspace h ≤ _) hw_sub
  rcases Submodule.mem_sup.mp hw_sup with ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, hw_add⟩
  have hw_add' : H_Ki.mulVec α + Hbar.mulVec β = w := hw_add
  have hFHbar : Fᴴ * Hbar = 0 := by
    have hHbarF : Hbarᴴ * F = 0 := by
      ext i j
      have hcol : F.mulVec (Pi.single j 1) ∈ LinearMap.ker Hbarᴴ.mulVecLin := by
        rw [← hF_range]; exact ⟨Pi.single j 1, rfl⟩
      have hi := congrFun hcol i
      have hsingle : F.mulVec (Pi.single j 1) = fun a ↦ F a j := by
        ext a; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hsingle] at hi; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
    calc Fᴴ * Hbar = (Hbarᴴ * F)ᴴ := by rw [Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      _ = 0 := by rw [hHbarF, Matrix.conjTranspose_zero]
  have hy_mem : y ∈ LinearMap.range (Fᴴ * H_Ki).mulVecLin := by
    refine ⟨α, ?_⟩
    change (Fᴴ * H_Ki).mulVec α = y
    calc (Fᴴ * H_Ki).mulVec α
        = (Fᴴ * H_Ki).mulVec α + (Fᴴ * Hbar).mulVec β := by
          rw [hFHbar, Matrix.zero_mulVec, add_zero]
      _ = Fᴴ.mulVec (H_Ki.mulVec α + Hbar.mulVec β) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = y := by rw [hw_add', hy_eq]
  rw [← Matrix.range_U_eq_range_of_isUnitaryReducedSVD hsvd] at hy_mem
  rcases hy_mem with ⟨v, hv⟩
  have hv' : U₁.mulVec v = y := hv
  exact ⟨v, by change (F * U₁).mulVec v = w; rw [← Matrix.mulVec_mulVec, hv', hy']⟩

end ThreeStagePrecoding

/-! ### Section V-C: Complexity Analysis (`main.tex:641-645`) -/

section ComplexityAnalysis

/-- Ungrouped `K`-user pairwise private-constellation cardinality:
$|\mathcal{X}_{\mathcal{K}}|^2 = M^{2K}$. -/
theorem card_piConstellation_univ_sq {K M : ℕ} {Xp : Fin K → Finset ℂ}
    (hXp : ∀ k : Fin K, (Xp k).card = M) :
    (piConstellation Finset.univ Xp).card ^ 2 = M ^ (2 * K) := by
  rw [card_piConstellation, Finset.prod_congr rfl (fun k _ ↦ hXp k), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-- Ungrouped `K`-user pairwise joint-constellation cardinality:
$|\mathcal{X}_{\mathrm{c}} \times \mathcal{X}_{\mathcal{K}}|^2 = M_{\mathrm{c}}^2 M^{2K}$. -/
theorem card_jointConstellation_univ_sq {K Mc M : ℕ} {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ}
    (hXc : Xc.card = Mc) (hXp : ∀ k : Fin K, (Xp k).card = M) :
    (Xc ×ˢ piConstellation Finset.univ Xp).card ^ 2 = Mc ^ 2 * M ^ (2 * K) := by
  rw [Finset.card_product, mul_pow, hXc, card_piConstellation_univ_sq hXp]

/-- 2-user group pairwise private-constellation cardinality:
$|\mathcal{X}_{\mathcal{K}_i}|^2 = (M^2)^2 = M^4$. -/
theorem card_piConstellation_pair_sq {K M : ℕ} {Gi : Finset (Fin K)} {Xp : Fin K → Finset ℂ}
    (hGi : Gi.card = 2) (hXp : ∀ k ∈ Gi, (Xp k).card = M) :
    (piConstellation Gi Xp).card ^ 2 = M ^ 4 := by
  rw [card_piConstellation, Finset.prod_congr rfl hXp, Finset.prod_const, hGi, ← pow_mul]

/-- 2-user group pairwise joint-constellation cardinality:
$|\mathcal{X}_{\mathrm{c}} \times \mathcal{X}_{\mathcal{K}_i}|^2 = M_{\mathrm{c}}^2 M^4$. -/
theorem card_jointConstellation_pair_sq {K Mc M : ℕ} {Gi : Finset (Fin K)}
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ}
    (hXc : Xc.card = Mc) (hGi : Gi.card = 2) (hXp : ∀ k ∈ Gi, (Xp k).card = M) :
    (Xc ×ˢ piConstellation Gi Xp).card ^ 2 = Mc ^ 2 * M ^ 4 := by
  rw [Finset.card_product, mul_pow, hXc, card_piConstellation_pair_sq hGi hXp]

/-- Strict complexity reduction for `2 ≤ M` and `3 ≤ K`: `M ^ 4 < M ^ (2 * K)`. -/
theorem grouped_constellation_factor_lt {M K : ℕ} (hM : 2 ≤ M) (hK : 3 ≤ K) :
    M ^ 4 < M ^ (2 * K) := Nat.pow_lt_pow_right (by omega) (by omega)

/-- Grouped vs. ungrouped rate-evaluation factor for `1 ≤ M` and `2 ≤ K`:
`(K / 2) * M ^ 4 ≤ K * M ^ (2 * K)`. -/
theorem grouped_rate_eval_complexity_le {M K : ℕ} (hM : 1 ≤ M) (hK : 2 ≤ K) :
    (K / 2) * M ^ 4 ≤ K * M ^ (2 * K) :=
  Nat.mul_le_mul (Nat.div_le_self K 2) (Nat.pow_le_pow_right hM (by omega))

/-- Case-1 witness for the printed exponent typo at `main.tex:644`: for QPSK (`M = 4`) on a
2-user group (`|Gi| = 2`), the printed factor `4^2 = 16` disagrees with the true pairwise
cardinality `(piConstellation Gi Xp).card ^ 2 = 4^4 = 256` (matching Table II). -/
theorem grouped_complexity_printed_exponent_counterexample :
    ∃ (Xp : Fin 2 → Finset ℂ), (∀ k : Fin 2, (Xp k).card = 4) ∧
      (4 : ℕ) ^ 2 ≠ (piConstellation Finset.univ Xp).card ^ 2 ∧
      (piConstellation Finset.univ Xp).card ^ 2 = 4 ^ 4 := by
  let qpsk : Finset ℂ := {1, -1, Complex.I, -Complex.I}
  have hqpsk : qpsk.card = 4 := by
    have h1 : (1 : ℂ) ≠ -1 := by norm_num
    have h2 : (1 : ℂ) ≠ Complex.I := fun h ↦ by have := congrArg Complex.re h; norm_num at this
    have h3 : (1 : ℂ) ≠ -Complex.I := fun h ↦ by have := congrArg Complex.re h; norm_num at this
    have h4 : (-1 : ℂ) ≠ Complex.I := fun h ↦ by have := congrArg Complex.re h; norm_num at this
    have h5 : (-1 : ℂ) ≠ -Complex.I := fun h ↦ by have := congrArg Complex.re h; norm_num at this
    have h6 : (Complex.I : ℂ) ≠ -Complex.I := fun h ↦ by
      have := congrArg Complex.im h; norm_num at this
    simp [qpsk, h1, h2, h3, h4, h5, h6]
  refine ⟨fun _ ↦ qpsk, fun _ ↦ hqpsk, ?_, card_piConstellation_pair_sq (by simp) fun _ _ ↦ hqpsk⟩
  rw [card_piConstellation_pair_sq (by simp) (fun _ _ ↦ hqpsk)]; norm_num

end ComplexityAnalysis

/-! ### Section VI-A: Rician Fading Channel Model and ULA Steering Vector -/

section RicianChannel

/-- Rician fading channel vector $\mathbf{h}_k = \sqrt{\frac{\kappa}{\kappa + 1}}
\mathbf{h}_k^{\mathrm{LoS}} + \sqrt{\frac{1}{\kappa + 1}} \mathbf{h}_k^{\mathrm{NLoS}}$
(Eq. (42)). -/
noncomputable def ricianChannel {nT : ℕ} (κ : ℝ) (hLoS hNLoS : Fin nT → ℂ) : Fin nT → ℂ :=
  fun i ↦ (Real.sqrt (κ / (κ + 1)) : ℂ) * hLoS i + (Real.sqrt (1 / (κ + 1)) : ℂ) * hNLoS i

/-- Definitional expansion of `ricianChannel`. -/
theorem ricianChannel_def {nT : ℕ} (κ : ℝ) (hLoS hNLoS : Fin nT → ℂ) :
    ricianChannel κ hLoS hNLoS = fun i ↦ (Real.sqrt (κ / (κ + 1)) : ℂ) * hLoS i +
      (Real.sqrt (1 / (κ + 1)) : ℂ) * hNLoS i := by rfl

@[simp, grind =]
theorem ricianChannel_apply {nT : ℕ} (κ : ℝ) (hLoS hNLoS : Fin nT → ℂ) (i : Fin nT) :
    ricianChannel κ hLoS hNLoS i =
      (Real.sqrt (κ / (κ + 1)) : ℂ) * hLoS i + (Real.sqrt (1 / (κ + 1)) : ℂ) * hNLoS i := by rfl

/-- The squared LoS and NLoS amplitude weights of `ricianChannel` sum to `1` for `0 ≤ κ`. -/
theorem rician_weights_sum_sq {κ : ℝ} (hκ : 0 ≤ κ) :
    Real.sqrt (κ / (κ + 1)) ^ 2 + Real.sqrt (1 / (κ + 1)) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div, div_self (by linarith)]

/-- Normalized half-wavelength ULA LoS steering vector
$[\mathbf{h}^{\mathrm{LoS}}(\theta)]_i =
  n_{\mathrm{T}}^{-1/2} \exp(\mathrm{j} i \pi \sin\theta)$. -/
noncomputable def ricianULASteeringVec (nT : ℕ) (θ : ℝ) : Fin nT → ℂ :=
  fun i : Fin nT ↦ (1 / Real.sqrt (nT : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((i : ℝ) * Real.pi * Real.sin θ))

/-- Definitional expansion of `ricianULASteeringVec`. -/
theorem ricianULASteeringVec_def (nT : ℕ) (θ : ℝ) :
    ricianULASteeringVec nT θ = fun i : Fin nT ↦ (1 / Real.sqrt (nT : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((i : ℝ) * Real.pi * Real.sin θ)) := by rfl

@[simp, grind =]
theorem ricianULASteeringVec_apply (nT : ℕ) (θ : ℝ) (i : Fin nT) :
    ricianULASteeringVec nT θ i = (1 / Real.sqrt (nT : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((i : ℝ) * Real.pi * Real.sin θ)) := by rfl

/-- For `0 < nT` and any azimuth angle `θ`, `ricianULASteeringVec nT θ` has unit squared norm. -/
theorem ricianULASteeringVec_normSq_eq_one {nT : ℕ} (hnT : 0 < nT) (θ : ℝ) :
    vecNormSq (ricianULASteeringVec nT θ) = 1 := by
  have hpos : (0 : ℝ) < (nT : ℝ) := Nat.cast_pos.mpr hnT
  rw [vecNormSq_def]
  have hterm : ∀ i : Fin nT, Complex.normSq (ricianULASteeringVec nT θ i) = (nT : ℝ)⁻¹ := fun i ↦ by
    rw [ricianULASteeringVec_apply, map_mul]
    have hcoeff : Complex.normSq ((1 / Real.sqrt (nT : ℝ) : ℝ) : ℂ) = (nT : ℝ)⁻¹ := by
      rw [Complex.normSq_ofReal, one_div, ← sq, inv_pow, Real.sq_sqrt hpos.le]
    have hexp : Complex.normSq (Complex.exp (Complex.I * ((i : ℝ) * Real.pi * Real.sin θ))) =
        1 := by
      rw [Complex.normSq_eq_norm_sq, show Complex.I * ((i : ℝ) * Real.pi * Real.sin θ) =
        (((i : ℝ) * Real.pi * Real.sin θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [show (1 / Real.sqrt (nT : ℝ) : ℂ) = ((1 / Real.sqrt (nT : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      hcoeff, hexp, mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']

end RicianChannel

/-! ### Section VI-B & Appendix C: Adaptive Modulation Transmission Mode Dictionaries -/

section AdaptiveModulation

/-- Transmission mode dictionary for $K = 2$ users and $R_{\max} = 6$ bits (Table III). -/
def txModeDict2UE6Bits : List TransmissionMode := [⟨0, 3⟩, ⟨2, 2⟩, ⟨4, 1⟩, ⟨6, 0⟩]

/-- Transmission mode dictionary for $K = 2$ users and $R_{\max} = 8$ bits (Table IV). -/
def txModeDict2UE8Bits : List TransmissionMode := [⟨0, 4⟩, ⟨2, 3⟩, ⟨4, 2⟩, ⟨6, 1⟩, ⟨8, 0⟩]

/-- Transmission mode dictionary for $K = 3$ users and $R_{\max} = 6$ bits (Table V). -/
def txModeDict3UE6Bits : List TransmissionMode := [⟨0, 2⟩, ⟨3, 1⟩, ⟨6, 0⟩]

/-- Transmission mode dictionary for $K = 3$ users and $R_{\max} = 9$ bits (Table VI). -/
def txModeDict3UE9Bits : List TransmissionMode := [⟨0, 3⟩, ⟨3, 2⟩, ⟨6, 1⟩, ⟨9, 0⟩]

/-- Every transmission mode in `txModeDict2UE6Bits` achieves `maxRate 2 = 6`. -/
theorem maxRate_mem_txModeDict2UE6Bits :
    ∀ m ∈ txModeDict2UE6Bits, m.maxRate 2 = 6 := by simp [txModeDict2UE6Bits]

/-- Every transmission mode in `txModeDict2UE8Bits` achieves `maxRate 2 = 8`. -/
theorem maxRate_mem_txModeDict2UE8Bits :
    ∀ m ∈ txModeDict2UE8Bits, m.maxRate 2 = 8 := by simp [txModeDict2UE8Bits]

/-- Every transmission mode in `txModeDict3UE6Bits` achieves `maxRate 3 = 6`. -/
theorem maxRate_mem_txModeDict3UE6Bits :
    ∀ m ∈ txModeDict3UE6Bits, m.maxRate 3 = 6 := by simp [txModeDict3UE6Bits]

/-- Every transmission mode in `txModeDict3UE9Bits` achieves `maxRate 3 = 9`. -/
theorem maxRate_mem_txModeDict3UE9Bits :
    ∀ m ∈ txModeDict3UE9Bits, m.maxRate 3 = 9 := by simp [txModeDict3UE9Bits]

/-- Mode 1 (the head entry) in each of the four dictionaries is an SDMA mode (`isSDMA`). -/
theorem modeOne_isSDMA_of_txModeDicts :
    (∀ m ∈ txModeDict2UE6Bits.head?, m.isSDMA) ∧
      (∀ m ∈ txModeDict2UE8Bits.head?, m.isSDMA) ∧
      (∀ m ∈ txModeDict3UE6Bits.head?, m.isSDMA) ∧
      (∀ m ∈ txModeDict3UE9Bits.head?, m.isSDMA) := by
  simp [txModeDict2UE6Bits, txModeDict2UE8Bits, txModeDict3UE6Bits, txModeDict3UE9Bits]

/-- Existence of an optimal transmission mode maximizing `obj` over any nonempty finite
transmission mode dictionary (Section VI-B exhaustive search). -/
theorem exists_optimal_txMode_of_nonempty {dict : List TransmissionMode} (hne : dict ≠ [])
    (obj : TransmissionMode → ℝ) :
    ∃ mstar ∈ dict, ∀ m ∈ dict, obj m ≤ obj mstar := by
  have hne' : dict.toFinset.Nonempty := by
    cases dict with
    | nil => exact absurd rfl hne
    | cons m _ => exact ⟨m, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
  rcases Finset.exists_max_image dict.toFinset obj hne' with ⟨mstar, hmstar, hmax⟩
  exact ⟨mstar, List.mem_toFinset.mp hmstar, fun m hm ↦ hmax m (List.mem_toFinset.mpr hm)⟩

/-- Adaptive modulation dominance over SDMA: whenever Mode 1 (`dict.head? = some m₁`) belongs to
`dict` and `mstar` maximizes `obj` over `dict`, RSMA adaptive modulation achieves at least the
Mode 1 SDMA objective. -/
theorem sdma_le_adaptiveModulation_opt {dict : List TransmissionMode} {m₁ mstar : TransmissionMode}
    (obj : TransmissionMode → ℝ) (hhead : dict.head? = some m₁)
    (hopt : ∀ m ∈ dict, obj m ≤ obj mstar) :
    obj m₁ ≤ obj mstar := hopt m₁ (List.mem_of_head? hhead)

end AdaptiveModulation

end Papers.arxiv_2506_12668

end
