module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Tangent Space
   Parametrization for Stochastic Differential Equations on SO(n)", arXiv:2504.12650 (v1),
   https://arxiv.org/abs/2504.12650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import Papers.arxiv_2504_12650.Scheme

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.BrownianMotion.Filtered

/-!
# Grid Filtration and Adaptedness of S-TaSP Iterates on $\mathrm{SO}(n)$

This module defines the discrete-time grid filtration $\mathcal{G}_k = \mathcal{F}_{k\delta}$
(`taspGridFiltration`) obtained by sampling the continuous-time filtration $\mathcal{F}$ along the
uniform S-TaSP step times $t_k = k\delta$, and proves that every S-TaSP iterate
$\hat{R}_k \in \mathrm{SO}(n)$ is $\mathcal{F}_{k\delta}$-measurable
(`measurable_taspIterate_grid`).

## Main declarations

* `Papers.arxiv_2504_12650.taspGridFiltration`: discrete-time filtration
  $\mathcal{G}_k = \mathcal{F}_{k\delta}$ on `[0, T]`.
* `Papers.arxiv_2504_12650.measurable_taspIterate_grid`: $\mathcal{F}_{k\delta}$-measurability
  of $\hat{R}_k \in \mathrm{SO}(n)$.
* `Papers.arxiv_2504_12650.measurable_taspIterate_entry`: entrywise
  $\mathcal{F}_{k\delta}$-measurability of $\hat{R}_k$.
* `Papers.arxiv_2504_12650.continuousOn_specialOrthogonalGroup_of_isFrobeniusLipschitz`:
  continuity on $\mathrm{SO}(n)$ of Frobenius-Lipschitz SDE coefficients.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix MatrixOrder

namespace Papers.arxiv_2504_12650

/-- Discrete-time filtration $\mathcal{G}_k = \mathcal{F}_{k\delta}$ obtained by sampling
$\mathcal{F}$ along the uniform S-TaSP time grid $t_k = k\delta$. -/
@[expose] def taspGridFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ) (M : ℕ) (hT : 0 ≤ T) : Filtration ℕ mΩ where
  seq k := ℱ (taspGridTime T M k)
  mono' _ _ hkl := ℱ.mono (taspGridTime_mono hT M hkl)
  le' k := ℱ.le (taspGridTime T M k)

private lemma measurable_matrix_of_entries {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : ∀ i j, Measurable (fun x ↦ f x i j)) :
    Measurable f :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hf i j

private lemma measurable_matrix_entry {n : ℕ} (i j : Fin n) :
    Measurable (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma measurable_matrix_add {n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 + p.2) :=
  measurable_matrix_of_entries fun i j ↦
    ((measurable_matrix_entry i j).comp measurable_fst).add
      ((measurable_matrix_entry i j).comp measurable_snd)

private lemma measurable_matrix_sub {n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 - p.2) :=
  measurable_matrix_of_entries fun i j ↦
    ((measurable_matrix_entry i j).comp measurable_fst).sub
      ((measurable_matrix_entry i j).comp measurable_snd)

private lemma measurable_matrix_mul {n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2) :=
  measurable_matrix_of_entries fun i j ↦ by
    have hmul : ∀ p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
        (p.1 * p.2) i j = ∑ k : Fin n, p.1 i k * p.2 k j :=
      fun _ ↦ Matrix.mul_apply
    simp_rw [hmul]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_matrix_entry i k).comp measurable_fst).mul
        ((measurable_matrix_entry k j).comp measurable_snd)

private lemma measurable_matrix_smul {n : ℕ} :
    Measurable (fun p : ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 • p.2) :=
  measurable_matrix_of_entries fun i j ↦
    measurable_fst.mul ((measurable_matrix_entry i j).comp measurable_snd)

private lemma measurableSet_skewSymmSubmodule (n : ℕ) :
    MeasurableSet {Z : Matrix (Fin n) (Fin n) ℝ | Z ∈ skewSymmSubmodule (Fin n)} := by
  have heq : {Z : Matrix (Fin n) (Fin n) ℝ | Z ∈ skewSymmSubmodule (Fin n)} =
      (fun Z : Matrix (Fin n) (Fin n) ℝ ↦ Zᵀ + Z) ⁻¹' {0} := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      mem_skewSymmSubmodule_iff, add_eq_zero_iff_eq_neg]
  rw [heq]
  have hcont : Continuous (fun Z : Matrix (Fin n) (Fin n) ℝ ↦ Zᵀ + Z) :=
    (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply j i).add continuous_id
  exact (isClosed_singleton.preimage hcont).measurableSet

private lemma isOpen_posDef_one_sub_transpose_mul (n : ℕ) :
    IsOpen {Z : Matrix (Fin n) (Fin n) ℝ | (1 - Zᵀ * Z).PosDef} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : {Z : Matrix (Fin 0) (Fin 0) ℝ | (1 - Zᵀ * Z).PosDef} = Set.univ := by
      ext Z
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v hv ↦ absurd (Subsingleton.elim v 0) hv⟩
      ext i
      exact Fin.elim0 i
    rw [huniv]
    exact isOpen_univ
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    let f : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun p ↦ dotProduct p.2.ofLp ((1 - p.1ᵀ * p.1) *ᵥ p.2.ofLp)
    have hf_cont : Continuous f := by
      unfold f
      have hsnd : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦ p.2) :=
        continuous_snd
      refine continuous_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
      refine ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp hsnd).mul ?_
      refine continuous_finsetSum (Finset.univ : Finset (Fin n)) fun j _ ↦ ?_
      have hentry : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
          (1 - p.1ᵀ * p.1) i j) := by
        have h1 : Continuous (fun _ : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
            (1 : Matrix (Fin n) (Fin n) ℝ) i j) := continuous_const
        have h2 : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
            (p.1ᵀ * p.1) i j) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          refine continuous_finsetSum (Finset.univ : Finset (Fin n)) fun k _ ↦ ?_
          exact ((continuous_apply_apply k i).comp continuous_fst).mul
            ((continuous_apply_apply k j).comp continuous_fst)
        exact h1.sub h2
      exact hentry.mul ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp hsnd)
    have hchar : {Z : Matrix (Fin n) (Fin n) ℝ | (1 - Zᵀ * Z).PosDef} =
        {Z : Matrix (Fin n) (Fin n) ℝ | ∀ v ∈ S, 0 < f (Z, v)} := by
      ext Z
      simp only [Set.mem_ofPred_eq, Matrix.posDef_iff_dotProduct_mulVec, star_trivial]
      have hherm : (1 - Zᵀ * Z).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
          Matrix.transpose_transpose]
      refine ⟨fun ⟨_, hpos⟩ v hv ↦ ?_, fun hS ↦ ⟨hherm, fun v hv ↦ ?_⟩⟩
      · have hv0 : v.ofLp ≠ 0 := by
          intro h0
          have hv' : v = 0 := WithLp.ofLp_injective _ h0
          simp [S, hv'] at hv
        exact hpos hv0
      · let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
        have hu_ne : u ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
        have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        let w : EuclideanSpace ℝ (Fin n) := (‖u‖⁻¹) • u
        have hw_mem : w ∈ S := by
          simp [S, w, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hposw := hS w hw_mem
        have hscale : f (Z, w) = (‖u‖⁻¹) ^ 2 * dotProduct v ((1 - Zᵀ * Z) *ᵥ v) := by
          simp only [f, w, u, WithLp.ofLp_smul, smul_dotProduct, dotProduct_smul,
            Matrix.mulVec_smul, smul_eq_mul]
          ring
        rw [hscale] at hposw
        exact (mul_pos_iff_of_pos_left (sq_pos_of_pos (inv_pos.mpr hnorm_pos))).mp hposw
    rw [hchar, isOpen_iff_mem_nhds]
    intro Z₀ hZ₀
    have hsub : ({Z₀} : Set (Matrix (Fin n) (Fin n) ℝ)) ×ˢ S ⊆ f ⁻¹' Set.Ioi 0 := by
      rintro ⟨Z, v⟩ ⟨hZ, hv⟩
      rw [Set.mem_singleton_iff] at hZ
      subst hZ
      exact hZ₀ v hv
    obtain ⟨U, V, hU_open, _, hZ₀U, hSV, hUV⟩ := generalized_tube_lemma isCompact_singleton hS_comp
      (isOpen_Ioi.preimage hf_cont) hsub
    refine Filter.mem_of_superset (hU_open.mem_nhds (hZ₀U rfl)) fun Z hZU v hv ↦ ?_
    exact hUV ⟨hZU, hSV hv⟩

private lemma measurable_taspStep_coe (n : ℕ) :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      by
        classical
        exact if p.2 ∈ skewSymmSubmodule (Fin n) ∧ (1 - p.2ᵀ * p.2).PosDef then
          p.1 + p.1 * p.2 + p.1 * taspCorrection p.2
        else p.1) := by
  classical
  have hsnd : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.2) :=
    continuous_snd
  let V : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
    {p | (1 - p.2ᵀ * p.2).PosDef}
  have hV_open : IsOpen V := (isOpen_posDef_one_sub_transpose_mul n).preimage hsnd
  have hV_meas : MeasurableSet V :=
    (isOpen_posDef_one_sub_transpose_mul n).measurableSet.preimage measurable_snd
  have hU_meas : MeasurableSet
      {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ |
        p.2 ∈ skewSymmSubmodule (Fin n) ∧ (1 - p.2ᵀ * p.2).PosDef} :=
    ((measurableSet_skewSymmSubmodule n).preimage measurable_snd).inter hV_meas
  have hsqrt_contOn : ContinuousOn
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        CFC.sqrt (1 - p.2ᵀ * p.2)) V := by
    let : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := Matrix.instL2OpNormedAddCommGroup
    let : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.instL2OpNormedSpace
    have hinner : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        1 - p.2ᵀ * p.2) := by
      have hsub : Continuous (fun Z : Matrix (Fin n) (Fin n) ℝ ↦ 1 - Zᵀ * Z) := by
        refine continuous_const.sub (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact continuous_finsetSum (Finset.univ : Finset (Fin n)) fun k _ ↦
          ((continuous_apply_apply k i).mul (continuous_apply_apply k j))
      exact hsub.comp hsnd
    have hmaps : Set.MapsTo (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        1 - p.2ᵀ * p.2) V {P : Matrix (Fin n) (Fin n) ℝ | P.PosDef} :=
      fun p hp ↦ hp
    exact (Matrix.contDiffOn_sqrt (𝕜 := ℝ) (k := 0)).continuousOn.comp hinner.continuousOn hmaps
  have htrue_contOn : ContinuousOn
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        p.1 + p.1 * p.2 + p.1 * taspCorrection p.2) V := by
    have hfst : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1) :=
      continuous_fst
    have h1 : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        p.1 + p.1 * p.2) := by
      refine hfst.add (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum (Finset.univ : Finset (Fin n)) fun k _ ↦
        ((continuous_apply_apply i k).comp hfst).mul
          ((continuous_apply_apply k j).comp hsnd)
    have hcorr_on : ContinuousOn
        (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ taspCorrection p.2) V := by
      simp_rw [taspCorrection_def]
      exact hsqrt_contOn.sub continuousOn_const
    have hmul_on : ContinuousOn
        (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
          p.1 * taspCorrection p.2) V := by
      refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
      simp only [Matrix.mul_apply]
      exact continuousOn_finsetSum (Finset.univ : Finset (Fin n)) fun k _ ↦
        ((continuous_apply_apply i k).comp hfst).continuousOn.mul
          ((continuous_apply_apply k j).continuousOn.comp hcorr_on (Set.mapsTo_univ _ _))
    exact h1.continuousOn.add hmul_on
  let g : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun p ↦ if p ∈ V then p.1 + p.1 * p.2 + p.1 * taspCorrection p.2 else 0
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    (inferInstance : SecondCountableTopology (Fin n → Fin n → ℝ))
  have : BorelSpace (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) := Prod.borelSpace
  have hg_meas : Measurable g := by
    have hrest_eq : V.domRestrict g =
        V.domRestrict (fun p ↦ p.1 + p.1 * p.2 + p.1 * taspCorrection p.2) := by
      ext ⟨p, hp⟩ i j
      dsimp only [g, Set.domRestrict]
      split_ifs
      rfl
    have hcompl_eq : Vᶜ.domRestrict g = 0 := by
      ext ⟨p, hp⟩ i j
      dsimp only [g, Set.domRestrict, Pi.zero_apply]
      split_ifs with h
      · exact absurd h hp
      · rfl
    refine measurable_of_restrict_of_restrict_compl hV_meas ?_ ?_
    · rw [hrest_eq]
      exact (continuousOn_iff_continuous_domRestrict.mp htrue_contOn).measurable
    · rw [hcompl_eq]
      exact measurable_zero
  have heq_ite : (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      if p.2 ∈ skewSymmSubmodule (Fin n) ∧ (1 - p.2ᵀ * p.2).PosDef then
        p.1 + p.1 * p.2 + p.1 * taspCorrection p.2
      else p.1) =
      fun p ↦ if p.2 ∈ skewSymmSubmodule (Fin n) ∧ (1 - p.2ᵀ * p.2).PosDef then g p else p.1 := by
    ext p i j
    dsimp only [g]
    split_ifs with h1 h2
    · rfl
    · exact absurd h1.2 h2
    · rfl
  rw [heq_ite]
  exact Measurable.ite hU_meas hg_meas measurable_fst

/-- Every S-TaSP iterate $\hat{R}_k \in \mathrm{SO}(n)$ is $\mathcal{F}_{k\delta}$-measurable. -/
theorem measurable_taspIterate_grid {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI) (hB_meas : ∀ j : Fin d, Measurable (B j))
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (M k : ℕ) :
    Measurable[taspGridFiltration ℱ T M hT k]
      (fun ω ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) := by
  induction k with
  | zero =>
    have h0 : (fun ω : Ω ↦ (taspIterate BoI B R₀ T M W 0 ω : Matrix (Fin n) (Fin n) ℝ)) =
        fun _ ↦ (R₀ : Matrix (Fin n) (Fin n) ℝ) := by
      ext ω
      rw [taspIterate_zero]
    rw [h0]
    exact measurable_const
  | succ k ih =>
    let _ : MeasurableSpace Ω := taspGridFiltration ℱ T M hT (k + 1)
    have hRk_meas : Measurable (fun ω ↦
        (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) :=
      ih.mono ((taspGridFiltration ℱ T M hT).mono (Nat.le_succ k)) le_rfl
    have hdW_meas : Measurable (fun ω (j : Fin d) ↦
        W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) := by
      refine Measurable.of_eval fun j ↦ ?_
      have h1 : Measurable (W j (taspGridTime T M (k + 1))) :=
        (hW.coord_isFilteredPreBrownianReal j).adapted (taspGridTime T M (k + 1))
      have h0 : Measurable (W j (taspGridTime T M k)) :=
        ((hW.coord_isFilteredPreBrownianReal j).adapted (taspGridTime T M k)).mono
          ((taspGridFiltration ℱ T M hT).mono (Nat.le_succ k)) le_rfl
      exact h1.sub h0
    have hZ_meas : Measurable (fun ω ↦ taspTangentIncrement BoI B
        (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) (taspStepSize T M)
        (fun j ↦ W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω)) := by
      have hdef : (fun ω ↦ taspTangentIncrement BoI B
          (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) (taspStepSize T M)
          (fun j ↦ W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω)) =
          fun ω ↦ (taspStepSize T M) •
            (BoI (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) -
              (1 / 2 : ℝ) • ∑ j : Fin d,
                (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) +
            ∑ j : Fin d,
              (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) •
                B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) :=
        by funext ω; rw [taspTangentIncrement_def]; rfl
      rw [hdef]
      refine measurable_matrix_add.comp (Measurable.prodMk ?_ ?_)
      · refine measurable_matrix_smul.comp (measurable_const.prodMk ?_)
        refine measurable_matrix_sub.comp ((hBoI_meas.comp hRk_meas).prodMk ?_)
        refine measurable_matrix_smul.comp (measurable_const.prodMk ?_)
        refine measurable_matrix_of_entries fun i l ↦ ?_
        have hsum_e : (fun ω ↦ (∑ j : Fin d,
            (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) i l) =
            fun ω ↦ ∑ j : Fin d,
              ((B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) i l :=
          funext fun _ ↦ Matrix.sum_apply i l Finset.univ _
        change Measurable (fun ω ↦ (∑ j : Fin d,
            (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) i l)
        rw [hsum_e]
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        have hsq : Measurable (fun ω ↦
            (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) := by
          simp_rw [sq]
          exact measurable_matrix_mul.comp
            (((hB_meas j).comp hRk_meas).prodMk ((hB_meas j).comp hRk_meas))
        exact (measurable_matrix_entry i l).comp hsq
      · refine measurable_matrix_of_entries fun i l ↦ ?_
        have hsum_e : (fun ω ↦ (∑ j : Fin d,
            (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) •
              B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) i l) =
            fun ω ↦ ∑ j : Fin d,
              ((W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) •
                B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) i l :=
          funext fun _ ↦ Matrix.sum_apply i l Finset.univ _
        change Measurable (fun ω ↦ (∑ j : Fin d,
            (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) •
              B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) i l)
        rw [hsum_e]
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        have hterm : Measurable (fun ω ↦
            (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) •
              B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) :=
          measurable_matrix_smul.comp
            (((measurable_pi_apply j).comp hdW_meas).prodMk ((hB_meas j).comp hRk_meas))
        exact (measurable_matrix_entry i l).comp hterm
    have hstep_eq : (fun ω ↦
        (taspIterate BoI B R₀ T M W (k + 1) ω : Matrix (Fin n) (Fin n) ℝ)) =
        fun ω ↦ by
          classical
          let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
          let Zk := taspTangentIncrement BoI B Rk (taspStepSize T M)
            (fun j ↦ W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω)
          exact if Zk ∈ skewSymmSubmodule (Fin n) ∧ (1 - Zkᵀ * Zk).PosDef then
            Rk + Rk * Zk + Rk * taspCorrection Zk
          else Rk := by
      ext ω i j
      rw [taspIterate_succ]
      classical
      have hunfold : (taspStep (taspIterate BoI B R₀ T M W k ω)
          (taspTangentIncrement BoI B (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
            (taspStepSize T M)
            (fun j ↦ W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω)) :
          Matrix (Fin n) (Fin n) ℝ) =
          let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
          let Zk := taspTangentIncrement BoI B Rk (taspStepSize T M)
            (fun j ↦ W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω)
          if Zk ∈ skewSymmSubmodule (Fin n) ∧ (1 - Zkᵀ * Zk).PosDef then
            Rk + Rk * Zk + Rk * taspCorrection Zk
          else Rk := by
        rw [taspStep_coe_def]
      exact congrFun (congrFun hunfold i) j
    rw [hstep_eq]
    exact (measurable_taspStep_coe n).comp (hRk_meas.prodMk hZ_meas)

/-- Entrywise $\mathcal{F}_{k\delta}$-measurability of S-TaSP iterates $\hat{R}_k$. -/
theorem measurable_taspIterate_entry {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI) (hB_meas : ∀ j : Fin d, Measurable (B j))
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (M k : ℕ) (p q : Fin n) :
    Measurable[taspGridFiltration ℱ T M hT k]
      (fun ω ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) p q) :=
  (measurable_matrix_entry p q).comp
    (measurable_taspIterate_grid hW hBoI_meas hB_meas R₀ hT M k)

open scoped Matrix.Norms.Frobenius in
private lemma continuousOn_so_of_frobenius_lip {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hLip : ∀ R R' : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ‖F R - F R'‖ ≤ L * ‖(R : Matrix (Fin n) (Fin n) ℝ) - R'‖) :
    ContinuousOn F (Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun l ↦ ?_
  intro X hX
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / ((L + 1) * ((n : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hnhds : {Y : Matrix (Fin n) (Fin n) ℝ | ∀ r s : Fin n, dist (Y r s) (X r s) < δ} ∈ 𝓝 X := by
    have heq : {Y : Matrix (Fin n) (Fin n) ℝ | ∀ r s : Fin n, dist (Y r s) (X r s) < δ} =
        ⋂ r : Fin n, ⋂ s : Fin n, {Y : Matrix (Fin n) (Fin n) ℝ | dist (Y r s) (X r s) < δ} := by
      ext Y; simp
    rw [heq]
    refine Filter.iInter_mem.mpr fun r ↦ Filter.iInter_mem.mpr fun s ↦ ?_
    exact (isOpen_lt ((continuous_apply_apply r s).dist continuous_const) continuous_const).mem_nhds
      (by simp [hδ])
  refine eventually_nhdsWithin_iff.mpr
    (Filter.mem_of_superset hnhds fun Y hY hYso ↦ ?_)
  have hfrob_le : ‖Y - X‖ ≤ (n : ℝ) * δ := by
    have hsq : ‖Y - X‖ ^ 2 ≤ ((n : ℝ) * δ) ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [RCLike.re_to_real, Matrix.sub_apply]
      calc
        ∑ r : Fin n, ∑ s : Fin n, (Y r s - X r s) * (Y r s - X r s)
          ≤ ∑ _r : Fin n, ∑ _s : Fin n, δ ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
            have h := (Real.dist_eq (Y r s) (X r s) ▸ hY r s).le
            have hsq_e : (Y r s - X r s) * (Y r s - X r s) ≤ δ ^ 2 := by
              rw [← sq, ← sq_abs]
              nlinarith [abs_nonneg (Y r s - X r s)]
            exact hsq_e
        _ = ((n : ℝ) * δ) ^ 2 := by simp [sq]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hdiff_le : |(F Y - F X) i l| ≤ ‖F Y - F X‖ := by
    have hsq : |(F Y - F X) i l| ^ 2 ≤ ‖F Y - F X‖ ^ 2 := by
      rw [sq_abs, norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [sq]
      exact (Finset.single_le_sum (fun s _ ↦ mul_self_nonneg _) (Finset.mem_univ l)).trans
        (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ mul_self_nonneg _)
          (Finset.mem_univ i))
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
  rw [Real.dist_eq]
  have hlip := hLip ⟨Y, hYso⟩ ⟨X, hX⟩
  have hprod : L * ((n : ℝ) * δ) < ε := by
    dsimp only [δ]
    have hpos1 : (0 : ℝ) < L + 1 := by linarith
    have hpos2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hden : (0 : ℝ) < (L + 1) * ((n : ℝ) + 1) := mul_pos hpos1 hpos2
    rw [mul_div_assoc', mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hsub : |(F Y - F X) i l| = |F Y i l - F X i l| := rfl
  rw [← hsub]
  have hmul := mul_le_mul_of_nonneg_left hfrob_le hL
  linarith

/-- Continuity on $\mathrm{SO}(n)$ of Frobenius-Lipschitz SDE coefficients. -/
theorem continuousOn_specialOrthogonalGroup_of_isFrobeniusLipschitz {n d : ℕ}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {L : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L) :
    ContinuousOn BoI (Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      ∀ j : Fin d, ContinuousOn (B j) (Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  ⟨continuousOn_so_of_frobenius_lip hLip.1 hLip.2.1,
    fun j ↦ continuousOn_so_of_frobenius_lip hLip.1 (hLip.2.2 j)⟩

end Papers.arxiv_2504_12650
