module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Zank, "A note on the space-time
variational formulation for the wave equation with source term in $L^2(Q)$", arXiv:2512.23807
(arXiv:2512.23807v2), https://arxiv.org/abs/2512.23807. Original paper copyright (c) 2026 Marco
Zank, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2512_23807.WaveModalSynthesis

import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Standard $H^1(Q)$ Well-Posedness, Stability, and Temporal Regularity

This module formalizes the standard $H^1(Q)$ space-time variational well-posedness, stability,
$H^1_{0;0,}(Q;\square)$ regularity, and temporal continuity theorems of Marco Zank
(`arXiv:2512.23807v2`, Section 1, lines 64–74, and Section 3, lines 124–130):

1. **Spectral Duhamel synthesis (`exists_waveBox_solution_with_stability`)**: constructs for every
   source term $f \in L^2(Q)$ a solution $u \in H^1_{0;0,}(Q;\square)$ with $\square u = f$,
   `IsWaveH1Solution f u.toH11InitZero`, and $\|u\|_{H^{1,1}_{0;0,}(Q)} \le \frac{T}{\sqrt{2}}
   \|f\|_{L^2(Q)}$.
2. **Unique solvability, stability, and $H^1_{0;0,}(Q;\square)$ regularity (`zank:einf:VFH1`,
   `zank:einf:stab`)**: proves `existsUnique_isWaveH1Solution`, `isWaveH1Solution_stability`,
   `mem_h1BoxSubmodule_of_isWaveH1Solution`, and `isWaveH1Solution_of_h1BoxSpace`.
3. **Continuous trajectories (`zank.tex`, line 73)**: defines `waveSpectralTrajectory` in
   $C([0, T]; H^1_0(\Omega))$ and `waveSpectralVelocity` in $C([0, T]; L^2(\Omega))$, proves
   `continuousOn_waveSpectralTrajectory` and `continuousOn_waveSpectralVelocity`, and identifies
   their spatial slices a.e. on $Q$ with $u(\cdot, t)$ and $\partial_t u(\cdot, t)$.

## Main declarations

* `Papers.«arxiv-2512.23807».exists_waveBox_solution_with_stability`,
  `Papers.«arxiv-2512.23807».existsUnique_isWaveH1Solution`,
  `Papers.«arxiv-2512.23807».isWaveH1Solution_stability`,
  `Papers.«arxiv-2512.23807».mem_h1BoxSubmodule_of_isWaveH1Solution`,
  `Papers.«arxiv-2512.23807».isWaveH1Solution_of_h1BoxSpace`: spectral synthesis, unique
  solvability, stability, and $H^1_{0;0,}(Q;\square)$ regularity for `zank:einf:VFH1`.
* `Papers.«arxiv-2512.23807».waveSpectralTrajectory`,
  `Papers.«arxiv-2512.23807».waveSpectralVelocity`,
  `Papers.«arxiv-2512.23807».continuousOn_waveSpectralTrajectory`,
  `Papers.«arxiv-2512.23807».continuousOn_waveSpectralVelocity`,
  `Papers.«arxiv-2512.23807».waveSpectralTrajectory_ae_eq_cylVal`,
  `Papers.«arxiv-2512.23807».waveSpectralVelocity_ae_eq_cylDt`: continuous temporal trajectories
  in $H^1_0(\Omega)$ and $L^2(\Omega)$ and slice-wise identification with $u$.

## Source correspondence

Corresponds to `zank.tex` (`arXiv:2512.23807v2`):
* Section 1, `zank:einf:VFH1`, `zank:einf:stab`, and temporal regularity (lines 64–74)
* Section 3, regularity of `zank:einf:VFH1` solutions into $H^1_{0;0,}(Q;\square)$ (lines 124–130)

-/

public section

noncomputable section

namespace Papers.arxiv_2512_23807

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Interval Topology

section H1WellPosednessAndRegularity

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

private def selectedDirichletBasis [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    HilbertBasis ℕ ℝ (L2Spatial Omega) :=
  Classical.choose (exists_dirichletEigenbasis_laplacian_with_weyl_bounds hOmega_bdd hOmega_ne)

private def selectedDirichletKappa [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ℕ → ℝ :=
  Classical.choose
    (Classical.choose_spec
      (exists_dirichletEigenbasis_laplacian_with_weyl_bounds hOmega_bdd hOmega_ne))

private def selectedDirichletEigFn [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ℕ → H10Spatial Omega :=
  Classical.choose
    (Classical.choose_spec
      (Classical.choose_spec
        (exists_dirichletEigenbasis_laplacian_with_weyl_bounds hOmega_bdd hOmega_ne)))

private lemma selectedDirichlet_spec [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    (∀ k, 0 < selectedDirichletKappa hOmega_bdd hOmega_ne k) ∧
    Monotone (selectedDirichletKappa hOmega_bdd hOmega_ne) ∧
    (∀ k, W1p.value (selectedDirichletEigFn hOmega_bdd hOmega_ne k : W1p volume Omega 2) =
      selectedDirichletBasis hOmega_bdd hOmega_ne k) ∧
    (∀ (k : ℕ) (ψ : H10Spatial Omega),
      dirichletBilin (selectedDirichletEigFn hOmega_bdd hOmega_ne k) ψ =
        selectedDirichletKappa hOmega_bdd hOmega_ne k *
          dirichletL2Inner (selectedDirichletEigFn hOmega_bdd hOmega_ne k) ψ) := by
  have hs := Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec
        (exists_dirichletEigenbasis_laplacian_with_weyl_bounds hOmega_bdd hOmega_ne)))
  refine ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩

private def spectralBoxApprox [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) (f : L2Cylinder Omega T) (M : ℕ) : H1BoxSpace Omega T :=
  let basis := selectedDirichletBasis hOmega_bdd hOmega_ne
  let kappa := selectedDirichletKappa hOmega_bdd hOmega_ne
  let u_eig := selectedDirichletEigFn hOmega_bdd hOmega_ne
  have hs := selectedDirichlet_spec hOmega_bdd hOmega_ne
  ∑ k ∈ Finset.range M,
    modalBoxElem hT f (u_eig k) (basis k) (kappa k) (hs.1 k) (hs.2.2.1 k) (hs.2.2.2 k)

private lemma h11InitZero_toH1_zero :
    (0 : H11InitZero Omega T).toH1 = 0 := by
  have h := H11InitZero.toH1_sub (0 : H11InitZero Omega T) 0
  simp only [sub_self] at h
  exact h

private lemma h1BoxSpace_toH1_zero :
    (0 : H1BoxSpace Omega T).toH1 = 0 := by
  have h := H1BoxSpace.toH1_sub (0 : H1BoxSpace Omega T) 0
  simp only [sub_self] at h
  exact h

private lemma h1BoxSpace_toH11InitZero_zero :
    (0 : H1BoxSpace Omega T).toH11InitZero = 0 := by
  refine H11InitZero.ext_toH1 ?_
  rw [H1BoxSpace.toH11InitZero_toH1, h1BoxSpace_toH1_zero, h11InitZero_toH1_zero]

private lemma h1BoxSpace_toH11InitZero_add (u v : H1BoxSpace Omega T) :
    (u + v).toH11InitZero = u.toH11InitZero + v.toH11InitZero := by
  refine H11InitZero.ext_toH1 ?_
  rw [H1BoxSpace.toH11InitZero_toH1, H11InitZero.toH1_add,
    H1BoxSpace.toH11InitZero_toH1, H1BoxSpace.toH11InitZero_toH1, H1BoxSpace.toH1_add]

private lemma h1BoxSpace_toH1_finset_sum_range (u : ℕ → H1BoxSpace Omega T) (M : ℕ) :
    (∑ k ∈ Finset.range M, u k).toH1 = ∑ k ∈ Finset.range M, (u k).toH1 := by
  induction M with
  | zero => simp only [Finset.sum_range_zero, h1BoxSpace_toH1_zero]
  | succ M ih => simp only [Finset.sum_range_succ, H1BoxSpace.toH1_add, ih]

private lemma h1BoxSpace_toH11InitZero_finset_sum_range (u : ℕ → H1BoxSpace Omega T) (M : ℕ) :
    (∑ k ∈ Finset.range M, u k).toH11InitZero = ∑ k ∈ Finset.range M, (u k).toH11InitZero := by
  induction M with
  | zero => simp only [Finset.sum_range_zero, h1BoxSpace_toH11InitZero_zero]
  | succ M ih => simp only [Finset.sum_range_succ, h1BoxSpace_toH11InitZero_add, ih]

private lemma aH1_finset_sum_range (u : ℕ → H11InitZero Omega T) (M : ℕ)
    (w : H11TermZero Omega T) :
    aH1 (∑ k ∈ Finset.range M, u k) w = ∑ k ∈ Finset.range M, aH1 (u k) w := by
  induction M with
  | zero =>
    rw [Finset.sum_range_zero, Finset.sum_range_zero, aH1_def, h11InitZero_toH1_zero,
      cylDt_zero, cylGradX_zero, inner_zero_left, inner_zero_left, neg_zero, add_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih, aH1_def, aH1_def, aH1_def,
      H11InitZero.toH1_add, cylDt_add, cylGradX_add, inner_add_left, inner_add_left]
    ring

private lemma inner_h1BoxSpace_eq (u v : H1BoxSpace Omega T) :
    ⟪u, v⟫_ℝ = ⟪cylDt u.toH1, cylDt v.toH1⟫_ℝ +
      ⟪cylGradX u.toH1, cylGradX v.toH1⟫_ℝ + ⟪squareOp u, squareOp v⟫_ℝ := by
  have h1 := norm_sq_h1BoxSpace_eq (u + v)
  rw [norm_add_sq_real, norm_sq_h1BoxSpace_eq u, norm_sq_h1BoxSpace_eq v,
    H1BoxSpace.toH1_add, cylDt_add, cylGradX_add, squareOp_add,
    norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at h1
  linarith

private lemma norm_sq_h1BoxSpace_sub_init (u v : H1BoxSpace Omega T) :
    ‖u.toH11InitZero - v.toH11InitZero‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
  have h1 : ‖u.toH11InitZero - v.toH11InitZero‖ ^ 2 =
      ‖cylDt (u.toH1 - v.toH1)‖ ^ 2 + ‖cylGradX (u.toH1 - v.toH1)‖ ^ 2 := by
    have h := norm_sq_h11InitZero_eq (u.toH11InitZero - v.toH11InitZero)
    rwa [H11InitZero.toH1_sub, H1BoxSpace.toH11InitZero_toH1,
      H1BoxSpace.toH11InitZero_toH1] at h
  have h2 : ‖u - v‖ ^ 2 =
      ‖cylDt (u.toH1 - v.toH1)‖ ^ 2 + ‖cylGradX (u.toH1 - v.toH1)‖ ^ 2 +
        ‖squareOp (u - v)‖ ^ 2 := by
    have h := norm_sq_h1BoxSpace_eq (u - v)
    rwa [H1BoxSpace.toH1_sub] at h
  rw [h1, h2]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma norm_sq_h1BoxSpace_sub_h1 (u v : H1BoxSpace Omega T) :
    ‖u.toH1 - v.toH1‖ ^ 2 ≤ (1 + T ^ 2 / 2) * ‖u - v‖ ^ 2 := by
  have h1 : ‖u.toH1 - v.toH1‖ ^ 2 =
      ‖cylVal (u.toH1 - v.toH1)‖ ^ 2 +
        ‖cylGradX (u.toH1 - v.toH1)‖ ^ 2 +
        ‖cylDt (u.toH1 - v.toH1)‖ ^ 2 :=
    norm_sq_h1Cylinder_eq _
  have h2 : ‖cylVal (u.toH1 - v.toH1)‖ ^ 2 ≤
      (T ^ 2 / 2) * ‖cylDt (u.toH1 - v.toH1)‖ ^ 2 := by
    have h :=
      norm_cylVal_sq_le_of_hasZeroInitTrace (u.toH11InitZero - v.toH11InitZero).hasZeroInitTrace
    rwa [H11InitZero.toH1_sub, H1BoxSpace.toH11InitZero_toH1,
      H1BoxSpace.toH11InitZero_toH1] at h
  have h3 : ‖u - v‖ ^ 2 =
      ‖cylDt (u.toH1 - v.toH1)‖ ^ 2 +
        ‖cylGradX (u.toH1 - v.toH1)‖ ^ 2 +
        ‖squareOp (u - v)‖ ^ 2 := by
    have h := norm_sq_h1BoxSpace_eq (u - v)
    rwa [H1BoxSpace.toH1_sub] at h
  rw [h1, h3]
  have hpos_terms : 0 ≤ (T ^ 2 / 2) * ‖cylGradX (u.toH1 - v.toH1)‖ ^ 2 +
      (T ^ 2 / 2) * ‖squareOp (u - v)‖ ^ 2 + ‖squareOp (u - v)‖ ^ 2 := by positivity
  nlinarith

private lemma orthogonal_finset_sum_init_norm_sq
    (h : ℕ → H1Cylinder Omega T)
    (horth : ∀ {j k : ℕ}, j ≠ k →
      ⟪cylDt (h j), cylDt (h k)⟫_ℝ + ⟪cylGradX (h j), cylGradX (h k)⟫_ℝ = 0)
    (M : ℕ) :
    ‖cylDt (∑ k ∈ Finset.range M, h k)‖ ^ 2 + ‖cylGradX (∑ k ∈ Finset.range M, h k)‖ ^ 2 =
      ∑ k ∈ Finset.range M, (‖cylDt (h k)‖ ^ 2 + ‖cylGradX (h k)‖ ^ 2) := by
  have horth_sum : ∀ {N k : ℕ}, N ≤ k →
      ⟪cylDt (∑ j ∈ Finset.range N, h j), cylDt (h k)⟫_ℝ +
        ⟪cylGradX (∑ j ∈ Finset.range N, h j), cylGradX (h k)⟫_ℝ = 0 := by
    intro N k hNk
    induction N with
    | zero =>
      simp only [Finset.sum_range_zero, cylDt_zero, cylGradX_zero, inner_zero_left, add_zero]
    | succ m ihm =>
      rw [Finset.sum_range_succ, cylDt_add, cylGradX_add, inner_add_left, inner_add_left]
      have hm_lt : m < k := Nat.lt_of_succ_le hNk
      have ihm' := ihm (Nat.le_of_lt hm_lt)
      have hm_orth := horth hm_lt.ne
      linarith
  have hstep : ∀ S b : H1Cylinder Omega T,
      ⟪cylDt S, cylDt b⟫_ℝ + ⟪cylGradX S, cylGradX b⟫_ℝ = 0 →
      ‖cylDt (S + b)‖ ^ 2 + ‖cylGradX (S + b)‖ ^ 2 =
        (‖cylDt S‖ ^ 2 + ‖cylGradX S‖ ^ 2) + (‖cylDt b‖ ^ 2 + ‖cylGradX b‖ ^ 2) := by
    intro S b hsb
    rw [cylDt_add, cylGradX_add, norm_add_sq_real (cylDt S), norm_add_sq_real (cylGradX S)]
    linarith
  induction M with
  | zero =>
    simp only [Finset.sum_range_zero, cylDt_zero, cylGradX_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (hstep (∑ k ∈ Finset.range M, h k) (h M) (horth_sum (N := M) (k := M) le_rfl)).trans
      (by rw [ih])

private lemma spectralBoxApprox_tendsto_and_properties [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) (f : L2Cylinder Omega T) :
    ∃ u : H1BoxSpace Omega T,
      Tendsto (spectralBoxApprox hOmega_bdd hOmega_ne hT f) atTop (nhds u) ∧
      squareOp u = f ∧
      IsWaveH1Solution f u.toH11InitZero ∧
      ‖u.toH11InitZero‖ ≤ (1 / Real.sqrt 2) * T * ‖f‖ := by
  let basis := selectedDirichletBasis hOmega_bdd hOmega_ne
  let kappa := selectedDirichletKappa hOmega_bdd hOmega_ne
  let u_eig := selectedDirichletEigFn hOmega_bdd hOmega_ne
  obtain ⟨hkappa_pos, _, hu_val, hu_eig⟩ := selectedDirichlet_spec hOmega_bdd hOmega_ne
  let u_mode : ℕ → H1BoxSpace Omega T := fun k ↦
    modalBoxElem hT f (u_eig k) (basis k) (kappa k) (hkappa_pos k) (hu_val k) (hu_eig k)
  let c_sq : ℕ → ℝ := fun k ↦ ∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2
  obtain ⟨hsumm, hparseval⟩ := summable_and_norm_sq_cyl_eq_tsum_cylTimeCoeff_sq basis f
  have horth_init : ∀ {j k : ℕ}, j ≠ k →
      ⟪cylDt (u_mode j).toH1, cylDt (u_mode k).toH1⟫_ℝ +
        ⟪cylGradX (u_mode j).toH1, cylGradX (u_mode k).toH1⟫_ℝ = 0 := by
    intro j k hjk
    dsimp only [u_mode]
    rw [modalBoxElem_toH1_def, modalBoxElem_toH1_def]
    have hjk0 : (if j = k then (1 : ℝ) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hjk
    rw [inner_cylDt_ofSpatialTemporal, inner_cylGradX_ofSpatialTemporal,
      hu_eig j (u_eig k), dirichletL2Inner_of_eigenbasis hu_val j k, hjk0]
    ring
  have horth_box : ∀ {j k : ℕ}, j ≠ k → ⟪u_mode j, u_mode k⟫_ℝ = 0 := by
    intro j k hjk
    rw [inner_h1BoxSpace_eq]
    have hsq0 : ⟪squareOp (u_mode j), squareOp (u_mode k)⟫_ℝ = 0 := by
      dsimp only [u_mode]
      rw [squareOp_modalBoxElem, squareOp_modalBoxElem]
      exact inner_modalRhs_eq_zero_of_ne f basis hjk
    linarith [horth_init hjk]
  have hnorm_sum_ico : ∀ m n : ℕ, m ≤ n →
      ‖∑ k ∈ Finset.Ico m n, u_mode k‖ ^ 2 ≤ (T ^ 2 / 2 + 1) * ∑ k ∈ Finset.Ico m n, c_sq k := by
    intro m n _
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hdiag : ∑ j ∈ Finset.Ico m n, ∑ k ∈ Finset.Ico m n, ⟪u_mode j, u_mode k⟫_ℝ =
        ∑ j ∈ Finset.Ico m n, ‖u_mode j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_eq_single j]
      · exact real_inner_self_eq_norm_sq _
      · intro k _ hkj; exact horth_box hkj.symm
      · intro hj_not; exact (hj_not hj).elim
    simp_rw [inner_sum]
    rw [hdiag, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_sq_h1BoxSpace_eq]
    exact (norm_sq_modalBoxElem_le hT f basis kappa u_eig hkappa_pos hu_val hu_eig k).2
  let U_seq : ℕ → H1BoxSpace Omega T := spectralBoxApprox hOmega_bdd hOmega_ne hT f
  have hU_eq : ∀ M : ℕ, U_seq M = ∑ k ∈ Finset.range M, u_mode k := fun _ ↦ rfl
  have hcauchy : CauchySeq U_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let C : ℝ := T ^ 2 / 2 + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hsumm.hasSum.tendsto_sum_nat.cauchySeq
      (ε ^ 2 / C) (div_pos (sq_pos_of_pos hε) hC_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hbound : ∀ {a b : ℕ}, N ≤ a → a ≤ b → ‖U_seq b - U_seq a‖ < ε := by
      intro a b ha hab
      have hdiff_eq : U_seq b - U_seq a = ∑ k ∈ Finset.Ico a b, u_mode k := by
        rw [hU_eq, hU_eq, ← Finset.sum_range_add_sum_Ico _ hab, add_sub_cancel_left]
      have hsum_diff : (∑ k ∈ Finset.range b, c_sq k) - (∑ k ∈ Finset.range a, c_sq k) =
          ∑ k ∈ Finset.Ico a b, c_sq k := by
        rw [← Finset.sum_range_add_sum_Ico _ hab, add_sub_cancel_left]
      have hd_c := hN b (ha.trans hab) a ha
      rw [Real.dist_eq, hsum_diff,
        abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)] at hd_c
      have hsq : ‖U_seq b - U_seq a‖ ^ 2 < ε ^ 2 := by
        rw [hdiff_eq]
        calc ‖∑ k ∈ Finset.Ico a b, u_mode k‖ ^ 2
            ≤ C * ∑ k ∈ Finset.Ico a b, c_sq k := hnorm_sum_ico a b hab
          _ < C * (ε ^ 2 / C) := mul_lt_mul_of_pos_left hd_c hC_pos
          _ = ε ^ 2 := mul_div_cancel₀ _ hC_pos.ne'
      exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]; exact hbound hm hmn
    · exact hbound hn hnm
  obtain ⟨u, hu_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hsq_tend : Tendsto (fun M : ℕ ↦ squareOp (U_seq M)) atTop (nhds (squareOp u)) := by
    have hclm : ∀ v : H1BoxSpace Omega T, ‖squareOp v‖ ≤ ‖v‖ := fun v ↦ by
      have hsq : ‖squareOp v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [norm_sq_h1BoxSpace_eq]
        linarith [sq_nonneg ‖cylDt v.toH1‖, sq_nonneg ‖cylGradX v.toH1‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    rw [tendsto_iff_norm_sub_tendsto_zero] at hu_tend ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hu_tend
    rw [← squareOp_sub]
    exact hclm _
  have hsq_sum : ∀ M : ℕ, squareOp (U_seq M) = ∑ k ∈ Finset.range M, modalRhs f (basis k) := by
    intro M
    rw [hU_eq]
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, squareOp_add, ih]
      congr 1
      exact squareOp_modalBoxElem hT f (u_eig M) (basis M) (kappa M) (hkappa_pos M)
        (hu_val M) (hu_eig M)
  have hsq_u : squareOp u = f := by
    have h1 := tendsto_sum_modalRhs basis f
    simp_rw [← hsq_sum] at h1
    exact tendsto_nhds_unique hsq_tend h1
  have hinit_tend : Tendsto (fun M : ℕ ↦ (U_seq M).toH11InitZero) atTop (nhds u.toH11InitZero) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hu_tend ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hu_tend
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (norm_sq_h1BoxSpace_sub_init (U_seq M) u)
  have hsol : IsWaveH1Solution f u.toH11InitZero := by
    rw [isWaveH1Solution_iff]
    intro w
    have hlhs : Tendsto (fun M : ℕ ↦ aH1 (U_seq M).toH11InitZero w) atTop
        (nhds (aH1 u.toH11InitZero w)) := by
      simp_rw [← aH1Bilin_flip_apply _ w]
      exact ((aH1Bilin.flip w).continuous.tendsto u.toH11InitZero).comp hinit_tend
    have hrhs : Tendsto (fun M : ℕ ↦ ⟪squareOp (U_seq M), cylVal w.toH1⟫_ℝ) atTop
        (nhds ⟪f, cylVal w.toH1⟫_ℝ) := by
      rw [← hsq_u]
      exact (hsq_tend.inner (𝕜 := ℝ) tendsto_const_nhds)
    have heq_seq : (fun M : ℕ ↦ aH1 (U_seq M).toH11InitZero w) =
        fun M : ℕ ↦ ⟪squareOp (U_seq M), cylVal w.toH1⟫_ℝ := by
      ext M
      rw [hsq_sum M, sum_inner, hU_eq, h1BoxSpace_toH11InitZero_finset_sum_range,
        aH1_finset_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact aH1_modalBoxElem_eq hT f (u_eig k) (basis k) (kappa k) (hkappa_pos k)
        (hu_val k) (hu_eig k) w
    rw [heq_seq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hstab_M : ∀ M : ℕ, ‖(U_seq M).toH11InitZero‖ ^ 2 ≤ (T ^ 2 / 2) * ‖f‖ ^ 2 := by
    intro M
    have hnorm_U : ‖(U_seq M).toH11InitZero‖ ^ 2 =
        ∑ k ∈ Finset.range M,
          (‖cylDt (u_mode k).toH1‖ ^ 2 + ‖cylGradX (u_mode k).toH1‖ ^ 2) := by
      rw [norm_sq_h11InitZero_eq, H1BoxSpace.toH11InitZero_toH1, hU_eq,
        h1BoxSpace_toH1_finset_sum_range]
      exact orthogonal_finset_sum_init_norm_sq (fun k ↦ (u_mode k).toH1) horth_init M
    rw [hnorm_U]
    calc ∑ k ∈ Finset.range M, (‖cylDt (u_mode k).toH1‖ ^ 2 + ‖cylGradX (u_mode k).toH1‖ ^ 2)
        ≤ ∑ k ∈ Finset.range M, ((T ^ 2 / 2) * c_sq k) :=
          Finset.sum_le_sum fun k _ ↦
            (norm_sq_modalBoxElem_le hT f basis kappa u_eig hkappa_pos hu_val hu_eig k).1
      _ = (T ^ 2 / 2) * ∑ k ∈ Finset.range M, c_sq k := (Finset.mul_sum _ _ _).symm
      _ ≤ (T ^ 2 / 2) * ∑' k : ℕ, c_sq k :=
          mul_le_mul_of_nonneg_left
            (hsumm.sum_le_tsum (Finset.range M) fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (by positivity)
      _ = (T ^ 2 / 2) * ‖f‖ ^ 2 := by rw [← hparseval]
  have hstab_lim : ‖u.toH11InitZero‖ ^ 2 ≤ (T ^ 2 / 2) * ‖f‖ ^ 2 :=
    le_of_tendsto ((continuous_norm.pow 2).tendsto u.toH11InitZero |>.comp hinit_tend)
      (Eventually.of_forall hstab_M)
  have hstab : ‖u.toH11InitZero‖ ≤ (1 / Real.sqrt 2) * T * ‖f‖ := by
    have hT_nn : 0 ≤ T := hT.le
    have hrhs_nn : 0 ≤ (1 / Real.sqrt 2) * T * ‖f‖ := by positivity
    rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, mul_pow, mul_pow, one_div, inv_pow,
      Real.sq_sqrt (by norm_num)]
    linarith
  exact ⟨u, hu_tend, hsq_u, hsol, hstab⟩

/-- Existence of a spectral solution $u \in H^1_{0;0,}(Q;\square)$ with $\square u = f$,
`IsWaveH1Solution f u.toH11InitZero`, and the stability bound
$\|u\|_{H^{1,1}_{0;0,}(Q)} \le \frac{T}{\sqrt{2}} \|f\|_{L^2(Q)}$ (`zank:einf:VFH1`,
`zank:einf:stab`). -/
theorem exists_waveBox_solution_with_stability [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) (f : L2Cylinder Omega T) :
    ∃ u : H1BoxSpace Omega T,
      squareOp u = f ∧
      IsWaveH1Solution f u.toH11InitZero ∧
      ‖u.toH11InitZero‖ ≤ (1 / Real.sqrt 2) * T * ‖f‖ := by
  obtain ⟨u, _, hsq, hsol, hstab⟩ :=
    spectralBoxApprox_tendsto_and_properties hOmega_bdd hOmega_ne hT f
  exact ⟨u, hsq, hsol, hstab⟩

/-- **Unique solvability of the standard $H^1(Q)$ variational formulation (`zank:einf:VFH1`, lines
64–68).** For every source term $f \in L^2(Q)$, there exists a unique $u \in H^{1,1}_{0;0,}(Q)$
such that $a_{H^1}(u, w) = \langle f, w \rangle_{L^2(Q)}$ for all $w \in H^{1,1}_{0;,0}(Q)$. -/
theorem existsUnique_isWaveH1Solution [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) (f : L2Cylinder Omega T) :
    ∃! u : H11InitZero Omega T, IsWaveH1Solution f u := by
  obtain ⟨u_box, _, hsol, _⟩ :=
    exists_waveBox_solution_with_stability hOmega_bdd hOmega_ne hT f
  refine ⟨u_box.toH11InitZero, hsol, fun v hv ↦ ?_⟩
  have hdiff0 : IsWaveH1Solution 0 (v - u_box.toH11InitZero) := by
    dsimp only at hv
    rw [isWaveH1Solution_iff] at hv hsol ⊢
    intro w
    rw [aH1_def, H11InitZero.toH1_sub, cylDt_sub, cylGradX_sub, inner_sub_left, inner_sub_left,
      inner_zero_left]
    have h1 := hv w
    have h2 := hsol w
    rw [aH1_def] at h1 h2
    linarith
  have hvel0 := hasZeroInitVelocity_of_isWaveH1Solution hT hdiff0
  have heq0 := eq_zero_of_hasZeroLateralTrace_hasZeroInitTrace_hasZeroInitVelocity_zero
    (v - u_box.toH11InitZero).hasZeroLateralTrace
    (v - u_box.toH11InitZero).hasZeroInitTrace hvel0
  exact sub_eq_zero.1 (H11InitZero.ext_toH1 (heq0.trans h11InitZero_toH1_zero.symm))

/-- **Stability estimate for the standard $H^1(Q)$ variational formulation (`zank:einf:stab`,
line 70).** Every solution $u \in H^{1,1}_{0;0,}(Q)$ of `zank:einf:VFH1` with source term
$f \in L^2(Q)$ satisfies $\|u\|_{H^{1,1}_{0;0,}(Q)} \le \frac{1}{\sqrt{2}} T \|f\|_{L^2(Q)}$. -/
theorem isWaveH1Solution_stability [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) {f : L2Cylinder Omega T} {u : H11InitZero Omega T}
    (hu : IsWaveH1Solution f u) :
    ‖u‖ ≤ (1 / Real.sqrt 2) * T * ‖f‖ := by
  obtain ⟨u_box, _, hsol, hstab⟩ :=
    exists_waveBox_solution_with_stability hOmega_bdd hOmega_ne hT f
  have huniq := (existsUnique_isWaveH1Solution hOmega_bdd hOmega_ne hT f).unique hu hsol
  rwa [huniq]

/-- **Regularity into $H^1_{0;0,}(Q;\square)$ (`zank.tex`, lines 128–130).** Every solution
$u \in H^{1,1}_{0;0,}(Q)$ of `zank:einf:VFH1` with source term $f \in L^2(Q)$ lies in
$H^1_{0;0,}(Q;\square)$ with $\square u = f$. -/
theorem mem_h1BoxSubmodule_of_isWaveH1Solution [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) {f : L2Cylinder Omega T} {u : H11InitZero Omega T}
    (hu : IsWaveH1Solution f u) :
    ∃ hmem : u.toH1 ∈ h1BoxSubmodule Omega T,
      squareOp (⟨u.toH1, hmem⟩ : H1BoxSpace Omega T) = f := by
  obtain ⟨u_box, hsq, hsol, _⟩ :=
    exists_waveBox_solution_with_stability hOmega_bdd hOmega_ne hT f
  have huniq := (existsUnique_isWaveH1Solution hOmega_bdd hOmega_ne hT f).unique hu hsol
  have hu_eq : u.toH1 = u_box.toH1 :=
    (congrArg H11InitZero.toH1 huniq).trans u_box.toH11InitZero_toH1
  have hmem : u.toH1 ∈ h1BoxSubmodule Omega T := by
    rw [hu_eq]
    exact u_box.mem_box
  exact ⟨hmem, (congrArg squareOp (H1BoxSpace.ext_toH1 hu_eq)).trans hsq⟩

/-- Every element $v \in H^1_{0;0,}(Q;\square)$ solves the standard $H^1(Q)$ variational
formulation `zank:einf:VFH1` with source term $f = \square v \in L^2(Q)$ (`zank.tex`, lines
149–150). -/
theorem isWaveH1Solution_of_h1BoxSpace [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) (v : H1BoxSpace Omega T) :
    IsWaveH1Solution (squareOp v) v.toH11InitZero := by
  obtain ⟨u_box, hsq_u, hsol_u, _⟩ :=
    exists_waveBox_solution_with_stability hOmega_bdd hOmega_ne hT (squareOp v)
  have hsub_toH1 : (v.toH11InitZero - u_box.toH11InitZero).toH1 = v.toH1 - u_box.toH1 := by
    rw [H11InitZero.toH1_sub, H1BoxSpace.toH11InitZero_toH1, H1BoxSpace.toH11InitZero_toH1]
  have hvel0 : HasZeroInitVelocity (v.toH11InitZero - u_box.toH11InitZero).toH1 0 := by
    rw [hasZeroInitVelocity_iff]
    intro ψ η hη hηT
    have hv := (hasZeroInitVelocity_iff _ _).1 (hasZeroInitVelocity_squareOp v) ψ η hη hηT
    have hu := (hasZeroInitVelocity_iff _ _).1 (hasZeroInitVelocity_squareOp u_box) ψ η hη hηT
    rw [hsub_toH1, cylDt_sub, cylGradX_sub, inner_sub_left, inner_sub_left, inner_zero_left]
    rw [hsq_u] at hu
    linarith
  have heq0 := eq_zero_of_hasZeroLateralTrace_hasZeroInitTrace_hasZeroInitVelocity_zero
    (v.toH11InitZero - u_box.toH11InitZero).hasZeroLateralTrace
    (v.toH11InitZero - u_box.toH11InitZero).hasZeroInitTrace hvel0
  have heq_init : v.toH11InitZero = u_box.toH11InitZero :=
    sub_eq_zero.1 (H11InitZero.ext_toH1 (heq0.trans h11InitZero_toH1_zero.symm))
  rwa [heq_init]

section W1p0Trajectories

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- Spectral solution trajectory $t \mapsto \sum_{k=0}^\infty z_k(t) \phi_k \in H^1_0(\Omega)$
(`zank.tex`, line 73). -/
def waveSpectralTrajectory [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (f : L2Cylinder Omega T) (t : ℝ) : H10Spatial Omega :=
  let basis := selectedDirichletBasis hOmega_bdd hOmega_ne
  let kappa := selectedDirichletKappa hOmega_bdd hOmega_ne
  let u_eig := selectedDirichletEigFn hOmega_bdd hOmega_ne
  ∑' k : ℕ, duhamelMode (Real.sqrt (kappa k)) (extTimeCoeff f (basis k)) t • u_eig k

/-- Spectral velocity trajectory $t \mapsto \sum_{k=0}^\infty \dot{z}_k(t) \phi_k \in L^2(\Omega)$
(`zank.tex`, line 73). -/
def waveSpectralVelocity [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (f : L2Cylinder Omega T) (t : ℝ) : L2Spatial Omega :=
  let basis := selectedDirichletBasis hOmega_bdd hOmega_ne
  let kappa := selectedDirichletKappa hOmega_bdd hOmega_ne
  ∑' k : ℕ, duhamelDeriv (Real.sqrt (kappa k)) (extTimeCoeff f (basis k)) t • basis k

@[simp]
theorem waveSpectralTrajectory_zero [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (f : L2Cylinder Omega T) :
    waveSpectralTrajectory hOmega_bdd hOmega_ne f 0 = 0 := by
  simp [waveSpectralTrajectory, duhamelMode_zero]

@[simp]
theorem waveSpectralVelocity_zero [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (f : L2Cylinder Omega T) :
    waveSpectralVelocity hOmega_bdd hOmega_ne f 0 = 0 := by
  simp [waveSpectralVelocity, duhamelDeriv_zero]

private lemma norm_sq_h10_eigFn [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (k : ℕ) :
    ‖selectedDirichletEigFn hOmega_bdd hOmega_ne k‖ ^ 2 =
      1 + selectedDirichletKappa hOmega_bdd hOmega_ne k := by
  obtain ⟨_, _, hu_val, hu_eig⟩ := selectedDirichlet_spec hOmega_bdd hOmega_ne
  rw [← Submodule.norm_coe, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← dirichletL2NormSq_def, ← dirichletEnergy_def,
    ← dirichletL2Inner_self, ← dirichletBilin_self,
    hu_eig k _, dirichletL2Inner_of_eigenbasis hu_val k k,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]

private lemma norm_sq_h10_eq (u : H10Spatial Omega) :
    ‖u‖ ^ 2 = dirichletL2NormSq u + dirichletEnergy u := by
  rw [← Submodule.norm_coe, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← dirichletL2NormSq_def, ← dirichletEnergy_def]

private lemma inner_h10_eigFn_eq_zero_of_ne [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {j k : ℕ} (hjk : j ≠ k) :
    ⟪selectedDirichletEigFn hOmega_bdd hOmega_ne j,
      selectedDirichletEigFn hOmega_bdd hOmega_ne k⟫_ℝ = 0 := by
  obtain ⟨_, _, hu_val, hu_eig⟩ := selectedDirichlet_spec hOmega_bdd hOmega_ne
  let ej := selectedDirichletEigFn hOmega_bdd hOmega_ne j
  let ek := selectedDirichletEigFn hOmega_bdd hOmega_ne k
  have h1 := norm_add_sq_real ej ek
  have hj2 : ‖ej‖ ^ 2 = 1 + selectedDirichletKappa hOmega_bdd hOmega_ne j :=
    norm_sq_h10_eigFn hOmega_bdd hOmega_ne j
  have hk2 : ‖ek‖ ^ 2 = 1 + selectedDirichletKappa hOmega_bdd hOmega_ne k :=
    norm_sq_h10_eigFn hOmega_bdd hOmega_ne k
  have hjk2 : ‖ej + ek‖ ^ 2 = dirichletL2NormSq (ej + ek) + dirichletEnergy (ej + ek) :=
    norm_sq_h10_eq (ej + ek)
  have hL2 : dirichletL2NormSq (ej + ek) =
      dirichletL2NormSq ej + 2 * dirichletL2Inner ej ek + dirichletL2NormSq ek := by
    rw [← dirichletL2Inner_self, dirichletL2Inner_add_left, dirichletL2Inner_add_right,
      dirichletL2Inner_add_right, dirichletL2Inner_comm ek ej, dirichletL2Inner_self,
      dirichletL2Inner_self]
    ring
  have hEn : dirichletEnergy (ej + ek) =
      dirichletEnergy ej + 2 * dirichletBilin ej ek + dirichletEnergy ek := by
    rw [← dirichletBilin_self, dirichletBilin_add_left, dirichletBilin_add_right,
      dirichletBilin_add_right, dirichletBilin_comm ek ej, dirichletBilin_self,
      dirichletBilin_self]
    ring
  have hL2_0 : dirichletL2Inner ej ek = 0 := by
    rw [dirichletL2Inner_of_eigenbasis hu_val j k, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
  have hB_0 : dirichletBilin ej ek = 0 := by
    rw [hu_eig j ek, hL2_0, mul_zero]
  have hL2j : dirichletL2NormSq ej = 1 := dirichletL2NormSq_of_eigenbasis hu_val j
  have hL2k : dirichletL2NormSq ek = 1 := dirichletL2NormSq_of_eigenbasis hu_val k
  have hEnj : dirichletEnergy ej = selectedDirichletKappa hOmega_bdd hOmega_ne j := by
    rw [← dirichletBilin_self, hu_eig j ej, dirichletL2Inner_self, hL2j, mul_one]
  have hEnk : dirichletEnergy ek = selectedDirichletKappa hOmega_bdd hOmega_ne k := by
    rw [← dirichletBilin_self, hu_eig k ek, dirichletL2Inner_self, hL2k, mul_one]
  linarith

private lemma summable_and_continuousOn_tsum_of_orthogonal_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (term : ℕ → ℝ → E) (hcont : ∀ k : ℕ, ContinuousOn (term k) (Icc 0 T))
    (horth : ∀ {j k : ℕ} {t : ℝ}, t ∈ Icc 0 T → j ≠ k → ⟪term j t, term k t⟫_ℝ = 0)
    (c_sq : ℕ → ℝ) (hc_nn : ∀ k : ℕ, 0 ≤ c_sq k) (hsumm : Summable c_sq)
    {C : ℝ} (hC_pos : 0 < C)
    (hbound : ∀ (k : ℕ) {t : ℝ}, t ∈ Icc 0 T → ‖term k t‖ ^ 2 ≤ C * c_sq k) :
    (∀ {t : ℝ}, t ∈ Icc 0 T → Summable (fun k : ℕ ↦ term k t)) ∧
      ContinuousOn (fun t ↦ ∑' k : ℕ, term k t) (Icc 0 T) := by
  have hsum_ico : ∀ (m n : ℕ) {t : ℝ}, t ∈ Icc 0 T →
      ‖∑ k ∈ Finset.Ico m n, term k t‖ ^ 2 ≤ C * ∑ k ∈ Finset.Ico m n, c_sq k := by
    intro m n t ht
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hdiag : ∑ j ∈ Finset.Ico m n, ∑ k ∈ Finset.Ico m n, ⟪term j t, term k t⟫_ℝ =
        ∑ j ∈ Finset.Ico m n, ‖term j t‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_eq_single j]
      · exact real_inner_self_eq_norm_sq _
      · intro k _ hkj; exact horth ht hkj.symm
      · intro hj_not; exact (hj_not hj).elim
    simp_rw [inner_sum]
    rw [hdiag, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hbound k ht
  let S_seq : ℕ → ℝ → E := fun M t ↦ ∑ k ∈ Finset.range M, term k t
  have hS_cont : ∀ M : ℕ, ContinuousOn (S_seq M) (Icc 0 T) := fun M ↦ by
    dsimp only [S_seq]
    induction M with
    | zero => simp only [Finset.sum_range_zero]; exact continuousOn_const
    | succ M ih => simp only [Finset.sum_range_succ]; exact ih.add (hcont M)
  have hS_cauchy_unif : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      ‖S_seq m t - S_seq n t‖ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hsumm.hasSum.tendsto_sum_nat.cauchySeq
      (ε ^ 2 / C) (div_pos (sq_pos_of_pos hε) hC_pos)
    refine ⟨N, fun m hm n hn t ht ↦ ?_⟩
    have hbound_ab : ∀ {a b : ℕ}, N ≤ a → a ≤ b → ‖S_seq b t - S_seq a t‖ < ε := by
      intro a b ha hab
      have hdiff : S_seq b t - S_seq a t = ∑ k ∈ Finset.Ico a b, term k t := by
        dsimp only [S_seq]
        rw [← Finset.sum_range_add_sum_Ico _ hab, add_sub_cancel_left]
      have hd_c := hN b (ha.trans hab) a ha
      have hsum_diff : (∑ k ∈ Finset.range b, c_sq k) - (∑ k ∈ Finset.range a, c_sq k) =
          ∑ k ∈ Finset.Ico a b, c_sq k := by
        rw [← Finset.sum_range_add_sum_Ico _ hab, add_sub_cancel_left]
      rw [Real.dist_eq, hsum_diff, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hc_nn k)] at hd_c
      have hsq : ‖S_seq b t - S_seq a t‖ ^ 2 < ε ^ 2 := by
        rw [hdiff]
        calc ‖∑ k ∈ Finset.Ico a b, term k t‖ ^ 2
            ≤ C * ∑ k ∈ Finset.Ico a b, c_sq k := hsum_ico a b ht
          _ < C * (ε ^ 2 / C) := mul_lt_mul_of_pos_left hd_c hC_pos
          _ = ε ^ 2 := mul_div_cancel₀ _ hC_pos.ne'
      exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]; exact hbound_ab hm hmn
    · exact hbound_ab hn hnm
  have hsumm_pt : ∀ {t : ℝ}, t ∈ Icc 0 T → Summable (fun k : ℕ ↦ term k t) := by
    intro t ht
    rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_vanishing_norm]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hsumm.hasSum.tendsto_sum_nat.cauchySeq
      (ε ^ 2 / C) (div_pos (sq_pos_of_pos hε) hC_pos)
    refine ⟨Finset.range N, fun s hs ↦ ?_⟩
    let M : ℕ := max N (s.sup id + 1)
    have hNM : N ≤ M := le_max_left _ _
    have hs_sub : s ⊆ Finset.Ico N M := by
      intro k hk
      rw [Finset.mem_Ico]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        exact Finset.disjoint_left.1 hs hk (Finset.mem_range.2 (not_le.1 hlt))
      · exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) (le_max_right _ _)
    have horth_s : ‖∑ k ∈ s, term k t‖ ^ 2 = ∑ k ∈ s, ‖term k t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · exact real_inner_self_eq_norm_sq _
      · intro k _ hkj; exact horth ht hkj.symm
      · intro hj_not; exact (hj_not hj).elim
    have horth_ico : ‖∑ k ∈ Finset.Ico N M, term k t‖ ^ 2 =
        ∑ k ∈ Finset.Ico N M, ‖term k t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · exact real_inner_self_eq_norm_sq _
      · intro k _ hkj; exact horth ht hkj.symm
      · intro hj_not; exact (hj_not hj).elim
    have hd_c := hN M hNM N le_rfl
    have hsum_diff : (∑ k ∈ Finset.range M, c_sq k) - (∑ k ∈ Finset.range N, c_sq k) =
        ∑ k ∈ Finset.Ico N M, c_sq k := by
      rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
    rw [Real.dist_eq, hsum_diff, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hc_nn k)] at hd_c
    have hsq : ‖∑ k ∈ s, term k t‖ ^ 2 < ε ^ 2 := by
      calc ‖∑ k ∈ s, term k t‖ ^ 2
          = ∑ k ∈ s, ‖term k t‖ ^ 2 := horth_s
        _ ≤ ∑ k ∈ Finset.Ico N M, ‖term k t‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun k _ _ ↦ sq_nonneg _
        _ = ‖∑ k ∈ Finset.Ico N M, term k t‖ ^ 2 := horth_ico.symm
        _ ≤ C * ∑ k ∈ Finset.Ico N M, c_sq k := hsum_ico N M ht
        _ < C * (ε ^ 2 / C) := mul_lt_mul_of_pos_left hd_c hC_pos
        _ = ε ^ 2 := mul_div_cancel₀ _ hC_pos.ne'
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  refine ⟨hsumm_pt, ?_⟩
  have hunif : TendstoUniformlyOn S_seq (fun t ↦ ∑' k : ℕ, term k t) atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hS_cauchy_unif (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with m hm t ht
    rw [dist_comm, dist_eq_norm]
    have hlim_norm : Tendsto (fun n : ℕ ↦ ‖S_seq m t - S_seq n t‖) atTop
        (nhds ‖S_seq m t - ∑' k : ℕ, term k t‖) :=
      (tendsto_const_nhds.sub (hsumm_pt ht).hasSum.tendsto_sum_nat).norm
    have hle : ‖S_seq m t - ∑' k : ℕ, term k t‖ ≤ ε / 2 :=
      le_of_tendsto hlim_norm
        (eventually_atTop.2 ⟨N, fun n hn ↦ (hN m hm n hn t ht).le⟩)
    exact hle.trans_lt (half_lt_self hε)
  exact hunif.continuousOn (Eventually.of_forall hS_cont).frequently

private lemma spectralTrajectory_data [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) (f : L2Cylinder Omega T) :
    (∀ {t : ℝ}, t ∈ Icc 0 T →
      Summable (fun k : ℕ ↦
        duhamelMode (Real.sqrt (selectedDirichletKappa hOmega_bdd hOmega_ne k))
          (extTimeCoeff f (selectedDirichletBasis hOmega_bdd hOmega_ne k)) t •
          selectedDirichletEigFn hOmega_bdd hOmega_ne k)) ∧
    ContinuousOn (waveSpectralTrajectory hOmega_bdd hOmega_ne f) (Icc 0 T) := by
  let basis := selectedDirichletBasis hOmega_bdd hOmega_ne
  let kappa := selectedDirichletKappa hOmega_bdd hOmega_ne
  let u_eig := selectedDirichletEigFn hOmega_bdd hOmega_ne
  obtain ⟨hkappa_pos, hkappa_mono, _, _⟩ := selectedDirichlet_spec hOmega_bdd hOmega_ne
  let term : ℕ → ℝ → H10Spatial Omega := fun k t ↦
    duhamelMode (Real.sqrt (kappa k)) (extTimeCoeff f (basis k)) t • u_eig k
  let c_sq : ℕ → ℝ := fun k ↦ ∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2
  obtain ⟨hsumm, _⟩ := summable_and_norm_sq_cyl_eq_tsum_cylTimeCoeff_sq basis f
  let C : ℝ := ((1 / kappa 0) + 1) * T
  have hC_pos : 0 < C := by
    have hk0 : 0 < kappa 0 := hkappa_pos 0
    positivity
  refine summable_and_continuousOn_tsum_of_orthogonal_bound term
    (fun k ↦ (continuous_duhamelMode_ext (Real.sqrt (kappa k)) f (basis k)).continuousOn.smul
      continuousOn_const)
    (fun {j k _} _ hjk ↦ by
      dsimp only [term]
      rw [real_inner_smul_left, real_inner_smul_right,
        inner_h10_eigFn_eq_zero_of_ne hOmega_bdd hOmega_ne hjk, mul_zero, mul_zero])
    c_sq (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsumm hC_pos ?_
  intro k t ht
  let ω_k := Real.sqrt (kappa k)
  have hω_pos : 0 < ω_k := Real.sqrt_pos.2 (hkappa_pos k)
  have hω_sq : ω_k ^ 2 = kappa k := Real.sq_sqrt (hkappa_pos k).le
  let gLp := (memLp_cylTimeCoeff_and_sq_le f (basis k)).1.toLp (cylTimeCoeff f (basis k))
  have hgLp_norm : ‖gLp‖ ^ 2 = c_sq k := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_cylTimeCoeff_and_sq_le f (basis k)).1.coeFn_toLp] with s hs
    rw [hs, Real.norm_eq_abs, sq_abs]
  have hpt := duhamelDeriv_sq_add_mul_duhamelMode_sq_le hω_pos gLp ht
  rw [hgLp_norm, hω_sq, ← duhamelMode_ext_eq_lp f (basis k) ht] at hpt
  have hc_nn : 0 ≤ c_sq k := integral_nonneg fun (s : ℝ) ↦ sq_nonneg (cylTimeCoeff f (basis k) s)
  have hkm : kappa k * (duhamelMode ω_k (extTimeCoeff f (basis k)) t) ^ 2 ≤ T * c_sq k := by
    nlinarith [sq_nonneg (duhamelDeriv ω_k gLp t), mul_le_mul_of_nonneg_right ht.2 hc_nn]
  have hmode_sq : (duhamelMode ω_k (extTimeCoeff f (basis k)) t) ^ 2 ≤
      (1 / kappa 0) * (T * c_sq k) := by
    have hk0_le : kappa 0 ≤ kappa k := hkappa_mono (Nat.zero_le k)
    have h2 : kappa 0 * (duhamelMode ω_k (extTimeCoeff f (basis k)) t) ^ 2 ≤ T * c_sq k :=
      (mul_le_mul_of_nonneg_right hk0_le (sq_nonneg _)).trans hkm
    rw [one_div, inv_mul_eq_div, le_div_iff₀' (hkappa_pos 0)]
    exact h2
  dsimp only [term]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_h10_eigFn hOmega_bdd hOmega_ne k]
  calc (duhamelMode ω_k (extTimeCoeff f (basis k)) t) ^ 2 * (1 + kappa k)
      = (duhamelMode ω_k (extTimeCoeff f (basis k)) t) ^ 2 +
          kappa k * (duhamelMode ω_k (extTimeCoeff f (basis k)) t) ^ 2 := by ring
    _ ≤ (1 / kappa 0) * (T * c_sq k) + T * c_sq k := add_le_add hmode_sq hkm
    _ = C * c_sq k := by dsimp only [C]; ring

private lemma spectralVelocity_data [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) (f : L2Cylinder Omega T) :
    (∀ {t : ℝ}, t ∈ Icc 0 T →
      Summable (fun k : ℕ ↦
        duhamelDeriv (Real.sqrt (selectedDirichletKappa hOmega_bdd hOmega_ne k))
          (extTimeCoeff f (selectedDirichletBasis hOmega_bdd hOmega_ne k)) t •
          selectedDirichletBasis hOmega_bdd hOmega_ne k)) ∧
    ContinuousOn (waveSpectralVelocity hOmega_bdd hOmega_ne f) (Icc 0 T) := by
  let basis := selectedDirichletBasis hOmega_bdd hOmega_ne
  let kappa := selectedDirichletKappa hOmega_bdd hOmega_ne
  obtain ⟨hkappa_pos, _, _, _⟩ := selectedDirichlet_spec hOmega_bdd hOmega_ne
  let term : ℕ → ℝ → L2Spatial Omega := fun k t ↦
    duhamelDeriv (Real.sqrt (kappa k)) (extTimeCoeff f (basis k)) t • basis k
  let c_sq : ℕ → ℝ := fun k ↦ ∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2
  obtain ⟨hsumm, _⟩ := summable_and_norm_sq_cyl_eq_tsum_cylTimeCoeff_sq basis f
  refine summable_and_continuousOn_tsum_of_orthogonal_bound term
    (fun k ↦ (continuous_duhamelDeriv_ext (Real.sqrt (kappa k)) f (basis k)).continuousOn.smul
      continuousOn_const)
    (fun {j k _} _ hjk ↦ by
      dsimp only [term]
      rw [real_inner_smul_left, real_inner_smul_right,
        basis.orthonormal.inner_eq_zero hjk, mul_zero, mul_zero])
    c_sq (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsumm hT ?_
  intro k t ht
  let ω_k := Real.sqrt (kappa k)
  have hω_pos : 0 < ω_k := Real.sqrt_pos.2 (hkappa_pos k)
  let gLp := (memLp_cylTimeCoeff_and_sq_le f (basis k)).1.toLp (cylTimeCoeff f (basis k))
  have hgLp_norm : ‖gLp‖ ^ 2 = c_sq k := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_cylTimeCoeff_and_sq_le f (basis k)).1.coeFn_toLp] with s hs
    rw [hs, Real.norm_eq_abs, sq_abs]
  have hpt := duhamelDeriv_sq_add_mul_duhamelMode_sq_le hω_pos gLp ht
  rw [hgLp_norm, ← duhamelDeriv_ext_eq_lp f (basis k) ht] at hpt
  dsimp only [term]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, basis.orthonormal.1 k, one_pow, mul_one]
  have hc_nn : 0 ≤ c_sq k := integral_nonneg fun (s : ℝ) ↦ sq_nonneg (cylTimeCoeff f (basis k) s)
  have h1 : (duhamelDeriv ω_k (extTimeCoeff f (basis k)) t) ^ 2 ≤ t * c_sq k := by
    linarith [mul_nonneg (sq_nonneg ω_k) (sq_nonneg (duhamelMode ω_k gLp t))]
  exact h1.trans (mul_le_mul_of_nonneg_right ht.2 hc_nn)

/-- **Temporal regularity $u \in C([0, T]; H^1_0(\Omega))$ (`zank.tex`, line 73).** -/
theorem continuousOn_waveSpectralTrajectory [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) (f : L2Cylinder Omega T) :
    ContinuousOn (waveSpectralTrajectory hOmega_bdd hOmega_ne f) (Icc 0 T) :=
  (spectralTrajectory_data hOmega_bdd hOmega_ne hT f).2

/-- **Temporal velocity regularity $\partial_t u \in C([0, T]; L^2(\Omega))$ (`zank.tex`, line
73).** -/
theorem continuousOn_waveSpectralVelocity [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) (f : L2Cylinder Omega T) :
    ContinuousOn (waveSpectralVelocity hOmega_bdd hOmega_ne f) (Icc 0 T) :=
  (spectralVelocity_data hOmega_bdd hOmega_ne hT f).2

private lemma memLp_cylCoord_of_L2Cylinder (f : L2Cylinder Omega T) :
    MemLp (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ f (cylCoord q.1 q.2)) 2
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T))) := by
  have hpre : (cylCoordMeasurableEquiv d) ⁻¹'
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T := by
    ext ⟨x, t⟩; simp [cylCoordMeasurableEquiv_apply]
  have hmp := (measurePreserving_cylCoordMeasurableEquiv d).restrict_preimage_emb
    (cylCoordMeasurableEquiv d).measurableEmbedding
    (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at hmp
  refine ((Lp.memLp f).comp_measurePreserving hmp).ae_eq (Eventually.of_forall fun q ↦ ?_)
  simp [Function.comp_apply, cylCoordMeasurableEquiv_apply]

private lemma cylTimeCoeff_zero_ae (b : L2Spatial Omega) :
    cylTimeCoeff (0 : L2Cylinder Omega T) b =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  filter_upwards [slice_ae_of_cyl_ae (Lp.coeFn_zero ℝ 2
    (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))))]
    with t ht
  rw [cylTimeCoeff_def, Pi.zero_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ht] with x hx
  rw [hx]; exact zero_mul (b x)

private lemma cylTimeCoeff_add_ae (g₁ g₂ : L2Cylinder Omega T) (b : L2Spatial Omega) :
    cylTimeCoeff (g₁ + g₂) b =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ cylTimeCoeff g₁ b t + cylTimeCoeff g₂ b t := by
  let μΩ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let μT := volume.restrict (Ioo 0 T)
  have hg₁_mem := memLp_cylCoord_of_L2Cylinder (T := T) g₁
  have hg₂_mem := memLp_cylCoord_of_L2Cylinder (T := T) g₂
  have hs₁ : ∀ᵐ t ∂μT, MemLp (fun x ↦ g₁ (cylCoord x t)) 2 μΩ := by
    filter_upwards [(MemLp.aestronglyMeasurable hg₁_mem).prodMk_right,
      hg₁_mem.norm.integrable_sq.prod_left_ae] with t hmt hit
    rwa [memLp_two_iff_integrable_sq_norm hmt]
  have hs₂ : ∀ᵐ t ∂μT, MemLp (fun x ↦ g₂ (cylCoord x t)) 2 μΩ := by
    filter_upwards [(MemLp.aestronglyMeasurable hg₂_mem).prodMk_right,
      hg₂_mem.norm.integrable_sq.prod_left_ae] with t hmt hit
    rwa [memLp_two_iff_integrable_sq_norm hmt]
  filter_upwards [hs₁, hs₂, slice_ae_of_cyl_ae (Lp.coeFn_add g₁ g₂)] with t ht₁ ht₂ hadd
  rw [cylTimeCoeff_def, cylTimeCoeff_def, cylTimeCoeff_def]
  have heq : (fun x ↦ (g₁ + g₂) (cylCoord x t) * b x) =ᵐ[μΩ]
      fun x ↦ g₁ (cylCoord x t) * b x + g₂ (cylCoord x t) * b x := by
    filter_upwards [hadd] with x hx
    rw [hx, Pi.add_apply]
    ring
  rw [integral_congr_ae heq,
    integral_add (f := fun x ↦ g₁ (cylCoord x t) * b x) (g := fun x ↦ g₂ (cylCoord x t) * b x)
      (ht₁.integrable_mul (Lp.memLp b)) (ht₂.integrable_mul (Lp.memLp b))]

private lemma cylTimeCoeff_sub_ae (g₁ g₂ : L2Cylinder Omega T) (b : L2Spatial Omega) :
    cylTimeCoeff (g₁ - g₂) b =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ cylTimeCoeff g₁ b t - cylTimeCoeff g₂ b t := by
  let μΩ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let μT := volume.restrict (Ioo 0 T)
  have hg₁_mem := memLp_cylCoord_of_L2Cylinder (T := T) g₁
  have hg₂_mem := memLp_cylCoord_of_L2Cylinder (T := T) g₂
  have hs₁ : ∀ᵐ t ∂μT, MemLp (fun x ↦ g₁ (cylCoord x t)) 2 μΩ := by
    filter_upwards [(MemLp.aestronglyMeasurable hg₁_mem).prodMk_right,
      hg₁_mem.norm.integrable_sq.prod_left_ae] with t hmt hit
    rwa [memLp_two_iff_integrable_sq_norm hmt]
  have hs₂ : ∀ᵐ t ∂μT, MemLp (fun x ↦ g₂ (cylCoord x t)) 2 μΩ := by
    filter_upwards [(MemLp.aestronglyMeasurable hg₂_mem).prodMk_right,
      hg₂_mem.norm.integrable_sq.prod_left_ae] with t hmt hit
    rwa [memLp_two_iff_integrable_sq_norm hmt]
  filter_upwards [hs₁, hs₂, slice_ae_of_cyl_ae (Lp.coeFn_sub g₁ g₂)] with t ht₁ ht₂ hsub
  rw [cylTimeCoeff_def, cylTimeCoeff_def, cylTimeCoeff_def]
  have heq : (fun x ↦ (g₁ - g₂) (cylCoord x t) * b x) =ᵐ[μΩ]
      fun x ↦ g₁ (cylCoord x t) * b x - g₂ (cylCoord x t) * b x := by
    filter_upwards [hsub] with x hx
    rw [hx, Pi.sub_apply]
    ring
  rw [integral_congr_ae heq,
    integral_sub (f := fun x ↦ g₁ (cylCoord x t) * b x) (g := fun x ↦ g₂ (cylCoord x t) * b x)
      (ht₁.integrable_mul (Lp.memLp b)) (ht₂.integrable_mul (Lp.memLp b))]

private lemma cylTimeCoeff_finset_sum_range_ae
    (g : ℕ → L2Cylinder Omega T) (b : L2Spatial Omega) (N : ℕ) :
    cylTimeCoeff (∑ j ∈ Finset.range N, g j) b =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ ∑ j ∈ Finset.range N, cylTimeCoeff (g j) b t := by
  induction N with
  | zero =>
    simp only [Finset.sum_range_zero]
    exact cylTimeCoeff_zero_ae b
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [cylTimeCoeff_add_ae (∑ j ∈ Finset.range N, g j) (g N) b, ih] with t ht1 ht2
    rw [ht1, ht2]

private lemma cylTimeCoeff_eq_of_tendsto_l2
    {g_seq : ℕ → L2Cylinder Omega T} {g : L2Cylinder Omega T}
    (hg_tend : Tendsto g_seq atTop (nhds g)) (b : L2Spatial Omega)
    {c_target : ℝ → ℝ} (hc_mem : MemLp c_target 2 (volume.restrict (Ioo 0 T)))
    (hconst : ∀ᶠ M in atTop, cylTimeCoeff (g_seq M) b =ᵐ[volume.restrict (Ioo 0 T)] c_target) :
    cylTimeCoeff g b =ᵐ[volume.restrict (Ioo 0 T)] c_target := by
  let μT := volume.restrict (Ioo 0 T)
  have hdiff_mem : MemLp (fun t ↦ c_target t - cylTimeCoeff g b t) 2 μT :=
    hc_mem.sub (memLp_cylTimeCoeff_and_sq_le g b).1
  have hdiff_sq_int : Integrable (fun t ↦ (c_target t - cylTimeCoeff g b t) ^ 2) μT := by
    simpa only [Real.norm_eq_abs, sq_abs] using hdiff_mem.norm.integrable_sq
  have hint_le : ∀ᶠ M in atTop,
      ∫ t in Ioo 0 T, (c_target t - cylTimeCoeff g b t) ^ 2 ≤ ‖b‖ ^ 2 * ‖g_seq M - g‖ ^ 2 := by
    refine hconst.mono fun M hM ↦ ?_
    have hae : (fun t ↦ (c_target t - cylTimeCoeff g b t) ^ 2) =ᵐ[μT]
        fun t ↦ (cylTimeCoeff (g_seq M - g) b t) ^ 2 := by
      filter_upwards [hM, cylTimeCoeff_sub_ae (g_seq M) g b] with t ht1 ht2
      rw [ht2, ht1]
    rw [integral_congr_ae hae]
    exact (memLp_cylTimeCoeff_and_sq_le (g_seq M - g) b).2
  have hlim0 : Tendsto (fun M : ℕ ↦ ‖b‖ ^ 2 * ‖g_seq M - g‖ ^ 2) atTop (nhds 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ ‖g_seq M - g‖) atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hg_tend
    simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
      tendsto_const_nhds.mul (h1.pow 2)
  have hint_nonpos : ∫ t in Ioo 0 T, (c_target t - cylTimeCoeff g b t) ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 hint_le
  have hint_zero : ∫ t in Ioo 0 T, (c_target t - cylTimeCoeff g b t) ^ 2 = 0 :=
    le_antisymm hint_nonpos (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hdiff_sq_int).1 hint_zero
  filter_upwards [hae_sq] with t ht
  exact (sub_eq_zero.1 (sq_eq_zero_iff.1 ht)).symm

private lemma cylVal_finset_sum_range (v : ℕ → H1Cylinder Omega T) (M : ℕ) :
    cylVal (∑ j ∈ Finset.range M, v j) = ∑ j ∈ Finset.range M, cylVal (v j) := by
  induction M with
  | zero => simp only [Finset.sum_range_zero, cylVal_zero]
  | succ M ih => simp only [Finset.sum_range_succ, cylVal_add, ih]

private lemma cylDt_finset_sum_range (v : ℕ → H1Cylinder Omega T) (M : ℕ) :
    cylDt (∑ j ∈ Finset.range M, v j) = ∑ j ∈ Finset.range M, cylDt (v j) := by
  induction M with
  | zero => simp only [Finset.sum_range_zero, cylDt_zero]
  | succ M ih => simp only [Finset.sum_range_succ, cylDt_add, ih]

private lemma cylTimeCoeff_spectral_ae [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) {f : L2Cylinder Omega T} {u : H11InitZero Omega T}
    (hu : IsWaveH1Solution f u) (k : ℕ) :
    let basis := selectedDirichletBasis hOmega_bdd hOmega_ne
    let kappa := selectedDirichletKappa hOmega_bdd hOmega_ne
    cylTimeCoeff (cylVal u.toH1) (basis k) =ᵐ[volume.restrict (Ioo 0 T)]
      duhamelMode (Real.sqrt (kappa k)) (extTimeCoeff f (basis k)) ∧
    cylTimeCoeff (cylDt u.toH1) (basis k) =ᵐ[volume.restrict (Ioo 0 T)]
      duhamelDeriv (Real.sqrt (kappa k)) (extTimeCoeff f (basis k)) := by
  let basis := selectedDirichletBasis hOmega_bdd hOmega_ne
  let kappa := selectedDirichletKappa hOmega_bdd hOmega_ne
  let u_eig := selectedDirichletEigFn hOmega_bdd hOmega_ne
  obtain ⟨hkappa_pos, _, hu_val, hu_eig⟩ := selectedDirichlet_spec hOmega_bdd hOmega_ne
  let U_seq := spectralBoxApprox hOmega_bdd hOmega_ne hT f
  obtain ⟨u_box, hU_tend, _, hsol_box, _⟩ :=
    spectralBoxApprox_tendsto_and_properties hOmega_bdd hOmega_ne hT f
  have huniq : u = u_box.toH11InitZero :=
    (existsUnique_isWaveH1Solution hOmega_bdd hOmega_ne hT f).unique hu hsol_box
  have hH1_tend : Tendsto (fun M : ℕ ↦ (U_seq M).toH1) atTop (nhds u.toH1) := by
    rw [huniq, H1BoxSpace.toH11InitZero_toH1, Metric.tendsto_atTop]
    rw [Metric.tendsto_atTop] at hU_tend
    intro ε hε
    let C : ℝ := Real.sqrt (1 + T ^ 2 / 2)
    have hC_pos : 0 < C := Real.sqrt_pos.2 (by positivity)
    obtain ⟨N, hN⟩ := hU_tend (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun M hM ↦ ?_⟩
    rw [dist_eq_norm]
    have hdiff := hN M hM
    rw [dist_eq_norm] at hdiff
    have hsq : ‖(U_seq M).toH1 - u_box.toH1‖ ^ 2 ≤ (C * ‖U_seq M - u_box‖) ^ 2 := by
      dsimp only [C]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact norm_sq_h1BoxSpace_sub_h1 (U_seq M) u_box
    calc ‖(U_seq M).toH1 - u_box.toH1‖
        ≤ C * ‖U_seq M - u_box‖ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdiff hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have hval_tend : Tendsto (fun M : ℕ ↦ cylVal (U_seq M).toH1) atTop (nhds (cylVal u.toH1)) := by
    have h0 := (W1p.valueL.continuous.tendsto u.toH1).comp hH1_tend
    simpa only [Function.comp_def, cylVal_def, W1p.valueL_apply] using h0
  have hdt_tend : Tendsto (fun M : ℕ ↦ cylDt (U_seq M).toH1) atTop (nhds (cylDt u.toH1)) := by
    have h1 : Tendsto (fun M : ℕ ↦ W1p.gradient (U_seq M).toH1) atTop
        (nhds (W1p.gradient u.toH1)) := by
      have h0 := (W1p.gradientL.continuous.tendsto u.toH1).comp hH1_tend
      simpa only [Function.comp_def, W1p.gradientL_apply] using h0
    have h2 :=
      (((temporalDerivProjCLM d).compLpL 2 _).continuous.tendsto (W1p.gradient u.toH1)).comp h1
    simpa only [Function.comp_def, cylDt_def] using h2
  let ζ : ℕ → ℝ → ℝ := fun j ↦ duhamelMode (Real.sqrt (kappa j)) (extTimeCoeff f (basis j))
  let η : ℕ → ℝ → ℝ := fun j ↦ duhamelDeriv (Real.sqrt (kappa j)) (extTimeCoeff f (basis j))
  let u_mode : ℕ → H1BoxSpace Omega T := fun j ↦
    modalBoxElem hT f (u_eig j) (basis j) (kappa j) (hkappa_pos j) (hu_val j) (hu_eig j)
  let modeVal : ℕ → L2Cylinder Omega T := fun j ↦ cylVal (u_mode j).toH1
  let modeDt : ℕ → L2Cylinder Omega T := fun j ↦ cylDt (u_mode j).toH1
  have hU_val_eq : ∀ M : ℕ, cylVal (U_seq M).toH1 = ∑ j ∈ Finset.range M, modeVal j := by
    intro M
    have hU : U_seq M = ∑ j ∈ Finset.range M, u_mode j := rfl
    rw [hU, h1BoxSpace_toH1_finset_sum_range, cylVal_finset_sum_range]
  have hU_dt_eq : ∀ M : ℕ, cylDt (U_seq M).toH1 = ∑ j ∈ Finset.range M, modeDt j := by
    intro M
    have hU : U_seq M = ∑ j ∈ Finset.range M, u_mode j := rfl
    rw [hU, h1BoxSpace_toH1_finset_sum_range, cylDt_finset_sum_range]
  have hmode_val : ∀ j : ℕ, cylTimeCoeff (modeVal j) (basis k) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ ζ j t * ⟪basis j, basis k⟫_ℝ := by
    intro j
    have hae := slice_ae_of_cyl_ae (cylVal_modalBoxElem_ae hT f (u_eig j) (basis j) (kappa j)
      (hkappa_pos j) (hu_val j) (hu_eig j))
    filter_upwards [hae] with t ht
    rw [cylTimeCoeff_def]
    have h1 :
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), modeVal j (cylCoord x t) * basis k x =
        ζ j t * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), basis j x * basis k x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ht] with x hx
      rw [hx, cylSpacePart_cylCoord, cylTimePart_cylCoord]
      dsimp only [ζ]
      ring
    rw [h1, L2.inner_def]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hmode_dt : ∀ j : ℕ, cylTimeCoeff (modeDt j) (basis k) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ η j t * ⟪basis j, basis k⟫_ℝ := by
    intro j
    have hae := slice_ae_of_cyl_ae (cylDt_modalBoxElem_ae hT f (u_eig j) (basis j) (kappa j)
      (hkappa_pos j) (hu_val j) (hu_eig j))
    filter_upwards [hae] with t ht
    rw [cylTimeCoeff_def]
    have h1 :
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), modeDt j (cylCoord x t) * basis k x =
        η j t * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), basis j x * basis k x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ht] with x hx
      rw [hx, cylSpacePart_cylCoord, cylTimePart_cylCoord]
      dsimp only [η]
      ring
    rw [h1, L2.inner_def]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hconst_val : ∀ᶠ M in atTop,
      cylTimeCoeff (cylVal (U_seq M).toH1) (basis k) =ᵐ[volume.restrict (Ioo 0 T)] ζ k := by
    refine eventually_atTop.2 ⟨k + 1, fun M hM ↦ ?_⟩
    rw [hU_val_eq M]
    have hall : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ j ∈ Finset.range M, cylTimeCoeff (modeVal j) (basis k) t = ζ j t * ⟪basis j, basis k⟫_ℝ :=
      ae_ball_iff (Finset.countable_toSet _) |>.2 fun j _ ↦ hmode_val j
    filter_upwards [cylTimeCoeff_finset_sum_range_ae modeVal (basis k) M, hall] with t ht1 ht2
    rw [ht1, Finset.sum_congr rfl fun j hj ↦ ht2 j hj, Finset.sum_eq_single k]
    · rw [real_inner_self_eq_norm_sq, basis.orthonormal.1 k, one_pow, mul_one]
    · intro j _ hjk
      rw [basis.orthonormal.inner_eq_zero hjk, mul_zero]
    · intro hk_not
      exact (hk_not (Finset.mem_range.2 (Nat.lt_of_succ_le hM))).elim
  have hconst_dt : ∀ᶠ M in atTop,
      cylTimeCoeff (cylDt (U_seq M).toH1) (basis k) =ᵐ[volume.restrict (Ioo 0 T)] η k := by
    refine eventually_atTop.2 ⟨k + 1, fun M hM ↦ ?_⟩
    rw [hU_dt_eq M]
    have hall : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ j ∈ Finset.range M, cylTimeCoeff (modeDt j) (basis k) t = η j t * ⟪basis j, basis k⟫_ℝ :=
      ae_ball_iff (Finset.countable_toSet _) |>.2 fun j _ ↦ hmode_dt j
    filter_upwards [cylTimeCoeff_finset_sum_range_ae modeDt (basis k) M, hall] with t ht1 ht2
    rw [ht1, Finset.sum_congr rfl fun j hj ↦ ht2 j hj, Finset.sum_eq_single k]
    · rw [real_inner_self_eq_norm_sq, basis.orthonormal.1 k, one_pow, mul_one]
    · intro j _ hjk
      rw [basis.orthonormal.inner_eq_zero hjk, mul_zero]
    · intro hk_not
      exact (hk_not (Finset.mem_range.2 (Nat.lt_of_succ_le hM))).elim
  have hζ_mem : MemLp (ζ k) 2 (volume.restrict (Ioo 0 T)) := by
    have hcont := continuous_duhamelMode_ext (Real.sqrt (kappa k)) f (basis k)
    rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
    exact (((hcont.norm.pow 2).continuousOn).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hη_mem : MemLp (η k) 2 (volume.restrict (Ioo 0 T)) := by
    have hcont := continuous_duhamelDeriv_ext (Real.sqrt (kappa k)) f (basis k)
    rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
    exact (((hcont.norm.pow 2).continuousOn).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  exact ⟨cylTimeCoeff_eq_of_tendsto_l2 hval_tend (basis k) hζ_mem hconst_val,
    cylTimeCoeff_eq_of_tendsto_l2 hdt_tend (basis k) hη_mem hconst_dt⟩

private lemma h10_value_clm_map_tsum {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {g : ℕ → H10Spatial Omega} (hg : Summable g) :
    W1p.value ((∑' k : ℕ, g k : H10Spatial Omega) : W1p volume Omega 2) =
      ∑' k : ℕ, W1p.value (g k : W1p volume Omega 2) := by
  let valCLM : H10Spatial Omega →L[ℝ] L2Spatial Omega :=
    W1p.valueL.comp (Submodule.subtypeL _)
  have hvalCLM_apply : ∀ ψ : H10Spatial Omega,
      valCLM ψ = W1p.value (ψ : W1p volume Omega 2) := fun ψ ↦ by
    dsimp only [valCLM]
    rw [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      W1p.valueL_apply]
  simpa only [hvalCLM_apply] using valCLM.map_tsum hg

private lemma h10_value_smul {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (ψ : H10Spatial Omega) :
    W1p.value ((c • ψ : H10Spatial Omega) : W1p volume Omega 2) =
      c • W1p.value (ψ : W1p volume Omega 2) := by
  rw [Submodule.coe_smul, ← W1p.valueL_apply, map_smul, W1p.valueL_apply]

private lemma h10_value_clm_summable {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {g : ℕ → H10Spatial Omega} (hg : Summable g) :
    Summable (fun k : ℕ ↦ W1p.value (g k : W1p volume Omega 2)) := by
  let valCLM : H10Spatial Omega →L[ℝ] L2Spatial Omega :=
    W1p.valueL.comp (Submodule.subtypeL _)
  have hvalCLM_apply : ∀ ψ : H10Spatial Omega,
      valCLM ψ = W1p.value (ψ : W1p volume Omega 2) := fun ψ ↦ by
    dsimp only [valCLM]
    rw [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      W1p.valueL_apply]
  exact (hg.map valCLM valCLM.continuous).congr fun k ↦ hvalCLM_apply (g k)

private lemma inner_basis_w1p_value_eq_cylTimeCoeff
    {v : H1Cylinder Omega T} {t : ℝ} {ψ_t : H10Spatial Omega}
    (hψ_val : (fun x ↦ cylVal v (cylCoord x t))
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
      (W1p.value (ψ_t : W1p volume Omega 2)))
    (b : L2Spatial Omega) :
    ⟪b, W1p.value (ψ_t : W1p volume Omega 2)⟫_ℝ = cylTimeCoeff (cylVal v) b t := by
  rw [L2.inner_def, cylTimeCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ_val] with x hx
  rw [RCLike.inner_apply, conj_trivial, ← hx, mul_comm]

private lemma h10_value_tsum_inner_basis [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {t : ℝ} {f : L2Cylinder Omega T}
    (hsumm_t : Summable (fun k : ℕ ↦
      duhamelMode (Real.sqrt (selectedDirichletKappa hOmega_bdd hOmega_ne k))
        (extTimeCoeff f (selectedDirichletBasis hOmega_bdd hOmega_ne k)) t •
        selectedDirichletEigFn hOmega_bdd hOmega_ne k))
    (k : ℕ) :
    ⟪selectedDirichletBasis hOmega_bdd hOmega_ne k,
      W1p.value
        (waveSpectralTrajectory hOmega_bdd hOmega_ne f t : W1p volume Omega 2)⟫_ℝ =
      duhamelMode (Real.sqrt (selectedDirichletKappa hOmega_bdd hOmega_ne k))
        (extTimeCoeff f (selectedDirichletBasis hOmega_bdd hOmega_ne k)) t := by
  let basis := selectedDirichletBasis hOmega_bdd hOmega_ne
  let kappa := selectedDirichletKappa hOmega_bdd hOmega_ne
  obtain ⟨_, _, hu_val, _⟩ := selectedDirichlet_spec hOmega_bdd hOmega_ne
  have hval_traj :
      W1p.value (waveSpectralTrajectory hOmega_bdd hOmega_ne f t : W1p volume Omega 2) =
      ∑' j : ℕ, duhamelMode (Real.sqrt (kappa j)) (extTimeCoeff f (basis j)) t • basis j := by
    rw [waveSpectralTrajectory, h10_value_clm_map_tsum hsumm_t]
    refine tsum_congr fun j ↦ ?_
    rw [h10_value_smul, hu_val j]
  have hsumm_l2 : Summable (fun j : ℕ ↦
      duhamelMode (Real.sqrt (kappa j)) (extTimeCoeff f (basis j)) t • basis j) := by
    refine (h10_value_clm_summable hsumm_t).congr fun j ↦ ?_
    rw [h10_value_smul, hu_val j]
  rw [hval_traj]
  have hlim :=
    (((continuous_const (y := basis k)).inner (𝕜 := ℝ) continuous_id).tendsto _).comp
      hsumm_l2.hasSum.tendsto_sum_nat
  have hpart : ∀ M : ℕ, k < M →
      ⟪basis k, ∑ j ∈ Finset.range M,
        duhamelMode (Real.sqrt (kappa j)) (extTimeCoeff f (basis j)) t • basis j⟫_ℝ =
      duhamelMode (Real.sqrt (kappa k)) (extTimeCoeff f (basis k)) t := by
    intro M hkM
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, basis.orthonormal.1 k, one_pow, mul_one]
    · intro j _ hjk
      rw [inner_smul_right, basis.orthonormal.inner_eq_zero hjk.symm, mul_zero]
    · intro hk_not
      exact (hk_not (Finset.mem_range.2 hkM)).elim
  exact tendsto_nhds_unique hlim
    (tendsto_atTop_of_eventually_const fun M hM ↦ hpart M (Nat.lt_of_succ_le hM))

/-- For any $f \in L^2(Q)$ and the unique solution $u \in H^{1,1}_{0;0,}(Q)$ of
`IsWaveH1Solution f u`, for almost every $t \in (0, T)$ the spatial slice $u(\cdot, t)$
agrees almost everywhere on $\Omega$ with `waveSpectralTrajectory hOmega_bdd hOmega_ne f t`. -/
theorem waveSpectralTrajectory_ae_eq_cylVal [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) {f : L2Cylinder Omega T} {u : H11InitZero Omega T}
    (hu : IsWaveH1Solution f u) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (fun x ↦ cylVal u.toH1 (cylCoord x t)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        (W1p.value (waveSpectralTrajectory hOmega_bdd hOmega_ne f t : W1p volume Omega 2)) := by
  let basis := selectedDirichletBasis hOmega_bdd hOmega_ne
  let kappa := selectedDirichletKappa hOmega_bdd hOmega_ne
  have hcoeff_all : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ k : ℕ, cylTimeCoeff (cylVal u.toH1) (basis k) t =
        duhamelMode (Real.sqrt (kappa k)) (extTimeCoeff f (basis k)) t :=
    ae_all_iff.2 fun k ↦ (cylTimeCoeff_spectral_ae hOmega_bdd hOmega_ne hT hu k).1
  filter_upwards [(hasZeroLateralTrace_iff u.toH1).1 u.hasZeroLateralTrace,
    hcoeff_all, (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ht)]
    with t ⟨ψ_t, hψ_val, _⟩ hcoeff htIoo
  have hsumm_t := (spectralTrajectory_data hOmega_bdd hOmega_ne hT f).1 (Ioo_subset_Icc_self htIoo)
  let trajVal : L2Spatial Omega :=
    W1p.value (waveSpectralTrajectory hOmega_bdd hOmega_ne f t : W1p volume Omega 2)
  have heq_l2 : W1p.value (ψ_t : W1p volume Omega 2) = trajVal := by
    apply basis.repr.injective
    ext k
    rw [basis.repr_apply_apply, basis.repr_apply_apply,
      inner_basis_w1p_value_eq_cylTimeCoeff hψ_val (basis k),
      h10_value_tsum_inner_basis hOmega_bdd hOmega_ne hsumm_t k, hcoeff k]
  change (fun x ↦ cylVal u.toH1 (cylCoord x t)) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] trajVal
  rw [← heq_l2]
  exact hψ_val

/-- For any $f \in L^2(Q)$ and the unique solution $u \in H^{1,1}_{0;0,}(Q)$ of
`IsWaveH1Solution f u`, for almost every $t \in (0, T)$ the spatial velocity slice
$\partial_t u(\cdot, t)$ agrees almost everywhere on $\Omega$ with
`waveSpectralVelocity hOmega_bdd hOmega_ne f t`. -/
theorem waveSpectralVelocity_ae_eq_cylDt [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) {f : L2Cylinder Omega T} {u : H11InitZero Omega T}
    (hu : IsWaveH1Solution f u) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (fun x ↦ cylDt u.toH1 (cylCoord x t)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        (waveSpectralVelocity hOmega_bdd hOmega_ne f t) := by
  let basis := selectedDirichletBasis hOmega_bdd hOmega_ne
  let kappa := selectedDirichletKappa hOmega_bdd hOmega_ne
  let μΩ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let μT := volume.restrict (Ioo 0 T)
  have hdt_mem := memLp_cylCoord_of_L2Cylinder (T := T) (cylDt u.toH1)
  have hslice_mem : ∀ᵐ t ∂μT, MemLp (fun x ↦ cylDt u.toH1 (cylCoord x t)) 2 μΩ := by
    filter_upwards [(MemLp.aestronglyMeasurable hdt_mem).prodMk_right,
      hdt_mem.norm.integrable_sq.prod_left_ae] with t hmt hit
    rwa [memLp_two_iff_integrable_sq_norm hmt]
  have hcoeff_all : ∀ᵐ t ∂μT,
      ∀ k : ℕ, cylTimeCoeff (cylDt u.toH1) (basis k) t =
        duhamelDeriv (Real.sqrt (kappa k)) (extTimeCoeff f (basis k)) t :=
    ae_all_iff.2 fun k ↦ (cylTimeCoeff_spectral_ae hOmega_bdd hOmega_ne hT hu k).2
  filter_upwards [hslice_mem, hcoeff_all,
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ht)]
    with t hdt_t hcoeff htIoo
  have hsumm_t := (spectralVelocity_data hOmega_bdd hOmega_ne hT f).1 (Ioo_subset_Icc_self htIoo)
  let dtLp : L2Spatial Omega := hdt_t.toLp (fun x ↦ cylDt u.toH1 (cylCoord x t))
  have heq_l2 : dtLp = waveSpectralVelocity hOmega_bdd hOmega_ne f t := by
    apply basis.repr.injective
    ext k
    rw [basis.repr_apply_apply, basis.repr_apply_apply]
    have h1 : ⟪basis k, dtLp⟫_ℝ = cylTimeCoeff (cylDt u.toH1) (basis k) t := by
      rw [L2.inner_def, cylTimeCoeff_def]
      refine integral_congr_ae ?_
      filter_upwards [hdt_t.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    have h2 : ⟪basis k, waveSpectralVelocity hOmega_bdd hOmega_ne f t⟫_ℝ =
        duhamelDeriv (Real.sqrt (kappa k)) (extTimeCoeff f (basis k)) t := by
      have hlim := (((continuous_const (y := basis k)).inner (𝕜 := ℝ) continuous_id).tendsto _).comp
        hsumm_t.hasSum.tendsto_sum_nat
      have hpart : ∀ M : ℕ, k < M →
          ⟪basis k, ∑ j ∈ Finset.range M,
            duhamelDeriv (Real.sqrt (kappa j)) (extTimeCoeff f (basis j)) t • basis j⟫_ℝ =
          duhamelDeriv (Real.sqrt (kappa k)) (extTimeCoeff f (basis k)) t := by
        intro M hkM
        rw [inner_sum, Finset.sum_eq_single k]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, basis.orthonormal.1 k,
            one_pow, mul_one]
        · intro j _ hjk
          rw [inner_smul_right, basis.orthonormal.inner_eq_zero hjk.symm, mul_zero]
        · intro hk_not
          exact (hk_not (Finset.mem_range.2 hkM)).elim
      exact tendsto_nhds_unique hlim
        (tendsto_atTop_of_eventually_const fun M hM ↦ hpart M (Nat.lt_of_succ_le hM))
    rw [h1, h2, hcoeff k]
  rw [← heq_l2]
  exact hdt_t.coeFn_toLp.symm

end W1p0Trajectories

end H1WellPosednessAndRegularity

end Papers.arxiv_2512_23807

end
