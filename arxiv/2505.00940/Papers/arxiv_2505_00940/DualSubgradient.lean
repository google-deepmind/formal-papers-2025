module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00940.FantopeTightness
public import Papers.arxiv_2505_00940.SimplexEntropy

import PaperLib.Analysis.Convex.BoundaryC1
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Regularity, Subgradients, and Dual Mirror Descent for $\phi(\omega)$

This module formalizes Appendix A.2 and Appendix C.1–C.2 of Wang, Liu, Lei, Bach, and Guo
(`arXiv:2505.00940v3`):

1. **Differentiability under an eigengap (Lemma 1) and subgradients (Lemma 2)**:
   `dualEigenSumGrad`, `hasFDerivAt_dualEigenSum_of_eigengap`,
   `differentiableAt_dualEigenSum_of_eigengap`, `differentiableAt_dualEigenSum_of_isSymm_eigengap`,
   and `dualEigenSum_subgrad_le`.
2. **Algorithm 2 and mirror-descent convergence rate**:
   `dualTopKProjector`, `dualSubgradVec`, `dualSubgradStep`, `dualSubgradSeq`, `dualSubgradAvg`,
   `abs_dualSubgradVec_le`, `dualEigenSum_dualSubgradAvg_sub_le`, and
   `dualEigenSum_dualSubgradAvg_opt_step_le`.

## Main declarations

- `Papers.arxiv_2505_00940.dualEigenSumGrad`,
  `Papers.arxiv_2505_00940.hasFDerivAt_dualEigenSum_of_eigengap`,
  `Papers.arxiv_2505_00940.differentiableAt_dualEigenSum_of_eigengap`,
  `Papers.arxiv_2505_00940.differentiableAt_dualEigenSum_of_isSymm_eigengap`: Fréchet
  differentiability of $\phi(\omega)$ at eigengap points via Compact Danskin and `BoundaryC1`.
- `Papers.arxiv_2505_00940.dualEigenSum_subgrad_le`: explicit subgradient inequality for
  $\phi(\omega)$ (Lemma 2).
- `Papers.arxiv_2505_00940.dualTopKProjector`, `Papers.arxiv_2505_00940.dualSubgradVec`,
  `Papers.arxiv_2505_00940.dualSubgradStep`, `Papers.arxiv_2505_00940.dualSubgradSeq`,
  `Papers.arxiv_2505_00940.dualSubgradAvg`,
  `Papers.arxiv_2505_00940.dualEigenSum_dualSubgradAvg_sub_le`,
  `Papers.arxiv_2505_00940.dualEigenSum_dualSubgradAvg_opt_step_le`: Algorithm 2
  and $\mathcal{O}(k \rho_{\max} \sqrt{\log L / T})$ convergence.

## Source correspondence

- `main.tex`:
  - Appendix A.2.1 (Lemma 1, Lemma 2), Appendix C.1–C.2 (proofs of Lemma 1 and Lemma 2):
    `dualEigenSumGrad`, `hasFDerivAt_dualEigenSum_of_eigengap`,
    `differentiableAt_dualEigenSum_of_eigengap`, `dualEigenSum_subgrad_le`.
  - Appendix A.2.2 (Algorithm 2): `dualTopKProjector`, `dualSubgradVec`, `dualSubgradStep`,
    `dualSubgradSeq`, `dualSubgradAvg`, `dualEigenSum_dualSubgradAvg_sub_le`,
    `dualEigenSum_dualSubgradAvg_opt_step_le`.

## Formalization notes

Only the stated forward claims of Lemma 1 (continuity, convexity, and differentiability under
$\lambda_k(\Sigma(\omega)) > \lambda_{k+1}(\Sigma(\omega))$) are formalized here (with continuity
and convexity in `FantopeTightness.lean`); the remark in the proof of Lemma 1 claiming
nondifferentiability at every eigenvalue collision $\lambda_k = \lambda_{k+1}$ is false (see
`WitnessesAndErrata.lean` and `README.md`).
-/

public section

namespace Papers.arxiv_2505_00940

open Finset Real Set
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Differentiability under Eigengap (`\label{lemma: eigenvalue function}`) and Subgradients
(`\label{lem: subgrad_phi}`) -/

section SubgradientsAndDifferentiability

/-- Continuous linear functional $h \mapsto \sum_{l=1}^L h_l \langle \Sigma^{(l)}, U_k U_k^\top
\rangle$ representing the gradient of `dualEigenSum Sigma k` at an eigengap point. -/
@[expose] noncomputable def dualEigenSumGrad {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (U : Matrix (Fin d) (Fin d) ℝ) : (Fin L → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ ∑ l : Fin L, h l * traceInner (Sigma l) (topKProjector k U)
      map_add' := fun h₁ h₂ ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c h ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }

/-- Definitional equation for `dualEigenSumGrad`. -/
theorem dualEigenSumGrad_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (U : Matrix (Fin d) (Fin d) ℝ) :
    ⇑(dualEigenSumGrad Sigma k U) =
      fun h ↦ ∑ l : Fin L, h l * traceInner (Sigma l) (topKProjector k U) :=
  rfl

@[simp, grind =]
theorem dualEigenSumGrad_apply {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (U : Matrix (Fin d) (Fin d) ℝ) (h : Fin L → ℝ) :
    dualEigenSumGrad Sigma k U h = ∑ l : Fin L, h l * traceInner (Sigma l) (topKProjector k U) :=
  rfl

private lemma continuous_sum_univ_ds {α X : Type*} [Fintype α] [TopologicalSpace X]
    (f : α → X → ℝ) (hf : ∀ a, Continuous (f a)) :
    Continuous (fun x : X ↦ ∑ a : α, f a x) := by
  classical
  have h : ∀ s : Finset α, Continuous (fun x : X ↦ ∑ a ∈ s, f a x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun x : X ↦ ∑ b ∈ insert a s, f b x) =
          (fun x : X ↦ f a x + ∑ b ∈ s, f b x) := by
        ext x
        exact Finset.sum_insert ha
      rw [heq]
      exact (hf a).add ih
  exact h Finset.univ

private lemma continuousOn_traceInner_weightedCov_ds {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) (k : ℕ) :
    ContinuousOn (fun M : Matrix (Fin d) (Fin d) ℝ ↦ traceInner (weightedCov Sigma ω) M)
      (fantope d k) := by
  have heq : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ traceInner (weightedCov Sigma ω) M) =
      fun M ↦ ∑ i : Fin d, ∑ j : Fin d, weightedCov Sigma ω i j * M i j := by
    ext M
    rw [traceInner_apply]
  rw [heq]
  exact (continuous_sum_univ_ds _ fun i ↦ continuous_sum_univ_ds _ fun j ↦
    continuous_const.mul (continuous_id.matrix_elem i j)).continuousOn

/-- **Differentiability of $\phi(\omega)$ under an eigengap** (`\label{lemma: eigenvalue function}`,
Lemma 1): if `Matrix.IsSortedEigenDecomp (weightedCov Sigma ω) lam U` satisfies the eigengap
across `k`, then `dualEigenSum Sigma k` has Fréchet derivative `dualEigenSumGrad Sigma k U` at
`ω`. -/
theorem hasFDerivAt_dualEigenSum_of_eigengap {L d k : ℕ}
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {ω : Fin L → ℝ}
    {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hk : k ≤ d) (heig : Matrix.IsSortedEigenDecomp (weightedCov Sigma ω) lam U)
    (hgap : ∀ i j : Fin d, i.1 < k → k ≤ j.1 → lam j < lam i) :
    HasFDerivAt (dualEigenSum Sigma k) (dualEigenSumGrad Sigma k U) ω := by
  let H := EuclideanSpace ℝ (Fin L)
  let ΦE : Matrix (Fin d) (Fin d) ℝ → H → ℝ := fun M x ↦ traceInner (weightedCov Sigma x.ofLp) M
  let φE : H → ℝ := Optimization.supEnvelope (fantope d k) ΦE
  let x₀ : H := WithLp.toLp 2 ω
  let g₀ : H := WithLp.toLp 2 fun l : Fin L ↦ traceInner (Sigma l) (topKProjector k U)
  have hP_ne : (fantope d k).Nonempty := (fantope_nonempty_iff d k).mpr hk
  have hP_comp : IsCompact (fantope d k) := isCompact_fantope d k
  have hΦ_inner : ∀ M (x : H),
      ΦE M x = inner ℝ x (WithLp.toLp 2 fun l : Fin L ↦ traceInner (Sigma l) M) := by
    intro M x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [ΦE, traceInner_weightedCov_left, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hconv : ∀ M ∈ fantope d k, ConvexOn ℝ Set.univ (ΦE M) := by
    intro M _
    let L_M : H →ₗ[ℝ] ℝ :=
      { toFun := ΦE M
        map_add' := fun x y ↦ by simp only [hΦ_inner, inner_add_left]
        map_smul' := fun c x ↦ by
          simp only [hΦ_inner, smul_eq_mul, inner_smul_left, RCLike.conj_to_real,
            RingHom.id_apply] }
    exact L_M.convexOn convex_univ
  have hcont : ∀ x : H, ContinuousOn (fun M ↦ ΦE M x) (fantope d k) := fun x ↦
    continuousOn_traceInner_weightedCov_ds Sigma x.ofLp k
  have hact : Optimization.activeSupSet (fantope d k) ΦE x₀ = {topKProjector k U} := by
    ext M
    rw [Optimization.mem_activeSupSet_iff, Set.mem_singleton_iff]
    have hsup_eq : Optimization.supEnvelope (fantope d k) ΦE x₀ = dualEigenSum Sigma k ω := by
      rw [Optimization.supEnvelope_def, dualEigenSum_def]
    rw [hsup_eq]
    constructor
    · rintro ⟨hM, heq⟩
      exact eq_topKProjector_of_traceInner_eq_dualEigenSum hk heig hM hgap heq
    · rintro rfl
      have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
      refine ⟨rankKProjectors_subset_fantope d k (topKProjector_mem_rankKProjectors hk hU), ?_⟩
      change traceInner (weightedCov Sigma ω) (topKProjector k U) = dualEigenSum Sigma k ω
      rw [dualEigenSum_eq_sum_top_eigenvalues hk heig,
        traceInner_topKProjector_eq_sum_top_eigenvalues heig hk]
  have hsub_single : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      TauCeti.subdifferential (innerₗ H) (fun x ↦ (ΦE M x : EReal)) x₀ =
        {WithLp.toLp 2 fun l : Fin L ↦ traceInner (Sigma l) M} := by
    intro M
    let gM : H := WithLp.toLp 2 fun l : Fin L ↦ traceInner (Sigma l) M
    ext g
    rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
    constructor
    · intro hg
      have h1 := hg (x₀ + (g - gM))
      rw [add_sub_cancel_left, innerₗ_apply_apply, hΦ_inner M x₀, hΦ_inner M (x₀ + (g - gM)),
        inner_add_left] at h1
      have hsq : ⟪g - gM, g - gM⟫_ℝ ≤ 0 := by
        have hlin : ⟪g - gM, g⟫_ℝ ≤ ⟪g - gM, gM⟫_ℝ := by linarith
        rw [inner_sub_right]
        linarith
      have hnorm : ‖g - gM‖ ^ 2 ≤ 0 := by rwa [← real_inner_self_eq_norm_sq]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))))
    · rintro rfl y
      rw [innerₗ_apply_apply, hΦ_inner M x₀, hΦ_inner M y, inner_sub_left]
      linarith
  have hdanskin := Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull hP_ne hP_comp
    hconv hcont x₀
  rw [hact] at hdanskin
  have hsub_φE : TauCeti.subdifferential (innerₗ H) (fun x ↦ (φE x : EReal)) x₀ = {g₀} := by
    rw [hdanskin]
    have hUnion : (⋃ M ∈ ({topKProjector k U} : Set (Matrix (Fin d) (Fin d) ℝ)),
        TauCeti.subdifferential (innerₗ H) (fun x ↦ (ΦE M x : EReal)) x₀) = {g₀} := by
      ext g
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left, hsub_single]
      rfl
    rw [hUnion, convexHull_singleton]
  have hconv_φE : ConvexOn ℝ Set.univ φE :=
    Optimization.convexOn_supEnvelope convex_univ hP_ne hP_comp hconv fun x _ ↦ hcont x
  have hmem_iff : ∀ g : H,
      (∀ y ∈ (Set.univ : Set H), φE x₀ + inner ℝ (y - x₀) g ≤ φE y) ↔
        g ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (φE x : EReal)) x₀ := by
    intro g
    rw [TauCeti.mem_subdifferential_coe_iff]
    simp only [Set.mem_univ, forall_const, innerₗ_apply_apply, inner_sub_left]
  have hgrad : HasGradientAt φE g₀ x₀ := by
    refine hconv_φE.hasGradientAt_of_unique_subgradient isOpen_univ (Set.mem_univ x₀) ?_ ?_
    · exact (hmem_iff g₀).mpr (by rw [hsub_φE]; exact Set.mem_singleton g₀)
    · intro g hg
      have hmem := (hmem_iff g).mp hg
      rwa [hsub_φE, Set.mem_singleton_iff] at hmem
  have hfderiv : HasFDerivAt φE (InnerProductSpace.toDual ℝ H g₀) x₀ := hgrad.hasFDerivAt
  let toLpCLM : (Fin L → ℝ) →L[ℝ] H :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_toLp 2 (fun _ : Fin L ↦ ℝ) }
  have hcomp := hfderiv.comp ω toLpCLM.hasFDerivAt
  have hfun_eq : (φE ∘ ⇑toLpCLM) = dualEigenSum Sigma k := rfl
  have hlin_eq :
      (InnerProductSpace.toDual ℝ H g₀).comp toLpCLM = dualEigenSumGrad Sigma k U := by
    ext h
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply, dualEigenSumGrad_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ l : Fin L, star ((toLpCLM h).ofLp l) * g₀.ofLp l = _
    simp only [star_trivial]
    rfl
  rw [← hfun_eq, ← hlin_eq]
  exact hcomp

/-- Pointwise differentiability of `dualEigenSum Sigma k` under an eigengap
(`\label{lemma: eigenvalue function}`, Lemma 1). -/
theorem differentiableAt_dualEigenSum_of_eigengap {L d k : ℕ}
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {ω : Fin L → ℝ}
    {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hk : k ≤ d) (heig : Matrix.IsSortedEigenDecomp (weightedCov Sigma ω) lam U)
    (hgap : ∀ i j : Fin d, i.1 < k → k ≤ j.1 → lam j < lam i) :
    DifferentiableAt ℝ (dualEigenSum Sigma k) ω :=
  (hasFDerivAt_dualEigenSum_of_eigengap hk heig hgap).differentiableAt

/-- Differentiability of `dualEigenSum Sigma k` under `eigenvalues₀` eigengap for symmetric
source matrices (`\label{lemma: eigenvalue function}`, Lemma 1). -/
theorem differentiableAt_dualEigenSum_of_isSymm_eigengap {L d k : ℕ}
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ l, (Sigma l).IsSymm)
    {ω : Fin L → ℝ} (hk0 : 0 < k) (hkd : k < d)
    (hgap :
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedCov hSigma ω)).eigenvalues₀
          ⟨k, by simpa using hkd⟩ <
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedCov hSigma ω)).eigenvalues₀
          ⟨k - 1, by simpa using (by omega : k - 1 < d)⟩) :
    DifferentiableAt ℝ (dualEigenSum Sigma k) ω := by
  let hH : (weightedCov Sigma ω).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedCov hSigma ω)
  obtain ⟨lam, U, heig⟩ := hH.exists_isSortedEigenDecomp
  have hanti : Antitone lam := (Matrix.isSortedEigenDecomp_iff.mp heig).2.1
  let eCard : Fin d ≃ Fin (Fintype.card (Fin d)) := finCongr (Fintype.card_fin d).symm
  let σ : Fin d ≃ Fin (Fintype.card (Fin d)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).symm
  let τ : Fin d ≃ Fin d := σ.trans eCard.symm
  let lam0 : Fin d → ℝ := fun i ↦ hH.eigenvalues₀ (eCard i)
  let U₀ : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let U0 : Matrix (Fin d) (Fin d) ℝ := U₀.submatrix id τ.symm
  have hU₀ : U₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := hH.eigenvectorUnitary.2
  have hU0 : U0 ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have hU₀t : U₀ * U₀ᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU₀
    have h := congrArg (fun M ↦ M i j) hU₀t
    simp only [U0, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] at h ⊢
    rwa [← Equiv.sum_comp τ.symm] at h
  have he : ∀ r : Fin d, lam0 (τ r) = hH.eigenvalues r := fun r ↦ by
    simp [lam0, τ, σ, Matrix.IsHermitian.eigenvalues]
  have hspec : weightedCov Sigma ω = U0 * Matrix.diagonal lam0 * U0ᵀ := by
    have hs : weightedCov Sigma ω = U₀ * Matrix.diagonal hH.eigenvalues * U₀ᵀ := by
      simpa [U₀, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
    rw [hs]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [U0, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    rw [← Equiv.sum_comp τ.symm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact congrArg (fun x ↦ U₀ i (τ.symm r) * x * U₀ j (τ.symm r))
      (by rw [← he, τ.apply_symm_apply])
  have heig0 : Matrix.IsSortedEigenDecomp (weightedCov Sigma ω) lam0 U0 :=
    ⟨hU0, fun _ _ hij ↦ hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij), hspec⟩
  have hlam_id : lam = lam0 := heig.lam_unique heig0
  have h1 : eCard ⟨k, hkd⟩ = ⟨k, by simpa using hkd⟩ := Fin.ext rfl
  have h2 : eCard ⟨k - 1, by omega⟩ = ⟨k - 1, by simpa using (by omega : k - 1 < d)⟩ :=
    Fin.ext rfl
  have hlt : lam ⟨k, hkd⟩ < lam ⟨k - 1, by omega⟩ := by
    rw [hlam_id]
    dsimp only [lam0]
    rw [h1, h2]
    exact hgap
  exact differentiableAt_dualEigenSum_of_eigengap hkd.le heig
    (forall_lt_of_antitone_of_eigengap hanti hk0 hkd hlt)

/-- **Subgradient characterization of $\phi(\omega)$** (`\label{lem: subgrad_phi}`, Lemma 2):
for any `ω : Fin L → ℝ`, any `k ≤ d`, and any sorted eigendecomposition `(lam, U)` of
`weightedCov Sigma ω`, the vector `g l = ⟨Σ^{(l)}, topKProjector k U⟩` is a subgradient of
`dualEigenSum Sigma k` at `ω`. -/
theorem dualEigenSum_subgrad_le {L d k : ℕ}
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {ω : Fin L → ℝ}
    {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hk : k ≤ d) (heig : Matrix.IsSortedEigenDecomp (weightedCov Sigma ω) lam U)
    (ω' : Fin L → ℝ) :
    dualEigenSum Sigma k ω +
        ∑ l : Fin L, traceInner (Sigma l) (topKProjector k U) * (ω' l - ω l) ≤
      dualEigenSum Sigma k ω' := by
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hP_mem : topKProjector k U ∈ fantope d k :=
    rankKProjectors_subset_fantope d k (topKProjector_mem_rankKProjectors hk hU)
  have hφ_ω : dualEigenSum Sigma k ω = traceInner (weightedCov Sigma ω) (topKProjector k U) := by
    rw [dualEigenSum_eq_sum_top_eigenvalues hk heig,
      traceInner_topKProjector_eq_sum_top_eigenvalues heig hk]
  have hφ_ω' : traceInner (weightedCov Sigma ω') (topKProjector k U) ≤ dualEigenSum Sigma k ω' :=
    traceInner_weightedCov_le_dualEigenSum Sigma ω' hP_mem
  have hlin :
      traceInner (weightedCov Sigma ω') (topKProjector k U) -
          traceInner (weightedCov Sigma ω) (topKProjector k U) =
        ∑ l : Fin L, traceInner (Sigma l) (topKProjector k U) * (ω' l - ω l) := by
    rw [traceInner_weightedCov_left, traceInner_weightedCov_left, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  linarith

end SubgradientsAndDifferentiability

/-! ### 2. Algorithm 2 (`\label{algo: dual}`) and Mirror-Descent Convergence Rate -/

section DualSubgradientAlgorithm

/-- Deterministic choice of sorted eigenpair `(lam, U)` of `weightedCov Sigma ω` for Algorithm 2. -/
@[expose] noncomputable def dualEigenDecomp {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (ω : Fin L → ℝ) :
    { p : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ //
      Matrix.IsSortedEigenDecomp (weightedCov Sigma ω) p.1 p.2 } :=
  let h : ∃ p : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ,
      Matrix.IsSortedEigenDecomp (weightedCov Sigma ω) p.1 p.2 :=
    let ⟨lam, U, heig⟩ :=
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedCov hSigma ω)).exists_isSortedEigenDecomp
    ⟨(lam, U), heig⟩
  ⟨Classical.choose h, Classical.choose_spec h⟩

/-- Deterministic choice of top-`k` eigenprojector $V(\omega) V(\omega)^\top$ of $\Sigma(\omega)$
used in Algorithm 2 (`\label{algo: dual}`). -/
@[expose] noncomputable def dualTopKProjector {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (ω : Fin L → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  topKProjector k (dualEigenDecomp Sigma hSigma ω).1.2

/-- Definitional equation for `dualTopKProjector`. -/
theorem dualTopKProjector_def {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (ω : Fin L → ℝ) :
    dualTopKProjector Sigma k hSigma ω = topKProjector k (dualEigenDecomp Sigma hSigma ω).1.2 :=
  rfl

/-- For `k ≤ d`, `dualTopKProjector Sigma k hSigma ω` lies in `rankKProjectors d k`. -/
theorem dualTopKProjector_mem_rankKProjectors {L d k : ℕ} (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (ω : Fin L → ℝ) :
    dualTopKProjector Sigma k hSigma ω ∈ rankKProjectors d k :=
  topKProjector_mem_rankKProjectors hk
    (Matrix.isSortedEigenDecomp_iff.mp (dualEigenDecomp Sigma hSigma ω).2).1

/-- For `k ≤ d`, `dualTopKProjector Sigma k hSigma ω` lies in `fantope d k`. -/
theorem dualTopKProjector_mem_fantope {L d k : ℕ} (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (ω : Fin L → ℝ) :
    dualTopKProjector Sigma k hSigma ω ∈ fantope d k :=
  rankKProjectors_subset_fantope d k (dualTopKProjector_mem_rankKProjectors hk Sigma hSigma ω)

/-- Subgradient vector $g(\omega)_l = \langle \Sigma^{(l)}, P(\omega) \rangle$ for
`\label{eq: subgrad of phi}` (Algorithm 2). -/
@[expose] noncomputable def dualSubgradVec {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (ω : Fin L → ℝ) : Fin L → ℝ :=
  fun l ↦ traceInner (Sigma l) (dualTopKProjector Sigma k hSigma ω)

/-- Definitional equation for `dualSubgradVec`. -/
theorem dualSubgradVec_def {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (ω : Fin L → ℝ) :
    dualSubgradVec Sigma k hSigma ω =
      fun l ↦ traceInner (Sigma l) (dualTopKProjector Sigma k hSigma ω) :=
  rfl

@[simp, grind =]
theorem dualSubgradVec_apply {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (ω : Fin L → ℝ) (l : Fin L) :
    dualSubgradVec Sigma k hSigma ω l =
      traceInner (Sigma l) (dualTopKProjector Sigma k hSigma ω) :=
  rfl

/-- `dualSubgradVec Sigma k hSigma ω` is a subgradient of `dualEigenSum Sigma k` at `ω`
(`\label{lem: subgrad_phi}`). -/
theorem dualSubgradVec_subgrad_le {L d k : ℕ} (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (ω ω' : Fin L → ℝ) :
    dualEigenSum Sigma k ω + ∑ l : Fin L, dualSubgradVec Sigma k hSigma ω l * (ω' l - ω l) ≤
      dualEigenSum Sigma k ω' :=
  dualEigenSum_subgrad_le hk (dualEigenDecomp Sigma hSigma ω).2 ω'

/-- Coordinate bound $|g_l(\omega)| \le k \rho_{\max}$ on the subgradient vector `dualSubgradVec`.
-/
theorem abs_dualSubgradVec_le {L d k : ℕ} (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (ω : Fin L → ℝ) (l : Fin L) :
    |dualSubgradVec Sigma k hSigma ω l| ≤ (k : ℝ) * maxSourceOpNorm Sigma := by
  rw [dualSubgradVec_apply]
  have htr := abs_traceInner_le_spectralNorm_mul_of_mem_fantope (Sigma l)
    (dualTopKProjector_mem_fantope hk Sigma hSigma ω)
  have hnorm := spectralNorm_le_maxSourceOpNorm Sigma l
  have hmul :
      Matrix.spectralNorm (Sigma l) * (k : ℝ) ≤ maxSourceOpNorm Sigma * (k : ℝ) :=
    mul_le_mul_of_nonneg_right hnorm (Nat.cast_nonneg k)
  exact (htr.trans hmul).trans_eq (mul_comm (maxSourceOpNorm Sigma) (k : ℝ))

/-- One multiplicative-weights mirror-descent step on $\Delta^L$ (`\label{eq: update on omega}`,
Algorithm 2). -/
@[expose] noncomputable def dualSubgradStep {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (η : ℝ) (ω : Fin L → ℝ) : Fin L → ℝ :=
  simplexMirrorUpdate ω (fun l ↦ -η * dualSubgradVec Sigma k hSigma ω l)

/-- Definitional equation for `dualSubgradStep`. -/
theorem dualSubgradStep_def {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (η : ℝ) (ω : Fin L → ℝ) :
    dualSubgradStep Sigma k hSigma η ω =
      simplexMirrorUpdate ω (fun l ↦ -η * dualSubgradVec Sigma k hSigma ω l) :=
  rfl

/-- Iterates $\omega^t$ of Algorithm 2 (`\label{algo: dual}`) initialized at
$\omega^0 = \frac{1}{L}\mathbf{1}_L$. -/
@[expose] noncomputable def dualSubgradSeq {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (η : ℝ) : ℕ → Fin L → ℝ
  | 0 => uniformWeights L
  | t + 1 => dualSubgradStep Sigma k hSigma η (dualSubgradSeq Sigma k hSigma η t)

@[simp, grind =]
theorem dualSubgradSeq_zero {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (η : ℝ) :
    dualSubgradSeq Sigma k hSigma η 0 = uniformWeights L :=
  rfl

@[simp, grind =]
theorem dualSubgradSeq_succ {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (η : ℝ) (t : ℕ) :
    dualSubgradSeq Sigma k hSigma η (t + 1) =
      dualSubgradStep Sigma k hSigma η (dualSubgradSeq Sigma k hSigma η t) :=
  rfl

/-- Averaged output $\widehat{\omega}_T = \frac{1}{T}\sum_{t=0}^{T-1} \omega^t$ of Algorithm 2
(`\label{algo: dual}`). -/
@[expose] noncomputable def dualSubgradAvg {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (η : ℝ) (T : ℕ) : Fin L → ℝ :=
  fun l ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, dualSubgradSeq Sigma k hSigma η t l

/-- Definitional equation for `dualSubgradAvg`. -/
theorem dualSubgradAvg_def {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (η : ℝ) (T : ℕ) :
    dualSubgradAvg Sigma k hSigma η T =
      fun l ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, dualSubgradSeq Sigma k hSigma η t l :=
  rfl

@[simp, grind =]
theorem dualSubgradAvg_apply {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (η : ℝ) (T : ℕ) (l : Fin L) :
    dualSubgradAvg Sigma k hSigma η T l =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, dualSubgradSeq Sigma k hSigma η t l :=
  rfl

/-- For `0 < L`, every iterate `dualSubgradSeq Sigma k hSigma η t` lies in `posProbSimplex L`. -/
theorem dualSubgradSeq_mem_posProbSimplex {L d : ℕ} (hL : 0 < L)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (η : ℝ) (t : ℕ) :
    dualSubgradSeq Sigma k hSigma η t ∈ posProbSimplex L := by
  induction t with
  | zero =>
    rw [dualSubgradSeq_zero]
    exact uniformWeights_mem_posProbSimplex hL
  | succ t ih =>
    rw [dualSubgradSeq_succ, dualSubgradStep_def, mem_posProbSimplex_iff]
    exact ⟨simplexMirrorUpdate_pos hL ih.1 _, simplexMirrorUpdate_sum_eq_one hL ih.1 _⟩

/-- For `0 < L` and `0 < T`, the averaged iterate `dualSubgradAvg Sigma k hSigma η T` lies in
`posProbSimplex L`. -/
theorem dualSubgradAvg_mem_posProbSimplex {L d : ℕ} (hL : 0 < L) {T : ℕ} (hT : 0 < T)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (η : ℝ) :
    dualSubgradAvg Sigma k hSigma η T ∈ posProbSimplex L := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hseq : ∀ t : ℕ, dualSubgradSeq Sigma k hSigma η t ∈ posProbSimplex L :=
    dualSubgradSeq_mem_posProbSimplex hL Sigma k hSigma η
  rw [mem_posProbSimplex_iff]
  refine ⟨fun l ↦ ?_, ?_⟩
  · rw [dualSubgradAvg_apply]
    refine mul_pos (inv_pos.mpr hT_pos) ?_
    exact Finset.sum_pos (fun t _ ↦ (hseq t).1 l) ⟨0, Finset.mem_range.mpr hT⟩
  · simp_rw [dualSubgradAvg_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum1 : ∑ t ∈ Finset.range T, ∑ l : Fin L, dualSubgradSeq Sigma k hSigma η t l =
        (T : ℝ) := by
      have hconst : ∀ t ∈ Finset.range T,
          ∑ l : Fin L, dualSubgradSeq Sigma k hSigma η t l = (1 : ℝ) :=
        fun t _ ↦ (hseq t).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum1, inv_mul_cancel₀ hT_pos.ne']

private lemma mirror_step_progress_kl {L : ℕ} (hL : 0 < L)
    {ω ωt : Fin L → ℝ} (hω : ω ∈ probSimplex L) (hωt : ωt ∈ posProbSimplex L)
    {g : Fin L → ℝ} {G η : ℝ} (hG : ∀ l, |g l| ≤ G) (hη : 0 ≤ η) :
    η * ∑ l : Fin L, g l * (ωt l - ω l) ≤
      simplexKLDiv ω ωt - simplexKLDiv ω (simplexMirrorUpdate ωt (fun l ↦ -η * g l)) +
        η ^ 2 * G ^ 2 / 2 := by
  let ωnext := simplexMirrorUpdate ωt (fun l ↦ -η * g l)
  have hω_c := mem_probSimplex_iff_coords.mp hω
  have hωnext_pos : ∀ l, 0 < ωnext l := simplexMirrorUpdate_pos hL hωt.1 _
  have hωnext_nn : ∀ l, 0 ≤ ωnext l := fun l ↦ (hωnext_pos l).le
  have hωnext_sum : ∑ l : Fin L, ωnext l = 1 := simplexMirrorUpdate_sum_eq_one hL hωt.1 _
  have hgap := simplexMirrorUpdate_obj_sub_eq_klDiv hL hω_c.1 hω_c.2 hωt.1 (fun l ↦ -η * g l)
  have hnext_eq :
      η * ∑ l : Fin L, g l * (ωnext l - ω l) =
        simplexKLDiv ω ωt - simplexKLDiv ω ωnext - simplexKLDiv ωnext ωt := by
    have h1 : -(∑ l : Fin L, ω l * (-η * g l)) = η * ∑ l : Fin L, ω l * g l := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have h2 : -(∑ l : Fin L, ωnext l * (-η * g l)) = η * ∑ l : Fin L, ωnext l * g l := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [h1, h2] at hgap
    have h3 : η * ∑ l : Fin L, g l * (ωnext l - ω l) =
        η * (∑ l : Fin L, ωnext l * g l) - η * (∑ l : Fin L, ω l * g l) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg (η * ·) (Finset.sum_congr rfl fun l _ ↦ by ring)
    linarith
  have hpinsker : (∑ l : Fin L, |ωnext l - ωt l|) ^ 2 ≤ 2 * simplexKLDiv ωnext ωt :=
    simplex_l1_sq_le_two_mul_simplexKLDiv hωnext_nn hωt.1 hωnext_sum hωt.2
  have hdiff_le : η * ∑ l : Fin L, g l * (ωt l - ωnext l) ≤
      (η * G) * ∑ l : Fin L, |ωnext l - ωt l| := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hle1 : g l * (ωt l - ωnext l) ≤ |g l * (ωt l - ωnext l)| := le_abs_self _
    have hle2 : |g l * (ωt l - ωnext l)| ≤ G * |ωnext l - ωt l| := by
      rw [abs_mul, abs_sub_comm (ωt l) (ωnext l)]
      exact mul_le_mul_of_nonneg_right (hG l) (abs_nonneg _)
    calc η * (g l * (ωt l - ωnext l))
      _ ≤ η * (G * |ωnext l - ωt l|) := mul_le_mul_of_nonneg_left (hle1.trans hle2) hη
      _ = η * G * |ωnext l - ωt l| := by ring
  have hquad :
      (η * G) * (∑ l : Fin L, |ωnext l - ωt l|) - (∑ l : Fin L, |ωnext l - ωt l|) ^ 2 / 2 ≤
        η ^ 2 * G ^ 2 / 2 := by
    have hsq : 0 ≤ (η * G - ∑ l : Fin L, |ωnext l - ωt l|) ^ 2 := sq_nonneg _
    linarith
  have hsplit : η * ∑ l : Fin L, g l * (ωt l - ω l) =
      η * ∑ l : Fin L, g l * (ωt l - ωnext l) + η * ∑ l : Fin L, g l * (ωnext l - ω l) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (η * ·) (Finset.sum_congr rfl fun l _ ↦ by ring)
  linarith

/-- **Convergence rate of Algorithm 2 (`\label{algo: dual}`)**: for `0 < L`, `k ≤ d`, `0 < T`,
`0 < η`, symmetric source matrices `Sigma`, and any reference mixture `ω ∈ probSimplex L`,
$\phi(\widehat{\omega}_T) - \phi(\omega) \le \frac{\log L}{T \eta} +
\frac{\eta (k \rho_{\max})^2}{2}$. -/
theorem dualEigenSum_dualSubgradAvg_sub_le {L d k : ℕ} (hL : 0 < L) (hk : k ≤ d)
    {T : ℕ} (hT : 0 < T) {η : ℝ} (hη : 0 < η)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (hSigma : ∀ l, (Sigma l).IsSymm)
    {ω : Fin L → ℝ} (hω : ω ∈ probSimplex L) :
    dualEigenSum Sigma k (dualSubgradAvg Sigma k hSigma η T) - dualEigenSum Sigma k ω ≤
      Real.log (L : ℝ) / ((T : ℝ) * η) + η * ((k : ℝ) * maxSourceOpNorm Sigma) ^ 2 / 2 := by
  let seq := dualSubgradSeq Sigma k hSigma η
  let G : ℝ := (k : ℝ) * maxSourceOpNorm Sigma
  have hseq_pos : ∀ t : ℕ, seq t ∈ posProbSimplex L :=
    dualSubgradSeq_mem_posProbSimplex hL Sigma k hSigma η
  have hω_c := mem_probSimplex_iff_coords.mp hω
  have hstep : ∀ t : ℕ,
      η * (dualEigenSum Sigma k (seq t) - dualEigenSum Sigma k ω) ≤
        simplexKLDiv ω (seq t) - simplexKLDiv ω (seq (t + 1)) + η ^ 2 * G ^ 2 / 2 := by
    intro t
    have hsub := dualSubgradVec_subgrad_le hk Sigma hSigma (seq t) ω
    have hlin : dualEigenSum Sigma k (seq t) - dualEigenSum Sigma k ω ≤
        ∑ l : Fin L, dualSubgradVec Sigma k hSigma (seq t) l * (seq t l - ω l) := by
      have hneg : -(∑ l : Fin L, dualSubgradVec Sigma k hSigma (seq t) l * (ω l - seq t l)) =
          ∑ l : Fin L, dualSubgradVec Sigma k hSigma (seq t) l * (seq t l - ω l) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      linarith
    have hprog := mirror_step_progress_kl hL hω (hseq_pos t)
      (fun l ↦ abs_dualSubgradVec_le hk Sigma hSigma (seq t) l) hη.le
    exact (mul_le_mul_of_nonneg_left hlin hη.le).trans hprog
  have hsum_step :
      ∑ t ∈ Finset.range T, η * (dualEigenSum Sigma k (seq t) - dualEigenSum Sigma k ω) ≤
        ∑ t ∈ Finset.range T,
          ((simplexKLDiv ω (seq t) - simplexKLDiv ω (seq (t + 1))) + η ^ 2 * G ^ 2 / 2) :=
    Finset.sum_le_sum fun t _ ↦ hstep t
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun t ↦ simplexKLDiv ω (seq t)) T,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum_step
  have hkl0 : simplexKLDiv ω (seq 0) ≤ Real.log (L : ℝ) := by
    simpa [seq, dualSubgradSeq_zero, uniformWeights_def] using
      simplexKLDiv_uniform_le_log hL hω_c.1 hω_c.2
  have hklT : 0 ≤ simplexKLDiv ω (seq T) :=
    simplexKLDiv_nonneg hω_c.1 (hseq_pos T).1 hω_c.2 (hseq_pos T).2
  have hsum_le :
      η * ∑ t ∈ Finset.range T, (dualEigenSum Sigma k (seq t) - dualEigenSum Sigma k ω) ≤
        Real.log (L : ℝ) + (T : ℝ) * (η ^ 2 * G ^ 2 / 2) := by
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hTη_pos : 0 < (T : ℝ) * η := mul_pos hT_pos hη
  have havg_le :
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (dualEigenSum Sigma k (seq t) - dualEigenSum Sigma k ω) ≤
        Real.log (L : ℝ) / ((T : ℝ) * η) + η * G ^ 2 / 2 := by
    calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          (dualEigenSum Sigma k (seq t) - dualEigenSum Sigma k ω)
      _ = (η * ∑ t ∈ Finset.range T,
            (dualEigenSum Sigma k (seq t) - dualEigenSum Sigma k ω)) / ((T : ℝ) * η) := by
          field_simp [hT_pos.ne', hη.ne']
      _ ≤ (Real.log (L : ℝ) + (T : ℝ) * (η ^ 2 * G ^ 2 / 2)) / ((T : ℝ) * η) :=
          div_le_div_of_nonneg_right hsum_le hTη_pos.le
      _ = Real.log (L : ℝ) / ((T : ℝ) * η) + η * G ^ 2 / 2 := by
          field_simp [hT_pos.ne', hη.ne']
  have havg_sub :
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, dualEigenSum Sigma k (seq t) - dualEigenSum Sigma k ω ≤
        Real.log (L : ℝ) / ((T : ℝ) * η) + η * G ^ 2 / 2 := by
    have heq : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        (dualEigenSum Sigma k (seq t) - dualEigenSum Sigma k ω) =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, dualEigenSum Sigma k (seq t) -
          dualEigenSum Sigma k ω := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul]
    linarith
  have hjensen :
      dualEigenSum Sigma k (dualSubgradAvg Sigma k hSigma η T) ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, dualEigenSum Sigma k (seq t) := by
    have havg_eq : dualSubgradAvg Sigma k hSigma η T =
        ∑ t ∈ Finset.range T, ((T : ℝ)⁻¹) • seq t := by
      ext l
      simp [seq, dualSubgradAvg_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    rw [havg_eq]
    have hsum_w : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']
    have hj := (convexOn_dualEigenSum Sigma k).map_sum_le (p := seq)
      (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) hsum_w (fun _ _ ↦ Set.mem_univ _)
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hj
  linarith

/-- **Tuned step-size convergence rate of Algorithm 2 (`\label{algo: dual}`)**: with step size
$\eta = \frac{\sqrt{2 \log L / T}}{k \rho_{\max}}$,
$\phi(\widehat{\omega}_T) - \phi(\omega) \le k \rho_{\max} \sqrt{\frac{2 \log L}{T}}$. -/
theorem dualEigenSum_dualSubgradAvg_opt_step_le {L d k : ℕ} (hL : 0 < L) (hk : k ≤ d)
    {T : ℕ} (hT : 0 < T)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (hSigma : ∀ l, (Sigma l).IsSymm)
    (hG : 0 < (k : ℝ) * maxSourceOpNorm Sigma)
    {ω : Fin L → ℝ} (hω : ω ∈ probSimplex L) :
    let η := Real.sqrt (2 * Real.log (L : ℝ) / (T : ℝ)) / ((k : ℝ) * maxSourceOpNorm Sigma)
    dualEigenSum Sigma k (dualSubgradAvg Sigma k hSigma η T) - dualEigenSum Sigma k ω ≤
      (k : ℝ) * maxSourceOpNorm Sigma * Real.sqrt (2 * Real.log (L : ℝ) / (T : ℝ)) := by
  intro η
  rcases Nat.eq_or_lt_of_le hL with hL1 | hLgt1
  · subst hL1
    have havg1 : dualSubgradAvg Sigma k hSigma η T = fun _ : Fin 1 ↦ (1 : ℝ) := by
      have havg_mem := dualSubgradAvg_mem_posProbSimplex Nat.one_pos hT Sigma k hSigma η
      ext l
      fin_cases l
      simpa using (mem_posProbSimplex_iff.mp havg_mem).2
    have hω1 : ω = fun _ : Fin 1 ↦ (1 : ℝ) := by
      ext l
      fin_cases l
      simpa using (mem_probSimplex_iff_coords.mp hω).2
    simp [havg1, hω1]
  · have hlog_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast hLgt1)
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hs_pos : 0 < Real.sqrt (2 * Real.log (L : ℝ) / (T : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hη_pos : 0 < η := div_pos hs_pos hG
    have hrate := dualEigenSum_dualSubgradAvg_sub_le hL hk hT hη_pos Sigma hSigma hω
    set G : ℝ := (k : ℝ) * maxSourceOpNorm Sigma
    set s : ℝ := Real.sqrt (2 * Real.log (L : ℝ) / (T : ℝ))
    have hs_sq : s ^ 2 = 2 * Real.log (L : ℝ) / (T : ℝ) := Real.sq_sqrt (by positivity)
    have heq : Real.log (L : ℝ) / ((T : ℝ) * η) + η * G ^ 2 / 2 = G * s := by
      dsimp only [η]
      have hlog_eq : Real.log (L : ℝ) / (T : ℝ) = s ^ 2 / 2 := by
        rw [hs_sq, mul_div_assoc]
        ring
      calc Real.log (L : ℝ) / ((T : ℝ) * (s / G)) + (s / G) * G ^ 2 / 2
        _ = (Real.log (L : ℝ) / (T : ℝ)) / (s / G) + (s / G) * G ^ 2 / 2 := by rw [div_div]
        _ = (s ^ 2 / 2) / (s / G) + (s / G) * G ^ 2 / 2 := by rw [hlog_eq]
        _ = G * s := by field_simp [hs_pos.ne', hG.ne']; ring
    linarith

end DualSubgradientAlgorithm

end Papers.arxiv_2505_00940
