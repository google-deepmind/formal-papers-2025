module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Zoen-Git Hiew, Tongseok Lim, Brendan
   Pass, Marcelo Cruz de Souza, "Data denoising with self consistency, variance maximization,
   and the Kantorovich dominance", arXiv:2502.02925 (v2), https://arxiv.org/abs/2502.02925.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02925.Defs
public import Papers.arxiv_2502_02925.GaussianFactorDomain
public import Papers.arxiv_2502_02925.KantorovichDominance
public import Papers.arxiv_2502_02925.KantorovichOptimization
public import Papers.arxiv_2502_02925.PrincipalComponents
import all Papers.arxiv_2502_02925.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Factor and Noise Recovery in Gaussian PCA (`arxiv:2502.02925`, Section 4.4)

Formalization of parameter identifiability (`NormDistConvLemma`), noise variance estimation, and
consistent factor/noise recovery (`PCADthm`) from Section 4.4 of Joshua Zoen-Git Hiew, Tongseok Lim,
Brendan Pass, and Marcelo Cruz de Souza, *"Data denoising with self consistency, variance
maximization, and the Kantorovich dominance"* (`arXiv:2502.02925v2`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2502_02925.rank_diagonal_eq_iff_forall_pos`: full-rank characterization for
  nonnegative diagonal matrices.
* `Papers.arxiv_2502_02925.pcaGaussian_tendsto_parameters`: parameter convergence from
  $\mathcal{W}_2$-convergence in `(PCAD)` (Lemma `NormDistConvLemma`).
* `Papers.arxiv_2502_02925.kdrOptSet_pcaGaussianDomain_noisyFactorLaw`: unique population KDR
  optimizer on `(PCAD)`.
* `Papers.arxiv_2502_02925.pcaNoiseVarEstimator`,
  `Papers.arxiv_2502_02925.pcaNoiseVarEstimator_noisyFactorLaw`: residual noise variance
  estimator $\sigma_n^2$ and its population value $\sigma^2$.
* `Papers.arxiv_2502_02925.pcaGaussian_kdr_recovery`: consistent factor and noise recovery under
  Kantorovich dominance (Theorem `PCADthm`).

## Source correspondence & errata

`KantorovichOrder-SIMODS-ver3.tex`, lines 1050–1088
(`arXiv:2502.02925v2`). Errata: None (strict codimension `m < d` in $\frac{1}{d - m}$ of Theorem
`PCADthm` is stated explicitly).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace MatrixOrder
open scoped Papers.arxiv_2502_02925

namespace Papers.arxiv_2502_02925

section FactorRecovery

private lemma toEuclideanLin_mul_apply {d m k : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (x : Euc k) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_left {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (z : Euc m) (y : Euc d) : ⟪A.toEuclideanLin z, y⟫ = ⟪z, A.transpose.toEuclideanLin y⟫ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [hadj, LinearMap.adjoint_inner_right]

private lemma transpose_toEuclideanLin_apply_self {d m : ℕ} {U : Matrix (Fin d) (Fin m) ℝ}
    (hU : U.transpose * U = 1) (z : Euc m) :
    U.transpose.toEuclideanLin (U.toEuclideanLin z) = z := by
  rw [← toEuclideanLin_mul_apply, hU]; ext i; simp

private lemma starProjection_range_toEuclideanLin {d m : ℕ} {U : Matrix (Fin d) (Fin m) ℝ}
    (hU : U.transpose * U = 1) (y : Euc d) :
    (LinearMap.range U.toEuclideanLin).starProjection y =
      (U * U.transpose).toEuclideanLin y := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (by rw [toEuclideanLin_mul_apply]; exact ⟨U.transpose.toEuclideanLin y, rfl⟩) ?_
  rintro w ⟨z, rfl⟩
  rw [inner_sub_left, real_inner_comm (U.toEuclideanLin z) y, inner_toEuclideanLin_left U z y,
    toEuclideanLin_mul_apply,
    real_inner_comm (U.toEuclideanLin z) (U.toEuclideanLin (U.transpose.toEuclideanLin y)),
    inner_toEuclideanLin_left U z, transpose_toEuclideanLin_apply_self hU, sub_self]

private lemma finrank_range_toEuclideanLin {d m : ℕ} {U : Matrix (Fin d) (Fin m) ℝ}
    (hU : U.transpose * U = 1) : Module.finrank ℝ (LinearMap.range U.toEuclideanLin) = m := by
  have hinj : Function.Injective U.toEuclideanLin := fun z₁ z₂ h ↦ by
    simpa only [transpose_toEuclideanLin_apply_self hU] using
      congrArg U.transpose.toEuclideanLin h
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]

/-- For nonnegative diagonal entries $\lambda_i \ge 0$, $\mathrm{rank}(\mathrm{diag}(\lambda)) =
m$ holds if and only if $\lambda_i > 0$ for all $i$. -/
theorem rank_diagonal_eq_iff_forall_pos {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (Matrix.diagonal lam).rank = m ↔ ∀ i : Fin m, 0 < lam i := by
  classical
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  have hcard : (Finset.univ.filter fun i : Fin m ↦ lam i ≠ 0).card = m ↔
      Finset.univ.filter (fun i : Fin m ↦ lam i ≠ 0) = Finset.univ := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_eq_iff_eq_univ (Finset.univ.filter fun i : Fin m ↦ lam i ≠ 0)
  rw [hcard, Finset.eq_univ_iff_forall]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, Finset.mem_filter, true_and]
  exact ⟨fun hne ↦ lt_of_le_of_ne (hlam i) hne.symm, ne_of_gt⟩

private lemma finrank_eigenspace_cov_eq_card {d m : ℕ} {U : Matrix (Fin d) (Fin m) ℝ}
    (hU : U.transpose * U = 1) (lam : Fin m → ℝ) {c : ℝ} (hc : c ≠ 0) :
    let S := U * Matrix.diagonal lam * U.transpose
    Module.finrank ℝ (LinearMap.ker (S.toEuclideanLin - c • LinearMap.id)) =
      (Finset.univ.filter fun i : Fin m ↦ lam i = c).card := by
  classical
  intro S
  let KS : Submodule ℝ (Euc d) := LinearMap.ker (S.toEuclideanLin - c • LinearMap.id)
  have hS_apply : ∀ x : Euc d, S.toEuclideanLin x =
      U.toEuclideanLin ((Matrix.diagonal lam).toEuclideanLin (U.transpose.toEuclideanLin x)) :=
    fun x ↦ by
      dsimp [S]; rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  let emb : ({i : Fin m // lam i = c} → ℝ) → Euc m :=
    fun f ↦ WithLp.toLp 2 fun j : Fin m ↦ if h : lam j = c then f ⟨j, h⟩ else 0
  have hemb_eig : ∀ f, (Matrix.diagonal lam).toEuclideanLin (emb f) = c • emb f := fun f ↦ by
    ext j; simp only [emb, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs with hj <;> [rw [hj]; ring]
  let e : ({i : Fin m // lam i = c} → ℝ) ≃ₗ[ℝ] KS :=
    { toFun := fun f ↦ ⟨U.toEuclideanLin (emb f), by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          hS_apply, transpose_toEuclideanLin_apply_self hU, hemb_eig, map_smul, sub_self]⟩
      map_add' := fun f g ↦ Subtype.ext <| by
        change U.toEuclideanLin (emb (f + g)) =
          U.toEuclideanLin (emb f) + U.toEuclideanLin (emb g)
        rw [← map_add]; congr 1; ext j
        simp only [emb, WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun r f ↦ Subtype.ext <| by
        change U.toEuclideanLin (emb (r • f)) = r • U.toEuclideanLin (emb f)
        rw [← map_smul]; congr 1; ext j
        simp only [emb, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      invFun := fun x i ↦ (U.transpose.toEuclideanLin x.1).ofLp i.1
      left_inv := fun f ↦ by
        ext ⟨i, hi⟩
        dsimp only
        rw [transpose_toEuclideanLin_apply_self hU]
        simp [emb, hi]
      right_inv := fun x ↦ Subtype.ext <| by
        dsimp only
        have hx : S.toEuclideanLin x.1 = c • x.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
        have hx' := congrArg U.transpose.toEuclideanLin hx
        rw [hS_apply, transpose_toEuclideanLin_apply_self hU, map_smul] at hx'
        have hemb_x : emb (fun i ↦ (U.transpose.toEuclideanLin x.1).ofLp i.1) =
            U.transpose.toEuclideanLin x.1 := by
          ext j
          have hzj := congrArg (fun v : Euc m ↦ v.ofLp j) hx'
          simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, WithLp.ofLp_toLp,
            WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hzj
          simp only [emb]
          split_ifs with hj
          · rfl
          · have hmul : (lam j - c) * U.transpose.mulVec x.1.ofLp j = 0 := by linarith
            exact ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hj)).symm
        rw [hemb_x]
        exact smul_right_injective _ hc (by dsimp only; rw [← map_smul, ← hx', ← hS_apply, hx]) }
  rw [show Module.finrank ℝ KS = Module.finrank ℝ ({i : Fin m // lam i = c} → ℝ) from
    e.symm.finrank_eq, Module.finrank_pi, Fintype.card_subtype]

private lemma eq_of_antitone_nonneg_card_eq {m : ℕ} {lam₁ lam₂ : Fin m → ℝ}
    (ha₁ : Antitone lam₁) (ha₂ : Antitone lam₂) (hn₁ : ∀ i, 0 ≤ lam₁ i) (hn₂ : ∀ i, 0 ≤ lam₂ i)
    (hcard : ∀ c : ℝ, 0 < c → (Finset.univ.filter fun i : Fin m ↦ lam₁ i = c).card =
      (Finset.univ.filter fun i : Fin m ↦ lam₂ i = c).card) : lam₁ = lam₂ := by
  classical
  by_contra hne
  have hD_ne : (Finset.univ.filter fun i : Fin m ↦ lam₁ i ≠ lam₂ i).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    exact hne (funext fun i ↦ not_ne_iff.mp (hemp (Finset.mem_univ i)))
  let k : Fin m := (Finset.univ.filter fun i : Fin m ↦ lam₁ i ≠ lam₂ i).min' hD_ne
  have hk_ne : lam₁ k ≠ lam₂ k := (Finset.mem_filter.mp (Finset.min'_mem _ hD_ne)).2
  have hk_min : ∀ i : Fin m, i < k → lam₁ i = lam₂ i := fun i hik ↦ by
    by_contra hne_i
    exact not_le_of_gt hik (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩))
  have hlt_false : ∀ (f g : Fin m → ℝ), Antitone g → (∀ i < k, f i = g i) → g k < f k →
      (Finset.univ.filter fun i : Fin m ↦ f i = f k).card =
        (Finset.univ.filter fun i : Fin m ↦ g i = f k).card → False := by
    intro f g hg hmin hlt heq
    have hssub : Finset.univ.filter (fun i : Fin m ↦ g i = f k) ⊂
        Finset.univ.filter (fun i : Fin m ↦ f i = f k) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩, by simp [ne_of_lt hlt]⟩
      · intro i hi
        have hgi : g i = f k := (Finset.mem_filter.mp hi).2
        have hik : i < k := lt_of_not_ge fun hki ↦ by linarith [hg hki]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hmin i hik).trans hgi⟩
    exact ne_of_lt (Finset.card_lt_card hssub) heq.symm
  rcases lt_or_gt_of_ne hk_ne with h12 | h21
  · exact hlt_false lam₂ lam₁ ha₁ (fun i hi ↦ (hk_min i hi).symm) h12
      (hcard (lam₂ k) (lt_of_le_of_lt (hn₁ k) h12)).symm
  · exact hlt_false lam₁ lam₂ ha₂ hk_min h21 (hcard (lam₁ k) (lt_of_le_of_lt (hn₂ k) h21))

private lemma range_cov_eq_range_stiefel {d m : ℕ} {U : Matrix (Fin d) (Fin m) ℝ}
    (hU : U.transpose * U = 1) {lam : Fin m → ℝ} (hpos : ∀ i, 0 < lam i) :
    LinearMap.range (U * Matrix.diagonal lam * U.transpose).toEuclideanLin =
      LinearMap.range U.toEuclideanLin := by
  ext y; rw [LinearMap.mem_range, LinearMap.mem_range]; constructor
  · rintro ⟨x, rfl⟩; rw [Matrix.mul_assoc, toEuclideanLin_mul_apply]; exact ⟨_, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨U.toEuclideanLin (WithLp.toLp 2 fun i : Fin m ↦ (lam i)⁻¹ * z.ofLp i), ?_⟩
    rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      transpose_toEuclideanLin_apply_self hU]
    congr 1; ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, mul_inv_cancel_left₀ (hpos i).ne']

private lemma eq_lam_and_proj_of_cov_eq {d m : ℕ} {U₁ U₂ : Matrix (Fin d) (Fin m) ℝ}
    {lam₁ lam₂ : Fin m → ℝ} (hU₁ : U₁.transpose * U₁ = 1) (hU₂ : U₂.transpose * U₂ = 1)
    (ha₁ : Antitone lam₁) (ha₂ : Antitone lam₂) (hn₁ : ∀ i, 0 ≤ lam₁ i) (hn₂ : ∀ i, 0 ≤ lam₂ i)
    (hcov : U₁ * Matrix.diagonal lam₁ * U₁.transpose =
      U₂ * Matrix.diagonal lam₂ * U₂.transpose) :
    lam₁ = lam₂ ∧ ((∀ i, 0 < lam₁ i) → U₁ * U₁.transpose = U₂ * U₂.transpose) := by
  have hlam_eq : lam₁ = lam₂ :=
    eq_of_antitone_nonneg_card_eq ha₁ ha₂ hn₁ hn₂ fun c hc ↦ by
      rw [← finrank_eigenspace_cov_eq_card hU₁ lam₁ hc.ne',
        ← finrank_eigenspace_cov_eq_card hU₂ lam₂ hc.ne', hcov]
  refine ⟨hlam_eq, fun hpos₁ ↦ ?_⟩
  have hrange : LinearMap.range U₁.toEuclideanLin = LinearMap.range U₂.toEuclideanLin := by
    rw [← range_cov_eq_range_stiefel hU₁ hpos₁, hcov,
      range_cov_eq_range_stiefel hU₂ (hlam_eq ▸ hpos₁)]
  have hstar_congr : ∀ {E₁ E₂ : Submodule ℝ (Euc d)}, E₁ = E₂ → ∀ y : Euc d,
      E₁.starProjection y = E₂.starProjection y := by rintro E _ rfl y; rfl
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun y ↦ ?_
  rw [← starProjection_range_toEuclideanLin hU₁ y, ← starProjection_range_toEuclideanLin hU₂ y]
  exact hstar_congr hrange y

private lemma tendsto_comp_of_isCompact_of_subseq {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [TopologicalSpace Y] {K : Set X} (hK : IsCompact K)
    {p : ℕ → X} (hp : ∀ n, p n ∈ K) {f : X → Y} (hf : Continuous f) {y₀ : Y}
    (huniq : ∀ q ∈ K, ∀ θ : ℕ → ℕ, StrictMono θ → Tendsto (p ∘ θ) atTop (𝓝 q) → f q = y₀) :
    Tendsto (fun n ↦ f (p n)) atTop (𝓝 y₀) := by
  by_contra hnot
  rw [Filter.tendsto_def] at hnot; push Not at hnot
  obtain ⟨V, hV, hnotV⟩ := hnot
  have hfreqK : ∃ᶠ n in atTop, p n ∈ K \ (f ⁻¹' interior V) :=
    (Filter.not_eventually.mp hnotV).mono fun n hn ↦ ⟨hp n, fun hmem ↦ hn (interior_subset hmem)⟩
  obtain ⟨q, ⟨hqK, hqnot⟩, θ, hθ, hsub⟩ :=
    (hK.diff (isOpen_interior.preimage hf)).tendsto_subseq' hfreqK
  exact hqnot (by
    rw [Set.mem_preimage, huniq q hqK θ hθ hsub]; exact mem_interior_iff_mem_nhds.mpr hV)

/-- **Parameter convergence from $\mathcal{W}_2$ convergence in `(PCAD)`** (Section 4.4, Lemma
`NormDistConvLemma`). -/
theorem pcaGaussian_tendsto_parameters {d m : ℕ}
    {Us : ℕ → Matrix (Fin d) (Fin m) ℝ} {lams : ℕ → Fin m → ℝ}
    {U : Matrix (Fin d) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hUs : ∀ n, (Us n).transpose * Us n = 1) (hlams_anti : ∀ n, Antitone (lams n))
    (hlams_nonneg : ∀ n i, 0 ≤ lams n i)
    (hU : U.transpose * U = 1) (hlam_anti : Antitone lam) (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hlim : Tendsto (fun n ↦ linearGaussianLaw (factorLoadingMatrix (Us n) (lams n))) atTop
      (𝓝 (linearGaussianLaw (factorLoadingMatrix U lam)))) :
    Tendsto (fun n ↦ Us n * Matrix.diagonal (lams n) * (Us n).transpose) atTop
      (𝓝 (U * Matrix.diagonal lam * U.transpose)) ∧
    Tendsto (fun n ↦ Matrix.diagonal (lams n)) atTop (𝓝 (Matrix.diagonal lam)) ∧
    ((Matrix.diagonal lam).rank = m →
      Tendsto (fun n ↦ Us n * (Us n).transpose) atTop (𝓝 (U * U.transpose))) := by
  let _ : FirstCountableTopology (Matrix (Fin d) (Fin m) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin d → Fin m → ℝ))
  have hvlim : Tendsto (fun n ↦ ∑ i : Fin m, lams n i) atTop (𝓝 (∑ i : Fin m, lam i)) := by
    simpa only [Function.comp_def, w2Variance_factorLoadingMatrix (hUs _) (hlams_nonneg _),
      w2Variance_factorLoadingMatrix hU hlam_nonneg] using
      (continuous_w2Variance.continuousAt.tendsto).comp hlim
  obtain ⟨δ, hδ⟩ := hvlim.bddAbove_range
  let p : ℕ → Matrix (Fin d) (Fin m) ℝ × (Fin m → ℝ) := fun n ↦ (Us n, lams n)
  have hp : ∀ n, p n ∈ pcaParamSlice d m δ :=
    fun n ↦ mem_pcaParamSlice_iff.mpr
      ⟨hUs n, hlams_anti n, hlams_nonneg n, hδ (Set.mem_range_self n)⟩
  have hK : IsCompact (pcaParamSlice d m δ) := isCompact_pcaParamSlice d m δ
  have hcont_law : Continuous (fun r : Matrix (Fin d) (Fin m) ℝ × (Fin m → ℝ) ↦
      linearGaussianLaw (factorLoadingMatrix r.1 r.2)) :=
    continuous_linearGaussianLaw.comp continuous_factorLoadingMatrix
  have hsub_cov : ∀ q ∈ pcaParamSlice d m δ, ∀ θ : ℕ → ℕ, StrictMono θ →
      Tendsto (p ∘ θ) atTop (𝓝 q) →
      q.1 * Matrix.diagonal q.2 * q.1.transpose = U * Matrix.diagonal lam * U.transpose ∧
      q.2 = lam ∧ ((Matrix.diagonal lam).rank = m → q.1 * q.1.transpose = U * U.transpose) := by
    intro q hq θ hθ hsub
    obtain ⟨hqU, hq_anti, hq_nonneg, _⟩ := mem_pcaParamSlice_iff.mp hq
    have hlaw_eq : linearGaussianLaw (factorLoadingMatrix q.1 q.2) =
        linearGaussianLaw (factorLoadingMatrix U lam) :=
      tendsto_nhds_unique ((hcont_law.continuousAt.tendsto).comp hsub)
        (hlim.comp hθ.tendsto_atTop)
    have hmeas_eq := congrArg (fun η : W2Space d ↦ TauCeti.covMatrix (w2Measure η)) hlaw_eq
    have hSq : (q.1 * Matrix.diagonal q.2 * q.1.transpose).PosSemidef := by
      rw [← factorLoadingMatrix_mul_transpose q.1 hq_nonneg]; exact posSemidef_mul_transpose _
    have hSU : (U * Matrix.diagonal lam * U.transpose).PosSemidef := by
      rw [← factorLoadingMatrix_mul_transpose U hlam_nonneg]; exact posSemidef_mul_transpose _
    rw [w2Measure_linearGaussianLaw, w2Measure_linearGaussianLaw,
      factorLoadingMatrix_mul_transpose q.1 hq_nonneg,
      factorLoadingMatrix_mul_transpose U hlam_nonneg,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hSq,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hSU] at hmeas_eq
    obtain ⟨hlam_eq, hproj_eq⟩ := eq_lam_and_proj_of_cov_eq hqU hU hq_anti hlam_anti
      hq_nonneg hlam_nonneg hmeas_eq
    exact ⟨hmeas_eq, hlam_eq, fun hrank ↦
      hproj_eq (hlam_eq.symm ▸ (rank_diagonal_eq_iff_forall_pos hlam_nonneg).mp hrank)⟩
  have hcont_diag : Continuous (fun v : Fin m → ℝ ↦ Matrix.diagonal v) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]; exact continuous_apply i
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const
  exact ⟨tendsto_comp_of_isCompact_of_subseq hK hp
      ((continuous_fst.matrix_mul (hcont_diag.comp continuous_snd)).matrix_mul
        continuous_fst.matrix_transpose)
      fun q hq θ hθ hsub ↦ (hsub_cov q hq θ hθ hsub).1,
    tendsto_comp_of_isCompact_of_subseq hK hp (hcont_diag.comp continuous_snd)
      fun q hq θ hθ hsub ↦ congrArg Matrix.diagonal (hsub_cov q hq θ hθ hsub).2.1,
    fun hrank ↦ tendsto_comp_of_isCompact_of_subseq hK hp
      (continuous_fst.matrix_mul continuous_fst.matrix_transpose)
      fun q hq θ hθ hsub ↦ (hsub_cov q hq θ hθ hsub).2.2 hrank⟩

private lemma isSupportedIn_range_of_factorLoadingMatrix {d m : ℕ}
    (U : Matrix (Fin d) (Fin m) ℝ) (lam : Fin m → ℝ) :
    isSupportedIn (LinearMap.range U.toEuclideanLin : Set (Euc d))
      (linearGaussianLaw (factorLoadingMatrix U lam)) := by
  let E : Submodule ℝ (Euc d) := LinearMap.range U.toEuclideanLin
  rw [isSupportedIn_iff, w2Measure_linearGaussianLaw_eq_map_stdGaussian,
    Measure.map_apply
      (factorLoadingMatrix U lam).toEuclideanLin.continuous_of_finiteDimensional.measurable
      E.isClosed_of_finiteDimensional.measurableSet]
  have hpre : (fun w : Euc m ↦ (factorLoadingMatrix U lam).toEuclideanLin w) ⁻¹'
      (E : Set (Euc d)) = Set.univ := Set.eq_univ_of_forall fun w ↦ by
    rw [Set.mem_preimage, factorLoadingMatrix_def, toEuclideanLin_mul_apply]; exact ⟨_, rfl⟩
  rw [hpre, measure_univ]

private lemma orthogonalProjW2_gaussianW2_zero {d m : ℕ} {U : Matrix (Fin d) (Fin m) ℝ}
    (hU : U.transpose * U = 1) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    orthogonalProjW2 (LinearMap.range U.toEuclideanLin) (gaussianW2 0 S) =
      gaussianW2 0 ((U * U.transpose) * S * (U * U.transpose).transpose) := by
  apply w2_ext
  rw [w2Measure_orthogonalProjW2, w2Measure_gaussianW2, w2Measure_gaussianW2]
  have hfn : (⇑(LinearMap.range U.toEuclideanLin).starProjection : Euc d → Euc d) =
      fun y ↦ (U * U.transpose).toEuclideanLin y + 0 := by
    ext y; rw [add_zero, starProjection_range_toEuclideanLin hU]
  rw [hfn, TauCeti.Probability.map_affine_multivariateGaussian 0 hS (U * U.transpose) 0]; simp

private lemma w2SecondMoment_noisyFactorLaw {d m : ℕ} {UStar : Matrix (Fin d) (Fin m) ℝ}
    (hUStar : UStar.transpose * UStar = 1) {lamStar : Fin m → ℝ}
    (hlamStar_nonneg : ∀ i, 0 ≤ lamStar i) (σ : ℝ) :
    w2SecondMoment (noisyFactorLaw (factorLoadingMatrix UStar lamStar) σ) =
      (∑ i : Fin m, lamStar i) + (d : ℝ) * σ ^ 2 := by
  rw [noisyFactorLaw_def, w2SecondMoment_gaussianW2_zero (posSemidef_noisyFactorCov _ σ),
    Matrix.trace_add, factorLoadingMatrix_mul_transpose UStar hlamStar_nonneg,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUStar, Matrix.one_mul, Matrix.trace_diagonal,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm (σ ^ 2) (d : ℝ)]

private lemma factorLoadingMatrix_add_sq_mul_transpose {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ)
    {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (σ : ℝ) :
    factorLoadingMatrix U (fun i ↦ lam i + σ ^ 2) *
      (factorLoadingMatrix U (fun i ↦ lam i + σ ^ 2)).transpose =
      factorLoadingMatrix U lam * (factorLoadingMatrix U lam).transpose +
        σ ^ 2 • (U * U.transpose) := by
  rw [factorLoadingMatrix_mul_transpose U (fun i ↦ add_nonneg (hlam i) (sq_nonneg σ)),
    factorLoadingMatrix_mul_transpose U hlam]
  ext i j
  simp [Matrix.mul_apply, Matrix.diagonal_apply, add_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc, mul_left_comm]

private lemma trace_proj_noisyFactorCov {d m : ℕ} {U UStar : Matrix (Fin d) (Fin m) ℝ}
    (hU : U.transpose * U = 1) {lamStar : Fin m → ℝ} (hlamStar_nonneg : ∀ i, 0 ≤ lamStar i)
    (σ : ℝ) :
    let E := LinearMap.range U.toEuclideanLin
    let Sν := factorLoadingMatrix UStar lamStar * (factorLoadingMatrix UStar lamStar).transpose +
      σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)
    Matrix.trace ((U * U.transpose) * Sν * (U * U.transpose).transpose) =
      (∑ i : Fin m, lamStar i *
        ‖E.starProjection (UStar.toEuclideanLin (EuclideanSpace.single i 1))‖ ^ 2) +
        (m : ℝ) * σ ^ 2 := by
  intro E Sν
  let P : Matrix (Fin d) (Fin d) ℝ := U * U.transpose
  have hPt : P.transpose = P := by dsimp [P]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP2 : P * P = P := by
    dsimp [P]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc U.transpose U U.transpose, hU,
      Matrix.one_mul]
  have htrP : Matrix.trace P = (m : ℝ) := by
    dsimp [P]; rw [Matrix.trace_mul_comm, hU, Matrix.trace_one, Fintype.card_fin]
  have hSν_eq : Sν = UStar * Matrix.diagonal lamStar * UStar.transpose +
      σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    dsimp [Sν]; rw [factorLoadingMatrix_mul_transpose UStar hlamStar_nonneg]
  change Matrix.trace (P * Sν * P.transpose) = _
  rw [hPt, Matrix.trace_mul_comm, ← Matrix.mul_assoc P P Sν, hP2, hSν_eq, Matrix.mul_add,
    Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htrP, smul_eq_mul,
    mul_comm (σ ^ 2) (m : ℝ)]
  congr 1
  rw [← Matrix.mul_assoc P (UStar * Matrix.diagonal lamStar) UStar.transpose,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc UStar.transpose P (UStar * Matrix.diagonal lamStar),
    ← Matrix.mul_assoc (UStar.transpose * P) UStar (Matrix.diagonal lamStar),
    Matrix.trace_mul_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul]; congr 1
  let v : Euc d := UStar.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))
  have hentry : (UStar.transpose * P * UStar) i i = ⟪v, P.toEuclideanLin v⟫ := by
    have h1 : ⟪v, P.toEuclideanLin v⟫ =
        ⟪EuclideanSpace.single i (1 : ℝ), (UStar.transpose * P * UStar).toEuclideanLin
          (EuclideanSpace.single i (1 : ℝ))⟫ := by
      dsimp [v]; rw [inner_toEuclideanLin_left UStar, ← toEuclideanLin_mul_apply,
        ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
    rw [h1, EuclideanSpace.inner_single_left]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have horth := Submodule.starProjection_inner_eq_zero v (E.starProjection v)
    (Submodule.starProjection_apply_mem E v)
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at horth
  rw [hentry, ← starProjection_range_toEuclideanLin hU v]; linarith

private lemma orthogonalProjW2_noisyFactorLaw_self {d m : ℕ} {UStar : Matrix (Fin d) (Fin m) ℝ}
    (hUStar : UStar.transpose * UStar = 1) {lamStar : Fin m → ℝ}
    (hlamStar_nonneg : ∀ i, 0 ≤ lamStar i) (σ : ℝ) :
    let EStar := LinearMap.range UStar.toEuclideanLin
    let ν := noisyFactorLaw (factorLoadingMatrix UStar lamStar) σ
    let μStar := linearGaussianLaw (factorLoadingMatrix UStar (fun i ↦ lamStar i + σ ^ 2))
    orthogonalProjW2 EStar ν = μStar ∧ w2Sq μStar ν = ((d : ℝ) - (m : ℝ)) * σ ^ 2 := by
  intro EStar ν μStar
  have hSν := posSemidef_noisyFactorCov (factorLoadingMatrix UStar lamStar) σ
  let PStar : Matrix (Fin d) (Fin d) ℝ := UStar * UStar.transpose
  let LStar := factorLoadingMatrix UStar lamStar
  have hPt : PStar.transpose = PStar := by
    dsimp [PStar]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPL : PStar * LStar = LStar := by
    dsimp [PStar, LStar]; rw [factorLoadingMatrix_def, ← Matrix.mul_assoc,
      Matrix.mul_assoc UStar UStar.transpose UStar, hUStar, Matrix.mul_one]
  have hPP : PStar * PStar = PStar := by
    dsimp [PStar]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc UStar.transpose UStar UStar.transpose,
      hUStar, Matrix.one_mul]
  have hcov_eq : PStar * (LStar * LStar.transpose + σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      PStar.transpose = factorLoadingMatrix UStar (fun i ↦ lamStar i + σ ^ 2) *
        (factorLoadingMatrix UStar (fun i ↦ lamStar i + σ ^ 2)).transpose := by
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc PStar LStar LStar.transpose, hPL,
      Matrix.mul_assoc LStar LStar.transpose PStar.transpose, ← Matrix.transpose_mul, hPL,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPt, hPP,
      factorLoadingMatrix_add_sq_mul_transpose UStar hlamStar_nonneg σ]
  have hproj_eq : orthogonalProjW2 EStar ν = μStar := by
    dsimp [ν, μStar]
    rw [noisyFactorLaw_def, orthogonalProjW2_gaussianW2_zero hUStar hSν, linearGaussianLaw_def,
      hcov_eq]
  refine ⟨hproj_eq, ?_⟩
  have hmom_μ : w2SecondMoment μStar = (∑ i : Fin m, lamStar i) + (m : ℝ) * σ ^ 2 := by
    rw [← w2Variance_eq_secondMoment_of_centered (isCentered_linearGaussianLaw _),
      w2Variance_factorLoadingMatrix hUStar (fun i ↦ add_nonneg (hlamStar_nonneg i) (sq_nonneg σ)),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpyth := w2SecondMoment_orthogonalProjW2_add_w2Sq EStar ν
  rw [hproj_eq, w2SecondMoment_noisyFactorLaw hUStar hlamStar_nonneg σ, hmom_μ] at hpyth
  linarith

/-- **Unique population KDR optimizer on `(PCAD)`** (Section 4.4, proof of Theorem `PCADthm`):
for $\nu = \mathcal{N}(0, U^* \Lambda^* (U^*)^\top + \sigma^2 I_d)$ with $\lambda_1^* \ge \dots
\ge \lambda_m^* > 0$, the unique solution to $\max_{\mu \in \mathcal{D} \cap \mathcal{M}_\nu^K}
\mathrm{Var}(\mu)$ is $\mu^* = \mathcal{N}(0, U^* (\Lambda^* + \sigma^2 I_m) (U^*)^\top)$. -/
theorem kdrOptSet_pcaGaussianDomain_noisyFactorLaw {d m : ℕ} {UStar : Matrix (Fin d) (Fin m) ℝ}
    (hUStar : UStar.transpose * UStar = 1) {lamStar : Fin m → ℝ}
    (hlamStar_anti : Antitone lamStar) (hlamStar_pos : ∀ i, 0 < lamStar i) (σ : ℝ) :
    kdrOptSet (pcaGaussianDomain d m)
      (noisyFactorLaw (factorLoadingMatrix UStar lamStar) σ) Set.univ =
      {linearGaussianLaw (factorLoadingMatrix UStar (fun i ↦ lamStar i + σ ^ 2))} := by
  let ν := noisyFactorLaw (factorLoadingMatrix UStar lamStar) σ
  let μStar := linearGaussianLaw (factorLoadingMatrix UStar (fun i ↦ lamStar i + σ ^ 2))
  have hlamStar_nonneg : ∀ i, 0 ≤ lamStar i := fun i ↦ (hlamStar_pos i).le
  have hμStar_mem : μStar ∈ pcaGaussianDomain d m :=
    mem_pcaGaussianDomain_iff.mpr ⟨UStar, fun i ↦ lamStar i + σ ^ 2, hUStar,
      fun i j hij ↦ by linarith [hlamStar_anti hij],
      fun i ↦ add_nonneg (hlamStar_nonneg i) (sq_nonneg σ), rfl⟩
  obtain ⟨hproj_star, hw_star⟩ := orthogonalProjW2_noisyFactorLaw_self hUStar hlamStar_nonneg σ
  have hmom_ν := w2SecondMoment_noisyFactorLaw hUStar hlamStar_nonneg σ
  have hw_proj_eq : ∀ {U : Matrix (Fin d) (Fin m) ℝ}, U.transpose * U = 1 →
      let E := LinearMap.range U.toEuclideanLin
      w2Sq (orthogonalProjW2 E ν) ν = w2Sq μStar ν + ∑ i : Fin m, lamStar i *
        ‖UStar.toEuclideanLin (EuclideanSpace.single i 1) -
          E.starProjection (UStar.toEuclideanLin (EuclideanSpace.single i 1))‖ ^ 2 := by
    intro U hU E
    have hpyth := w2SecondMoment_orthogonalProjW2_add_w2Sq E ν
    have hSν := posSemidef_noisyFactorCov (factorLoadingMatrix UStar lamStar) σ
    have hPS : ((U * U.transpose) * (factorLoadingMatrix UStar lamStar *
        (factorLoadingMatrix UStar lamStar).transpose + σ ^ 2 • 1) *
        (U * U.transpose).transpose).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hSν.mul_mul_conjTranspose_same (U * U.transpose)
    have hmom_E : w2SecondMoment (orthogonalProjW2 E ν) =
        (∑ i : Fin m, lamStar i *
          ‖E.starProjection (UStar.toEuclideanLin (EuclideanSpace.single i 1))‖ ^ 2) +
          (m : ℝ) * σ ^ 2 := by
      dsimp [E, ν]
      rw [noisyFactorLaw_def, orthogonalProjW2_gaussianW2_zero hU hSν,
        w2SecondMoment_gaussianW2_zero hPS]
      exact trace_proj_noisyFactorCov hU hlamStar_nonneg σ
    have hsum_diff : (∑ i : Fin m, lamStar i) - (∑ i : Fin m, lamStar i *
        ‖E.starProjection (UStar.toEuclideanLin (EuclideanSpace.single i 1))‖ ^ 2) =
        ∑ i : Fin m, lamStar i *
          ‖UStar.toEuclideanLin (EuclideanSpace.single i 1) -
            E.starProjection (UStar.toEuclideanLin (EuclideanSpace.single i 1))‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let v := UStar.toEuclideanLin (EuclideanSpace.single i 1)
      have hv1 : ‖v‖ ^ 2 = 1 := by
        dsimp [v]; rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left,
          transpose_toEuclideanLin_apply_self hUStar]; simp
      have hn := norm_sq_eq_starProjection_add E v
      rw [hv1] at hn
      have hb : 1 - ‖E.starProjection v‖ ^ 2 = ‖v - E.starProjection v‖ ^ 2 := by linarith
      calc lamStar i - lamStar i * ‖E.starProjection v‖ ^ 2
          = lamStar i * (1 - ‖E.starProjection v‖ ^ 2) := by ring
        _ = lamStar i * ‖v - E.starProjection v‖ ^ 2 := by rw [hb]
    linarith
  rw [kdrOptSet_pcaGaussianDomain_eq_relaxedOptSet (isCentered_noisyFactorLaw _ σ)]
  ext μ; rw [mem_relaxedOptSet_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hμD, hmin⟩
    have hle_star : w2Sq μ ν ≤ w2Sq μStar ν := hmin μStar hμStar_mem
    obtain ⟨U, lam, hU, _, _, rfl⟩ := mem_pcaGaussianDomain_iff.mp hμD
    have hsupp := isSupportedIn_range_of_factorLoadingMatrix U lam
    have hle_proj := w2Sq_orthogonalProjW2_le_of_isSupportedIn (ν := ν) hsupp
    have hid := hw_proj_eq hU
    have hsum_zero : ∑ i : Fin m, lamStar i *
        ‖UStar.toEuclideanLin (EuclideanSpace.single i 1) -
          (LinearMap.range U.toEuclideanLin).starProjection
            (UStar.toEuclideanLin (EuclideanSpace.single i 1))‖ ^ 2 = 0 := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hlamStar_nonneg i)
        (sq_nonneg ‖UStar.toEuclideanLin (EuclideanSpace.single i 1) -
          (LinearMap.range U.toEuclideanLin).starProjection
            (UStar.toEuclideanLin (EuclideanSpace.single i 1))‖)]
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hlamStar_nonneg i) (sq_nonneg _)).mp hsum_zero
    have hsub_le : LinearMap.range UStar.toEuclideanLin ≤ LinearMap.range U.toEuclideanLin := by
      rintro y ⟨z, rfl⟩
      rw [show z = ∑ i : Fin m, z.ofLp i • EuclideanSpace.single i (1 : ℝ) by
        ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]; refine Submodule.smul_mem _ (z.ofLp i) ?_
      have hnorm0 := (mul_eq_zero.mp (hall_zero i (Finset.mem_univ i))).resolve_left
        (hlamStar_pos i).ne'
      rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))]
      exact Submodule.starProjection_apply_mem _ _
    have hE_eq : LinearMap.range UStar.toEuclideanLin = LinearMap.range U.toEuclideanLin :=
      Submodule.eq_of_le_of_finrank_eq hsub_le
        ((finrank_range_toEuclideanLin hUStar).trans (finrank_range_toEuclideanLin hU).symm)
    rw [eq_orthogonalProjW2_of_isSupportedIn_of_w2Sq_le hsupp (by linarith), ← hE_eq, hproj_star]
  · rintro rfl
    refine ⟨hμStar_mem, fun ξ hξ ↦ ?_⟩
    obtain ⟨U, lam, hU, _, _, rfl⟩ := mem_pcaGaussianDomain_iff.mp hξ
    have hle_proj := w2Sq_orthogonalProjW2_le_of_isSupportedIn (ν := ν)
      (isSupportedIn_range_of_factorLoadingMatrix U lam)
    linarith [hw_proj_eq hU, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg (hlamStar_nonneg i) (sq_nonneg
        ‖UStar.toEuclideanLin (EuclideanSpace.single i 1) -
          (LinearMap.range U.toEuclideanLin).starProjection
            (UStar.toEuclideanLin (EuclideanSpace.single i 1))‖)]

/-- Residual noise variance estimator
$\sigma_n^2 := \frac{1}{d - m} \int \|y - U U^\top y\|^2 \, d\nu(y)$. -/
def pcaNoiseVarEstimator {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ) (ν : W2Space d) : ℝ :=
  (1 / ((d : ℝ) - (m : ℝ))) *
    ∫ y : Euc d, ‖y - (U * U.transpose).toEuclideanLin y‖ ^ 2 ∂(w2Measure ν)

theorem pcaNoiseVarEstimator_def {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ) (ν : W2Space d) :
    pcaNoiseVarEstimator U ν = (1 / ((d : ℝ) - (m : ℝ))) *
      ∫ y : Euc d, ‖y - (U * U.transpose).toEuclideanLin y‖ ^ 2 ∂(w2Measure ν) := by rfl

@[simp, grind =]
theorem pcaNoiseVarEstimator_apply {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ) (ν : W2Space d) :
    pcaNoiseVarEstimator U ν = (1 / ((d : ℝ) - (m : ℝ))) *
      ∫ y : Euc d, ‖y - (U * U.transpose).toEuclideanLin y‖ ^ 2 ∂(w2Measure ν) := by rfl

/-- At the population parameters $(U^*, \nu)$, the noise variance estimator equals $\sigma^2$. -/
theorem pcaNoiseVarEstimator_noisyFactorLaw {d m : ℕ} (hmd : m < d)
    {UStar : Matrix (Fin d) (Fin m) ℝ} (hUStar : UStar.transpose * UStar = 1)
    {lamStar : Fin m → ℝ} (hlamStar_nonneg : ∀ i, 0 ≤ lamStar i) (σ : ℝ) :
    pcaNoiseVarEstimator UStar (noisyFactorLaw (factorLoadingMatrix UStar lamStar) σ) = σ ^ 2 :=
  by
  obtain ⟨hproj, hw⟩ := orthogonalProjW2_noisyFactorLaw_self hUStar hlamStar_nonneg σ
  have h1 := w2Sq_orthogonalProjW2_eq_integral (LinearMap.range UStar.toEuclideanLin)
    (noisyFactorLaw (factorLoadingMatrix UStar lamStar) σ)
  rw [hproj, hw] at h1
  have hint_eq : ∫ y : Euc d, ‖y - (UStar * UStar.transpose).toEuclideanLin y‖ ^ 2
      ∂(w2Measure (noisyFactorLaw (factorLoadingMatrix UStar lamStar) σ)) =
      ((d : ℝ) - (m : ℝ)) * σ ^ 2 :=
    (integral_congr_ae (.of_forall fun y ↦ by
      change ‖y - (UStar * UStar.transpose).toEuclideanLin y‖ ^ 2 =
        ‖y - (LinearMap.range UStar.toEuclideanLin).starProjection y‖ ^ 2
      rw [← starProjection_range_toEuclideanLin hUStar])).trans h1.symm
  have hsub_ne : (d : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hmd).ne'
  rw [pcaNoiseVarEstimator_apply, hint_eq]; field_simp [hsub_ne]

private lemma integral_inner_toEuclideanLin_eq_sum {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (ν : W2Space d) :
    ∫ y : Euc d, ⟪y, P.toEuclideanLin y⟫ ∂(w2Measure ν) =
      ∑ i : Fin d, ∑ j : Fin d, P i j * ∫ y : Euc d, y.ofLp i * y.ofLp j ∂(w2Measure ν) := by
  have hfn : (fun y : Euc d ↦ ⟪y, P.toEuclideanLin y⟫) =
      fun y : Euc d ↦ ∑ i : Fin d, ∑ j : Fin d, P i j * (y.ofLp i * y.ofLp j) := by
    ext y; rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun y : Euc d ↦ y.ofLp i * y.ofLp j) (w2Measure ν) := fun i j ↦
    (w2Measure_integrable_norm_sq ν).mono'
      (((EuclideanSpace.proj i).continuous).mul
        ((EuclideanSpace.proj j).continuous)).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (PiLp.norm_apply_le y i) (PiLp.norm_apply_le y j) (abs_nonneg _)
          (norm_nonneg _))
  rw [hfn, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hint_ij i j).const_mul (P i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint_ij i j).const_mul (P i j)]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (P i j) _

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_pcaNoiseVarEstimator {d m : ℕ} (_hmd : m < d)
    {Us : ℕ → Matrix (Fin d) (Fin m) ℝ} (hUs : ∀ n, (Us n).transpose * Us n = 1)
    {UStar : Matrix (Fin d) (Fin m) ℝ} (hUStar : UStar.transpose * UStar = 1)
    {νs : ℕ → W2Space d} {ν : W2Space d} (hνlim : Tendsto νs atTop (𝓝 ν))
    (hPlim : Tendsto (fun n ↦ Us n * (Us n).transpose) atTop (𝓝 (UStar * UStar.transpose))) :
    Tendsto (fun n ↦ pcaNoiseVarEstimator (Us n) (νs n)) atTop
      (𝓝 (pcaNoiseVarEstimator UStar ν)) := by
  have hid_res : ∀ {U : Matrix (Fin d) (Fin m) ℝ}, U.transpose * U = 1 → ∀ η : W2Space d,
      ∫ y : Euc d, ‖y - (U * U.transpose).toEuclideanLin y‖ ^ 2 ∂(w2Measure η) =
        w2SecondMoment η -
          ∫ y : Euc d, ⟪y, (U * U.transpose).toEuclideanLin y⟫ ∂(w2Measure η) := by
    intro U hU η; let E := LinearMap.range U.toEuclideanLin
    have hpt : ∀ y : Euc d, ‖y - (U * U.transpose).toEuclideanLin y‖ ^ 2 =
        ‖y‖ ^ 2 - ⟪y, (U * U.transpose).toEuclideanLin y⟫ := fun y ↦ by
      rw [← starProjection_range_toEuclideanLin hU]
      have horth := Submodule.starProjection_inner_eq_zero y (E.starProjection y)
        (Submodule.starProjection_apply_mem E y)
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at horth
      linarith [norm_sq_eq_starProjection_add E y]
    have hint_in : Integrable (fun y : Euc d ↦ ⟪y, (U * U.transpose).toEuclideanLin y⟫)
        (w2Measure η) := by
      have heq : (fun y : Euc d ↦ ⟪y, (U * U.transpose).toEuclideanLin y⟫) =
          fun y ↦ ‖y‖ ^ 2 - ‖y - E.starProjection y‖ ^ 2 :=
        funext fun y ↦ by
          have := hpt y
          dsimp only [E]
          rw [← starProjection_range_toEuclideanLin hU y] at this ⊢
          linarith
      rw [heq]
      exact (w2Measure_integrable_norm_sq η).sub (integrable_norm_sub_starProjection_sq E η)
    rw [integral_congr_ae (.of_forall hpt), integral_sub (w2Measure_integrable_norm_sq η) hint_in,
      w2SecondMoment_apply]
  have hij_lim : ∀ i j : Fin d,
      Tendsto (fun n ↦ ∫ y : Euc d, y.ofLp i * y.ofLp j ∂(w2Measure (νs n))) atTop
        (𝓝 (∫ y : Euc d, y.ofLp i * y.ofLp j ∂(w2Measure ν))) := fun i j ↦ by
    have hcont : Continuous (fun y : Euc d ↦ y.ofLp i * y.ofLp j) :=
      ((EuclideanSpace.proj i).continuous).mul ((EuclideanSpace.proj j).continuous)
    have hgrowth : ∀ y : Euc d, ‖y.ofLp i * y.ofLp j‖ ≤ (1 : ℝ) * (1 + dist y 0 ^ (2 : ℝ)) :=
      fun y ↦ by
        rw [one_mul, Real.norm_eq_abs, abs_mul, dist_zero_right, Real.rpow_two]
        linarith [show |y.ofLp i| * |y.ofLp j| ≤ ‖y‖ ^ 2 by
          rw [sq]; exact mul_le_mul (PiLp.norm_apply_le y i) (PiLp.norm_apply_le y j)
            (abs_nonneg _) (norm_nonneg _)]
    simpa [w2Measure_def] using
      MeasureTheory.tendsto_integral_of_tendsto_wassersteinSpace (p := 2) ENNReal.ofNat_ne_top
        hνlim (0 : Euc d) (q := 2) (C := 1) (by norm_num) (by norm_num) hcont hgrowth
  have hinner_lim : Tendsto
      (fun n ↦ ∫ y : Euc d, ⟪y, (Us n * (Us n).transpose).toEuclideanLin y⟫ ∂(w2Measure (νs n)))
      atTop (𝓝 (∫ y : Euc d, ⟪y, (UStar * UStar.transpose).toEuclideanLin y⟫ ∂(w2Measure ν))) :=
    by
    simp_rw [integral_inner_toEuclideanLin_eq_sum]
    refine tendsto_sum_finset Finset.univ fun i _ ↦ tendsto_sum_finset Finset.univ fun j _ ↦ ?_
    have hcont_ij : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) := by fun_prop
    exact ((hcont_ij.continuousAt.tendsto).comp hPlim).mul (hij_lim i j)
  have hres_lim : Tendsto
      (fun n ↦ ∫ y : Euc d, ‖y - (Us n * (Us n).transpose).toEuclideanLin y‖ ^ 2
        ∂(w2Measure (νs n))) atTop
      (𝓝 (∫ y : Euc d, ‖y - (UStar * UStar.transpose).toEuclideanLin y‖ ^ 2 ∂(w2Measure ν))) :=
    by
    simp_rw [fun n ↦ hid_res (hUs n) (νs n), hid_res hUStar ν]
    exact ((continuous_w2SecondMoment.continuousAt.tendsto).comp hνlim).sub hinner_lim
  simp_rw [pcaNoiseVarEstimator_apply]
  exact hres_lim.const_mul (1 / ((d : ℝ) - (m : ℝ)))

/-- **Consistent PCA and noise recovery under Kantorovich dominance** (Section 4.4, Theorem
`PCADthm`): as centered laws $\nu_n \to \nu = \mathcal{L}(L^* W + R)$ in $\mathcal{W}_2$ with
$m < d$, $\mathcal{D} \cap \mathcal{M}_{\nu_n}^K$ (and the KDR optimizer set) is nonempty for all
$n$, and any sequence of KDR variance maximizers $\mu_{L_n}$ with $L_n = U_n \Lambda_n^{1/2}$
satisfies $L_n L_n^\top - \sigma_n^2 U_n U_n^\top \to L^* (L^*)^\top$ and $\sigma_n^2 \to
\sigma^2$. -/
theorem pcaGaussian_kdr_recovery {d m : ℕ} (hmd : m < d)
    {UStar : Matrix (Fin d) (Fin m) ℝ} (hUStar : UStar.transpose * UStar = 1)
    {lamStar : Fin m → ℝ} (hlamStar_anti : Antitone lamStar)
    (hlamStar_pos : ∀ i, 0 < lamStar i) (σ : ℝ)
    {νs : ℕ → W2Space d} (hνs : ∀ n, isCentered (νs n))
    (hνlim : Tendsto νs atTop (𝓝 (noisyFactorLaw (factorLoadingMatrix UStar lamStar) σ))) :
    let LStar := factorLoadingMatrix UStar lamStar
    (∀ n, (pcaGaussianDomain d m ∩ kdrSublevel (νs n)).Nonempty) ∧
    (∀ n, (kdrOptSet (pcaGaussianDomain d m) (νs n) Set.univ).Nonempty) ∧
    ∀ (Us : ℕ → Matrix (Fin d) (Fin m) ℝ) (lams : ℕ → Fin m → ℝ),
      (∀ n, (Us n).transpose * Us n = 1) → (∀ n, Antitone (lams n)) →
      (∀ n i, 0 ≤ lams n i) →
      (∀ n, linearGaussianLaw (factorLoadingMatrix (Us n) (lams n)) ∈
        kdrOptSet (pcaGaussianDomain d m) (νs n) Set.univ) →
      Tendsto (fun n ↦ linearGaussianLaw (factorLoadingMatrix (Us n) (lams n))) atTop
        (𝓝 (linearGaussianLaw (factorLoadingMatrix UStar (fun i ↦ lamStar i + σ ^ 2)))) ∧
      Tendsto (fun n ↦
          factorLoadingMatrix (Us n) (lams n) * (factorLoadingMatrix (Us n) (lams n)).transpose -
            pcaNoiseVarEstimator (Us n) (νs n) • (Us n * (Us n).transpose))
        atTop (𝓝 (LStar * LStar.transpose)) ∧
      Tendsto (fun n ↦ pcaNoiseVarEstimator (Us n) (νs n)) atTop (𝓝 (σ ^ 2)) := by
  intro LStar
  let ν := noisyFactorLaw LStar σ
  let lamTarget : Fin m → ℝ := fun i ↦ lamStar i + σ ^ 2
  let μStar := linearGaussianLaw (factorLoadingMatrix UStar lamTarget)
  have hlamStar_nonneg : ∀ i, 0 ≤ lamStar i := fun i ↦ (hlamStar_pos i).le
  have hlamTarget_anti : Antitone lamTarget := fun i j hij ↦ by
    dsimp [lamTarget]; linarith [hlamStar_anti hij]
  have hlamTarget_pos : ∀ i, 0 < lamTarget i :=
    fun i ↦ add_pos_of_pos_of_nonneg (hlamStar_pos i) (sq_nonneg σ)
  have hlamTarget_nonneg : ∀ i, 0 ≤ lamTarget i := fun i ↦ (hlamTarget_pos i).le
  have hne : ∀ n, (pcaGaussianDomain d m ∩ kdrSublevel (νs n)).Nonempty := fun n ↦
    ⟨diracW2 0, diracW2_zero_mem_pcaGaussianDomain hmd.le,
      mem_kdrSublevel_iff.mpr (kdr_of_convexOrder (convexOrder_diracW2_zero (hνs n)))⟩
  have hopt_ne : ∀ n, (kdrOptSet (pcaGaussianDomain d m) (νs n) Set.univ).Nonempty := fun n ↦ by
    obtain ⟨η, ⟨hηD, hηK⟩, hmax⟩ :=
      (isCompact_pcaGaussianDomain_inter_kdrSublevel (hνs n)).exists_isMaxOn (hne n)
        continuous_w2Variance.continuousOn
    exact ⟨η, mem_kdrOptSet_iff.mpr ⟨hηD, by rw [isSupportedIn_iff]; simp,
      mem_kdrSublevel_iff.mp hηK, fun ξ hξD _ hξK ↦ hmax ⟨hξD, mem_kdrSublevel_iff.mpr hξK⟩⟩⟩
  refine ⟨hne, hopt_ne, fun Us lams hUs hlams_anti hlams_nonneg hμs ↦ ?_⟩
  let μs : ℕ → W2Space d := fun n ↦ linearGaussianLaw (factorLoadingMatrix (Us n) (lams n))
  obtain ⟨δ, hδ⟩ := ((continuous_w2SecondMoment.continuousAt.tendsto).comp hνlim).bddAbove_range
  let K : Set (W2Space d) := pcaGaussianDomain d m ∩ {η | w2Variance η ≤ δ}
  have hK : IsCompact K := isCompact_pcaGaussianDomain_inter_variance_le d m δ
  have hμs_K : ∀ n, μs n ∈ K := fun n ↦ by
    obtain ⟨hD, _, hK_n, _⟩ := mem_kdrOptSet_iff.mp (hμs n)
    refine ⟨hD, ?_⟩
    rw [Set.mem_ofPred,
      w2Variance_eq_secondMoment_of_centered (isCentered_of_mem_pcaGaussianDomain hD)]
    exact (secondMoment_le_of_kdr (hνs n) hK_n).trans (hδ (Set.mem_range_self n))
  have hD_app : IsApproachableFromInterior (pcaGaussianDomain d m) ν :=
    isApproachableFromInterior_of_isClosedUnderContractions
      (isClosedUnderContractions_of_isCone (isCone_pcaGaussianDomain d m))
      (isCentered_noisyFactorLaw LStar σ)
  have hμ_lim : Tendsto μs atTop (𝓝 μStar) := by
    refine tendsto_comp_of_isCompact_of_subseq hK hμs_K continuous_id fun q _ θ hθ hsub ↦ ?_
    have hq_opt : q ∈ kdrOptSet (pcaGaussianDomain d m) ν Set.univ :=
      kdrOptSet_stability_univ (isClosed_pcaGaussianDomain d m) hD_app
        (hνlim.comp hθ.tendsto_atTop) (fun k ↦ hμs (θ k)) hsub
    rwa [kdrOptSet_pcaGaussianDomain_noisyFactorLaw hUStar hlamStar_anti hlamStar_pos σ,
      Set.mem_singleton_iff] at hq_opt
  obtain ⟨hcov_lim, _, hproj_lim⟩ := pcaGaussian_tendsto_parameters hUs hlams_anti hlams_nonneg
    hUStar hlamTarget_anti hlamTarget_nonneg hμ_lim
  have hPlim : Tendsto (fun n ↦ Us n * (Us n).transpose) atTop (𝓝 (UStar * UStar.transpose)) :=
    hproj_lim ((rank_diagonal_eq_iff_forall_pos hlamTarget_nonneg).mpr hlamTarget_pos)
  have hσ_lim : Tendsto (fun n ↦ pcaNoiseVarEstimator (Us n) (νs n)) atTop (𝓝 (σ ^ 2)) := by
    have h := tendsto_pcaNoiseVarEstimator hmd hUs hUStar hνlim hPlim
    rwa [pcaNoiseVarEstimator_noisyFactorLaw hmd hUStar hlamStar_nonneg σ] at h
  refine ⟨hμ_lim, ?_, hσ_lim⟩
  simp_rw [fun n ↦ factorLoadingMatrix_mul_transpose (Us n) (hlams_nonneg n)]
  have htarget_eq : UStar * Matrix.diagonal lamTarget * UStar.transpose -
      σ ^ 2 • (UStar * UStar.transpose) = LStar * LStar.transpose := by
    rw [← factorLoadingMatrix_mul_transpose UStar hlamTarget_nonneg,
      factorLoadingMatrix_add_sq_mul_transpose UStar hlamStar_nonneg σ, add_sub_cancel_right]
  rw [← htarget_eq]
  exact hcov_lim.sub (hσ_lim.smul hPlim)

end FactorRecovery

end Papers.arxiv_2502_02925
