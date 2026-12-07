module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Information-Theoretic Security via Euclidean
   Geometry", arXiv:2510.13661 (v2), https://arxiv.org/abs/2510.13661. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13661.CommutingChannels
public import Papers.arxiv_2510_13661.ContractionCoefficients

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Binary-Input Channels and the Binary Symmetric Wiretap Channel (BSWC)

Formalization of the binary-input channel reduction and the complete Binary Symmetric Wiretap
Channel (BSWC) case study for Emmanouil M. Athanasakos, Nicholas Kalouptsidis, and Hariprasad
Manjunath, *Local Information-Theoretic Security via Euclidean Geometry* (`arXiv:2510.13661v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13661.standardLocalContractionCoeff_eq_maxEigOnPerturb`:
  exact equality between the standard local contraction coefficient $\eta_{\mathrm{loc}}$ and the
  largest perturbation-subspace eigenvalue $\lambda_{\max}^{\perp}(V)$.
- `Papers.arxiv_2510_13661.finrank_perturbationSubspace_of_card_two`,
  `Papers.arxiv_2510_13661.lpInterVertices_eq_empty_of_subsingleton`,
  `Papers.arxiv_2510_13661.commute_of_isHermitian_of_card_two`,
  `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_eq_min_of_card_two`:
  one-dimensional perturbation geometry, automatic commutativity of symmetric channel Gram matrices
  fixing $\sqrt{P_X}$, collapse of the interior LP regime, and lower-envelope capacity formula for
  general binary-input channels ($|\mathcal{X}| = 2$).
- `Papers.arxiv_2510_13661.toReal_uniformFintype_bool`,
  `Papers.arxiv_2510_13661.pMin_uniformFintype_bool`,
  `Papers.arxiv_2510_13661.sqrtVec_uniformFintype_bool_apply`,
  `Papers.arxiv_2510_13661.finrank_perturbationSubspace_bool`,
  `Papers.arxiv_2510_13661.bswcPerturbVec`,
  `Papers.arxiv_2510_13661.eq_dotProduct_smul_bswcPerturbVec`:
  uniform binary input distribution geometry and orthonormal perturbation basis vector
  $\boldsymbol{\tau}$.
- `Papers.arxiv_2510_13661.channelOutputPMF_uniform_bsc`,
  `Papers.arxiv_2510_13661.dtm_uniform_bsc_apply`,
  `Papers.arxiv_2510_13661.dtm_uniform_bsc_mulVec_bswcPerturbVec`,
  `Papers.arxiv_2510_13661.dtmGram_uniform_bsc_mulVec_bswcPerturbVec`,
  `Papers.arxiv_2510_13661.dtmGram_uniform_bsc_commute`,
  `Papers.arxiv_2510_13661.isPosDefOnPerturb_uniform_bsc_iff`,
  `Papers.arxiv_2510_13661.maxEigOnPerturb_uniform_bsc`,
  `Papers.arxiv_2510_13661.secretLocalContractionCoeff_uniform_bsc`,
  `Papers.arxiv_2510_13661.maxGenEigOnPerturb_uniform_bsc`,
  `Papers.arxiv_2510_13661.secret_contraction_bounds_uniform_bsc`:
  BSWC Divergence Transfer Matrix, Gram eigenvalues $(1 - 2p)^2$ and $(1 - 2q)^2$, commutativity,
  positive-definiteness characterization $q \neq 1/2$, local contraction coefficients, and global
  contraction bounds $[\eta_{\mathrm{loc}}^{\mathrm{sec}}, 4\eta_{\mathrm{loc}}^{\mathrm{sec}}]$.
- `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_uniform_bsc`,
  `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_uniform_bsc_eq_min`:
  piecewise closed-form approximate local secrecy capacity for all $p, q \in [0, 1]$ (including
  pure-noise $q = 1/2$) and lower-envelope formula $\min(C_{R\text{-dom}}, C_{\Theta\text{-dom}})$.
- `Papers.arxiv_2510_13661.perturb_eq_zero_of_perfect_secrecy_uniform_bsc`,
  `Papers.arxiv_2510_13661.eitObjective_eq_zero_of_perfect_secrecy_uniform_bsc`,
  `Papers.arxiv_2510_13661.eitOptValue_perfect_secrecy_uniform_bsc_of_ne_half`,
  `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_zero_leakage_uniform_bsc_of_ne_half`,
  `Papers.arxiv_2510_13661.quad_dtmGram_uniform_bsc_eq_zero_of_eq_half`,
  `Papers.arxiv_2510_13661.eitOptValue_perfect_secrecy_uniform_bsc_of_eq_half`,
  `Papers.arxiv_2510_13661.eitOptValue_perfect_secrecy_uniform_bsc_pos_of_eq_half`,
  `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_zero_leakage_uniform_bsc_of_eq_half`:
  perfect local secrecy ($\Theta' = 0$) dichotomy between a competent eavesdropper ($q \neq 1/2$)
  and a pure-noise eavesdropper ($q = 1/2$).
- `Papers.arxiv_2510_13661.bswcOptMultipliers`,
  `Papers.arxiv_2510_13661.isSDPDualFeasible_bswcOptMultipliers`,
  `Papers.arxiv_2510_13661.bswcOptMultipliers_dual_obj_eq_approxLocalSecrecyCapacity`,
  `Papers.arxiv_2510_13661.bswcOptMultipliers_kkt_overlap`,
  `Papers.arxiv_2510_13661.bswcOptMultipliers_kkt_stationarity`:
  explicit optimal Lagrange multipliers $(\rho^*, \nu^*)$, dual optimality, active-mode overlap
  $\rho^* + \nu^* (1 - 2q)^2 = (1 - 2p)^2$, and KKT stationarity.

## Source correspondence

- Section VI-B (`subsec:binary_channels`, `ath_SIC_EIT_v12.tex:982-1039`) and Appendix I
  (`app:bswc_details`, `eq:app_lambda_v_bswc_final`, `eq:app_lambda_lambda_bswc_final`,
  `eq:clic_bswc_formula_appendix_final`, `ath_SIC_EIT_v12.tex:1736-1773`).
- Section VII-A (`eq:eta_loc_standard`, `ath_SIC_EIT_v12.tex:1051-1054`):
  `standardLocalContractionCoeff_eq_maxEigOnPerturb`.
- Section VII-D (Lemma 15 `lem:glo_ge_loc_sec_final` BSWC specialization,
  `ath_SIC_EIT_v12.tex:1164-1171`): `secret_contraction_bounds_uniform_bsc`.

## Formalization notes

None in this module; see `Papers/arxiv_2510_13661/README.md` (`## Formalization Notes` and
`## Refuted Key Results`) for paper-wide notes.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace
open InformationTheory Matrix Set

namespace Papers.arxiv_2510_13661

/-! ### 1. Standard Local Contraction Bridge and General Binary-Input Channels -/

section GeneralBinaryInput

variable {U X : Type*}

/-- For any symmetric matrix `V`, the standard local contraction coefficient equals the largest
eigenvalue of `V` restricted to the valid perturbation subspace $\mathcal{S}^{\perp}$. -/
theorem standardLocalContractionCoeff_eq_maxEigOnPerturb [Fintype X] (pX : PMF X)
    {V : Matrix X X ℝ} (hV : V.IsHermitian) :
    standardLocalContractionCoeff pX V = maxEigOnPerturb pX V := by
  classical
  have h1pos : IsPosDefOnPerturb pX (1 : Matrix X X ℝ) := fun L _ hLne ↦ by
    rw [Matrix.one_mulVec]
    have hnn : 0 ≤ L ⬝ᵥ L := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    refine lt_of_le_of_ne hnn fun h0 ↦ hLne (funext fun x ↦ mul_self_eq_zero.mp ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (L i)).mp h0.symm x
      (Finset.mem_univ x)
  rw [standardLocalContractionCoeff_eq_secretLocalContractionCoeff_one,
    secretLocalContractionCoeff_eq_maxGenEigOnPerturb hV Matrix.isHermitian_one h1pos,
    maxEigOnPerturb_def, maxGenEigOnPerturb_def]
  simp only [isGenEigenOnPerturb_iff, Matrix.one_mulVec]

/-- For any binary input alphabet (`Fintype.card X = 2`), the valid perturbation subspace
$\mathcal{S}^{\perp}$ is one-dimensional. -/
theorem finrank_perturbationSubspace_of_card_two [Fintype X] (hX : Fintype.card X = 2)
    (pX : PMF X) : Module.finrank ℝ (perturbationSubspace pX) = 1 := by
  rw [finrank_perturbationSubspace, hX]

/-- Over a subsingleton eigenmode index type (such as `Fin 1`), there are no distinct non-parallel
active constraint pairs, so `lpInterVertices a b` is empty. -/
theorem lpInterVertices_eq_empty_of_subsingleton {ι : Type*} [Subsingleton ι] (a b : ι → ℝ) :
    lpInterVertices a b = ∅ := by
  ext p
  simp only [mem_lpInterVertices_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun j k ⟨hne, _⟩ ↦ hne (congr_arg a (Subsingleton.elim j k))

private lemma dotProduct_mulVec_comm_of_herm [Fintype X] {A : Matrix X X ℝ} (hA : A.IsHermitian)
    (v w : X → ℝ) : v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
  have hT : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hT]

/-- On any binary alphabet (`Fintype.card X = 2`), two real symmetric matrices `V` and `Λ` that
both fix the unit reference vector `sqrtVec pX` automatically commute (`V * Λ = Λ * V`), since
their orthogonal complement $\mathcal{S}^{\perp}$ is one-dimensional. -/
theorem commute_of_isHermitian_of_card_two [Fintype X] (hX : Fintype.card X = 2) (pX : PMF X)
    {V Λ : Matrix X X ℝ} (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hV_eig : V *ᵥ sqrtVec pX = sqrtVec pX) (hΛ_eig : Λ *ᵥ sqrtVec pX = sqrtVec pX) :
    V * Λ = Λ * V := by
  classical
  let b : OrthonormalBasis (Fin 1) ℝ (perturbationSubspace pX) :=
    (stdOrthonormalBasis ℝ (perturbationSubspace pX)).reindex
      (finCongr (finrank_perturbationSubspace_of_card_two hX pX))
  let e₀ : X → ℝ := (b 0 : EuclideanSpace ℝ X).ofLp
  have he₀_orth : e₀ ⬝ᵥ sqrtVec pX = 0 := (mem_perturbationSubspace_iff pX _).mp (b 0).2
  have hspan : ∀ w : X → ℝ, w ⬝ᵥ sqrtVec pX = 0 → w = (w ⬝ᵥ e₀) • e₀ := fun w hw ↦ by
    let u : perturbationSubspace pX := ⟨WithLp.toLp 2 w, (mem_perturbationSubspace_iff pX _).mpr hw⟩
    have hu := congr_arg (fun y : perturbationSubspace pX ↦ (y : EuclideanSpace ℝ X).ofLp)
      (b.sum_repr' u)
    have hc : inner ℝ (b 0) u = w ⬝ᵥ e₀ := by
      change inner ℝ (b 0 : EuclideanSpace ℝ X) (WithLp.toLp 2 w) = w ⬝ᵥ e₀
      simp [e₀, EuclideanSpace.inner_eq_star_dotProduct]
    rw [Fin.sum_univ_one, hc] at hu
    simpa [u, e₀] using hu.symm
  set dV₀ : ℝ := (V *ᵥ e₀) ⬝ᵥ e₀
  set dΛ₀ : ℝ := (Λ *ᵥ e₀) ⬝ᵥ e₀
  have hVe₀ : V *ᵥ e₀ = dV₀ • e₀ := hspan _ (by
    rw [dotProduct_comm, dotProduct_mulVec_comm_of_herm hV, hV_eig, he₀_orth])
  have hΛe₀ : Λ *ᵥ e₀ = dΛ₀ • e₀ := hspan _ (by
    rw [dotProduct_comm, dotProduct_mulVec_comm_of_herm hΛ, hΛ_eig, he₀_orth])
  have hVΛ_u : (V * Λ) *ᵥ sqrtVec pX = (Λ * V) *ᵥ sqrtVec pX := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hΛ_eig, hV_eig, hΛ_eig]
  have hVΛ_e : (V * Λ) *ᵥ e₀ = (Λ * V) *ᵥ e₀ := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hΛe₀, hVe₀,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hVe₀, hΛe₀, smul_smul, smul_smul, mul_comm]
  have hmulVec_eq : ∀ x : X → ℝ, (V * Λ) *ᵥ x = (Λ * V) *ᵥ x := fun x ↦ by
    set y : X → ℝ := x - (x ⬝ᵥ sqrtVec pX) • sqrtVec pX
    have hx_decomp : x = (x ⬝ᵥ sqrtVec pX) • sqrtVec pX + (y ⬝ᵥ e₀) • e₀ := by
      rw [← hspan y (by simp [y, sub_dotProduct, smul_dotProduct])]; simp [y]
    rw [hx_decomp, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hVΛ_u, hVΛ_e]
  ext i j
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun (hmulVec_eq (Pi.single j 1)) i

/-- For any binary-input wiretap setting (`Fintype.card X = 2`) with positive semidefinite `V` and
`Λ` positive definite on $\mathcal{S}^{\perp}$ (both symmetric and fixing `sqrtVec pX`), the
interior LP regime is empty and the approximate local secrecy capacity collapses to
`min (maxEigOnPerturb pX V * R) (secretLocalContractionCoeff pX V Λ * Θ)`. -/
theorem approxLocalSecrecyCapacity_eq_min_of_card_two (U : Type*) [Fintype U] [Fintype X]
    {pX : PMF X} {V Λ : Matrix X X ℝ} {ε R Θ : ℝ}
    (hX : Fintype.card X = 2) (hU : 2 ≤ Fintype.card U)
    (hV : V.PosSemidef) (hΛ : Λ.IsHermitian)
    (hV_eig : V *ᵥ sqrtVec pX = sqrtVec pX) (hΛ_eig : Λ *ᵥ sqrtVec pX = sqrtVec pX)
    (hΛpos : IsPosDefOnPerturb pX Λ) (hε : ε ≠ 0) (hR : 0 < R) (hΘ : 0 < Θ) :
    approxLocalSecrecyCapacity U pX V Λ ε R Θ =
      min (maxEigOnPerturb pX V * R) (secretLocalContractionCoeff pX V Λ * Θ) := by
  have hcomm := commute_of_isHermitian_of_card_two hX pX hV.isHermitian hΛ hV_eig hΛ_eig
  obtain ⟨e, dV, dΛ, he_orth, he_onb, he_span, he_V, he_Λ⟩ :=
    exists_common_orthonormalBasis_on_perturb pX hV.isHermitian hΛ hV_eig hΛ_eig hcomm
  have : NeZero (Fintype.card X - 1) := ⟨by omega⟩
  have : Subsingleton (Fin (Fintype.card X - 1)) := ⟨fun i j ↦ Fin.ext (by omega)⟩
  exact approxLocalSecrecyCapacity_eq_min_of_inter_empty_of_commute U hU hV hΛ hΛpos hε hR hΘ
    he_orth he_onb he_span he_V he_Λ (lpInterVertices_eq_empty_of_subsingleton dΛ dV)

end GeneralBinaryInput

/-! ### 2. Uniform Binary Input Geometry and Perturbation Basis Vector -/

section UniformBinaryGeometry

/-- Each symbol under `PMF.uniformFintype Bool` has real probability mass `1 / 2`. -/
theorem toReal_uniformFintype_bool (x : Bool) :
    (PMF.uniformFintype Bool x).toReal = 1 / 2 := by
  rw [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv]; norm_num

/-- Every probability mass of `PMF.uniformFintype Bool` is strictly positive. -/
theorem toReal_uniformFintype_bool_pos (x : Bool) :
    0 < (PMF.uniformFintype Bool x).toReal := by
  rw [toReal_uniformFintype_bool]; norm_num

/-- The minimum entry `pMin` of `PMF.uniformFintype Bool` equals `1 / 2`. -/
@[simp]
theorem pMin_uniformFintype_bool : pMin (PMF.uniformFintype Bool) = 1 / 2 := by
  rw [pMin_def]
  exact le_antisymm
    ((Finset.inf'_le _ (Finset.mem_univ false)).trans_eq (toReal_uniformFintype_bool false))
    ((Finset.le_inf'_iff _ _).mpr fun x _ ↦ (toReal_uniformFintype_bool x).ge)

/-- Each coordinate of `sqrtVec (PMF.uniformFintype Bool)` equals `(Real.sqrt 2)⁻¹`. -/
theorem sqrtVec_uniformFintype_bool_apply (x : Bool) :
    sqrtVec (PMF.uniformFintype Bool) x = (Real.sqrt 2)⁻¹ := by
  rw [sqrtVec_apply, toReal_uniformFintype_bool, one_div, Real.sqrt_inv]

/-- For any binary input PMF `pX : PMF Bool`, the perturbation subspace has dimension `1`. -/
theorem finrank_perturbationSubspace_of_bool (pX : PMF Bool) :
    Module.finrank ℝ (perturbationSubspace pX) = 1 :=
  finrank_perturbationSubspace_of_card_two Fintype.card_bool pX

/-- The perturbation subspace at `PMF.uniformFintype Bool` is one-dimensional. -/
@[simp]
theorem finrank_perturbationSubspace_bool :
    Module.finrank ℝ (perturbationSubspace (PMF.uniformFintype Bool)) = 1 :=
  finrank_perturbationSubspace_of_bool (PMF.uniformFintype Bool)

/-- Normalized perturbation basis vector $\boldsymbol{\tau}$ for uniform binary input on `Bool`,
taking value `(Real.sqrt 2)⁻¹` at `false` and `-(Real.sqrt 2)⁻¹` at `true`. -/
def bswcPerturbVec : Bool → ℝ :=
  fun b ↦ if b then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹

/-- Definitional unfolding of `bswcPerturbVec`. -/
theorem bswcPerturbVec_def :
    bswcPerturbVec = fun b ↦ if b then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹ := by rfl

/-- Pointwise evaluation of `bswcPerturbVec`. -/
@[simp]
theorem bswcPerturbVec_apply (b : Bool) :
    bswcPerturbVec b = if b then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹ := by rfl

private lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- `bswcPerturbVec` is orthogonal to `sqrtVec (PMF.uniformFintype Bool)`. -/
@[simp]
theorem bswcPerturbVec_dotProduct_sqrtVec :
    bswcPerturbVec ⬝ᵥ sqrtVec (PMF.uniformFintype Bool) = 0 := by simp [dotProduct]

/-- `bswcPerturbVec` is a unit vector (`bswcPerturbVec ⬝ᵥ bswcPerturbVec = 1`). -/
@[simp]
theorem bswcPerturbVec_dotProduct_self : bswcPerturbVec ⬝ᵥ bswcPerturbVec = 1 := by
  simp only [dotProduct, Fintype.sum_bool, bswcPerturbVec_apply, ↓reduceIte, Bool.false_eq_true,
    neg_mul_neg, inv_sqrt_two_mul_self]
  norm_num

/-- `bswcPerturbVec` is nonzero. -/
theorem bswcPerturbVec_ne_zero : bswcPerturbVec ≠ 0 := fun h ↦ by
  have h1 := bswcPerturbVec_dotProduct_self; rw [h, dotProduct_zero] at h1; norm_num at h1

/-- One-dimensional spanning property: every vector `L : Bool → ℝ` orthogonal to
`sqrtVec (PMF.uniformFintype Bool)` equals `(L ⬝ᵥ bswcPerturbVec) • bswcPerturbVec`. -/
theorem eq_dotProduct_smul_bswcPerturbVec {L : Bool → ℝ}
    (hL : L ⬝ᵥ sqrtVec (PMF.uniformFintype Bool) = 0) :
    L = (L ⬝ᵥ bswcPerturbVec) • bswcPerturbVec := by
  have hinv_ne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [dotProduct, Fintype.sum_bool, sqrtVec_uniformFintype_bool_apply] at hL
  have htrue : L true = -L false :=
    eq_neg_of_add_eq_zero_left (mul_right_cancel₀ hinv_ne (by linarith))
  ext b
  cases b <;>
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Fintype.sum_bool, bswcPerturbVec_apply,
      ↓reduceIte, Bool.false_eq_true, htrue]
  · calc L false = 2 * L false * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) := by
          rw [inv_sqrt_two_mul_self]; ring
      _ = (-L false * -(Real.sqrt 2)⁻¹ + L false * (Real.sqrt 2)⁻¹) * (Real.sqrt 2)⁻¹ := by ring
  · calc -L false = -(2 * L false * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹)) := by
          rw [inv_sqrt_two_mul_self]; ring
      _ = (-L false * -(Real.sqrt 2)⁻¹ + L false * (Real.sqrt 2)⁻¹) * -(Real.sqrt 2)⁻¹ := by ring

private lemma dotProduct_self_eq_sq_bswcPerturbVec {L : Bool → ℝ}
    (hL : L ⬝ᵥ sqrtVec (PMF.uniformFintype Bool) = 0) :
    L ⬝ᵥ L = (L ⬝ᵥ bswcPerturbVec) ^ 2 := by
  conv_lhs => rw [eq_dotProduct_smul_bswcPerturbVec hL]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, bswcPerturbVec_dotProduct_self,
    mul_one, sq]

private lemma dotProduct_self_pos_of_ortho_ne_zero {L : Bool → ℝ}
    (hL : L ⬝ᵥ sqrtVec (PMF.uniformFintype Bool) = 0) (hLne : L ≠ 0) : 0 < L ⬝ᵥ L := by
  rw [dotProduct_self_eq_sq_bswcPerturbVec hL]
  refine sq_pos_of_ne_zero fun h0 ↦ hLne ?_
  rw [eq_dotProduct_smul_bswcPerturbVec hL, h0, zero_smul]

end UniformBinaryGeometry

/-! ### 3. BSWC DTM, Gram Matrix, Commutativity, and Contraction Bounds -/

section BSWCSpectral

/-- Passing a uniform binary input through `binarySymmetricChannel p hp0 hp1` produces the uniform
binary output distribution. -/
theorem channelOutputPMF_uniform_bsc (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    channelOutputPMF (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) =
      PMF.uniformFintype Bool := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF _ _).apply_ne_top y)
    ((PMF.uniformFintype Bool).apply_ne_top y)).mp
  rw [toReal_channelOutputPMF_apply, toReal_uniformFintype_bool]
  simp_rw [toReal_binarySymmetricChannel_apply, toReal_uniformFintype_bool]
  cases y <;> simp <;> ring

/-- Under uniform binary input, the Divergence Transfer Matrix of `binarySymmetricChannel p hp0 hp1`
coincides entrywise with the channel transition matrix (`1 - p` on the diagonal and `p` off the
diagonal). -/
theorem dtm_uniform_bsc_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y x : Bool) :
    dtm (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) y x =
      if y = x then 1 - p else p := by
  have hs : Real.sqrt (1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [dtm_apply, channelOutputPMF_uniform_bsc, toReal_binarySymmetricChannel_apply,
    toReal_uniformFintype_bool, toReal_uniformFintype_bool]
  field_simp [hs]

private lemma dtm_uniform_bsc_transpose (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (dtm (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1))ᵀ =
      dtm (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) := by
  ext x y
  rw [Matrix.transpose_apply, dtm_uniform_bsc_apply, dtm_uniform_bsc_apply]
  cases x <;> cases y <;> rfl

/-- `bswcPerturbVec` is an eigenvector of the uniform-input BSC Divergence Transfer Matrix with
eigenvalue `1 - 2 * p`. -/
theorem dtm_uniform_bsc_mulVec_bswcPerturbVec (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dtm (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) *ᵥ bswcPerturbVec =
      (1 - 2 * p) • bswcPerturbVec := by
  ext y
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, dtm_uniform_bsc_apply,
    bswcPerturbVec_apply, Pi.smul_apply, smul_eq_mul]
  cases y <;> simp <;> ring

/-- `bswcPerturbVec` is an eigenvector of the uniform-input BSC Gram matrix with eigenvalue
`(1 - 2 * p) ^ 2`. -/
theorem dtmGram_uniform_bsc_mulVec_bswcPerturbVec (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) *ᵥ bswcPerturbVec =
      (1 - 2 * p) ^ 2 • bswcPerturbVec := by
  rw [dtmGram_def, ← Matrix.mulVec_mulVec, dtm_uniform_bsc_transpose,
    dtm_uniform_bsc_mulVec_bswcPerturbVec, Matrix.mulVec_smul,
    dtm_uniform_bsc_mulVec_bswcPerturbVec, smul_smul, ← sq]

private lemma dtmGram_uniform_bsc_mulVec_of_ortho (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {L : Bool → ℝ} (hL : L ⬝ᵥ sqrtVec (PMF.uniformFintype Bool) = 0) :
    dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) *ᵥ L =
      (1 - 2 * p) ^ 2 • L := by
  conv_lhs => rw [eq_dotProduct_smul_bswcPerturbVec hL]
  rw [Matrix.mulVec_smul, dtmGram_uniform_bsc_mulVec_bswcPerturbVec, smul_comm,
    ← eq_dotProduct_smul_bswcPerturbVec hL]

private lemma quad_dtmGram_uniform_bsc_of_ortho (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {L : Bool → ℝ} (hL : L ⬝ᵥ sqrtVec (PMF.uniformFintype Bool) = 0) :
    L ⬝ᵥ (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) *ᵥ L) =
      (1 - 2 * p) ^ 2 * (L ⬝ᵥ L) := by
  rw [dtmGram_uniform_bsc_mulVec_of_ortho p hp0 hp1 hL, dotProduct_smul, smul_eq_mul]

/-- Bob's and Eve's uniform-input BSC Gram matrices commute for all crossover probabilities
`p, q ∈ [0, 1]`. -/
theorem dtmGram_uniform_bsc_commute (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) *
        dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1) =
      dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1) *
        dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) := by
  refine commute_of_isHermitian_of_card_two Fintype.card_bool (PMF.uniformFintype Bool)
    (dtmGram_isHermitian _ _) (dtmGram_isHermitian _ _)
    (dtmGram_mulVec_sqrtVec _ _ fun y ↦ ?_) (dtmGram_mulVec_sqrtVec _ _ fun z ↦ ?_)
  · rw [channelOutputPMF_uniform_bsc]; exact toReal_uniformFintype_bool_pos y
  · rw [channelOutputPMF_uniform_bsc]; exact toReal_uniformFintype_bool_pos z

/-- Eve's uniform-input BSC Gram matrix is positive definite on the valid perturbation subspace if
and only if `q ≠ 1 / 2`. -/
theorem isPosDefOnPerturb_uniform_bsc_iff (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsPosDefOnPerturb (PMF.uniformFintype Bool)
        (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) ↔
      q ≠ 1 / 2 := by
  rw [isPosDefOnPerturb_iff]
  constructor
  · intro hpd hq_eq
    have hpos := hpd bswcPerturbVec bswcPerturbVec_dotProduct_sqrtVec bswcPerturbVec_ne_zero
    rw [quad_dtmGram_uniform_bsc_of_ortho q hq0 hq1 bswcPerturbVec_dotProduct_sqrtVec,
      bswcPerturbVec_dotProduct_self, hq_eq] at hpos
    norm_num at hpos
  · intro hq L hLo hLne
    rw [quad_dtmGram_uniform_bsc_of_ortho q hq0 hq1 hLo]
    exact mul_pos (sq_pos_of_ne_zero (by intro h; apply hq; linarith))
      (dotProduct_self_pos_of_ortho_ne_zero hLo hLne)

/-- The largest perturbation-subspace eigenvalue `maxEigOnPerturb` of the uniform-input BSC Gram
matrix equals `(1 - 2 * p) ^ 2`. -/
theorem maxEigOnPerturb_uniform_bsc (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    maxEigOnPerturb (PMF.uniformFintype Bool)
        (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1)) =
      (1 - 2 * p) ^ 2 := by
  rw [← standardLocalContractionCoeff_eq_maxEigOnPerturb _ (dtmGram_isHermitian _ _),
    standardLocalContractionCoeff_def]
  have hset : {r : ℝ | ∃ L : Bool → ℝ, L ⬝ᵥ sqrtVec (PMF.uniformFintype Bool) = 0 ∧ L ≠ 0 ∧
      r = (L ⬝ᵥ (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) *ᵥ L)) /
        (L ⬝ᵥ L)} = {(1 - 2 * p) ^ 2} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨L, hLo, hLne, rfl⟩
      rw [quad_dtmGram_uniform_bsc_of_ortho p hp0 hp1 hLo,
        mul_div_cancel_right₀ _ (dotProduct_self_pos_of_ortho_ne_zero hLo hLne).ne']
    · rintro rfl
      refine ⟨bswcPerturbVec, bswcPerturbVec_dotProduct_sqrtVec, bswcPerturbVec_ne_zero, ?_⟩
      rw [quad_dtmGram_uniform_bsc_of_ortho p hp0 hp1 bswcPerturbVec_dotProduct_sqrtVec,
        bswcPerturbVec_dotProduct_self, mul_one, div_one]
  rw [hset, csSup_singleton]

/-- On the uniform-input BSWC with `q ≠ 1 / 2`, the secret local contraction coefficient equals
`(1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2`. -/
theorem secretLocalContractionCoeff_uniform_bsc (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≠ 1 / 2) :
    secretLocalContractionCoeff (PMF.uniformFintype Bool)
        (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1))
        (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) =
      (1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2 := by
  rw [secretLocalContractionCoeff_def]
  have hq_pos : 0 < (1 - 2 * q) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hq; linarith)
  have hset : {r : ℝ | ∃ L : Bool → ℝ, L ⬝ᵥ sqrtVec (PMF.uniformFintype Bool) = 0 ∧
      0 < L ⬝ᵥ (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1) *ᵥ L) ∧
      r = (L ⬝ᵥ (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) *ᵥ L)) /
        (L ⬝ᵥ (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1) *ᵥ L))} =
      {(1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨L, hLo, hLΛ, rfl⟩
      rw [quad_dtmGram_uniform_bsc_of_ortho q hq0 hq1 hLo] at hLΛ ⊢
      rw [quad_dtmGram_uniform_bsc_of_ortho p hp0 hp1 hLo]
      exact mul_div_mul_right _ _ (fun h0 ↦ by simp [h0] at hLΛ)
    · rintro rfl
      refine ⟨bswcPerturbVec, bswcPerturbVec_dotProduct_sqrtVec, ?_, ?_⟩
      · rw [quad_dtmGram_uniform_bsc_of_ortho q hq0 hq1 bswcPerturbVec_dotProduct_sqrtVec,
          bswcPerturbVec_dotProduct_self, mul_one]; exact hq_pos
      · rw [quad_dtmGram_uniform_bsc_of_ortho p hp0 hp1 bswcPerturbVec_dotProduct_sqrtVec,
          quad_dtmGram_uniform_bsc_of_ortho q hq0 hq1 bswcPerturbVec_dotProduct_sqrtVec,
          bswcPerturbVec_dotProduct_self, mul_one, mul_one]
  rw [hset, csSup_singleton]

/-- On the uniform-input BSWC with `q ≠ 1 / 2`, the largest generalized eigenvalue
`maxGenEigOnPerturb` equals `(1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2`. -/
theorem maxGenEigOnPerturb_uniform_bsc (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≠ 1 / 2) :
    maxGenEigOnPerturb (PMF.uniformFintype Bool)
        (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1))
        (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) =
      (1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2 := by
  rw [← secretLocalContractionCoeff_eq_maxGenEigOnPerturb (dtmGram_isHermitian _ _)
      (dtmGram_isHermitian _ _) ((isPosDefOnPerturb_uniform_bsc_iff q hq0 hq1).mpr hq),
    secretLocalContractionCoeff_uniform_bsc p hp0 hp1 q hq0 hq1 hq]

/-- Two-sided bounds on the global secret contraction coefficient for the uniform-input BSWC
($P_{\min} = 1/2$, so $2 / P_{\min} = 4$): for `2 ≤ Fintype.card U`, `R > 0`, `Θ > 0`, and
`q ≠ 1 / 2`, `secretGlobalContractionCoeff` lies in
`[(1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2, 4 * ((1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2)]`. -/
theorem secret_contraction_bounds_uniform_bsc (U : Type*) [Fintype U]
    {p q R Θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : q ≠ 1 / 2) (hU : 2 ≤ Fintype.card U) (hR : 0 < R) (hΘ : 0 < Θ) :
    (1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2 ≤
        secretGlobalContractionCoeff U (PMF.uniformFintype Bool)
          (binarySymmetricChannel p hp0 hp1) (binarySymmetricChannel q hq0 hq1) R Θ ∧
      secretGlobalContractionCoeff U (PMF.uniformFintype Bool)
          (binarySymmetricChannel p hp0 hp1) (binarySymmetricChannel q hq0 hq1) R Θ ≤
        4 * ((1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2) := by
  have hbd := secret_contraction_global_local_bounds U (PMF.uniformFintype Bool)
    (binarySymmetricChannel p hp0 hp1) (binarySymmetricChannel q hq0 hq1)
    hU (by decide : 2 ≤ Fintype.card Bool) hR hΘ toReal_uniformFintype_bool_pos
    (fun y ↦ by rw [channelOutputPMF_uniform_bsc]; exact toReal_uniformFintype_bool_pos y)
    (fun z ↦ by rw [channelOutputPMF_uniform_bsc]; exact toReal_uniformFintype_bool_pos z)
    ((isPosDefOnPerturb_uniform_bsc_iff q hq0 hq1).mpr hq)
  rw [secretLocalContractionCoeff_uniform_bsc p hp0 hp1 q hq0 hq1 hq,
    pMin_uniformFintype_bool] at hbd
  norm_num at hbd
  exact hbd

end BSWCSpectral

/-! ### 4. Piecewise Closed-Form BSWC Approximate Local Secrecy Capacity -/

section BSWCCapacityFormula

private lemma bswc_regime_or_iff {q R Θ : ℝ} (hR : 0 < R) (hΘ : 0 < Θ) :
    ((1 - 2 * q) ^ 2 ≤ Θ / R ∨ q = 1 / 2) ↔ (1 - 2 * q) ^ 2 ≤ Θ / R := by
  refine ⟨?_, Or.inl⟩
  rintro (hle | rfl)
  · exact hle
  · norm_num; exact (div_pos hΘ hR).le

private lemma lpMinOpt_fin_one {a₀ b₀ R Θ : ℝ} (hb₀ : 0 ≤ b₀) (hR : 0 < R) (hΘ : 0 < Θ) :
    lpMinOpt (fun _ : Fin 1 ↦ a₀) (fun _ : Fin 1 ↦ b₀) R Θ =
      if a₀ ≤ Θ / R then b₀ * R else (b₀ / a₀) * Θ := by
  rw [lpMinOpt_def]
  set S : Set ℝ := {v : ℝ | ∃ ρ ν : ℝ,
    IsDiagLPFeasible (fun _ : Fin 1 ↦ a₀) (fun _ : Fin 1 ↦ b₀) ρ ν ∧ v = ρ * R + ν * Θ}
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ρ, ν, ⟨hρ, hν, _⟩, rfl⟩
    exact add_nonneg (mul_nonneg hρ hR.le) (mul_nonneg hν hΘ.le)
  split_ifs with ha_le
  · have hfeas : IsDiagLPFeasible (fun _ : Fin 1 ↦ a₀) (fun _ : Fin 1 ↦ b₀) b₀ 0 :=
      ⟨hb₀, le_rfl, fun _ ↦ by simp⟩
    refine le_antisymm ((csInf_le hbdd ⟨b₀, 0, hfeas, rfl⟩).trans_eq (by ring)) ?_
    refine le_csInf ⟨b₀ * R + 0 * Θ, b₀, 0, hfeas, rfl⟩ ?_
    rintro _ ⟨ρ, ν, ⟨_, hν, hlin⟩, rfl⟩
    have haR : a₀ * R ≤ Θ := (le_div_iff₀ hR).mp ha_le
    calc b₀ * R ≤ (ρ + ν * a₀) * R := mul_le_mul_of_nonneg_right (hlin 0) hR.le
      _ = ρ * R + ν * (a₀ * R) := by ring
      _ ≤ ρ * R + ν * Θ := by linarith [mul_le_mul_of_nonneg_left haR hν]
  · have hΘR : Θ / R < a₀ := lt_of_not_ge ha_le
    have ha_pos : 0 < a₀ := lt_trans (div_pos hΘ hR) hΘR
    have hfeas : IsDiagLPFeasible (fun _ : Fin 1 ↦ a₀) (fun _ : Fin 1 ↦ b₀) 0 (b₀ / a₀) :=
      ⟨le_rfl, div_nonneg hb₀ ha_pos.le, fun _ ↦ by rw [zero_add, div_mul_cancel₀ _ ha_pos.ne']⟩
    refine le_antisymm ((csInf_le hbdd ⟨0, b₀ / a₀, hfeas, rfl⟩).trans_eq (by ring)) ?_
    refine le_csInf ⟨0 * R + (b₀ / a₀) * Θ, 0, b₀ / a₀, hfeas, rfl⟩ ?_
    rintro _ ⟨ρ, ν, ⟨hρ, _, hlin⟩, rfl⟩
    have hdiv_lt : Θ / a₀ < R := (div_lt_iff₀ ha_pos).mpr (by linarith [(div_lt_iff₀ hR).mp hΘR])
    calc (b₀ / a₀) * Θ = b₀ * (Θ / a₀) := by ring
      _ ≤ (ρ + ν * a₀) * (Θ / a₀) := mul_le_mul_of_nonneg_right (hlin 0) (div_pos hΘ ha_pos).le
      _ = ρ * (Θ / a₀) + ν * Θ := by rw [add_mul, mul_assoc, mul_div_cancel₀ _ ha_pos.ne']
      _ ≤ ρ * R + ν * Θ := by linarith [mul_le_mul_of_nonneg_left hdiv_lt.le hρ]

/-- Piecewise closed-form formula for the approximate local secrecy capacity of the uniform-input
BSWC across all `p, q ∈ [0, 1]` (including pure-noise `q = 1 / 2`), `2 ≤ Fintype.card U`,
`ε ≠ 0`, `R > 0`, and `Θ > 0`. -/
theorem approxLocalSecrecyCapacity_uniform_bsc (U : Type*) [Fintype U]
    {p q ε R Θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hU : 2 ≤ Fintype.card U) (hε : ε ≠ 0) (hR : 0 < R) (hΘ : 0 < Θ) :
    approxLocalSecrecyCapacity U (PMF.uniformFintype Bool)
        (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1))
        (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) ε R Θ =
      if (1 - 2 * q) ^ 2 ≤ Θ / R ∨ q = 1 / 2 then (1 - 2 * p) ^ 2 * R
      else ((1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2) * Θ := by
  let e : Fin 1 → Bool → ℝ := fun _ ↦ bswcPerturbVec
  have he_onb : ∀ i j : Fin 1, e i ⬝ᵥ e j = if i = j then 1 else 0 := fun i j ↦ by
    simp [e, Subsingleton.elim i j]
  have he_span : ∀ L : Bool → ℝ,
      L ⬝ᵥ sqrtVec (PMF.uniformFintype Bool) = 0 → L = ∑ j : Fin 1, (L ⬝ᵥ e j) • e j :=
    fun L hL ↦ by simpa [e, Fin.sum_univ_one] using eq_dotProduct_smul_bswcPerturbVec hL
  rw [approxLocalSecrecyCapacity_eq_lpMinOpt_of_commute U hU (dtmGram_isHermitian _ _)
      (dtmGram_isHermitian _ _) hε hR hΘ (fun _ ↦ bswcPerturbVec_dotProduct_sqrtVec) he_onb
      he_span (fun _ ↦ dtmGram_uniform_bsc_mulVec_bswcPerturbVec p hp0 hp1)
      (fun _ ↦ dtmGram_uniform_bsc_mulVec_bswcPerturbVec q hq0 hq1),
    lpMinOpt_fin_one (sq_nonneg (1 - 2 * p)) hR hΘ]
  simp only [bswc_regime_or_iff hR hΘ]

/-- Lower-envelope regime formula for the uniform-input BSWC when `q ≠ 1 / 2`: the approximate
local secrecy capacity equals the minimum of the rate-dominant capacity `(1 - 2 * p) ^ 2 * R` and
the leakage-dominant capacity `((1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2) * Θ`. -/
theorem approxLocalSecrecyCapacity_uniform_bsc_eq_min (U : Type*) [Fintype U]
    {p q ε R Θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : q ≠ 1 / 2) (hU : 2 ≤ Fintype.card U) (hε : ε ≠ 0) (hR : 0 < R) (hΘ : 0 < Θ) :
    approxLocalSecrecyCapacity U (PMF.uniformFintype Bool)
        (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1))
        (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) ε R Θ =
      min ((1 - 2 * p) ^ 2 * R) (((1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2) * Θ) := by
  rw [approxLocalSecrecyCapacity_eq_min_of_card_two U Fintype.card_bool hU
      (dtmGram_posSemidef _ _) (dtmGram_isHermitian _ _)
      (dtmGram_mulVec_sqrtVec _ _ fun y ↦ by
        rw [channelOutputPMF_uniform_bsc]; exact toReal_uniformFintype_bool_pos y)
      (dtmGram_mulVec_sqrtVec _ _ fun z ↦ by
        rw [channelOutputPMF_uniform_bsc]; exact toReal_uniformFintype_bool_pos z)
      ((isPosDefOnPerturb_uniform_bsc_iff q hq0 hq1).mpr hq) hε hR hΘ,
    maxEigOnPerturb_uniform_bsc p hp0 hp1,
    secretLocalContractionCoeff_uniform_bsc p hp0 hp1 q hq0 hq1 hq]

end BSWCCapacityFormula

/-! ### 5. Perfect Local Secrecy Case ($\Theta' = 0$) -/

section PerfectSecrecy

variable {U : Type*}

/-- Against a competent eavesdropper (`q ≠ 1 / 2`) under perfect local secrecy (`Θ' = 0`), every
active perturbation vector in the support of `pU` is forced to vanish (`L u = 0`). -/
theorem perturb_eq_zero_of_perfect_secrecy_uniform_bsc [Fintype U]
    {q R' : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≠ 1 / 2)
    {pU : PMF U} {L : U → Bool → ℝ}
    (hfeas : IsEITSICFeasible (PMF.uniformFintype Bool)
      (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) R' 0 pU L)
    {u : U} (hu : 0 < (pU u).toReal) :
    L u = 0 := by
  obtain ⟨_, hLΘ, hLo, _⟩ := hfeas
  have hq_pos : 0 < (1 - 2 * q) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hq; linarith)
  have hterm_nn : ∀ v : U, 0 ≤ (pU v).toReal *
      (L v ⬝ᵥ (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1) *ᵥ L v)) :=
    fun v ↦ mul_nonneg ENNReal.toReal_nonneg (dotProduct_dtmGram_mulVec_nonneg _ _ _)
  have hsum0 := le_antisymm hLΘ (Finset.sum_nonneg fun v _ ↦ hterm_nn v)
  have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hterm_nn v).mp hsum0 u (Finset.mem_univ u)
  have hquad0 := (mul_eq_zero.mp hu0).resolve_left hu.ne'
  rw [quad_dtmGram_uniform_bsc_of_ortho q hq0 hq1 (hLo u),
    dotProduct_self_eq_sq_bswcPerturbVec (hLo u)] at hquad0
  have hdot0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hquad0).resolve_left hq_pos.ne')
  rw [eq_dotProduct_smul_bswcPerturbVec (hLo u), hdot0, zero_smul]

/-- Against a competent eavesdropper (`q ≠ 1 / 2`) under perfect local secrecy (`Θ' = 0`), every
feasible `(pU, L)` achieves zero EIT utility `eitObjective V pU L = 0` for any `V`. -/
theorem eitObjective_eq_zero_of_perfect_secrecy_uniform_bsc [Fintype U]
    {q R' : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≠ 1 / 2)
    (V : Matrix Bool Bool ℝ) {pU : PMF U} {L : U → Bool → ℝ}
    (hfeas : IsEITSICFeasible (PMF.uniformFintype Bool)
      (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) R' 0 pU L) :
    eitObjective V pU L = 0 := by
  rw [eitObjective_def]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rcases (ENNReal.toReal_nonneg (a := pU u)).eq_or_lt with hp0 | hp_pos
  · simp [← hp0]
  · simp [perturb_eq_zero_of_perfect_secrecy_uniform_bsc hq0 hq1 hq hfeas hp_pos]

/-- Against a competent eavesdropper (`q ≠ 1 / 2`) with `0 ≤ R'` and `[Nonempty U]`, the optimal
EIT utility under perfect local secrecy (`Θ' = 0`) vanishes. -/
theorem eitOptValue_perfect_secrecy_uniform_bsc_of_ne_half (U : Type*) [Fintype U] [Nonempty U]
    {q R' : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≠ 1 / 2) (hR' : 0 ≤ R')
    (V : Matrix Bool Bool ℝ) :
    eitOptValue U (PMF.uniformFintype Bool) V
      (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) R' 0 = 0 := by
  rw [eitOptValue_def]
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hset : {v : ℝ | ∃ (pU : PMF U) (L : U → Bool → ℝ),
      IsEITSICFeasible (PMF.uniformFintype Bool)
        (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) R' 0 pU L ∧
        v = eitObjective V pU L} = {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨pU, L, hfeas, h⟩ ↦
      h.trans (eitObjective_eq_zero_of_perfect_secrecy_uniform_bsc hq0 hq1 hq V hfeas), ?_⟩
    rintro rfl
    exact ⟨PMF.pure u₀, 0, by simp [hR'], by simp [eitObjective_def]⟩
  rw [hset, csSup_singleton]

/-- Against a competent eavesdropper (`q ≠ 1 / 2`) with `0 ≤ R`, `ε ≠ 0`, and `[Nonempty U]`, the
approximate local secrecy capacity at zero leakage (`Θ = 0`) equals `0`. -/
theorem approxLocalSecrecyCapacity_zero_leakage_uniform_bsc_of_ne_half (U : Type*) [Fintype U]
    [Nonempty U] {q ε R : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≠ 1 / 2)
    (hε : ε ≠ 0) (hR : 0 ≤ R) (V : Matrix Bool Bool ℝ) :
    approxLocalSecrecyCapacity U (PMF.uniformFintype Bool) V
      (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) ε R 0 = 0 := by
  have hR' : 0 ≤ 2 * R / ε ^ 2 := div_nonneg (by linarith) (sq_pos_of_ne_zero hε).le
  rw [approxLocalSecrecyCapacity_def, mul_zero, zero_div,
    eitOptValue_perfect_secrecy_uniform_bsc_of_ne_half U hq0 hq1 hq hR' V, mul_zero]

/-- When Eve's BSC is pure noise (`q = 1 / 2`), Eve's Gram quadratic form vanishes identically on
the valid perturbation subspace $\mathcal{S}^{\perp}$. -/
theorem quad_dtmGram_uniform_bsc_eq_zero_of_eq_half {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : q = 1 / 2) {L : Bool → ℝ} (hL : L ⬝ᵥ sqrtVec (PMF.uniformFintype Bool) = 0) :
    L ⬝ᵥ (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1) *ᵥ L) = 0 := by
  rw [quad_dtmGram_uniform_bsc_of_ortho q hq0 hq1 hL, hq]; norm_num

private lemma sum_eq_add_of_two_support [Fintype U] {M : Type*}
    [AddCommMonoid M] {u₁ u₂ : U} (hne : u₁ ≠ u₂) (g : U → M)
    (hzero : ∀ u, u ≠ u₁ → u ≠ u₂ → g u = 0) :
    ∑ u : U, g u = g u₁ + g u₂ := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({u₁, u₂} : Finset U))]
  · exact Finset.sum_pair hne
  · intro u _ hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    exact hzero u hu.1 hu.2

/-- When Eve's BSC is pure noise (`q = 1 / 2`), the leakage constraint is automatically satisfied
and the perfect-secrecy (`Θ' = 0`) EIT problem reduces to the Information Bottleneck problem with
optimal value `(1 - 2 * p) ^ 2 * R'`. -/
theorem eitOptValue_perfect_secrecy_uniform_bsc_of_eq_half (U : Type*) [Fintype U]
    {p q R' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : q = 1 / 2) (hU : 2 ≤ Fintype.card U) (hR' : 0 < R') :
    eitOptValue U (PMF.uniformFintype Bool)
      (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1))
      (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) R' 0 =
      (1 - 2 * p) ^ 2 * R' := by
  classical
  set V := dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1)
  set Λ := dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)
  set S : Set ℝ := {v : ℝ | ∃ (pU : PMF U) (L : U → Bool → ℝ),
    IsEITSICFeasible (PMF.uniformFintype Bool) Λ R' 0 pU L ∧ v = eitObjective V pU L}
  have hbd : ∀ v ∈ S, v ≤ (1 - 2 * p) ^ 2 * R' := by
    rintro _ ⟨pU, L, ⟨hLR, _, hLo, _⟩, rfl⟩
    rw [eitObjective_def]
    calc ∑ u : U, (pU u).toReal * (L u ⬝ᵥ (V *ᵥ L u))
        = (1 - 2 * p) ^ 2 * ∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [quad_dtmGram_uniform_bsc_of_ortho p hp0 hp1 (hLo u)]; ring
      _ ≤ (1 - 2 * p) ^ 2 * R' := mul_le_mul_of_nonneg_left hLR (sq_nonneg _)
  obtain ⟨u₁, u₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card U)
  let f : U → ℝ≥0∞ := fun u ↦ if u = u₁ then (2 : ℝ≥0∞)⁻¹ else if u = u₂ then (2 : ℝ≥0∞)⁻¹ else 0
  have hf_sum : ∑ u : U, f u = 1 := by
    rw [sum_eq_add_of_two_support hne f fun u h1 h2 ↦ by simp [f, h1, h2]]
    simp [f, hne.symm, ENNReal.inv_two_add_inv_two]
  let pU : PMF U := PMF.ofFintype f hf_sum
  have hpU₁ : (pU u₁).toReal = 1 / 2 := by simp [pU, f]
  have hpU₂ : (pU u₂).toReal = 1 / 2 := by simp [pU, f, hne.symm]
  let v₀ : Bool → ℝ := Real.sqrt R' • bswcPerturbVec
  let L : U → Bool → ℝ := fun u ↦ if u = u₁ then v₀ else if u = u₂ then -v₀ else 0
  have hv₀_orth : v₀ ⬝ᵥ sqrtVec (PMF.uniformFintype Bool) = 0 := by simp [v₀, smul_dotProduct]
  have hv₀_self : v₀ ⬝ᵥ v₀ = R' := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, bswcPerturbVec_dotProduct_self,
      mul_one, Real.mul_self_sqrt hR'.le]
  have hLo : ∀ u : U, L u ⬝ᵥ sqrtVec (PMF.uniformFintype Bool) = 0 := fun u ↦ by
    by_cases h1 : u = u₁
    · simp [L, h1, hv₀_orth]
    · by_cases h2 : u = u₂ <;> simp [L, h1, h2, hne.symm, neg_dotProduct, hv₀_orth]
  have hpair_sum : ∀ g : (Bool → ℝ) → ℝ, g 0 = 0 → g (-v₀) = g v₀ →
      ∑ u : U, (pU u).toReal * g (L u) = g v₀ := fun g hg0 hgneg ↦ by
    rw [sum_eq_add_of_two_support hne _ fun u h1 h2 ↦ by simp [L, h1, h2, hg0]]
    simp only [L, ↓reduceIte, hne.symm, hpU₁, hpU₂, hgneg]; ring
  have hmem : (1 - 2 * p) ^ 2 * R' ∈ S := by
    refine ⟨pU, L, ⟨?_, ?_, hLo, fun x ↦ ?_⟩, ?_⟩
    · rw [hpair_sum (fun w ↦ w ⬝ᵥ w) (by simp) (by simp), hv₀_self]
    · refine (Finset.sum_eq_zero fun u _ ↦ ?_).le
      rw [quad_dtmGram_uniform_bsc_eq_zero_of_eq_half hq0 hq1 hq (hLo u), mul_zero]
    · rw [sum_eq_add_of_two_support hne _ fun u h1 h2 ↦ by simp [L, h1, h2]]
      simp only [L, ↓reduceIte, hne.symm, hpU₁, hpU₂, Pi.neg_apply]; ring
    · rw [eitObjective_def,
        hpair_sum (fun w ↦ w ⬝ᵥ (V *ᵥ w)) (by simp) (by simp [Matrix.mulVec_neg]),
        quad_dtmGram_uniform_bsc_of_ortho p hp0 hp1 hv₀_orth, hv₀_self]
  rw [eitOptValue_def]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hbd) (le_csSup ⟨_, hbd⟩ hmem)

/-- Under pure-noise eavesdropping (`q = 1 / 2`) and a non-trivial legitimate channel
(`p ≠ 1 / 2`), strictly positive local utility is achievable under perfect local secrecy
(`Θ' = 0`). -/
theorem eitOptValue_perfect_secrecy_uniform_bsc_pos_of_eq_half (U : Type*) [Fintype U]
    {p q R' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp : p ≠ 1 / 2) (hq : q = 1 / 2) (hU : 2 ≤ Fintype.card U) (hR' : 0 < R') :
    0 < eitOptValue U (PMF.uniformFintype Bool)
      (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1))
      (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) R' 0 := by
  rw [eitOptValue_perfect_secrecy_uniform_bsc_of_eq_half U hp0 hp1 hq0 hq1 hq hU hR']
  exact mul_pos (sq_pos_of_ne_zero (by intro h; apply hp; linarith)) hR'

/-- When Eve's BSC is pure noise (`q = 1 / 2`), the approximate local secrecy capacity at zero
leakage (`Θ = 0`) equals `(1 - 2 * p) ^ 2 * R`. -/
theorem approxLocalSecrecyCapacity_zero_leakage_uniform_bsc_of_eq_half (U : Type*) [Fintype U]
    {p q ε R : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : q = 1 / 2) (hU : 2 ≤ Fintype.card U) (hε : ε ≠ 0) (hR : 0 < R) :
    approxLocalSecrecyCapacity U (PMF.uniformFintype Bool)
      (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1))
      (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) ε R 0 =
      (1 - 2 * p) ^ 2 * R := by
  have hR' : 0 < 2 * R / ε ^ 2 := div_pos (by linarith) (sq_pos_of_ne_zero hε)
  rw [approxLocalSecrecyCapacity_def, mul_zero, zero_div,
    eitOptValue_perfect_secrecy_uniform_bsc_of_eq_half U hp0 hp1 hq0 hq1 hq hU hR']
  field_simp [hε]

end PerfectSecrecy

/-! ### 6. Explicit BSWC KKT Multipliers and Stationarity Verification -/

section BSWCKKTVerification

/-- Explicit optimal Lagrange multiplier pair `(ρ*, ν*)` for the uniform-input BSWC:
`((1 - 2 * p) ^ 2, 0)` in the rate-dominant regime `(1 - 2 * q) ^ 2 ≤ Θ / R`, and
`(0, (1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2)` in the leakage-dominant regime. -/
def bswcOptMultipliers (p q R Θ : ℝ) : ℝ × ℝ :=
  if (1 - 2 * q) ^ 2 ≤ Θ / R then ((1 - 2 * p) ^ 2, 0)
  else (0, (1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2)

/-- Definitional unfolding of `bswcOptMultipliers`. -/
theorem bswcOptMultipliers_def (p q R Θ : ℝ) :
    bswcOptMultipliers p q R Θ =
      if (1 - 2 * q) ^ 2 ≤ Θ / R then ((1 - 2 * p) ^ 2, 0)
      else (0, (1 - 2 * p) ^ 2 / (1 - 2 * q) ^ 2) := by rfl

/-- Exact KKT active-mode overlap identity across all parameters `p, q : ℝ` when `R > 0` and
`Θ > 0`: `ρ* + ν* * (1 - 2 * q) ^ 2 = (1 - 2 * p) ^ 2`. -/
theorem bswcOptMultipliers_kkt_overlap (p q : ℝ) {R Θ : ℝ} (hR : 0 < R) (hΘ : 0 < Θ) :
    (bswcOptMultipliers p q R Θ).1 + (bswcOptMultipliers p q R Θ).2 * (1 - 2 * q) ^ 2 =
      (1 - 2 * p) ^ 2 := by
  rw [bswcOptMultipliers_def]
  split_ifs with hle
  · simp
  · have hq_pos : 0 < (1 - 2 * q) ^ 2 := lt_trans (div_pos hΘ hR) (lt_of_not_ge hle)
    simpa only [zero_add] using div_mul_cancel₀ _ hq_pos.ne'

/-- `bswcOptMultipliers p q R Θ` is feasible for the exact 2-variable dual SDP on the
uniform-input BSWC for all `p, q ∈ [0, 1]`, `R > 0`, and `Θ > 0`. -/
theorem isSDPDualFeasible_bswcOptMultipliers {p q R Θ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hR : 0 < R) (hΘ : 0 < Θ) :
    IsSDPDualFeasible (PMF.uniformFintype Bool)
      (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1))
      (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1))
      (bswcOptMultipliers p q R Θ).1 (bswcOptMultipliers p q R Θ).2 := by
  rw [isSDPDualFeasible_iff]
  refine ⟨?_, ?_, fun L hLo ↦ ?_⟩
  · rw [bswcOptMultipliers_def]; split_ifs <;> positivity
  · rw [bswcOptMultipliers_def]; split_ifs <;> positivity
  · rw [quad_dtmGram_uniform_bsc_of_ortho p hp0 hp1 hLo,
      quad_dtmGram_uniform_bsc_of_ortho q hq0 hq1 hLo]
    have hov := congr_arg (· * (L ⬝ᵥ L)) (bswcOptMultipliers_kkt_overlap p q hR hΘ)
    linarith [show (bswcOptMultipliers p q R Θ).1 * (L ⬝ᵥ L) +
        (bswcOptMultipliers p q R Θ).2 * ((1 - 2 * q) ^ 2 * (L ⬝ᵥ L)) =
        ((bswcOptMultipliers p q R Θ).1 + (bswcOptMultipliers p q R Θ).2 * (1 - 2 * q) ^ 2) *
          (L ⬝ᵥ L) by ring]

/-- The dual objective evaluated at `bswcOptMultipliers p q R Θ` equals the BSWC approximate local
secrecy capacity for all `p, q ∈ [0, 1]`, `2 ≤ Fintype.card U`, `ε ≠ 0`, `R > 0`, and `Θ > 0`. -/
theorem bswcOptMultipliers_dual_obj_eq_approxLocalSecrecyCapacity (U : Type*) [Fintype U]
    {p q ε R Θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hU : 2 ≤ Fintype.card U) (hε : ε ≠ 0) (hR : 0 < R) (hΘ : 0 < Θ) :
    (bswcOptMultipliers p q R Θ).1 * R + (bswcOptMultipliers p q R Θ).2 * Θ =
      approxLocalSecrecyCapacity U (PMF.uniformFintype Bool)
        (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1))
        (dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) ε R Θ := by
  rw [approxLocalSecrecyCapacity_uniform_bsc U hp0 hp1 hq0 hq1 hU hε hR hΘ, bswcOptMultipliers_def]
  simp only [bswc_regime_or_iff hR hΘ]
  split_ifs <;> ring

/-- Full-space KKT stationarity at `bswcPerturbVec` for `bswcOptMultipliers p q R Θ`:
`(-V + ρ* • 1 + ν* • Λ) *ᵥ bswcPerturbVec = 0`. -/
theorem bswcOptMultipliers_kkt_stationarity {p q R Θ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hR : 0 < R) (hΘ : 0 < Θ) :
    (-dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) +
        (bswcOptMultipliers p q R Θ).1 • (1 : Matrix Bool Bool ℝ) +
        (bswcOptMultipliers p q R Θ).2 •
          dtmGram (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) *ᵥ
      bswcPerturbVec = 0 := by
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dtmGram_uniform_bsc_mulVec_bswcPerturbVec,
    dtmGram_uniform_bsc_mulVec_bswcPerturbVec, smul_smul]
  have hov := bswcOptMultipliers_kkt_overlap p q hR hΘ
  ext b
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  have h0 : -(1 - 2 * p) ^ 2 + (bswcOptMultipliers p q R Θ).1 +
      (bswcOptMultipliers p q R Θ).2 * (1 - 2 * q) ^ 2 = 0 := by linarith
  calc -((1 - 2 * p) ^ 2 * bswcPerturbVec b) +
        (bswcOptMultipliers p q R Θ).1 * bswcPerturbVec b +
        (bswcOptMultipliers p q R Θ).2 * (1 - 2 * q) ^ 2 * bswcPerturbVec b
      = (-(1 - 2 * p) ^ 2 + (bswcOptMultipliers p q R Θ).1 +
          (bswcOptMultipliers p q R Θ).2 * (1 - 2 * q) ^ 2) * bswcPerturbVec b := by ring
    _ = 0 := by rw [h0, zero_mul]

end BSWCKKTVerification

end Papers.arxiv_2510_13661

end
