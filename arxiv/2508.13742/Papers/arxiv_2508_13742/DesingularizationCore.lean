/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Agler, Connor Evans, Zinaida Lykova, N.
   J. Young, "Boundary behavior of functions in the Schur-Agler class of the polydisc",
   arXiv:2508.13742, https://arxiv.org/abs/2508.13742. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13742.Defs
public import Papers.arxiv_2508_13742.OperatorFunction

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Desingularization Core, Boundary Properties, and Bidisc Comparison

Formalizes the algebraic and operator-theoretic desingularization engine from Section 5
(`interaction.tex`, Lemma 5.2) and Section 8 (`GenModel.tex`, Theorem 8.2, Corollary 8.3,
Remark 8.4) of Agler--Evans--Lykova--Young, *Boundary behavior of functions in the Schur-Agler
class of the polydisc* (`arXiv:2508.13742v2`), all under standard Lean axioms:

* **Part 1 (Section 5, Lemma 5.2)**: fixed-point subspace `desingKer`,
  contraction fixed-point adjoint symmetry (`T x = x ↔ T† x = x`),
  `star_aglerTupleOp_beta_mem_desingKer_orth`, `range_one_sub_le_desingKer_orth`, and
  `gamma_mem_desingKer_orth_of_mem_range`.
* **Part 2 (Section 8, Block Diagonalization)**: compression `desingStateOp` of `D ∘L τ_P` to
  `Nᗮ`, contractivity, invariance of `Nᗮ`, and injectivity of `1 - desingStateOp`.
* **Part 3 (Section 8, Desingularized Generalized Model, Theorem 8.2)**: Schur-complement state
  equations (`desing_w_eq`, `desing_tauStar_lambda_v_eq`, `desing_state_eq`), construction of
  `desingGeneralizedModel`, and its inner property.
* **Part 4 (Section 8, Boundary and Carapoint Properties, Theorem 8.2)**: analytic extension off
  `τ` (`extendsAnalyticallyAt_desingInnerOp_of_ne`), operator carapoint property
  (`isOpCarapoint_desingInnerOp`), non-tangential limit `1` (`hasNTLimit_desingInnerOp_one`),
  and nontrivial direct-sum padding (`padGeneralizedModel`, `padGeneralizedUnitaryRealization`).
* **Part 5 (Section 8, Desingularized Unitary Realization, Corollary 8.3)**: construction of
  `desingUnitaryRealization` with unitary colligation on `ℂ ⊕ Nᗮ`.
* **Part 6 (Section 8, Remark 8.4)**: bidisc comparison
  `desingInnerOp_two_eq_atyInnerOp` showing `desingInnerOp` coincides with the
  Agler--Tully-Doyle--Young formula `atyInnerOp`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TopologicalSpace ContinuousLinearMap OperatorDilation
open scoped ComplexConjugate InnerProduct InnerProductSpace

namespace Papers.arxiv_2508_13742

universe u

private lemma clm_one_comp' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] F) :
    (1 : F →L[ℂ] F) ∘L A = A := by ext; rfl

private lemma clm_comp_one' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] F) :
    A ∘L (1 : E →L[ℂ] E) = A := by ext; rfl

private lemma withLp_prod_ext {A B : Type*} {x y : WithLp 2 (A × B)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective (p := 2) (Prod.ext h1 h2)

private lemma coe_orthogonalProjectionOnto_of_mem {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] {K : Submodule ℂ L} [CompleteSpace K] {x : L} (hx : x ∈ K) :
    ((K.orthogonalProjectionOnto x : K) : L) = x :=
  congrArg Subtype.val (K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩)

private lemma re_star_mul_lt_one_of_polydisc' {d : ℕ} {τ z : Fin d → ℂ}
    (hτ : τ ∈ distinguishedTorus d) (hz : z ∈ polydisc d) :
    star τ * z ∈ ltOneRePolydisc d :=
  mem_ltOneRePolydisc.mpr fun j ↦ by
    have h1 : (star (τ j) * z j).re ≤ ‖star (τ j) * z j‖ := Complex.re_le_norm _
    rw [norm_mul, norm_star, mem_distinguishedTorus.mp hτ j, one_mul] at h1
    exact h1.trans_lt (mem_polydisc.mp hz j)

private lemma star_mul_self_of_distinguishedTorus {d : ℕ} {τ : Fin d → ℂ}
    (hτ : τ ∈ distinguishedTorus d) (j : Fin d) : star (τ j) * τ j = 1 := by
  rw [RCLike.star_def, RCLike.conj_mul, mem_distinguishedTorus.mp hτ j]; norm_num

private lemma self_mul_star_of_distinguishedTorus {d : ℕ} {τ : Fin d → ℂ}
    (hτ : τ ∈ distinguishedTorus d) (j : Fin d) : τ j * star (τ j) = 1 := by
  rw [mul_comm]; exact star_mul_self_of_distinguishedTorus hτ j

private lemma norm_aglerTupleOp_le_one_of_torus {d : ℕ} {L : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (od : OrthogonalDecomp d L) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) :
    ‖aglerTupleOp od.P τ‖ ≤ 1 :=
  od.norm_aglerTupleOp_le_of_forall zero_le_one fun j ↦ (mem_distinguishedTorus.mp hτ j).le

private lemma aglerTupleOp_comp_star_mul {d : ℕ} {L : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (od : OrthogonalDecomp d L) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (z : Fin d → ℂ) :
    aglerTupleOp od.P τ ∘L aglerTupleOp od.P (star τ * z) = aglerTupleOp od.P z := by
  have h1 : aglerTupleOp od.P τ = (aglerTupleOp od.P (star τ))† := by
    rw [od.adjoint_aglerTupleOp, star_star]
  rw [h1, od.adjoint_aglerTupleOp_comp, aglerTupleOp_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, Pi.mul_apply, star_star]
  rw [← mul_assoc, self_mul_star_of_distinguishedTorus hτ j, one_mul]

private lemma aglerTupleOp_star_comp {d : ℕ} {L : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (od : OrthogonalDecomp d L) (τ z : Fin d → ℂ) :
    aglerTupleOp od.P (star τ) ∘L aglerTupleOp od.P z = aglerTupleOp od.P (star τ * z) := by
  rw [← od.adjoint_aglerTupleOp, od.adjoint_aglerTupleOp_comp, aglerTupleOp_def]
  rfl

private lemma aglerTupleOp_comp_star_self {d : ℕ} {L : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (od : OrthogonalDecomp d L) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) :
    aglerTupleOp od.P τ ∘L aglerTupleOp od.P (star τ) = 1 := by
  have h := aglerTupleOp_comp_star_mul od hτ 1
  rw [mul_one, aglerTupleOp_one, od.sum_eq_one] at h
  exact h

private lemma eq_proj_add_orth {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (N : Submodule ℂ L) [CompleteSpace N] (x : L) :
    x = (N.orthogonalProjectionOnto x : L) + (Nᗮ.orthogonalProjectionOnto x : L) := by
  have hsplit : N.subtypeL ∘L N.orthogonalProjectionOnto +
      Nᗮ.subtypeL ∘L Nᗮ.orthogonalProjectionOnto = 1 := by
    change N.starProjection + Nᗮ.starProjection = 1
    rw [N.starProjection_orthogonal', add_sub_cancel]
  have h := (congrArg (· x) hsplit).symm
  rw [one_apply_eq_self, add_apply, comp_apply, comp_apply] at h
  exact h

private lemma inner_eq_proj_add_orth {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (N : Submodule ℂ L) [CompleteSpace N] (x y : L) :
    ⟪x, y⟫_ℂ = ⟪N.orthogonalProjectionOnto x, N.orthogonalProjectionOnto y⟫_ℂ +
      ⟪Nᗮ.orthogonalProjectionOnto x, Nᗮ.orthogonalProjectionOnto y⟫_ℂ := by
  have h12 : ⟪(N.orthogonalProjectionOnto x : L), (Nᗮ.orthogonalProjectionOnto y : L)⟫_ℂ = 0 :=
    (Nᗮ.orthogonalProjectionOnto y).2 _ (N.orthogonalProjectionOnto x).2
  have h21 : ⟪(Nᗮ.orthogonalProjectionOnto x : L), (N.orthogonalProjectionOnto y : L)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, (Nᗮ.orthogonalProjectionOnto x).2 _ (N.orthogonalProjectionOnto y).2,
      map_zero]
  conv_lhs => rw [eq_proj_add_orth N x, eq_proj_add_orth N y]
  rw [inner_add_left, inner_add_right, inner_add_right, h12, h21, add_zero, zero_add]
  rfl

/-! ### Part 1 (Section 5): Fixed-Point Subspace and Algebraic Orthogonality (Lemma 5.2) -/

section AlgebraicOrthogonality

variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- The closed fixed-point subspace `N = ker(1 - D ∘L τ_P)` used for desingularization at `τ`. -/
def desingKer (m : PolydiscAglerDecomp φ L) (D : L →L[ℂ] L) (τ : Fin d → ℂ) : Submodule ℂ L :=
  LinearMap.ker (((1 : L →L[ℂ] L) - D ∘L aglerTupleOp m.decomp.P τ).toLinearMap)

/-- Definitional formula for `desingKer`. -/
theorem desingKer_def (m : PolydiscAglerDecomp φ L) (D : L →L[ℂ] L) (τ : Fin d → ℂ) :
    desingKer m D τ =
      LinearMap.ker (((1 : L →L[ℂ] L) - D ∘L aglerTupleOp m.decomp.P τ).toLinearMap) := by
  unfold desingKer; rfl

/-- Membership characterization of `desingKer`. -/
@[simp] theorem mem_desingKer {m : PolydiscAglerDecomp φ L} {D : L →L[ℂ] L} {τ : Fin d → ℂ}
    {x : L} : x ∈ desingKer m D τ ↔ (D ∘L aglerTupleOp m.decomp.P τ) x = x := by
  rw [desingKer_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self,
    sub_eq_zero, eq_comm]

/-- `desingKer m D τ` is a closed subspace of `L`. -/
theorem isClosed_desingKer (m : PolydiscAglerDecomp φ L) (D : L →L[ℂ] L) (τ : Fin d → ℂ) :
    IsClosed (desingKer m D τ : Set L) := by
  have heq : (desingKer m D τ : Set L) =
      ((1 : L →L[ℂ] L) - D ∘L aglerTupleOp m.decomp.P τ) ⁻¹' {0} := by
    ext x; simp [desingKer_def]
  rw [heq]
  exact isClosed_singleton.preimage ((1 : L →L[ℂ] L) - D ∘L aglerTupleOp m.decomp.P τ).continuous

/-- Completeness of `desingKer m D τ` as a closed subspace of the Hilbert space `L`. -/
theorem completeSpace_desingKer (m : PolydiscAglerDecomp φ L) (D : L →L[ℂ] L) (τ : Fin d → ℂ) :
    CompleteSpace (desingKer m D τ) :=
  (isClosed_desingKer m D τ).completeSpace_coe

/-- For a contraction `T` on a Hilbert space `L`, `T x = x` if and only if `T† x = x`. -/
theorem adjoint_apply_eq_self_iff_of_norm_le_one {T : L →L[ℂ] L} (hT : ‖T‖ ≤ 1) (x : L) :
    (T†) x = x ↔ T x = x := by
  have himp : ∀ {S : L →L[ℂ] L}, ‖S‖ ≤ 1 → S x = x → (S†) x = x := fun {S} hS hSx ↦ by
    have hns : ‖(S†) x - x‖ ^ 2 ≤ 0 := by
      have hexp : ‖(S†) x - x‖ ^ 2 = ‖(S†) x‖ ^ 2 - 2 * (⟪(S†) x, x⟫_ℂ).re + ‖x‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ)]; rfl
      have hre : (⟪(S†) x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
        rw [ContinuousLinearMap.adjoint_inner_left, hSx]
        simpa [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
      have hnorm : ‖(S†) x‖ ≤ ‖x‖ := by
        calc ‖(S†) x‖ ≤ ‖S†‖ * ‖x‖ := (S†).le_opNorm x
          _ = ‖S‖ * ‖x‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg x)
          _ = ‖x‖ := one_mul _
      have hsq : ‖(S†) x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hns (sq_nonneg _))))
  refine ⟨fun h ↦ ?_, himp hT⟩
  have h1 := himp (S := T†) (by rwa [ContinuousLinearMap.adjoint.norm_map]) h
  rwa [ContinuousLinearMap.adjoint_adjoint] at h1

/-- Lemma 5.2 (algebraic orthogonality of `τ̄_P β`): for any
contractive realization `r` of `m` and `τ ∈ 𝕋^d`, `aglerTupleOp m.decomp.P (star τ) r.β ∈ Nᗮ`. -/
theorem star_aglerTupleOp_beta_mem_desingKer_orth {m : PolydiscAglerDecomp φ L}
    (r : PolydiscRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) :
    aglerTupleOp m.decomp.P (star τ) r.β ∈ (desingKer m r.D τ)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  have hDx : r.D (aglerTupleOp m.decomp.P τ x) = x := mem_desingKer.mp hx
  let p : WithLp 2 (ℂ × L) := WithLp.toLp 2 (0, aglerTupleOp m.decomp.P τ x)
  have hτ_iso := m.decomp.isometry_aglerTupleOp_of_mem_distinguishedTorus hτ
  have hp_norm : ‖p‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := WithLp.prod_norm_sq_eq_of_L2 p
    change ‖p‖ ^ 2 = ‖(0 : ℂ)‖ ^ 2 + ‖aglerTupleOp m.decomp.P τ x‖ ^ 2 at h
    rw [h, norm_zero, zero_pow two_ne_zero, zero_add, hτ_iso.norm_map_of_map_zero (map_zero _)]
  have hLp_sq : ‖colligationCLM r.a r.β r.γ r.D p‖ ^ 2 =
      ‖⟪r.β, aglerTupleOp m.decomp.P τ x⟫_ℂ‖ ^ 2 + ‖x‖ ^ 2 := by
    have h := WithLp.prod_norm_sq_eq_of_L2 (colligationCLM r.a r.β r.γ r.D p)
    have hfst : (colligationCLM r.a r.β r.γ r.D p).fst = ⟪r.β, aglerTupleOp m.decomp.P τ x⟫_ℂ := by
      change r.a * 0 + ⟪r.β, aglerTupleOp m.decomp.P τ x⟫_ℂ = _
      rw [mul_zero, zero_add]
    have hsnd : (colligationCLM r.a r.β r.γ r.D p).snd = x := by
      change (0 : ℂ) • r.γ + r.D (aglerTupleOp m.decomp.P τ x) = x
      rw [zero_smul, zero_add, hDx]
    rw [h, hfst, hsnd]
  have hle : ‖colligationCLM r.a r.β r.γ r.D p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
    exact (le_opNorm _ p).trans (mul_le_of_le_one_left (norm_nonneg p) r.norm_colligationCLM_le_one)
  have hinner0 : ⟪r.β, aglerTupleOp m.decomp.P τ x⟫_ℂ = 0 := by
    have hsq0 : ‖⟪r.β, aglerTupleOp m.decomp.P τ x⟫_ℂ‖ ^ 2 ≤ 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  calc ⟪x, aglerTupleOp m.decomp.P (star τ) r.β⟫_ℂ
      = ⟪x, ((aglerTupleOp m.decomp.P τ)†) r.β⟫_ℂ := by rw [m.decomp.adjoint_aglerTupleOp]
    _ = ⟪aglerTupleOp m.decomp.P τ x, r.β⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = starRingEnd ℂ ⟪r.β, aglerTupleOp m.decomp.P τ x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = 0 := by rw [hinner0, map_zero]

/-- For any contraction `T` on a Hilbert space `L`, `range (1 - T) ≤ (ker (1 - T))ᗮ`
(Lemma 5.2). -/
theorem range_one_sub_le_desingKer_orth {T : L →L[ℂ] L} (hT : ‖T‖ ≤ 1) :
    LinearMap.range (((1 : L →L[ℂ] L) - T).toLinearMap) ≤
      (LinearMap.ker (((1 : L →L[ℂ] L) - T).toLinearMap))ᗮ := by
  rintro _ ⟨z, rfl⟩
  rw [Submodule.mem_orthogonal]
  intro x hx
  have hTx : T x = x := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self,
      sub_eq_zero] at hx
    exact hx.symm
  have hTadjx : (T†) x = x := (adjoint_apply_eq_self_iff_of_norm_le_one hT x).mpr hTx
  change ⟪x, z - T z⟫_ℂ = 0
  rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hTadjx, sub_self]

/-- Lemma 5.2 (algebraic orthogonality of `γ`): if `r.γ ∈ range (1 - D ∘L τ_P)`, then
`r.γ ∈ (desingKer m r.D τ)ᗮ`. -/
theorem gamma_mem_desingKer_orth_of_mem_range {m : PolydiscAglerDecomp φ L}
    (r : PolydiscRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hγ : r.γ ∈
      LinearMap.range (((1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp m.decomp.P τ).toLinearMap)) :
    r.γ ∈ (desingKer m r.D τ)ᗮ := by
  have hnorm : ‖r.D ∘L aglerTupleOp m.decomp.P τ‖ ≤ 1 :=
    (opNorm_comp_le _ _).trans <|
      (mul_le_mul r.norm_D_le_one (norm_aglerTupleOp_le_one_of_torus m.decomp hτ)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [desingKer_def]
  exact range_one_sub_le_desingKer_orth hnorm hγ

end AlgebraicOrthogonality

/-! ### Part 2 (Section 8): Block Diagonalization of `D ∘L τ_P` on `N ⊕ Nᗮ` -/

section BlockDiagonalization

variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- The compressed state operator `Q = P_{Nᗮ} (D ∘L τ_P) ι_{Nᗮ}` on `Nᗮ`. -/
def desingStateOp (m : PolydiscAglerDecomp φ L) (D : L →L[ℂ] L) (τ : Fin d → ℂ) :
    (desingKer m D τ)ᗮ →L[ℂ] (desingKer m D τ)ᗮ :=
  (desingKer m D τ)ᗮ.orthogonalProjectionOnto ∘L
    (D ∘L aglerTupleOp m.decomp.P τ) ∘L (desingKer m D τ)ᗮ.subtypeL

/-- Definitional formula for `desingStateOp`. -/
theorem desingStateOp_def (m : PolydiscAglerDecomp φ L) (D : L →L[ℂ] L) (τ : Fin d → ℂ) :
    desingStateOp m D τ =
      (desingKer m D τ)ᗮ.orthogonalProjectionOnto ∘L
        (D ∘L aglerTupleOp m.decomp.P τ) ∘L (desingKer m D τ)ᗮ.subtypeL := by
  unfold desingStateOp; rfl

/-- Pointwise evaluation of `desingStateOp`. -/
@[simp] theorem desingStateOp_apply (m : PolydiscAglerDecomp φ L) (D : L →L[ℂ] L)
    (τ : Fin d → ℂ) (y : (desingKer m D τ)ᗮ) :
    desingStateOp m D τ y =
      (desingKer m D τ)ᗮ.orthogonalProjectionOnto ((D ∘L aglerTupleOp m.decomp.P τ) (y : L)) := by
  rw [desingStateOp_def]; rfl

/-- The compressed state operator `desingStateOp m r.D τ` is a contraction. -/
theorem desingStateOp_norm_le_one {m : PolydiscAglerDecomp φ L} (r : PolydiscRealization m)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) :
    ‖desingStateOp m r.D τ‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul, desingStateOp_apply]
  have h1 : ‖(desingKer m r.D τ)ᗮ.orthogonalProjectionOnto
      ((r.D ∘L aglerTupleOp m.decomp.P τ) (y : L))‖ ≤
      ‖(r.D ∘L aglerTupleOp m.decomp.P τ) (y : L)‖ :=
    (desingKer m r.D τ)ᗮ.norm_orthogonalProjectionOnto_apply_le _
  have hτ_iso := m.decomp.isometry_aglerTupleOp_of_mem_distinguishedTorus hτ
  have h2 : ‖(r.D ∘L aglerTupleOp m.decomp.P τ) (y : L)‖ ≤ ‖(y : L)‖ := by
    calc ‖r.D (aglerTupleOp m.decomp.P τ (y : L))‖
        ≤ ‖r.D‖ * ‖aglerTupleOp m.decomp.P τ (y : L)‖ := r.D.le_opNorm _
      _ ≤ 1 * ‖aglerTupleOp m.decomp.P τ (y : L)‖ :=
          mul_le_mul_of_nonneg_right r.norm_D_le_one (norm_nonneg _)
      _ = ‖(y : L)‖ := by rw [one_mul, hτ_iso.norm_map_of_map_zero (map_zero _)]
  exact h1.trans h2

/-- `D ∘L τ_P` maps `(desingKer m r.D τ)ᗮ` into itself. -/
theorem mapsTo_desingKer_orth_D_comp_tau {m : PolydiscAglerDecomp φ L}
    (r : PolydiscRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    {y : L} (hy : y ∈ (desingKer m r.D τ)ᗮ) :
    (r.D ∘L aglerTupleOp m.decomp.P τ) y ∈ (desingKer m r.D τ)ᗮ := by
  have hnorm : ‖r.D ∘L aglerTupleOp m.decomp.P τ‖ ≤ 1 :=
    (opNorm_comp_le _ _).trans <|
      (mul_le_mul r.norm_D_le_one (norm_aglerTupleOp_le_one_of_torus m.decomp hτ)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [Submodule.mem_orthogonal] at hy ⊢
  intro x hx
  have hTx : (r.D ∘L aglerTupleOp m.decomp.P τ) x = x := mem_desingKer.mp hx
  have hTadjx : ((r.D ∘L aglerTupleOp m.decomp.P τ)†) x = x :=
    (adjoint_apply_eq_self_iff_of_norm_le_one hnorm x).mpr hTx
  rw [← ContinuousLinearMap.adjoint_inner_left, hTadjx]
  exact hy x hx

/-- On `(desingKer m r.D τ)ᗮ`, `desingStateOp` agrees directly with `D ∘L τ_P`. -/
theorem subtypeL_desingStateOp_apply {m : PolydiscAglerDecomp φ L}
    (r : PolydiscRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (y : (desingKer m r.D τ)ᗮ) :
    ((desingStateOp m r.D τ y : (desingKer m r.D τ)ᗮ) : L) =
      (r.D ∘L aglerTupleOp m.decomp.P τ) (y : L) := by
  rw [desingStateOp_apply]
  exact coe_orthogonalProjectionOnto_of_mem (mapsTo_desingKer_orth_D_comp_tau r hτ y.2)

/-- `1 - desingStateOp m r.D τ` is injective on `Nᗮ` (`ker(1 - Q) = {0}`). -/
theorem ker_one_sub_desingStateOp_eq_bot {m : PolydiscAglerDecomp φ L}
    (r : PolydiscRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) :
    LinearMap.ker (((1 : (desingKer m r.D τ)ᗮ →L[ℂ] (desingKer m r.D τ)ᗮ) -
      desingStateOp m r.D τ).toLinearMap) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self,
    sub_eq_zero] at hy
  have hmemN : (y : L) ∈ desingKer m r.D τ := by
    rw [mem_desingKer, ← subtypeL_desingStateOp_apply r hτ y, ← hy]
  have hinner : ⟪(y : L), (y : L)⟫_ℂ = 0 := y.2 (y : L) hmemN
  exact Subtype.ext (inner_self_eq_zero.mp hinner)

private lemma proj_desingKer_D_comp_tau {m : PolydiscAglerDecomp φ L}
    (r : PolydiscRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    [CompleteSpace (desingKer m r.D τ)] (v : L) :
    (desingKer m r.D τ).orthogonalProjectionOnto ((r.D ∘L aglerTupleOp m.decomp.P τ) v) =
      (desingKer m r.D τ).orthogonalProjectionOnto v := by
  let N := desingKer m r.D τ
  conv_lhs => rw [eq_proj_add_orth N v]
  rw [map_add, map_add, mem_desingKer.mp (N.orthogonalProjectionOnto v).2,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (mapsTo_desingKer_orth_D_comp_tau r hτ (Nᗮ.orthogonalProjectionOnto v).2),
    add_zero]

private lemma proj_desingKer_orth_D_comp_tau {m : PolydiscAglerDecomp φ L}
    (r : PolydiscRealization m) {τ : Fin d → ℂ}
    [CompleteSpace (desingKer m r.D τ)] (v : L) :
    (desingKer m r.D τ)ᗮ.orthogonalProjectionOnto ((r.D ∘L aglerTupleOp m.decomp.P τ) v) =
      desingStateOp m r.D τ ((desingKer m r.D τ)ᗮ.orthogonalProjectionOnto v) := by
  let N := desingKer m r.D τ
  conv_lhs => rw [eq_proj_add_orth N v]
  rw [map_add, map_add, mem_desingKer.mp (N.orthogonalProjectionOnto v).2]
  have hzero : Nᗮ.orthogonalProjectionOnto (N.orthogonalProjectionOnto v : L) = 0 := by
    refine Subtype.ext ?_
    have hmem : (N.orthogonalProjectionOnto v : L) ∈ Nᗮᗮ :=
      Submodule.le_orthogonal_orthogonal N (N.orthogonalProjectionOnto v).2
    simpa using congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hmem)
  rw [hzero, zero_add, desingStateOp_apply]

end BlockDiagonalization

/-! ### Part 3 (Section 8): Construction of the Desingularized Generalized Model `(Nᗮ, u, I)` -/

section DesingModel

variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private lemma block_aglerTupleOp_left {od : OrthogonalDecomp d L} {N : Submodule ℂ L}
    [CompleteSpace N] (db : DecompBlocks od N) (μ : Fin d → ℂ) (x : L) :
    N.orthogonalProjectionOnto (aglerTupleOp od.P μ x) =
      aglerTupleOp db.X μ (N.orthogonalProjectionOnto x) +
        rectTupleOp db.B μ (Nᗮ.orthogonalProjectionOnto x) := by
  rw [aglerTupleOp_apply, map_sum, aglerTupleOp_apply, rectTupleOp_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, db.block_proj_left j x, smul_add]

private lemma block_aglerTupleOp_right {od : OrthogonalDecomp d L} {N : Submodule ℂ L}
    [CompleteSpace N] (db : DecompBlocks od N) (μ : Fin d → ℂ) (x : L) :
    Nᗮ.orthogonalProjectionOnto (aglerTupleOp od.P μ x) =
      rectTupleOp (fun j ↦ (db.B j)†) μ (N.orthogonalProjectionOnto x) +
        aglerTupleOp db.Y μ (Nᗮ.orthogonalProjectionOnto x) := by
  rw [aglerTupleOp_apply, map_sum, rectTupleOp_apply, aglerTupleOp_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, db.block_proj_right j x, smul_add]

private lemma desing_N_eq_zero {m : PolydiscAglerDecomp φ L} (r : PolydiscRealization m)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hγ : r.γ ∈ (desingKer m r.D τ)ᗮ)
    [CompleteSpace (desingKer m r.D τ)] {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    (desingKer m r.D τ).orthogonalProjectionOnto
      (aglerTupleOp m.decomp.P (star τ * z) (m.v z)) =
      (desingKer m r.D τ).orthogonalProjectionOnto (m.v z) := by
  let N := desingKer m r.D τ
  have hstate := r.one_sub_apply_v hz
  have hcomp : r.D (aglerTupleOp m.decomp.P z (m.v z)) =
      (r.D ∘L aglerTupleOp m.decomp.P τ) (aglerTupleOp m.decomp.P (star τ * z) (m.v z)) := by
    have h := congrArg (fun A : L →L[ℂ] L ↦ r.D (A (m.v z)))
      (aglerTupleOp_comp_star_mul m.decomp hτ z)
    simpa only [comp_apply] using h.symm
  have hproj := congrArg N.orthogonalProjectionOnto hstate
  rw [sub_apply, one_apply_eq_self, comp_apply, hcomp, map_sub,
    proj_desingKer_D_comp_tau r hτ, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hγ]
    at hproj
  exact (sub_eq_zero.mp hproj).symm

/-- Equation `(8.8)`: the `N`-component `w(z) = P_N v(z)` is
determined by `u(z) = P_{Nᗮ} v(z)` via `(1 - (τ̄ z)_X)⁻¹ (τ̄ z)_B u(z)`. -/
theorem desing_w_eq {m : PolydiscAglerDecomp φ L} (r : PolydiscRealization m)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hγ : r.γ ∈ (desingKer m r.D τ)ᗮ)
    [CompleteSpace (desingKer m r.D τ)] {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    let N := desingKer m r.D τ
    let db := DecompBlocks.canonical m.decomp N
    N.orthogonalProjectionOnto (m.v z) =
      Ring.inverse (1 - aglerTupleOp db.X (star τ * z))
        (rectTupleOp db.B (star τ * z) (Nᗮ.orthogonalProjectionOnto (m.v z))) := by
  intro N db
  have h1 := desing_N_eq_zero r hτ hγ hz
  rw [block_aglerTupleOp_left db] at h1
  have hlin : (1 - aglerTupleOp db.X (star τ * z)) (N.orthogonalProjectionOnto (m.v z)) =
      rectTupleOp db.B (star τ * z) (Nᗮ.orthogonalProjectionOnto (m.v z)) := by
    rw [sub_apply, one_apply_eq_self]
    exact sub_eq_of_eq_add' h1.symm
  have hu : IsUnit (1 - aglerTupleOp db.X (star τ * z)) :=
    db.isPositivePartition_X.isUnit_one_sub_aglerTupleOp (re_star_mul_lt_one_of_polydisc' hτ hz)
  have hcancel := congrArg (· (N.orthogonalProjectionOnto (m.v z))) (Ring.inverse_mul_cancel _ hu)
  rw [ContinuousLinearMap.mul_def, comp_apply, one_apply_eq_self, hlin] at hcancel
  exact hcancel.symm

/-- Equation `(8.15)`: orthogonal block action of
`(τ̄ z)_P` on `m.v z` for `z ∈ polydisc d`. -/
theorem desing_tauStar_lambda_v_eq {m : PolydiscAglerDecomp φ L} (r : PolydiscRealization m)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hγ : r.γ ∈ (desingKer m r.D τ)ᗮ)
    [CompleteSpace (desingKer m r.D τ)] {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    let N := desingKer m r.D τ
    let db := DecompBlocks.canonical m.decomp N
    N.orthogonalProjectionOnto (aglerTupleOp m.decomp.P (star τ * z) (m.v z)) =
        N.orthogonalProjectionOnto (m.v z) ∧
      Nᗮ.orthogonalProjectionOnto (aglerTupleOp m.decomp.P (star τ * z) (m.v z)) =
        desingInnerOp db.Y τ z (Nᗮ.orthogonalProjectionOnto (m.v z)) := by
  intro N db
  refine ⟨desing_N_eq_zero r hτ hγ hz, ?_⟩
  rw [block_aglerTupleOp_right db, desing_w_eq r hτ hγ hz]
  have hschur := db.schur_complement_eq (re_star_mul_lt_one_of_polydisc' hτ hz)
  have hI : 1 - Ring.inverse (aglerTupleOp db.Y (fun j ↦ (1 - (star τ * z) j)⁻¹)) =
      desingInnerOp db.Y τ z := by
    rw [desingInnerOp_def]; rfl
  rw [hI] at hschur
  have happ := congrArg (· (Nᗮ.orthogonalProjectionOnto (m.v z))) hschur
  simpa only [add_apply, comp_apply, add_comm] using happ

/-- Equation `(8.11)`: desingularized state equation
`(1 - Q ∘L I(z)) u(z) = P_{Nᗮ} γ` on `polydisc d`. -/
theorem desing_state_eq {m : PolydiscAglerDecomp φ L} (r : PolydiscRealization m)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hγ : r.γ ∈ (desingKer m r.D τ)ᗮ)
    [CompleteSpace (desingKer m r.D τ)] {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    let N := desingKer m r.D τ
    let db := DecompBlocks.canonical m.decomp N
    ((1 : Nᗮ →L[ℂ] Nᗮ) - desingStateOp m r.D τ ∘L desingInnerOp db.Y τ z)
      (Nᗮ.orthogonalProjectionOnto (m.v z)) = Nᗮ.orthogonalProjectionOnto r.γ := by
  intro N db
  have hstate := r.one_sub_apply_v hz
  have hcomp : r.D (aglerTupleOp m.decomp.P z (m.v z)) =
      (r.D ∘L aglerTupleOp m.decomp.P τ) (aglerTupleOp m.decomp.P (star τ * z) (m.v z)) := by
    have h := congrArg (fun A : L →L[ℂ] L ↦ r.D (A (m.v z)))
      (aglerTupleOp_comp_star_mul m.decomp hτ z)
    simpa only [comp_apply] using h.symm
  have hproj := congrArg Nᗮ.orthogonalProjectionOnto hstate
  rw [sub_apply, one_apply_eq_self, comp_apply, hcomp, map_sub,
    proj_desingKer_orth_D_comp_tau r, (desing_tauStar_lambda_v_eq r hτ hγ hz).2] at hproj
  simpa only [sub_apply, one_apply_eq_self, comp_apply] using hproj

/-- The **desingularized generalized model** `(Nᗮ, u, I)` associated with a separable Agler
model `m`, contractive realization `r`, and `τ ∈ 𝕋^d` with `r.γ ∈ Nᗮ` (Theorem 8.2). -/
def desingGeneralizedModel [SeparableSpace L] (m : PolydiscAglerDecomp φ L)
    (r : PolydiscRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hγ : r.γ ∈ (desingKer m r.D τ)ᗮ) :
    GeneralizedModel φ (desingKer m r.D τ)ᗮ :=
  let _ : CompleteSpace (desingKer m r.D τ) := completeSpace_desingKer m r.D τ
  let db := DecompBlocks.canonical m.decomp (desingKer m r.D τ)
  { separable := inferInstance
    u := fun z ↦ (desingKer m r.D τ)ᗮ.orthogonalProjectionOnto (m.v z)
    I := desingInnerOp db.Y τ
    differentiableOn_u :=
      (desingKer m r.D τ)ᗮ.orthogonalProjectionOnto.differentiable.differentiableOn.comp
        m.differentiableOn_v (Set.mapsTo_univ _ _)
    differentiableOn_I := differentiableOn_desingInnerOp_polydisc db.isPositivePartition_Y hτ
    norm_I_lt_one := fun _ hz ↦ norm_desingInnerOp_lt_one db.isPositivePartition_Y hτ hz
    model_eq := fun μ hμ z hz ↦ by
      let N := desingKer m r.D τ
      have h1 := m.model_eq μ hμ z hz
      change 1 - star (φ μ) * φ z =
        ⟪m.v μ, m.v z - ((aglerTupleOp m.decomp.P μ)†) (aglerTupleOp m.decomp.P z (m.v z))⟫_ℂ at h1
      rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right] at h1
      have hτ_inner : ⟪aglerTupleOp m.decomp.P μ (m.v μ), aglerTupleOp m.decomp.P z (m.v z)⟫_ℂ =
          ⟪aglerTupleOp m.decomp.P (star τ * μ) (m.v μ),
            aglerTupleOp m.decomp.P (star τ * z) (m.v z)⟫_ℂ := by
        have hmul : ∀ w : Fin d → ℂ, aglerTupleOp m.decomp.P (star τ)
            (aglerTupleOp m.decomp.P w (m.v w)) =
            aglerTupleOp m.decomp.P (star τ * w) (m.v w) := fun w ↦ by
          simpa only [comp_apply] using
            congrArg (· (m.v w)) (aglerTupleOp_star_comp m.decomp τ w)
        symm
        rw [← hmul μ, ← hmul z, ← ContinuousLinearMap.adjoint_inner_right,
          m.decomp.adjoint_aglerTupleOp, star_star]
        have hcomp : aglerTupleOp m.decomp.P τ (aglerTupleOp m.decomp.P (star τ)
            (aglerTupleOp m.decomp.P z (m.v z))) = aglerTupleOp m.decomp.P z (m.v z) := by
          simpa only [comp_apply, one_apply_eq_self] using
            congrArg (· (aglerTupleOp m.decomp.P z (m.v z)))
              (aglerTupleOp_comp_star_self m.decomp hτ)
        rw [hcomp]
      rw [hτ_inner, inner_eq_proj_add_orth N (m.v μ) (m.v z),
        inner_eq_proj_add_orth N (aglerTupleOp m.decomp.P (star τ * μ) (m.v μ))
          (aglerTupleOp m.decomp.P (star τ * z) (m.v z)),
        (desing_tauStar_lambda_v_eq r hτ hγ hμ).1,
        (desing_tauStar_lambda_v_eq r hτ hγ hz).1,
        (desing_tauStar_lambda_v_eq r hτ hγ hμ).2,
        (desing_tauStar_lambda_v_eq r hτ hγ hz).2] at h1
      rw [h1]
      change ⟪N.orthogonalProjectionOnto (m.v μ), N.orthogonalProjectionOnto (m.v z)⟫_ℂ +
          ⟪Nᗮ.orthogonalProjectionOnto (m.v μ), Nᗮ.orthogonalProjectionOnto (m.v z)⟫_ℂ -
        (⟪N.orthogonalProjectionOnto (m.v μ), N.orthogonalProjectionOnto (m.v z)⟫_ℂ +
          ⟪desingInnerOp db.Y τ μ (Nᗮ.orthogonalProjectionOnto (m.v μ)),
            desingInnerOp db.Y τ z (Nᗮ.orthogonalProjectionOnto (m.v z))⟫_ℂ) =
        ⟪Nᗮ.orthogonalProjectionOnto (m.v μ),
          Nᗮ.orthogonalProjectionOnto (m.v z) -
            ((desingInnerOp db.Y τ μ)†)
              (desingInnerOp db.Y τ z (Nᗮ.orthogonalProjectionOnto (m.v z)))⟫_ℂ
      rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
      ring }

/-- Model vector projection of `desingGeneralizedModel`. -/
@[simp] theorem desingGeneralizedModel_u [SeparableSpace L] (m : PolydiscAglerDecomp φ L)
    (r : PolydiscRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hγ : r.γ ∈ (desingKer m r.D τ)ᗮ) :
    (desingGeneralizedModel m r hτ hγ).u =
      fun z ↦ (desingKer m r.D τ)ᗮ.orthogonalProjectionOnto (m.v z) := by
  unfold desingGeneralizedModel; rfl

/-- Model operator projection of `desingGeneralizedModel`. -/
@[simp] theorem desingGeneralizedModel_I [SeparableSpace L] (m : PolydiscAglerDecomp φ L)
    (r : PolydiscRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hγ : r.γ ∈ (desingKer m r.D τ)ᗮ) [CompleteSpace (desingKer m r.D τ)] :
    (desingGeneralizedModel m r hτ hγ).I =
      desingInnerOp (DecompBlocks.canonical m.decomp (desingKer m r.D τ)).Y τ := by
  unfold desingGeneralizedModel
  congr 1

/-- The desingularized generalized model `desingGeneralizedModel m r hτ hγ` is inner. -/
theorem desingGeneralizedModel_isInner [SeparableSpace L] (m : PolydiscAglerDecomp φ L)
    (r : PolydiscRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hγ : r.γ ∈ (desingKer m r.D τ)ᗮ) :
    (desingGeneralizedModel m r hτ hγ).IsInner := by
  let _ : CompleteSpace (desingKer m r.D τ) := completeSpace_desingKer m r.D τ
  rw [GeneralizedModel.isInner_iff, desingGeneralizedModel_I]
  exact isOperatorInner_desingInnerOp
    (DecompBlocks.canonical m.decomp (desingKer m r.D τ)).isPositivePartition_Y hτ

end DesingModel

/-! ### Part 4 (Section 8): Boundary Properties, Operator Carapoint, and Nontrivial Padding -/

section BoundaryAndPadding

variable {d : ℕ} {M : Type u} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]

private lemma re_star_mul_lt_one_of_torus_ne' {τ ζ : Fin d → ℂ}
    (hτ : τ ∈ distinguishedTorus d) (hζ : ζ ∈ distinguishedTorus d) (hne : ∀ j, ζ j ≠ τ j)
    (j : Fin d) : (star (τ j) * ζ j).re < 1 := by
  have hu : ‖star (τ j) * ζ j‖ = 1 := by
    rw [norm_mul, norm_star, mem_distinguishedTorus.mp hτ j, mem_distinguishedTorus.mp hζ j,
      mul_one]
  have hdiff : 1 - star (τ j) * ζ j ≠ 0 := fun h0 ↦ by
    have heq : τ j - ζ j = 0 := by
      calc τ j - ζ j = τ j - (τ j * star (τ j)) * ζ j := by
              rw [self_mul_star_of_distinguishedTorus hτ j, one_mul]
        _ = τ j * (1 - star (τ j) * ζ j) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact hne j (sub_eq_zero.mp heq).symm
  have hpos : 0 < ‖1 - star (τ j) * ζ j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdiff)
  have hsq : ‖1 - star (τ j) * ζ j‖ ^ 2 = 2 * (1 - (star (τ j) * ζ j).re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hns : (star (τ j) * ζ j).re * (star (τ j) * ζ j).re +
        (star (τ j) * ζ j).im * (star (τ j) * ζ j).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
    simp only [sub_re, one_re, sub_im, one_im, zero_sub, mul_neg, neg_mul, neg_neg]; linarith
  rw [hsq] at hpos; linarith

/-- Theorem 8.2 (2): `desingInnerOp Y τ` extends analytically to every `ζ ∈ 𝕋^d` with
`∀ j, ζ j ≠ τ j`. -/
theorem extendsAnalyticallyAt_desingInnerOp_of_ne {Y : Fin d → (M →L[ℂ] M)}
    (hY : IsPositivePartition Y) {τ ζ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hζ : ζ ∈ distinguishedTorus d) (hne : ∀ j, ζ j ≠ τ j) :
    ExtendsAnalyticallyAt (desingInnerOp Y τ) ζ := by
  rw [extendsAnalyticallyAt_iff]
  refine ⟨{z : Fin d → ℂ | ∀ j, (star (τ j) * z j).re < 1}, desingInnerOp Y τ, ?_,
    re_star_mul_lt_one_of_torus_ne' hτ hζ hne, differentiableOn_desingInnerOp hY τ,
    Set.eqOn_refl _ _⟩
  have hset : {z : Fin d → ℂ | ∀ j, (star (τ j) * z j).re < 1} =
      ⋂ j : Fin d, (fun z : Fin d → ℂ ↦ (star (τ j) * z j).re) ⁻¹' Set.Iio 1 := by
    ext z; simp
  rw [hset]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_Iio.preimage <|
    Complex.continuous_re.comp (continuous_const.mul (continuous_apply j))

/-- Theorem 8.2 (3a): on a nontrivial Hilbert space `M`, `τ ∈ 𝕋^d` is an operator carapoint for
`desingInnerOp Y τ`. -/
theorem isOpCarapoint_desingInnerOp [Nontrivial M] {Y : Fin d → (M →L[ℂ] M)}
    (hY : IsPositivePartition Y) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) :
    IsOpCarapoint (desingInnerOp Y τ) τ := by
  have hd : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    subst hd0
    have h10 : (1 : M →L[ℂ] M) = 0 := by simpa using (isPositivePartition_iff.mp hY).2.2.symm
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact hx (by simpa using congrArg (· x) h10)
  have hτ_bd : τ ∈ polydiscBoundary d := distinguishedTorus_subset_polydiscBoundary hd hτ
  rw [isOpCarapoint_iff]
  refine ⟨differentiableOn_desingInnerOp_polydisc hY hτ,
    fun z hz ↦ (norm_desingInnerOp_lt_one hY hτ hz).le, hτ, ?_⟩
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let z : ℕ → Fin d → ℂ := fun n ↦ (r n : ℂ) • τ
  obtain ⟨hz_pol, hz_lim, _⟩ := isNTSeq_iff.mp (isNTSeq_radial hτ_bd)
  have hquot : ∀ n, (1 - ‖desingInnerOp Y τ (z n)‖) / (1 - ‖z n‖) = 1 := fun n ↦ by
    have hr_pos : 0 < r n := by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp [r]; linarith
    have hr_lt : r n < 1 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      dsimp [r]; linarith [one_div_pos.mpr hpos]
    have hIn : ‖desingInnerOp Y τ (z n)‖ = r n := by
      rw [desingInnerOp_smul_self hY hτ (ne_of_lt hr_lt), norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, norm_one, mul_one]
    have hzn : ‖z n‖ = r n := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        norm_eq_one_of_mem_polydiscBoundary hτ_bd, mul_one]
    rw [hIn, hzn, div_self (sub_pos.mpr hr_lt).ne']
  have hle : Filter.liminf
      (fun w ↦ (((1 - ‖desingInnerOp Y τ w‖) / (1 - ‖w‖) : ℝ) : EReal)) (𝓝[polydisc d] τ) ≤
      (1 : EReal) :=
    (liminf_le_liminf_of_le
      (tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Eventually.of_forall hz_pol⟩)).trans
      (liminf_le_of_frequently_le' (Filter.frequently_map.mpr <|
        Frequently.of_forall fun n ↦ by rw [hquot n]; exact le_rfl))
  exact hle.trans_lt (EReal.coe_lt_top (1 : ℝ))

/-- Theorem 8.2 (3b): `desingInnerOp Y τ` has non-tangential limit `1` in operator norm at `τ`. -/
theorem hasNTLimit_desingInnerOp_one {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) :
    HasNTLimit (desingInnerOp Y τ) τ (1 : M →L[ℂ] M) := by
  rw [hasNTLimit_iff]
  by_cases hd0 : d = 0
  · subst hd0
    have h10 : (1 : M →L[ℂ] M) = 0 := by simpa using (isPositivePartition_iff.mp hY).2.2.symm
    have hI1 : ∀ z, desingInnerOp Y τ z = 1 := fun z ↦ by
      ext x
      have h0 : desingInnerOp Y τ z x = 0 := by
        have h := congrArg (· (desingInnerOp Y τ z x)) h10
        rwa [one_apply_eq_self, zero_apply] at h
      have hx : x = 0 := by
        have h := congrArg (· x) h10
        rwa [one_apply_eq_self, zero_apply] at h
      rw [h0, one_apply_eq_self, hx]
    intro S _
    rw [show desingInnerOp Y τ = fun _ ↦ 1 from funext hI1]
    exact tendsto_const_nhds
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  intro S hS
  obtain ⟨hS_sub, _, c, hc, hbd⟩ := isNTApproach_iff.mp hS
  have hnorm_le : ∀ z ∈ polydisc d,
      ‖desingInnerOp Y τ z - 1‖ ≤ ‖z - τ‖ ^ 2 / (1 - ‖z‖) := fun z hz ↦ by
    have hre := re_star_mul_lt_one_of_polydisc' hτ hz
    have hsub : desingInnerOp Y τ z - 1 =
        -Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - (star τ * z) j)⁻¹)) := by
      rw [desingInnerOp_def]; abel
    rw [hsub, norm_neg]
    refine (hY.norm_inverse_aglerTupleOp_one_sub_inv_le hd hre).trans ?_
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have hnum : ‖1 - (star τ * z) j‖ ≤ ‖z - τ‖ := by
      have heq : 1 - (star τ * z) j = star (τ j) * (τ j - z j) := by
        simp only [Pi.mul_apply, Pi.star_apply]
        rw [mul_sub, star_mul_self_of_distinguishedTorus hτ j]
      rw [heq, norm_mul, norm_star, mem_distinguishedTorus.mp hτ j, one_mul, norm_sub_rev]
      exact norm_le_pi_norm (z - τ) j
    have hden_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (norm_lt_one_of_mem_polydisc hz)
    have hden_le : 1 - ‖z‖ ≤ 1 - ((star τ * z) j).re := by
      have hre_le : ((star τ * z) j).re ≤ ‖z j‖ := by
        calc ((star τ * z) j).re ≤ ‖(star τ * z) j‖ := Complex.re_le_norm _
          _ = ‖z j‖ := by
              simp only [Pi.mul_apply, Pi.star_apply, norm_mul, norm_star,
                mem_distinguishedTorus.mp hτ j, one_mul]
      linarith [norm_le_pi_norm z j]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hnum 2) hden_pos hden_le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun z ↦ c * ‖z - τ‖) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hpol := hS_sub hz
    have hden_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (norm_lt_one_of_mem_polydisc hpol)
    have hquot : ‖z - τ‖ / (1 - ‖z‖) ≤ c := (div_le_iff₀ hden_pos).mpr (hbd z hz)
    calc ‖desingInnerOp Y τ z - 1‖ ≤ ‖z - τ‖ ^ 2 / (1 - ‖z‖) := hnorm_le z hpol
      _ = ‖z - τ‖ * (‖z - τ‖ / (1 - ‖z‖)) := by ring
      _ ≤ ‖z - τ‖ * c := mul_le_mul_of_nonneg_left hquot (norm_nonneg _)
      _ = c * ‖z - τ‖ := mul_comm _ _
  · have ht : Tendsto (fun z : Fin d → ℂ ↦ c * ‖z - τ‖) (𝓝[S] τ) (𝓝 (c * ‖τ - τ‖)) :=
      ((continuous_id.sub continuous_const).norm.const_mul c).continuousWithinAt.tendsto
    simpa using ht

end BoundaryAndPadding

/-! #### Nontrivial Direct-Sum Padding (`M ⊕ ℂ`) -/

private lemma withLp_fst_sum {ι A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (s : Finset ι) (f : ι → WithLp 2 (A × B)) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma withLp_snd_sum {ι A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (s : Finset ι) (f : ι → WithLp 2 (A × B)) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Left inclusion `x ↦ (x, 0)` from `M` into `WithLp 2 (M × ℂ)`. -/
def padInlCLM (M : Type u) [NormedAddCommGroup M] [InnerProductSpace ℂ M] :
    M →L[ℂ] WithLp 2 (M × ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
      map_add' := fun x y ↦ withLp_prod_ext (by simp) (by simp)
      map_smul' := fun α x ↦ withLp_prod_ext (by simp) (by simp) }
    1 fun x ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖WithLp.toLp 2 (x, (0 : ℂ))‖ ^ 2 ≤ ‖x‖ ^ 2
      have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, (0 : ℂ)))
      change ‖WithLp.toLp 2 (x, (0 : ℂ))‖ ^ 2 = ‖x‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 at h
      rw [h]; simp

section PaddingBasic

variable {d : ℕ} {M : Type u} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- Evaluation of `padInlCLM`. -/
@[simp] theorem padInlCLM_apply (x : M) : padInlCLM M x = WithLp.toLp 2 (x, 0) := by
  unfold padInlCLM; rfl

/-- Block-diagonal operator `A ⊕ c • 1_ℂ` on `WithLp 2 (M × ℂ)`. -/
def padOp (A : M →L[ℂ] M) (c : ℂ) : WithLp 2 (M × ℂ) →L[ℂ] WithLp 2 (M × ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ WithLp.toLp 2 (A p.fst, c * p.snd)
      map_add' := fun p q ↦ withLp_prod_ext (by simp) (by simp [mul_add])
      map_smul' := fun α p ↦ withLp_prod_ext (by simp) (by simp [mul_left_comm]) }
    (max ‖A‖ ‖c‖) fun p ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_of_le_left (norm_nonneg _))
        (norm_nonneg _))).mp ?_
      change ‖WithLp.toLp 2 (A p.fst, c * p.snd)‖ ^ 2 ≤ (max ‖A‖ ‖c‖ * ‖p‖) ^ 2
      have h1 := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (A p.fst, c * p.snd))
      have h2 := WithLp.prod_norm_sq_eq_of_L2 p
      change ‖WithLp.toLp 2 (A p.fst, c * p.snd)‖ ^ 2 = ‖A p.fst‖ ^ 2 + ‖c * p.snd‖ ^ 2 at h1
      rw [h1, mul_pow, h2, mul_add]
      have hA : ‖A p.fst‖ ^ 2 ≤ max ‖A‖ ‖c‖ ^ 2 * ‖p.fst‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
      have hc : ‖c * p.snd‖ ^ 2 ≤ max ‖A‖ ‖c‖ ^ 2 * ‖p.snd‖ ^ 2 := by
        rw [norm_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) 2
      linarith

/-- Evaluation of `padOp A c`. -/
@[simp] theorem padOp_apply (A : M →L[ℂ] M) (c : ℂ) (p : WithLp 2 (M × ℂ)) :
    padOp A c p = WithLp.toLp 2 (A p.fst, c * p.snd) := by
  unfold padOp; rfl

private lemma padOp_comp (A₁ A₂ : M →L[ℂ] M) (c₁ c₂ : ℂ) :
    padOp A₁ c₁ ∘L padOp A₂ c₂ = padOp (A₁ ∘L A₂) (c₁ * c₂) :=
  ContinuousLinearMap.ext fun p ↦ withLp_prod_ext (by simp) (by simp [mul_assoc])

private lemma padOp_one : padOp (1 : M →L[ℂ] M) 1 = 1 :=
  ContinuousLinearMap.ext fun p ↦ withLp_prod_ext (by simp) (by simp)

private lemma padOp_sub (A₁ A₂ : M →L[ℂ] M) (c₁ c₂ : ℂ) :
    padOp A₁ c₁ - padOp A₂ c₂ = padOp (A₁ - A₂) (c₁ - c₂) :=
  ContinuousLinearMap.ext fun p ↦ withLp_prod_ext (by simp) (by simp [sub_mul])

private lemma padOp_isPositive {A : M →L[ℂ] M} (hA : A.IsPositive) {r : ℝ} (hr : 0 ≤ r) :
    (padOp A (r : ℂ)).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro p
  have hinner : ⟪padOp A (r : ℂ) p, p⟫_ℂ =
      ⟪A p.fst, p.fst⟫_ℂ + (r : ℂ) * (star p.snd * p.snd) := by
    rw [padOp_apply, WithLp.prod_inner_apply]
    change ⟪A p.fst, p.fst⟫_ℂ + ⟪(r : ℂ) * p.snd, p.snd⟫_ℂ = _
    congr 1
    rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    simp only [RCLike.star_def]
    ring
  have hnorm : star p.snd * p.snd = ((‖p.snd‖ ^ 2 : ℝ) : ℂ) := by
    simp [RCLike.star_def, RCLike.conj_mul]
  rw [hinner, hnorm, ← Complex.ofReal_mul]
  have hAp := (ContinuousLinearMap.isPositive_iff_complex A).mp hA p.fst
  refine ⟨?_, ?_⟩
  · simp only [RCLike.re_to_complex, add_re, Complex.ofReal_re, Complex.ofReal_add]
    exact congrArg (· + ((r * ‖p.snd‖ ^ 2 : ℝ) : ℂ)) hAp.1
  · simp only [RCLike.re_to_complex, add_re, Complex.ofReal_re]
    exact add_nonneg hAp.2 (mul_nonneg hr (sq_nonneg _))

/-- Positive partition on `WithLp 2 (M × ℂ)` extending `Y` by `1_ℂ` on coordinate `0`. -/
def padPartition (hd : 0 < d) (Y : Fin d → (M →L[ℂ] M)) :
    Fin d → (WithLp 2 (M × ℂ) →L[ℂ] WithLp 2 (M × ℂ)) :=
  fun j ↦ padOp (Y j) (if j = ⟨0, hd⟩ then 1 else 0)

/-- Evaluation of `padPartition`. -/
@[simp] theorem padPartition_apply (hd : 0 < d) (Y : Fin d → (M →L[ℂ] M)) (j : Fin d) :
    padPartition hd Y j = padOp (Y j) (if j = ⟨0, hd⟩ then 1 else 0) := by
  unfold padPartition; rfl

/-- `padPartition hd Y` is a positive partition of unity on `WithLp 2 (M × ℂ)`. -/
theorem isPositivePartition_padPartition (hd : 0 < d) {Y : Fin d → (M →L[ℂ] M)}
    (hY : IsPositivePartition Y) : IsPositivePartition (padPartition hd Y) := by
  obtain ⟨hY1, hY2, hYsum⟩ := isPositivePartition_iff.mp hY
  rw [isPositivePartition_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [padPartition_apply]
    split_ifs
    · exact_mod_cast padOp_isPositive (hY1 j) zero_le_one
    · exact_mod_cast padOp_isPositive (hY1 j) le_rfl
  · rw [padPartition_apply, ← padOp_one, padOp_sub]
    split_ifs
    · rw [sub_self]; exact_mod_cast padOp_isPositive (hY2 j) le_rfl
    · rw [sub_zero]; exact_mod_cast padOp_isPositive (hY2 j) zero_le_one
  · refine ContinuousLinearMap.ext fun p ↦ withLp_prod_ext ?_ ?_
    · rw [sum_apply, withLp_fst_sum, one_apply_eq_self]
      simp [← sum_apply, hYsum]
    · rw [sum_apply, withLp_snd_sum, one_apply_eq_self]
      simp

end PaddingBasic

section PaddingComplete

variable {d : ℕ} {M : Type u} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]

/-- Explicit block-diagonal formula for `desingInnerOp (padPartition hd Y) τ z`. -/
theorem desingInnerOp_padPartition (hd : 0 < d) {Y : Fin d → (M →L[ℂ] M)}
    (hY : IsPositivePartition Y) {τ z : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hz : z ∈ polydisc d) :
    desingInnerOp (padPartition hd Y) τ z =
      padOp (desingInnerOp Y τ z) (star (τ ⟨0, hd⟩) * z ⟨0, hd⟩) := by
  have hre := re_star_mul_lt_one_of_polydisc' hτ hz
  have h1ne : 1 - star (τ ⟨0, hd⟩) * z ⟨0, hd⟩ ≠ 0 := fun h0 ↦ by
    have hre0 := congrArg Complex.re h0
    rw [sub_re, one_re, zero_re] at hre0
    have hlt := mem_ltOneRePolydisc.mp hre ⟨0, hd⟩
    simp only [Pi.mul_apply, Pi.star_apply] at hlt
    linarith
  set W := aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹)
  set c := (1 - star (τ ⟨0, hd⟩) * z ⟨0, hd⟩)⁻¹
  have hWp : aglerTupleOp (padPartition hd Y) (fun j ↦ (1 - star (τ j) * z j)⁻¹) = padOp W c := by
    refine ContinuousLinearMap.ext fun p ↦ withLp_prod_ext ?_ ?_
    · rw [aglerTupleOp_apply, withLp_fst_sum, padOp_apply]
      simp [W, aglerTupleOp_apply]
    · rw [aglerTupleOp_apply, withLp_snd_sum, padOp_apply]
      simp [c]
  have hWu : IsUnit W := hY.isUnit_aglerTupleOp_one_sub_inv hre
  have hcne : c ≠ 0 := inv_ne_zero h1ne
  let u : (WithLp 2 (M × ℂ) →L[ℂ] WithLp 2 (M × ℂ))ˣ :=
    { val := padOp W c
      inv := padOp (Ring.inverse W) c⁻¹
      val_inv := by
        change padOp W c ∘L padOp (Ring.inverse W) c⁻¹ = 1
        rw [padOp_comp, ← ContinuousLinearMap.mul_def, Ring.mul_inverse_cancel _ hWu,
          mul_inv_cancel₀ hcne, padOp_one]
      inv_val := by
        change padOp (Ring.inverse W) c⁻¹ ∘L padOp W c = 1
        rw [padOp_comp, ← ContinuousLinearMap.mul_def, Ring.inverse_mul_cancel _ hWu,
          inv_mul_cancel₀ hcne, padOp_one] }
  rw [desingInnerOp_def, hWp, show padOp W c = ↑u from rfl, Ring.inverse_unit, desingInnerOp_def,
    ← padOp_one, show (↑u⁻¹ : WithLp 2 (M × ℂ) →L[ℂ] WithLp 2 (M × ℂ)) =
      padOp (Ring.inverse W) c⁻¹ from rfl, padOp_sub]
  have hc1 : 1 - c⁻¹ = star (τ ⟨0, hd⟩) * z ⟨0, hd⟩ := by dsimp [c]; simp
  rw [hc1]

/-- Direct-sum padding of a generalized model with `I = desingInnerOp Y τ` to the always-nontrivial
separable Hilbert space `WithLp 2 (M × ℂ)`. -/
def padGeneralizedModel {φ : (Fin d → ℂ) → ℂ} (hd : 0 < d) (gm : GeneralizedModel φ M)
    (Y : Fin d → (M →L[ℂ] M)) (hY : IsPositivePartition Y) {τ : Fin d → ℂ}
    (hτ : τ ∈ distinguishedTorus d) (hI : gm.I = desingInnerOp Y τ) :
    GeneralizedModel φ (WithLp 2 (M × ℂ)) where
  separable := let _ := gm.separable; inferInstance
  u := fun z ↦ padInlCLM M (gm.u z)
  I := desingInnerOp (padPartition hd Y) τ
  differentiableOn_u := (padInlCLM M).differentiable.differentiableOn.comp gm.differentiableOn_u
    (Set.mapsTo_univ _ _)
  differentiableOn_I :=
    differentiableOn_desingInnerOp_polydisc (isPositivePartition_padPartition hd hY) hτ
  norm_I_lt_one := fun _ hz ↦
    norm_desingInnerOp_lt_one (isPositivePartition_padPartition hd hY) hτ hz
  model_eq := fun μ hμ z hz ↦ by
    have hm := gm.model_eq μ hμ z hz
    change 1 - star (φ μ) * φ z =
      ⟪gm.u μ, gm.u z - ((gm.I μ)†) (gm.I z (gm.u z))⟫_ℂ at hm
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, hI] at hm
    change 1 - star (φ μ) * φ z =
      ⟪padInlCLM M (gm.u μ), padInlCLM M (gm.u z) -
        ((desingInnerOp (padPartition hd Y) τ μ)†)
          (desingInnerOp (padPartition hd Y) τ z (padInlCLM M (gm.u z)))⟫_ℂ
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
      desingInnerOp_padPartition hd hY hτ hμ, desingInnerOp_padPartition hd hY hτ hz]
    simp only [padInlCLM_apply, padOp_apply, WithLp.prod_inner_apply]
    change 1 - star (φ μ) * φ z =
      (⟪gm.u μ, gm.u z⟫_ℂ + ⟪(0 : ℂ), (0 : ℂ)⟫_ℂ) -
        (⟪desingInnerOp Y τ μ (gm.u μ), desingInnerOp Y τ z (gm.u z)⟫_ℂ +
          ⟪star (τ ⟨0, hd⟩) * μ ⟨0, hd⟩ * 0, star (τ ⟨0, hd⟩) * z ⟨0, hd⟩ * 0⟫_ℂ)
    simp only [mul_zero, inner_zero_left, add_zero]
    exact hm

/-- Vector map of `padGeneralizedModel`. -/
@[simp] theorem padGeneralizedModel_u {φ : (Fin d → ℂ) → ℂ} (hd : 0 < d)
    (gm : GeneralizedModel φ M) (Y : Fin d → (M →L[ℂ] M)) (hY : IsPositivePartition Y)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hI : gm.I = desingInnerOp Y τ) :
    (padGeneralizedModel hd gm Y hY hτ hI).u = fun z ↦ padInlCLM M (gm.u z) := by
  unfold padGeneralizedModel; rfl

/-- Operator map of `padGeneralizedModel`. -/
@[simp] theorem padGeneralizedModel_I {φ : (Fin d → ℂ) → ℂ} (hd : 0 < d)
    (gm : GeneralizedModel φ M) (Y : Fin d → (M →L[ℂ] M)) (hY : IsPositivePartition Y)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hI : gm.I = desingInnerOp Y τ) :
    (padGeneralizedModel hd gm Y hY hτ hI).I = desingInnerOp (padPartition hd Y) τ := by
  unfold padGeneralizedModel; rfl

/-- Direct-sum padding preserves `C`-points. -/
theorem isCPointOfModel_padGeneralizedModel {φ : (Fin d → ℂ) → ℂ} (hd : 0 < d)
    {gm : GeneralizedModel φ M} {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hI : gm.I = desingInnerOp Y τ)
    (hC : IsCPointOfModel gm τ) :
    IsCPointOfModel (padGeneralizedModel hd gm Y hY hτ hI) τ := by
  obtain ⟨hτ_bd, uτ, huτ⟩ := isCPointOfModel_iff.mp hC
  rw [isCPointOfModel_iff]
  exact ⟨hτ_bd, padInlCLM M uτ, hasNTLimit_iff.mpr fun S hS ↦
    ((padInlCLM M).continuous.tendsto uτ).comp ((hasNTLimit_iff.mp huτ) S hS)⟩

/-- Direct-sum padding of a unitary realization `u` by setting `D' = D ⊕ (-1_ℂ)`. -/
def padGeneralizedUnitaryRealization {φ : (Fin d → ℂ) → ℂ} (hd : 0 < d)
    {gm : GeneralizedModel φ M} (u : GeneralizedUnitaryRealization gm)
    (Y : Fin d → (M →L[ℂ] M)) (hY : IsPositivePartition Y) {τ : Fin d → ℂ}
    (hτ : τ ∈ distinguishedTorus d) (hI : gm.I = desingInnerOp Y τ) :
    GeneralizedUnitaryRealization (padGeneralizedModel hd gm Y hY hτ hI) where
  a := u.a
  β := padInlCLM M u.β
  γ := padInlCLM M u.γ
  D := padOp u.D (-1)
  isometry_colligationCLM := by
    refine AddMonoidHomClass.isometry_of_norm _ fun p ↦
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hL := WithLp.prod_norm_sq_eq_of_L2
      (colligationCLM u.a (padInlCLM M u.β) (padInlCLM M u.γ) (padOp u.D (-1)) p)
    have hS := WithLp.prod_norm_sq_eq_of_L2
      ((colligationCLM u.a (padInlCLM M u.β) (padInlCLM M u.γ) (padOp u.D (-1)) p).snd)
    have hP := WithLp.prod_norm_sq_eq_of_L2 p
    have hPs := WithLp.prod_norm_sq_eq_of_L2 p.snd
    let q : WithLp 2 (ℂ × M) := WithLp.toLp 2 (p.fst, p.snd.fst)
    have hq_iso := congrArg (· ^ 2) (u.isometry_colligationCLM.norm_map_of_map_zero (map_zero _) q)
    have hLq := WithLp.prod_norm_sq_eq_of_L2 (colligationCLM u.a u.β u.γ u.D q)
    have hq := WithLp.prod_norm_sq_eq_of_L2 q
    have hfst : (colligationCLM u.a (padInlCLM M u.β) (padInlCLM M u.γ) (padOp u.D (-1)) p).fst =
        (colligationCLM u.a u.β u.γ u.D q).fst := by
      simp [q, WithLp.prod_inner_apply]
    have hsnd1 : ((colligationCLM u.a (padInlCLM M u.β) (padInlCLM M u.γ)
        (padOp u.D (-1)) p).snd).fst = (colligationCLM u.a u.β u.γ u.D q).snd := by
      simp [q]
    have hsnd2 : ((colligationCLM u.a (padInlCLM M u.β) (padInlCLM M u.γ)
        (padOp u.D (-1)) p).snd).snd = -p.snd.snd := by
      simp
    rw [hL, hS, hfst, hsnd1, hsnd2, norm_neg, hP, hPs]
    change ‖(colligationCLM u.a u.β u.γ u.D q).fst‖ ^ 2 +
      (‖(colligationCLM u.a u.β u.γ u.D q).snd‖ ^ 2 + ‖p.snd.snd‖ ^ 2) =
      ‖p.fst‖ ^ 2 + (‖p.snd.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2)
    change ‖q‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd.fst‖ ^ 2 at hq
    linarith
  surjective_colligationCLM := fun p' ↦ by
    obtain ⟨q, hq⟩ := u.surjective_colligationCLM (WithLp.toLp 2 (p'.fst, p'.snd.fst))
    refine ⟨WithLp.toLp 2 (q.fst, WithLp.toLp 2 (q.snd, -p'.snd.snd)), ?_⟩
    have hfst := congrArg (fun x : WithLp 2 (ℂ × M) ↦ x.fst) hq
    have hsnd := congrArg (fun x : WithLp 2 (ℂ × M) ↦ x.snd) hq
    refine withLp_prod_ext ?_ (withLp_prod_ext ?_ ?_)
    · simpa [WithLp.prod_inner_apply] using hfst
    · simpa using hsnd
    · simp
  apply_model := fun z hz ↦ by
    have hm := u.apply_model z hz
    have hfst := congrArg (fun x : WithLp 2 (ℂ × M) ↦ x.fst) hm
    have hsnd := congrArg (fun x : WithLp 2 (ℂ × M) ↦ x.snd) hm
    rw [padGeneralizedModel_u, padGeneralizedModel_I, desingInnerOp_padPartition hd hY hτ hz]
    refine withLp_prod_ext ?_ (withLp_prod_ext ?_ ?_)
    · simpa [hI, WithLp.prod_inner_apply] using hfst
    · simpa [hI] using hsnd
    · simp

/-- State operator of `padGeneralizedUnitaryRealization`. -/
@[simp] theorem padGeneralizedUnitaryRealization_D {φ : (Fin d → ℂ) → ℂ} (hd : 0 < d)
    {gm : GeneralizedModel φ M} (u : GeneralizedUnitaryRealization gm)
    (Y : Fin d → (M →L[ℂ] M)) (hY : IsPositivePartition Y) {τ : Fin d → ℂ}
    (hτ : τ ∈ distinguishedTorus d) (hI : gm.I = desingInnerOp Y τ) :
    (padGeneralizedUnitaryRealization hd u Y hY hτ hI).D = padOp u.D (-1) := by
  unfold padGeneralizedUnitaryRealization; rfl

omit [CompleteSpace M] in
/-- `ker(1 - padOp D (-1)) = ⊥` whenever `ker(1 - D) = ⊥`. -/
theorem ker_one_sub_padOp_neg_one_eq_bot {D : M →L[ℂ] M}
    (hker : LinearMap.ker (((1 : M →L[ℂ] M) - D).toLinearMap) = ⊥) :
    LinearMap.ker (((1 : WithLp 2 (M × ℂ) →L[ℂ] WithLp 2 (M × ℂ)) - padOp D (-1)).toLinearMap) =
      ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self,
    sub_eq_zero] at hp
  have h1 : p.fst = D p.fst := by simpa using congrArg (fun x : WithLp 2 (M × ℂ) ↦ x.fst) hp
  have h2 : p.snd = -p.snd := by simpa using congrArg (fun x : WithLp 2 (M × ℂ) ↦ x.snd) hp
  have hp1 : p.fst = 0 := by
    have hmem : p.fst ∈ LinearMap.ker (((1 : M →L[ℂ] M) - D).toLinearMap) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self,
        sub_eq_zero]
      exact h1
    rwa [hker, Submodule.mem_bot] at hmem
  have hp2 : p.snd = 0 := by
    have : (2 : ℂ) * p.snd = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  exact withLp_prod_ext hp1 hp2

end PaddingComplete

/-! ### Part 5 (Section 8): Desingularized Unitary Realization (Corollary 8.3 Algebraic Core) -/

section DesingUnitaryRealization

variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- Corollary 8.3: unitary realization
`(a, P_{Nᗮ}(τ̄_P β), P_{Nᗮ} γ, Q)` of the desingularized generalized model `(Nᗮ, u, I)`. -/
def desingUnitaryRealization [SeparableSpace L] (m : PolydiscAglerDecomp φ L)
    (u : PolydiscUnitaryRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hγ : u.γ ∈ (desingKer m u.D τ)ᗮ) :
    GeneralizedUnitaryRealization
      (desingGeneralizedModel m u.toPolydiscRealization hτ hγ) := by
  let r := u.toPolydiscRealization
  let _ : CompleteSpace (desingKer m r.D τ) := completeSpace_desingKer m r.D τ
  let N := desingKer m r.D τ
  have hγ' : r.γ ∈ Nᗮ := hγ
  have hβ_orth : aglerTupleOp m.decomp.P (star τ) r.β ∈ Nᗮ :=
    star_aglerTupleOp_beta_mem_desingKer_orth r hτ
  let β' : Nᗮ := Nᗮ.orthogonalProjectionOnto (aglerTupleOp m.decomp.P (star τ) r.β)
  let γ' : Nᗮ := Nᗮ.orthogonalProjectionOnto r.γ
  let Q : Nᗮ →L[ℂ] Nᗮ := desingStateOp m r.D τ
  let U : WithLp 2 (ℂ × L) → WithLp 2 (ℂ × L) := fun p ↦
    colligationCLM r.a r.β r.γ r.D (WithLp.toLp 2 (p.fst, aglerTupleOp m.decomp.P τ p.snd))
  have hU_iso : ∀ p : WithLp 2 (ℂ × L), ‖U p‖ = ‖p‖ := fun p ↦ by
    have h1 := u.isometry_colligationCLM.norm_map_of_map_zero (map_zero _)
      (WithLp.toLp 2 (p.fst, aglerTupleOp m.decomp.P τ p.snd))
    rw [show U p = colligationCLM u.a u.β u.γ u.D
      (WithLp.toLp 2 (p.fst, aglerTupleOp m.decomp.P τ p.snd)) from rfl, h1]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hA := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (p.fst, aglerTupleOp m.decomp.P τ p.snd))
    have hB := WithLp.prod_norm_sq_eq_of_L2 p
    change ‖WithLp.toLp 2 (p.fst, aglerTupleOp m.decomp.P τ p.snd)‖ ^ 2 =
      ‖p.fst‖ ^ 2 + ‖aglerTupleOp m.decomp.P τ p.snd‖ ^ 2 at hA
    have hτ_iso := m.decomp.isometry_aglerTupleOp_of_mem_distinguishedTorus hτ
    rw [hA, hB, hτ_iso.norm_map_of_map_zero (map_zero _)]
  have hU_restrict : ∀ q : WithLp 2 (ℂ × Nᗮ),
      U (WithLp.toLp 2 (q.fst, (q.snd : L))) =
        WithLp.toLp 2 ((colligationCLM r.a β' γ' Q q).fst,
          ((colligationCLM r.a β' γ' Q q).snd : L)) := fun q ↦ by
    refine withLp_prod_ext ?_ ?_
    · change r.a * q.fst + ⟪r.β, aglerTupleOp m.decomp.P τ (q.snd : L)⟫_ℂ =
        r.a * q.fst + ⟪β', q.snd⟫_ℂ
      congr 1
      rw [← ContinuousLinearMap.adjoint_inner_left, m.decomp.adjoint_aglerTupleOp]
      have hβcoe : (β' : L) = aglerTupleOp m.decomp.P (star τ) r.β :=
        coe_orthogonalProjectionOnto_of_mem hβ_orth
      rw [← hβcoe]; rfl
    · change q.fst • r.γ + r.D (aglerTupleOp m.decomp.P τ (q.snd : L)) =
        q.fst • (γ' : L) + (Q q.snd : L)
      have hγcoe : (γ' : L) = r.γ := coe_orthogonalProjectionOnto_of_mem hγ'
      have hQcoe : (Q q.snd : L) = (r.D ∘L aglerTupleOp m.decomp.P τ) (q.snd : L) :=
        subtypeL_desingStateOp_apply r hτ q.snd
      rw [hγcoe, hQcoe]; rfl
  refine
    { a := r.a
      β := β'
      γ := γ'
      D := Q
      isometry_colligationCLM := AddMonoidHomClass.isometry_of_norm _ fun q ↦ by
        have hnorm_emb : ∀ (c : ℂ) (y : Nᗮ),
            ‖WithLp.toLp 2 (c, (y : L))‖ = ‖WithLp.toLp 2 (c, y)‖ := fun c y ↦
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
            have h1 := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (c, (y : L)))
            have h2 := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (c, y))
            simpa using h1.trans h2.symm
        calc ‖colligationCLM r.a β' γ' Q q‖
            = ‖WithLp.toLp 2 ((colligationCLM r.a β' γ' Q q).fst,
                ((colligationCLM r.a β' γ' Q q).snd : L))‖ :=
              (hnorm_emb _ _).symm
          _ = ‖U (WithLp.toLp 2 (q.fst, (q.snd : L)))‖ := by rw [← hU_restrict q]
          _ = ‖WithLp.toLp 2 (q.fst, (q.snd : L))‖ := hU_iso _
          _ = ‖q‖ := hnorm_emb q.fst q.snd
      surjective_colligationCLM := fun q' ↦ by
        obtain ⟨p0, hp0⟩ := u.surjective_colligationCLM (WithLp.toLp 2 (q'.fst, (q'.snd : L)))
        let x : L := aglerTupleOp m.decomp.P (star τ) p0.snd
        have hτx : aglerTupleOp m.decomp.P τ x = p0.snd := by
          simpa only [x, comp_apply, one_apply_eq_self] using
            congrArg (· p0.snd) (aglerTupleOp_comp_star_self m.decomp hτ)
        have hUx : U (WithLp.toLp 2 (p0.fst, x)) = WithLp.toLp 2 (q'.fst, (q'.snd : L)) := by
          change colligationCLM u.a u.β u.γ u.D
            (WithLp.toLp 2 (p0.fst, aglerTupleOp m.decomp.P τ x)) = _
          rw [hτx]; exact hp0
        let w : N := N.orthogonalProjectionOnto x
        let y : Nᗮ := Nᗮ.orthogonalProjectionOnto x
        have hx : x = (w : L) + (y : L) := eq_proj_add_orth N x
        have hUw_snd : (U (WithLp.toLp 2 (p0.fst, x))).snd =
            (w : L) + (p0.fst • r.γ + (r.D ∘L aglerTupleOp m.decomp.P τ) (y : L)) := by
          change p0.fst • r.γ + (r.D ∘L aglerTupleOp m.decomp.P τ) x = _
          rw [hx, map_add, mem_desingKer.mp w.2]; abel
        have hprojN : w = 0 := by
          have h1 := congrArg (fun p : WithLp 2 (ℂ × L) ↦ N.orthogonalProjectionOnto p.snd) hUx
          rw [hUw_snd, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
            Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
              (Submodule.add_mem _ (Submodule.smul_mem _ _ hγ')
                (mapsTo_desingKer_orth_D_comp_tau r hτ y.2)),
            add_zero, show (WithLp.toLp 2 (q'.fst, (q'.snd : L))).snd = (q'.snd : L) from rfl,
            Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal q'.snd.2] at h1
          exact h1
        have hxy : x = (y : L) := by rw [hx, hprojN, Submodule.coe_zero, zero_add]
        refine ⟨WithLp.toLp 2 (p0.fst, y), ?_⟩
        have harg : WithLp.toLp 2 ((WithLp.toLp 2 (p0.fst, y)).fst,
            ((WithLp.toLp 2 (p0.fst, y)).snd : L)) = WithLp.toLp 2 (p0.fst, x) := by
          rw [hxy]; rfl
        have heq : WithLp.toLp 2
            ((colligationCLM r.a β' γ' Q (WithLp.toLp 2 (p0.fst, y))).fst,
              ((colligationCLM r.a β' γ' Q (WithLp.toLp 2 (p0.fst, y))).snd : L)) =
            WithLp.toLp 2 (q'.fst, (q'.snd : L)) :=
          (hU_restrict (WithLp.toLp 2 (p0.fst, y))).symm.trans ((congrArg U harg).trans hUx)
        refine withLp_prod_ext ?_ (Subtype.ext ?_)
        · exact congrArg (fun p : WithLp 2 (ℂ × L) ↦ p.fst) heq
        · exact congrArg (fun p : WithLp 2 (ℂ × L) ↦ p.snd) heq
      apply_model := fun z hz ↦ by
        rw [desingGeneralizedModel_u m r hτ hγ', desingGeneralizedModel_I m r hτ hγ']
        refine withLp_prod_ext ?_ ?_
        · change r.a * 1 + ⟪β', desingInnerOp (DecompBlocks.canonical m.decomp N).Y τ z
            (Nᗮ.orthogonalProjectionOnto (m.v z))⟫_ℂ = φ z
          have hβcoe : (β' : L) = aglerTupleOp m.decomp.P (star τ) r.β :=
            coe_orthogonalProjectionOnto_of_mem hβ_orth
          have hinner : ⟪β', desingInnerOp (DecompBlocks.canonical m.decomp N).Y τ z
              (Nᗮ.orthogonalProjectionOnto (m.v z))⟫_ℂ =
              ⟪r.β, aglerTupleOp m.decomp.P z (m.v z)⟫_ℂ := by
            rw [← (desing_tauStar_lambda_v_eq r hτ hγ' hz).2,
              Nᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left β', hβcoe,
              ← m.decomp.adjoint_aglerTupleOp, ContinuousLinearMap.adjoint_inner_left]
            have h := congrArg (· (m.v z)) (aglerTupleOp_comp_star_mul m.decomp hτ z)
            simpa only [comp_apply] using congrArg (⟪r.β, ·⟫_ℂ) h
          rw [mul_one, hinner]
          have hfst := congrArg (fun p : WithLp 2 (ℂ × L) ↦ p.fst) (r.apply_model z hz)
          change r.a * 1 + ⟪r.β, aglerTupleOp m.decomp.P z (m.v z)⟫_ℂ = φ z at hfst
          rw [mul_one] at hfst
          exact hfst
        · change (1 : ℂ) • γ' + Q (desingInnerOp (DecompBlocks.canonical m.decomp N).Y τ z
            (Nᗮ.orthogonalProjectionOnto (m.v z))) = Nᗮ.orthogonalProjectionOnto (m.v z)
          have hst := desing_state_eq r hτ hγ' hz
          dsimp only at hst
          rw [sub_apply, one_apply_eq_self, comp_apply] at hst
          rw [one_smul]
          dsimp only [γ', Q, N]
          exact eq_of_sub_eq_zero (by rw [← hst]; abel) }

/-- Feedthrough projection of `desingUnitaryRealization`. -/
@[simp] theorem desingUnitaryRealization_a [SeparableSpace L] (m : PolydiscAglerDecomp φ L)
    (u : PolydiscUnitaryRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hγ : u.γ ∈ (desingKer m u.D τ)ᗮ) :
    (desingUnitaryRealization m u hτ hγ).a = u.a := by
  unfold desingUnitaryRealization; rfl

/-- Output-vector projection of `desingUnitaryRealization`. -/
@[simp] theorem desingUnitaryRealization_β [SeparableSpace L] (m : PolydiscAglerDecomp φ L)
    (u : PolydiscUnitaryRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hγ : u.γ ∈ (desingKer m u.D τ)ᗮ) :
    (desingUnitaryRealization m u hτ hγ).β =
      (desingKer m u.D τ)ᗮ.orthogonalProjectionOnto (aglerTupleOp m.decomp.P (star τ) u.β) := by
  unfold desingUnitaryRealization; rfl

/-- Input-vector projection of `desingUnitaryRealization`. -/
@[simp] theorem desingUnitaryRealization_γ [SeparableSpace L] (m : PolydiscAglerDecomp φ L)
    (u : PolydiscUnitaryRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hγ : u.γ ∈ (desingKer m u.D τ)ᗮ) :
    (desingUnitaryRealization m u hτ hγ).γ =
      (desingKer m u.D τ)ᗮ.orthogonalProjectionOnto u.γ := by
  unfold desingUnitaryRealization; rfl

/-- State-operator projection of `desingUnitaryRealization`. -/
@[simp] theorem desingUnitaryRealization_D [SeparableSpace L] (m : PolydiscAglerDecomp φ L)
    (u : PolydiscUnitaryRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hγ : u.γ ∈ (desingKer m u.D τ)ᗮ) :
    (desingUnitaryRealization m u hτ hγ).D = desingStateOp m u.D τ := by
  unfold desingUnitaryRealization; rfl

end DesingUnitaryRealization

/-! ### Part 6 (Section 8): Remark 8.4 — Bidisc Comparison with `I_{ATY}` -/

section Remark84

variable {M : Type u} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]

/-- The Agler--Tully-Doyle--Young inner operator function `I_{ATY}` on `𝔻²` (Remark 8.4,
eq. `(8.24)`). -/
def atyInnerOp (Y : Fin 2 → (M →L[ℂ] M)) (τ z : Fin 2 → ℂ) : M →L[ℂ] M :=
  Ring.inverse (1 - (star (τ 0) * z 0) • Y 1 - (star (τ 1) * z 1) • Y 0) ∘L
    ((star (τ 0) * z 0) • Y 0 + (star (τ 1) * z 1) • Y 1 -
      (star (τ 0) * star (τ 1) * z 0 * z 1) • (1 : M →L[ℂ] M))

omit [CompleteSpace M] in
/-- Definitional formula for `atyInnerOp`. -/
theorem atyInnerOp_def (Y : Fin 2 → (M →L[ℂ] M)) (τ z : Fin 2 → ℂ) :
    atyInnerOp Y τ z =
      Ring.inverse (1 - (star (τ 0) * z 0) • Y 1 - (star (τ 1) * z 1) • Y 0) ∘L
        ((star (τ 0) * z 0) • Y 0 + (star (τ 1) * z 1) • Y 1 -
          (star (τ 0) * star (τ 1) * z 0 * z 1) • (1 : M →L[ℂ] M)) := by
  unfold atyInnerOp; rfl

omit [CompleteSpace M] in
/-- Remark 8.4: in dimension `d = 2`, the two operators of any positive
partition `Y_0 + Y_1 = 1` commute. -/
theorem isPositivePartition_two_comm {Y : Fin 2 → (M →L[ℂ] M)} (hY : IsPositivePartition Y) :
    Y 0 ∘L Y 1 = Y 1 ∘L Y 0 := by
  have hsum : Y 0 + Y 1 = 1 := by simpa [Fin.sum_univ_two] using (isPositivePartition_iff.mp hY).2.2
  have hY1 : Y 1 = 1 - Y 0 := eq_sub_of_add_eq' hsum
  rw [hY1, comp_sub, sub_comp, clm_comp_one', clm_one_comp']

/-- Remark 8.4: the denominator `1 - τ̄₀ z₀ Y₁ - τ̄₁ z₁ Y₀` is invertible on
`polydisc 2`. -/
theorem isUnit_atyDenom {Y : Fin 2 → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ z : Fin 2 → ℂ} (hτ : τ ∈ distinguishedTorus 2) (hz : z ∈ polydisc 2) :
    IsUnit ((1 : M →L[ℂ] M) - (star (τ 0) * z 0) • Y 1 - (star (τ 1) * z 1) • Y 0) := by
  have hsum : Y 0 + Y 1 = 1 := by simpa [Fin.sum_univ_two] using (isPositivePartition_iff.mp hY).2.2
  have hre := mem_ltOneRePolydisc.mp (re_star_mul_lt_one_of_polydisc' hτ hz)
  let w : Fin 2 → ℂ := ![star (τ 1) * z 1, star (τ 0) * z 0]
  have hw : w ∈ ltOneRePolydisc 2 := mem_ltOneRePolydisc.mpr fun j ↦ by
    fin_cases j
    · exact hre 1
    · exact hre 0
  have heq : aglerTupleOp Y (1 - w) =
      (1 : M →L[ℂ] M) - (star (τ 0) * z 0) • Y 1 - (star (τ 1) * z 1) • Y 0 := by
    rw [aglerTupleOp_def, Fin.sum_univ_two]
    simp only [Pi.sub_apply, Pi.one_apply, w, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul,
      one_smul]
    rw [← hsum]; abel
  rw [← heq]
  exact hY.isUnit_aglerTupleOp_one_sub hw

/-- Remark 8.4, eq. `(8.26)`: reformulation of `atyInnerOp` as
`1 - (1 - τ̄₀ z₀)(1 - τ̄₁ z₁) (1 - τ̄₀ z₀ Y₁ - τ̄₁ z₁ Y₀)⁻¹`. -/
theorem atyInnerOp_eq_one_sub {Y : Fin 2 → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ z : Fin 2 → ℂ} (hτ : τ ∈ distinguishedTorus 2) (hz : z ∈ polydisc 2) :
    atyInnerOp Y τ z =
      1 - ((1 - star (τ 0) * z 0) * (1 - star (τ 1) * z 1)) •
        Ring.inverse ((1 : M →L[ℂ] M) - (star (τ 0) * z 0) • Y 1 - (star (τ 1) * z 1) • Y 0) := by
  have hsum : Y 0 + Y 1 = 1 := by simpa [Fin.sum_univ_two] using (isPositivePartition_iff.mp hY).2.2
  set a := star (τ 0) * z 0
  set b := star (τ 1) * z 1
  set D : M →L[ℂ] M := 1 - a • Y 1 - b • Y 0
  have hD : IsUnit D := isUnit_atyDenom hY hτ hz
  have hDD : Ring.inverse D ∘L D = 1 := Ring.inverse_mul_cancel D hD
  have hnum : a • Y 0 + b • Y 1 - (star (τ 0) * star (τ 1) * z 0 * z 1) • (1 : M →L[ℂ] M) =
      D - ((1 - a) * (1 - b)) • (1 : M →L[ℂ] M) := by
    have hab : star (τ 0) * star (τ 1) * z 0 * z 1 = a * b := by dsimp [a, b]; ring
    have hcoeff : (1 - a) * (1 - b) = 1 - a - b + a * b := by ring
    have hD_sub : D - (a • Y 0 + b • Y 1 - (a * b) • (1 : M →L[ℂ] M)) =
        (1 - a - b + a * b) • (1 : M →L[ℂ] M) := by
      have haY : a • Y 0 + a • Y 1 = a • (1 : M →L[ℂ] M) := by rw [← smul_add, hsum]
      have hbY : b • Y 0 + b • Y 1 = b • (1 : M →L[ℂ] M) := by rw [← smul_add, hsum]
      rw [add_smul, sub_smul, sub_smul, one_smul, ← haY, ← hbY]
      dsimp [D]; abel
    rw [hab, hcoeff, ← hD_sub]; abel
  rw [atyInnerOp_def, hnum, comp_sub, hDD, comp_smul, clm_comp_one']

/-- Remark 8.4: for `d = 2`, the desingularized inner operator function
`desingInnerOp Y τ` coincides with `atyInnerOp Y τ` on `polydisc 2`. -/
theorem desingInnerOp_two_eq_atyInnerOp {Y : Fin 2 → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ z : Fin 2 → ℂ} (hτ : τ ∈ distinguishedTorus 2) (hz : z ∈ polydisc 2) :
    desingInnerOp Y τ z = atyInnerOp Y τ z := by
  have hre := re_star_mul_lt_one_of_polydisc' hτ hz
  have h1ne : ∀ j : Fin 2, 1 - star (τ j) * z j ≠ 0 := fun j h0 ↦ by
    have hre0 := congrArg Complex.re h0
    rw [sub_re, one_re, zero_re] at hre0
    have hlt := mem_ltOneRePolydisc.mp hre j
    simp only [Pi.mul_apply, Pi.star_apply] at hlt
    linarith
  have hsum : Y 0 + Y 1 = 1 := by simpa [Fin.sum_univ_two] using (isPositivePartition_iff.mp hY).2.2
  set a := star (τ 0) * z 0
  set b := star (τ 1) * z 1
  set D : M →L[ℂ] M := 1 - a • Y 1 - b • Y 0
  set W : M →L[ℂ] M := aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹)
  have hD : IsUnit D := isUnit_atyDenom hY hτ hz
  have hW : IsUnit W := hY.isUnit_aglerTupleOp_one_sub_inv hre
  have hDD : Ring.inverse D ∘L D = 1 := Ring.inverse_mul_cancel D hD
  have hWW : W ∘L Ring.inverse W = 1 := Ring.mul_inverse_cancel W hW
  have hscale : ((1 - a) * (1 - b)) • W = D := by
    have hW_eq : W = (1 - a)⁻¹ • Y 0 + (1 - b)⁻¹ • Y 1 := by
      dsimp [W, a, b]; rw [aglerTupleOp_def, Fin.sum_univ_two]
    have ha1 : 1 - a ≠ 0 := h1ne 0
    have hb1 : 1 - b ≠ 0 := h1ne 1
    rw [hW_eq, smul_add, smul_smul, smul_smul]
    have hc0 : (1 - a) * (1 - b) * (1 - a)⁻¹ = 1 - b := by field_simp [ha1]
    have hc1 : (1 - a) * (1 - b) * (1 - b)⁻¹ = 1 - a := by field_simp [hb1]
    rw [hc0, hc1, sub_smul, sub_smul, one_smul, one_smul]
    dsimp [D]; rw [← hsum]; abel
  have hinv_eq : Ring.inverse W = ((1 - a) * (1 - b)) • Ring.inverse D := by
    have hprod : (((1 - a) * (1 - b)) • Ring.inverse D) ∘L W = 1 := by
      calc (((1 - a) * (1 - b)) • Ring.inverse D) ∘L W
          = Ring.inverse D ∘L (((1 - a) * (1 - b)) • W) := by rw [smul_comp, comp_smul]
        _ = Ring.inverse D ∘L D := by rw [hscale]
        _ = 1 := hDD
    have h := congrArg (· ∘L Ring.inverse W) hprod
    rw [comp_assoc, hWW, clm_comp_one', clm_one_comp'] at h
    exact h.symm
  rw [desingInnerOp_def, atyInnerOp_eq_one_sub hY hτ hz, hinv_eq]

end Remark84

end Papers.arxiv_2508_13742
