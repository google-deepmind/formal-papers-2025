module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, Jun Zhang, "Pairs of Subspaces,
   Split Quaternions and the Modular Operator", arXiv:2501.04010 (v2),
   https://arxiv.org/abs/2501.04010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04010.ComplexifiedSubspaces
public import Papers.arxiv_2501_04010.ModularOperator
public import Papers.arxiv_2501_04010.SymmetricSubspace

/-!
# Complexified Polar Decomposition of $\hat p + \hat q - \hat{\mathbb I}$ and Modular Operators

Formalization of Section 3.6 (Proposition 3.4) and Sections 3.7--3.8 of Jan Naudts and Jun Zhang,
*Pairs of Subspaces, Split Quaternions and the Modular Operator* (`arXiv:2501.04010v2`),
under standard Lean axioms, building on `Papers.arxiv_2501_04010.ComplexifiedSubspaces`.

Given closed complementary subspaces $K, L$ of a real Hilbert space $V$ with orthogonal
projections $P = K.\mathrm{starProjection}$ and $Q = L.\mathrm{starProjection}$, this module:
* establishes the complex-linear polar decomposition
  $\hat p + \hat q - \hat{\mathbb I} = [K : 0][C : 0]$ and its uniqueness when $C$ is invertible
  (Proposition 3.4);
* defines the complexified Tomita involution $S_\oplus = [S \cdot\cdot 0]$ and modular operator
  $\Delta_\oplus = [\Delta : 0]$, proves $S_\oplus^\star S_\oplus = \Delta_\oplus$ and the polar
  decompositions $S_\oplus = \hat m \Delta_\oplus^{1/2}$ and
  $[0 \cdot\cdot S] = \hat n \Delta_\oplus^{1/2}$;
* characterizes $\mathscr{K}_\oplus$ and $\mathscr{L}_\oplus$ as the $\pm 1$-eigenspaces of
  $S_\oplus$ (Proposition 3.5) and proves
  $z \in \mathscr{K}_\oplus \iff \hat i z \in \mathscr{L}_\oplus$ (Proposition 3.6).

## Main declarations

* `Papers.arxiv_2501_04010.toProd_complexOp_opK_zero`,
  `Papers.arxiv_2501_04010.complexOp_add_sub_one_eq_mul`,
  `Papers.arxiv_2501_04010.phat_add_qhat_sub_one_eq_toProd_complexOp`,
  `Papers.arxiv_2501_04010.adjoint_complexOp_add_sub_one_mul_self`,
  `Papers.arxiv_2501_04010.polar_decomposition_complexOp_add_sub_one_of_isUnit_opC`.
* `Papers.arxiv_2501_04010.tomitaSPlus`, `Papers.arxiv_2501_04010.modularDeltaPlus`,
  `Papers.arxiv_2501_04010.antilinearAdjoint_tomitaSPlus_comp_self`,
  `Papers.arxiv_2501_04010.tomitaSPlus_eq_mhat_comp_sqrt_modularDeltaPlus`,
  `Papers.arxiv_2501_04010.toProd_antilinearOp_zero_tomitaS_eq_opn_comp`.
* `Papers.arxiv_2501_04010.mem_kPlus_iff_tomitaSPlus_eq_self`,
  `Papers.arxiv_2501_04010.mem_lPlus_iff_tomitaSPlus_eq_neg`,
  `Papers.arxiv_2501_04010.mem_kPlus_iff_I_smul_mem_lPlus`.

## Source correspondence

* Section 3.6 (`kms24v5.tex`, lines 1911--1982): Proposition 3.4
  (`toProd_complexOp_opK_zero`, `complexOp_add_sub_one_eq_mul`,
  `phat_add_qhat_sub_one_eq_toProd_complexOp`).
* Section 3.7 (`kms24v5.tex`, lines 1986--2087): `tomitaSPlus`, `modularDeltaPlus`, and
  `antilinearOp K L hKL 0 (tomitaS K L hKL)`.
* Section 3.8 (`kms24v5.tex`, lines 2088--2140): Propositions 3.5 and 3.6.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04010

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

/-! ### Section 3.6 (Proposition 3.4): Polar Decomposition of $\hat p + \hat q - \hat{\mathbb I}$
-/

section Proposition3_4

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (K L : Submodule ℝ V) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
  (hKL : IsCompl K L)

theorem toProd_complexOp_add_sub_one (z : ComplexifiedHilbert K L hKL) :
    (complexOp K L hKL (K.starProjection + L.starProjection - 1) 0 z).toProd =
      (phat K.starProjection + qhat L.starProjection - 1) z.toProd := by
  let P := K.starProjection; let Q := L.starProjection
  let J := opJ P Q
  have hJPQ : J * (P + Q - 1) * J = -(P + Q - 1) := by
    calc J * (P + Q - 1) * J
        = (J * P) * J + (J * Q) * J - J * J := by noncomm_ring
      _ = (1 - Q) * (J * J) + (1 - P) * (J * J) - (J * J) := by
        rw [opJ_mul_starProjection_left K L hKL, opJ_mul_starProjection_right K L hKL]
        noncomm_ring
      _ = -(P + Q - 1) := by rw [opJ_mul_opJ_eq_one K L hKL]; noncomm_ring
  have hblk : phat P + qhat Q - 1 = blockOp (P + Q - 1) 0 0 (J * (P + Q - 1) * J) := by
    rw [phat_def, qhat_def, phat_def, ← blockOp_one, ← blockOp_add, ← blockOp_sub, hJPQ,
      blockOp_eq_iff]
    refine ⟨rfl, by simp, by simp, by noncomm_ring⟩
  rw [toProd_complexOp_apply, hblk]; simp [P, Q, J]

theorem toProd_complexOp_opC_zero (z : ComplexifiedHilbert K L hKL) :
    (complexOp K L hKL (opC K.starProjection L.starProjection) 0 z).toProd =
      blockOp (opC K.starProjection L.starProjection) 0 0
        (opC K.starProjection L.starProjection) z.toProd := by
  have hP := isStarProjection_starProjection (E := V) (U := K)
  have hQ := isStarProjection_starProjection (E := V) (U := L)
  exact toProd_complexOp_zero_right_of_commute K L hKL (commute_opJ_opC hP hQ).symm z

/-- Equation `\label{ortho:revisit:}` (`kms24v5.tex`, line 1916):
$\hat p + \hat q - \hat{\mathbb I} = [K : 0][C : 0]$. -/
theorem complexOp_add_sub_one_eq_mul :
    complexOp K L hKL (K.starProjection + L.starProjection - 1) 0 =
      complexOp K L hKL (opK K.starProjection L.starProjection) 0 *
        complexOp K L hKL (opC K.starProjection L.starProjection) 0 := by
  rw [complexOp_mul_complexOp]; simp

theorem toProd_complexOp_opK_zero (z : ComplexifiedHilbert K L hKL) :
    (complexOp K L hKL (opK K.starProjection L.starProjection) 0 z).toProd =
      blockOp (opK K.starProjection L.starProjection) 0 0
        (-opK K.starProjection L.starProjection) z.toProd := by
  let P := K.starProjection; let Q := L.starProjection
  let J := opJ P Q; let K₀ := opK P Q
  have hP := isStarProjection_starProjection (E := V) (U := K)
  have hQ := isStarProjection_starProjection (E := V) (U := L)
  have hJKJ : J * K₀ * J = -K₀ := by
    calc J * K₀ * J = -(K₀ * J) * J := by rw [opJ_mul_opK_eq_neg hP hQ]
      _ = -K₀ * (J * J) := by noncomm_ring
      _ = -K₀ := by rw [opJ_mul_opJ_eq_one K L hKL]; noncomm_ring
  rw [toProd_complexOp_apply]; simp [P, Q, J, K₀, hJKJ]

theorem phat_add_qhat_sub_one_eq_toProd_complexOp (z : ComplexifiedHilbert K L hKL) :
    (phat K.starProjection + qhat L.starProjection - 1) z.toProd =
      ((complexOp K L hKL (opK K.starProjection L.starProjection) 0 *
        complexOp K L hKL (opC K.starProjection L.starProjection) 0) z).toProd :=
  (toProd_complexOp_add_sub_one K L hKL z).symm.trans
    (congrArg (fun T ↦ (T z).toProd) (complexOp_add_sub_one_eq_mul K L hKL))

theorem complexOp_opC_nonneg :
    0 ≤ complexOp K L hKL (opC K.starProjection L.starProjection) 0 :=
  complexOp_nonneg_of_nonneg K L hKL (opC_nonneg K.starProjection L.starProjection)

theorem isPartialIsometry_complexOp_opK :
    (complexOp K L hKL (opK K.starProjection L.starProjection) 0).IsPartialIsometry := by
  let P := K.starProjection; let Q := L.starProjection
  have hP := (isStarProjection_starProjection (E := V) (U := K)).isSelfAdjoint
  have hQ := (isStarProjection_starProjection (E := V) (U := L)).isSelfAdjoint
  rw [ContinuousLinearMap.isPartialIsometry_iff, ← mul_def, ← mul_def, adjoint_complexOp,
    map_zero, neg_zero, complexOp_mul_complexOp, complexOp_mul_complexOp]
  simp only [mul_zero, sub_zero, zero_mul, add_zero]
  have hpi : opK P Q * (opK P Q)† * opK P Q = opK P Q :=
    (isPartialIsometry_opK P Q).comp_adjoint_comp
  rw [adjoint_opK hP hQ] at hpi
  change complexOp K L hKL (opK P Q * (opK P Q)† * opK P Q) 0 = complexOp K L hKL (opK P Q) 0
  rw [adjoint_opK hP hQ, hpi]

/-- Gram identity $(\hat p + \hat q - \hat{\mathbb I})^\star (\hat p + \hat q - \hat{\mathbb I}) =
[C : 0]^2$ (`kms24v5.tex`, line 1978). -/
theorem adjoint_complexOp_add_sub_one_mul_self :
    (complexOp K L hKL (K.starProjection + L.starProjection - 1) 0)† *
        complexOp K L hKL (K.starProjection + L.starProjection - 1) 0 =
      complexOp K L hKL (opC K.starProjection L.starProjection) 0 ^ 2 := by
  let P := K.starProjection; let Q := L.starProjection
  have hP := (isStarProjection_starProjection (E := V) (U := K)).isSelfAdjoint
  have hQ := (isStarProjection_starProjection (E := V) (U := L)).isSelfAdjoint
  have hPQ : (P + Q - 1)† = P + Q - 1 := (hP.add hQ).sub (IsSelfAdjoint.one _)
  rw [adjoint_complexOp_mul_self, hPQ, sq, complexOp_mul_complexOp]
  simp [P, Q, ← sq, opC_sq_eq_add_sub_one_sq hP hQ]

theorem modulus_complexOp_add_sub_one :
    (complexOp K L hKL (K.starProjection + L.starProjection - 1) 0).modulus =
      complexOp K L hKL (opC K.starProjection L.starProjection) 0 := by
  let P := K.starProjection; let Q := L.starProjection
  refine (eq_modulus_iff.2 ⟨nonneg_iff_isPositive.1 (complexOp_opC_nonneg K L hKL), ?_⟩).symm
  change complexOp K L hKL (opC P Q) 0 * complexOp K L hKL (opC P Q) 0 =
    (complexOp K L hKL (P + Q - 1) 0)† * complexOp K L hKL (P + Q - 1) 0
  rw [adjoint_complexOp_add_sub_one_mul_self K L hKL, sq]

theorem polarFactor_complexOp_add_sub_one :
    (complexOp K L hKL (K.starProjection + L.starProjection - 1) 0).polarFactor =
      complexOp K L hKL (opK K.starProjection L.starProjection) 0 := by
  let P := K.starProjection; let Q := L.starProjection
  refine (eq_polarFactor ?_ fun z hz ↦ ?_).symm
  · change complexOp K L hKL (opK P Q) 0 *
        (complexOp K L hKL (P + Q - 1) 0).modulus =
      complexOp K L hKL (P + Q - 1) 0
    rw [modulus_complexOp_add_sub_one, ← complexOp_add_sub_one_eq_mul]
  · rw [LinearMap.mem_ker, coe_coe] at hz
    have hfst : (P + Q - 1) z.fst = 0 := by
      simpa [P, Q] using congrArg (ComplexifiedHilbert.fst K L hKL) hz
    have hsnd : (P + Q - 1) (opJ P Q z.snd) = 0 := by
      have h2 := congrArg (fun u : ComplexifiedHilbert K L hKL ↦ opJ P Q u.snd) hz
      simp only [P, Q, snd_complexOp_apply, snd_zero, zero_apply, map_zero, neg_zero, zero_add,
        opJ_apply_opJ_apply K L hKL] at h2
      exact h2
    have hK1 : opK P Q z.fst = 0 := by
      rw [opK_def]
      exact (P + Q - 1).polarFactor_apply_of_mem_ker (LinearMap.mem_ker.2 hfst)
    have hK2 : opK P Q (opJ P Q z.snd) = 0 := by
      rw [opK_def]
      exact (P + Q - 1).polarFactor_apply_of_mem_ker (LinearMap.mem_ker.2 hsnd)
    ext <;> simp [P, Q, hK1, hK2]

/-- Sesquilinear inner-product identity (`kms24v5.tex`, lines 1954--1974):
$((\hat p + \hat q - \hat{\mathbb I}) z, (\hat p + \hat q - \hat{\mathbb I}) w)_s =
([C : 0] z, [C : 0] w)_s$. -/
theorem sesqForm_complexOp_add_sub_one (z w : ComplexifiedHilbert K L hKL) :
    sesqForm K L hKL (complexOp K L hKL (K.starProjection + L.starProjection - 1) 0 z)
        (complexOp K L hKL (K.starProjection + L.starProjection - 1) 0 w) =
      sesqForm K L hKL (complexOp K L hKL (opC K.starProjection L.starProjection) 0 z)
        (complexOp K L hKL (opC K.starProjection L.starProjection) 0 w) := by
  let P := K.starProjection; let Q := L.starProjection
  rw [sesqForm_def, sesqForm_def, ← adjoint_inner_right, ← mul_apply_eq_comp]
  conv_rhs => rw [← adjoint_inner_right, ← mul_apply_eq_comp]
  have heq : (complexOp K L hKL (P + Q - 1) 0)† * complexOp K L hKL (P + Q - 1) 0 =
      (complexOp K L hKL (opC P Q) 0)† * complexOp K L hKL (opC P Q) 0 := by
    rw [adjoint_complexOp_add_sub_one_mul_self K L hKL, adjoint_complexOp, map_zero, neg_zero,
      adjoint_opC, sq]
  rw [heq]

theorem complexOp_opK_sq_of_isUnit_opC
    (hC : IsUnit (opC K.starProjection L.starProjection)) :
    complexOp K L hKL (opK K.starProjection L.starProjection) 0 ^ 2 = 1 := by
  let P := K.starProjection; let Q := L.starProjection
  have hP := (isStarProjection_starProjection (E := V) (U := K)).isSelfAdjoint
  have hQ := (isStarProjection_starProjection (E := V) (U := L)).isSelfAdjoint
  have hran : (opC P Q).range = ⊤ := by
    obtain ⟨u, hu⟩ := hC
    rw [eq_top_iff]; intro x _
    refine ⟨(↑u⁻¹ : V →L[ℝ] V) x, ?_⟩
    have hmul : opC P Q * (↑u⁻¹ : V →L[ℝ] V) = 1 := hu ▸ u.mul_inv
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hmul x
  have hcl : (opC P Q).range.topologicalClosure = ⊤ := by
    rw [hran]; exact le_antisymm le_top (Submodule.le_topologicalClosure _)
  have hKsq : opK P Q ^ 2 = 1 := by
    rw [opK_sq_eq_starProjection hP hQ]
    ext x
    exact Submodule.starProjection_eq_self_iff.2 (hcl.symm ▸ Submodule.mem_top)
  rw [sq, complexOp_mul_complexOp]
  simp [← sq, P, Q, hKsq]

theorem isometry_complexOp_opK_of_isUnit_opC
    (hC : IsUnit (opC K.starProjection L.starProjection)) :
    Isometry (complexOp K L hKL (opK K.starProjection L.starProjection) 0) := by
  let P := K.starProjection; let Q := L.starProjection
  have hP := (isStarProjection_starProjection (E := V) (U := K)).isSelfAdjoint
  have hQ := (isStarProjection_starProjection (E := V) (U := L)).isSelfAdjoint
  rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self, ← mul_def, adjoint_complexOp,
    map_zero, neg_zero, adjoint_opK hP hQ, ← sq]
  exact complexOp_opK_sq_of_isUnit_opC K L hKL hC

theorem isStrictlyPositive_complexOp_opC_of_isUnit_opC
    (hC : IsUnit (opC K.starProjection L.starProjection)) :
    IsStrictlyPositive (complexOp K L hKL (opC K.starProjection L.starProjection) 0) :=
  isStrictlyPositive_complexOp_of_isStrictlyPositive K L hKL
    (hC.isStrictlyPositive (opC_nonneg K.starProjection L.starProjection))

/-- Conditional polar decomposition statement matching Proposition 3.4 (`kms24v5.tex`, lines
1919--1921): when $C$ is invertible, $[K : 0]$ is an isometry, $[C : 0]$ is strictly positive,
and $\hat p + \hat q - \hat{\mathbb I} = [K : 0][C : 0]$ is its unique polar decomposition. -/
theorem polar_decomposition_complexOp_add_sub_one_of_isUnit_opC
    (hC : IsUnit (opC K.starProjection L.starProjection)) :
    Isometry (complexOp K L hKL (opK K.starProjection L.starProjection) 0) ∧
      IsStrictlyPositive (complexOp K L hKL (opC K.starProjection L.starProjection) 0) ∧
      complexOp K L hKL (K.starProjection + L.starProjection - 1) 0 =
        complexOp K L hKL (opK K.starProjection L.starProjection) 0 *
          complexOp K L hKL (opC K.starProjection L.starProjection) 0 ∧
      ∀ U M : ComplexifiedHilbert K L hKL →L[ℂ] ComplexifiedHilbert K L hKL,
        Isometry U → 0 ≤ M →
        U * M = complexOp K L hKL (K.starProjection + L.starProjection - 1) 0 →
        M = complexOp K L hKL (opC K.starProjection L.starProjection) 0 ∧
          U = complexOp K L hKL (opK K.starProjection L.starProjection) 0 := by
  let P := K.starProjection; let Q := L.starProjection
  let C₀ := complexOp K L hKL (opC P Q) 0
  refine ⟨isometry_complexOp_opK_of_isUnit_opC K L hKL hC,
    isStrictlyPositive_complexOp_opC_of_isUnit_opC K L hKL hC,
    complexOp_add_sub_one_eq_mul K L hKL, fun U M hU hM hUM ↦ ?_⟩
  have hUs : U† ∘L U = 1 := (ContinuousLinearMap.isometry_iff_adjoint_comp_self U).1 hU
  have hC0 : 0 ≤ C₀ := complexOp_opC_nonneg K L hKL
  have hC0_pos : C₀.IsPositive := nonneg_iff_isPositive.1 hC0
  have hMsa : M† = M := (nonneg_iff_isPositive.1 hM).isSelfAdjoint.adjoint_eq
  have hMgram : M ∘L M = C₀† ∘L C₀ := by
    calc M ∘L M = M† ∘L ((U† ∘L U) ∘L M) := by rw [hUs, one_def, id_comp, hMsa]
      _ = (M† ∘L U†) ∘L (U ∘L M) := by simp only [comp_assoc]
      _ = (U ∘L M)† ∘L (U ∘L M) := by rw [adjoint_comp]
      _ = (complexOp K L hKL (P + Q - 1) 0)† * complexOp K L hKL (P + Q - 1) 0 := by
        change (U * M)† * (U * M) = _; rw [hUM]
      _ = C₀† * C₀ := by
        rw [adjoint_complexOp_add_sub_one_mul_self K L hKL]
        change complexOp K L hKL (opC P Q) 0 ^ 2 =
          (complexOp K L hKL (opC P Q) 0)† * complexOp K L hKL (opC P Q) 0
        rw [adjoint_complexOp, map_zero, neg_zero, adjoint_opC, sq]
      _ = C₀† ∘L C₀ := rfl
  have hMeq : M = C₀ :=
    (eq_modulus_iff.2 ⟨nonneg_iff_isPositive.1 hM, hMgram⟩).trans hC0_pos.modulus_eq
  refine ⟨hMeq, ?_⟩
  rw [hMeq, complexOp_add_sub_one_eq_mul K L hKL] at hUM
  exact (isStrictlyPositive_complexOp_opC_of_isUnit_opC K L hKL hC).isUnit.mul_right_cancel hUM

end Proposition3_4

/-! ### Section 3.7: Complexified Modular Operator $S_\oplus$ and $\Delta_\oplus$ -/

section ComplexifiedModularOp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (K L : Submodule ℝ V) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
  (hKL : IsCompl K L)

/-- The complexified Tomita involution $S_\oplus = [S \cdot\cdot 0]$ on $\mathscr{H}$. -/
def tomitaSPlus :
    ComplexifiedHilbert K L hKL →SL[starRingEnd ℂ] ComplexifiedHilbert K L hKL :=
  antilinearOp K L hKL (tomitaS K L hKL) 0

theorem tomitaSPlus_def :
    tomitaSPlus K L hKL = antilinearOp K L hKL (tomitaS K L hKL) 0 := by rfl

theorem tomitaSPlus_apply (z : ComplexifiedHilbert K L hKL) :
    tomitaSPlus K L hKL z = antilinearOp K L hKL (tomitaS K L hKL) 0 z := by rfl

@[simp]
theorem fst_tomitaSPlus_apply (z : ComplexifiedHilbert K L hKL) :
    (tomitaSPlus K L hKL z).fst = tomitaS K L hKL z.fst := by
  rw [tomitaSPlus_apply, fst_antilinearOp_apply]; simp

@[simp]
theorem snd_tomitaSPlus_apply (z : ComplexifiedHilbert K L hKL) :
    (tomitaSPlus K L hKL z).snd = -(((tomitaS K L hKL)†) z.snd) := by
  rw [tomitaSPlus_apply, snd_antilinearOp_apply, zero_apply, map_zero, zero_sub]
  have hS : opJ K.starProjection L.starProjection * tomitaS K L hKL *
      opJ K.starProjection L.starProjection = (tomitaS K L hKL)† :=
    opJ_mul_tomitaS_mul_opJ K L hKL
  exact congrArg (fun M ↦ -(M z.snd)) hS

/-- The complexified modular operator $\Delta_\oplus = [\Delta : 0]$ on $\mathscr{H}$. -/
def modularDeltaPlus :
    ComplexifiedHilbert K L hKL →L[ℂ] ComplexifiedHilbert K L hKL :=
  complexOp K L hKL (modularDelta K L hKL) 0

theorem modularDeltaPlus_def :
    modularDeltaPlus K L hKL = complexOp K L hKL (modularDelta K L hKL) 0 := by rfl

theorem modularDeltaPlus_apply (z : ComplexifiedHilbert K L hKL) :
    modularDeltaPlus K L hKL z = complexOp K L hKL (modularDelta K L hKL) 0 z := by rfl

@[simp]
theorem fst_modularDeltaPlus_apply (z : ComplexifiedHilbert K L hKL) :
    (modularDeltaPlus K L hKL z).fst = modularDelta K L hKL z.fst := by
  rw [modularDeltaPlus_apply, fst_complexOp_apply]; simp

@[simp]
theorem snd_modularDeltaPlus_apply (z : ComplexifiedHilbert K L hKL) :
    (modularDeltaPlus K L hKL z).snd = Ring.inverse (modularDelta K L hKL) z.snd := by
  rw [modularDeltaPlus_apply, snd_complexOp_apply, zero_apply, map_zero, neg_zero, zero_add]
  exact congrArg (fun M ↦ M z.snd) (opJ_mul_modularDelta_mul_opJ K L hKL)

theorem toProd_tomitaSPlus_apply (z : ComplexifiedHilbert K L hKL) :
    (tomitaSPlus K L hKL z).toProd =
      blockOp (tomitaS K L hKL) 0 0 (-(tomitaS K L hKL)†) z.toProd := by
  have hS : -(opJ K.starProjection L.starProjection * tomitaS K L hKL *
      opJ K.starProjection L.starProjection) = -(tomitaS K L hKL)† := by
    rw [opJ_mul_tomitaS_mul_opJ K L hKL]
  rw [tomitaSPlus_apply, toProd_antilinearOp_apply]
  simpa [neg_mul] using congrArg (fun M ↦ blockOp (tomitaS K L hKL) 0 0 M z.toProd) hS

theorem antilinearAdjoint_tomitaSPlus :
    antilinearAdjoint (tomitaSPlus K L hKL) =
      antilinearOp K L hKL ((tomitaS K L hKL)†) 0 := by
  rw [tomitaSPlus_def, antilinearAdjoint_antilinearOp, map_zero]

theorem toProd_antilinearAdjoint_tomitaSPlus_apply (z : ComplexifiedHilbert K L hKL) :
    (antilinearAdjoint (tomitaSPlus K L hKL) z).toProd =
      blockOp ((tomitaS K L hKL)†) 0 0 (-tomitaS K L hKL) z.toProd := by
  have hS : -(opJ K.starProjection L.starProjection * (tomitaS K L hKL)† *
      opJ K.starProjection L.starProjection) = -tomitaS K L hKL := by
    rw [opJ_mul_adjoint_tomitaS_mul_opJ K L hKL]
  rw [antilinearAdjoint_tomitaSPlus, toProd_antilinearOp_apply]
  simpa [neg_mul] using congrArg (fun M ↦ blockOp ((tomitaS K L hKL)†) 0 0 M z.toProd) hS

theorem toProd_modularDeltaPlus_apply (z : ComplexifiedHilbert K L hKL) :
    (modularDeltaPlus K L hKL z).toProd =
      blockOp (modularDelta K L hKL) 0 0 (Ring.inverse (modularDelta K L hKL)) z.toProd := by
  rw [modularDeltaPlus_apply, toProd_complexOp_apply]
  simpa using congrArg (fun M ↦ blockOp (modularDelta K L hKL) 0 0 M z.toProd)
    (opJ_mul_modularDelta_mul_opJ K L hKL)

theorem isStrictlyPositive_modularDeltaPlus : IsStrictlyPositive (modularDeltaPlus K L hKL) := by
  rw [modularDeltaPlus_def]
  exact isStrictlyPositive_complexOp_of_isStrictlyPositive K L hKL
    (isStrictlyPositive_modularDelta K L hKL)

theorem antilinearAdjoint_tomitaSPlus_comp_self :
    (antilinearAdjoint (tomitaSPlus K L hKL)).comp (tomitaSPlus K L hKL) =
      modularDeltaPlus K L hKL := by
  rw [antilinearAdjoint_tomitaSPlus, tomitaSPlus_def, antilinearOp_comp_antilinearOp,
    modularDeltaPlus_def]
  simp [adjoint_tomitaS_mul_self K L hKL]

theorem toProd_antilinearOp_zero_tomitaS (z : ComplexifiedHilbert K L hKL) :
    (antilinearOp K L hKL 0 (tomitaS K L hKL) z).toProd =
      blockOp 0 (Ring.inverse (CFC.sqrt (modularDelta K L hKL)))
        (CFC.sqrt (modularDelta K L hKL)) 0 z.toProd := by
  rw [toProd_antilinearOp_apply]
  simp [tomitaS_mul_opJ K L hKL, opJ_mul_tomitaS K L hKL]

theorem antilinearAdjoint_antilinearOp_zero_tomitaS_comp_self :
    (antilinearAdjoint (antilinearOp K L hKL 0 (tomitaS K L hKL))).comp
        (antilinearOp K L hKL 0 (tomitaS K L hKL)) =
      modularDeltaPlus K L hKL := by
  rw [antilinearAdjoint_antilinearOp, map_zero, antilinearOp_comp_antilinearOp,
    modularDeltaPlus_def]
  simp [adjoint_tomitaS_mul_self K L hKL]

section ModularCFC

theorem sqrt_modularDeltaPlus :
    cfc Real.sqrt (modularDeltaPlus K L hKL) =
      complexOp K L hKL (CFC.sqrt (modularDelta K L hKL)) 0 := by
  let Δ := modularDelta K L hKL
  have hmap := StarAlgHom.map_cfc (complexOpZeroStarAlgHom K L hKL) Real.sqrt Δ
    Real.continuous_sqrt.continuousOn (continuous_complexOpZeroStarAlgHom K L hKL)
    (isSelfAdjoint_modularDelta K L hKL)
    ((isSelfAdjoint_modularDelta K L hKL).map (complexOpZeroStarAlgHom K L hKL))
  simp only [complexOpZeroStarAlgHom_apply] at hmap
  have hcfc : CFC.sqrt Δ = cfc Real.sqrt Δ := by
    rw [CFC.sqrt_eq_real_sqrt Δ (modularDelta_nonneg K L hKL), cfcₙ_eq_cfc]
  rw [hcfc]
  exact hmap.symm

theorem nonneg_sqrt_modularDeltaPlus :
    0 ≤ cfc Real.sqrt (modularDeltaPlus K L hKL) := by
  rw [sqrt_modularDeltaPlus]
  exact complexOp_nonneg_of_nonneg K L hKL (CFC.sqrt_nonneg _)

theorem sqrt_modularDeltaPlus_mul_self :
    cfc Real.sqrt (modularDeltaPlus K L hKL) * cfc Real.sqrt (modularDeltaPlus K L hKL) =
      modularDeltaPlus K L hKL := by
  rw [sqrt_modularDeltaPlus, complexOp_mul_complexOp, modularDeltaPlus_def]
  simp [CFC.sqrt_mul_sqrt_self _ (modularDelta_nonneg K L hKL)]

theorem inv_sqrt_modularDeltaPlus_eq :
    Ring.inverse (cfc Real.sqrt (modularDeltaPlus K L hKL)) =
      complexOp K L hKL (Ring.inverse (CFC.sqrt (modularDelta K L hKL))) 0 := by
  let D := CFC.sqrt (modularDelta K L hKL)
  have hD : IsUnit D := isUnit_sqrt_modularDelta K L hKL
  rw [sqrt_modularDeltaPlus K L hKL]
  exact Ring.inverse_unit ⟨complexOp K L hKL D 0, complexOp K L hKL (Ring.inverse D) 0,
    by rw [complexOp_mul_complexOp]; simp [Ring.mul_inverse_cancel D hD],
    by rw [complexOp_mul_complexOp]; simp [Ring.inverse_mul_cancel D hD]⟩

theorem inv_sqrt_modularDeltaPlus_toProd (z : ComplexifiedHilbert K L hKL) :
    (Ring.inverse (cfc Real.sqrt (modularDeltaPlus K L hKL)) z).toProd =
      blockOp (Ring.inverse (CFC.sqrt (modularDelta K L hKL))) 0 0
        (CFC.sqrt (modularDelta K L hKL)) z.toProd := by
  let J := opJ K.starProjection L.starProjection
  have hJDJ : J * Ring.inverse (CFC.sqrt (modularDelta K L hKL)) * J =
      CFC.sqrt (modularDelta K L hKL) := by
    rw [inv_sqrt_modularDelta_eq_conj_opJ K L hKL]
    calc J * (J * CFC.sqrt (modularDelta K L hKL) * J) * J
        = (J * J) * CFC.sqrt (modularDelta K L hKL) * (J * J) := by noncomm_ring
      _ = CFC.sqrt (modularDelta K L hKL) := by rw [opJ_mul_opJ_eq_one K L hKL]; simp
  rw [inv_sqrt_modularDeltaPlus_eq, toProd_complexOp_apply]
  simpa using congrArg
    (fun M ↦ blockOp (Ring.inverse (CFC.sqrt (modularDelta K L hKL))) 0 0 M z.toProd) hJDJ

theorem tomitaSPlus_comp_inv_sqrt_modularDeltaPlus :
    (tomitaSPlus K L hKL).comp (Ring.inverse (cfc Real.sqrt (modularDeltaPlus K L hKL))) =
      antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0 := by
  have hS : tomitaS K L hKL * Ring.inverse (CFC.sqrt (modularDelta K L hKL)) =
      opJ K.starProjection L.starProjection := by
    rw [tomitaS_eq_opJ_mul_sqrt_modularDelta K L hKL, mul_assoc,
      Ring.mul_inverse_cancel _ (isUnit_sqrt_modularDelta K L hKL), mul_one]
  rw [tomitaSPlus_def, inv_sqrt_modularDeltaPlus_eq, antilinearOp_comp_complexOp]
  simp [hS]

theorem tomitaSPlus_eq_mhat_comp_sqrt_modularDeltaPlus :
    tomitaSPlus K L hKL =
      (antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0).comp
        (cfc Real.sqrt (modularDeltaPlus K L hKL)) := by
  rw [sqrt_modularDeltaPlus, antilinearOp_comp_complexOp, tomitaSPlus_def]
  simp only [mul_zero, zero_mul, sub_zero, add_zero,
    ← tomitaS_eq_opJ_mul_sqrt_modularDelta K L hKL]

theorem tomitaSPlus_eq_mhat_comp :
    tomitaSPlus K L hKL = (mhat K L hKL).comp (cfc Real.sqrt (modularDeltaPlus K L hKL)) := by
  rw [mhat_def]; exact tomitaSPlus_eq_mhat_comp_sqrt_modularDeltaPlus K L hKL

theorem antilinearOp_zero_tomitaS_eq_comp_sqrt_modularDeltaPlus :
    antilinearOp K L hKL 0 (tomitaS K L hKL) =
      (antilinearOp K L hKL 0 (opJ K.starProjection L.starProjection)).comp
        (cfc Real.sqrt (modularDeltaPlus K L hKL)) := by
  rw [sqrt_modularDeltaPlus, antilinearOp_comp_complexOp]
  simp only [zero_mul, mul_zero, sub_zero, zero_add,
    ← tomitaS_eq_opJ_mul_sqrt_modularDelta K L hKL]

/-- Polar decomposition $[0 \cdot\cdot S] = \hat n \Delta_\oplus^{1/2}$
(`kms24v5.tex`, line 2086). -/
theorem toProd_antilinearOp_zero_tomitaS_eq_opn_comp (z : ComplexifiedHilbert K L hKL) :
    (antilinearOp K L hKL 0 (tomitaS K L hKL) z).toProd =
      opn V ((cfc Real.sqrt (modularDeltaPlus K L hKL) z).toProd) := by
  rw [antilinearOp_zero_tomitaS_eq_comp_sqrt_modularDeltaPlus K L hKL, comp_apply]
  exact (table2_correspondences K L hKL (cfc Real.sqrt (modularDeltaPlus K L hKL) z)).2.2.2

end ModularCFC

end ComplexifiedModularOp

/-! ### Section 3.8: Modular Characterization of $\mathscr{K}_\oplus, \mathscr{L}_\oplus$ -/

section Proposition3_5_And_3_6

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (K L : Submodule ℝ V) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
  (hKL : IsCompl K L)

theorem tomitaSPlus_comp_self :
    (tomitaSPlus K L hKL).comp (tomitaSPlus K L hKL) =
      (1 : ComplexifiedHilbert K L hKL →L[ℂ] ComplexifiedHilbert K L hKL) := by
  rw [tomitaSPlus_def, antilinearOp_comp_antilinearOp]
  simp [tomitaS_mul_self K L hKL]

/-- **Proposition 3.5 (first part)** (`kms24v5.tex`, line 2100): $S_\oplus z = z$ for
$z \in \mathscr{K}_\oplus$. -/
theorem tomitaSPlus_apply_of_mem_kPlus {z : ComplexifiedHilbert K L hKL}
    (hz : z ∈ kPlus K L hKL) : tomitaSPlus K L hKL z = z := by
  rcases mem_kPlus_iff.1 hz with ⟨hxK, hyKorth⟩
  ext <;> simp [tomitaS_apply_of_mem_left K L hKL hxK,
    adjoint_tomitaS_apply_of_mem_orthogonal_left K L hKL hyKorth]

/-- **Proposition 3.5 (second part)** (`kms24v5.tex`, line 2101): $S_\oplus z = -z$ for
$z \in \mathscr{L}_\oplus$. -/
theorem tomitaSPlus_apply_of_mem_lPlus {z : ComplexifiedHilbert K L hKL}
    (hz : z ∈ lPlus K L hKL) : tomitaSPlus K L hKL z = -z := by
  rcases mem_lPlus_iff.1 hz with ⟨hxL, hyLorth⟩
  ext <;> simp [tomitaS_apply_of_mem_right K L hKL hxL,
    adjoint_tomitaS_apply_of_mem_orthogonal_right K L hKL hyLorth]

/-- Fixed-point characterization $\mathscr{K}_\oplus = \{z \in \mathscr{H} : S_\oplus z = z\}$
(`kms24v5.tex`, line 2124). -/
theorem mem_kPlus_iff_tomitaSPlus_eq_self (z : ComplexifiedHilbert K L hKL) :
    z ∈ kPlus K L hKL ↔ tomitaSPlus K L hKL z = z := by
  refine ⟨tomitaSPlus_apply_of_mem_kPlus K L hKL, fun hz ↦ ?_⟩
  have h1 : tomitaS K L hKL z.fst = z.fst := by
    simpa using congrArg (ComplexifiedHilbert.fst K L hKL) hz
  have h2 : ((tomitaS K L hKL)†) z.snd = -z.snd := by
    have hneg : -((tomitaS K L hKL)†) z.snd = z.snd := by
      simpa using congrArg (ComplexifiedHilbert.snd K L hKL) hz
    exact neg_eq_iff_eq_neg.1 hneg
  refine mem_kPlus_iff.2 ⟨?_, ?_⟩
  · obtain ⟨⟨y, w⟩, ⟨hyK, hwL, hzw⟩, _⟩ := existsUnique_add_mem_of_isCompl K L hKL z.fst
    have hSw : tomitaS K L hKL z.fst = y - w :=
      hzw ▸ tomitaS_apply_add_of_mem K L hKL hyK hwL
    rw [h1, hzw] at hSw
    have hw0 : w = 0 := by
      have h' : w = -w := by simpa [sub_eq_add_neg] using hSw
      have h2w : (2 : ℝ) • w = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h'
      exact (smul_eq_zero.1 h2w).resolve_left two_ne_zero
    rwa [hzw, hw0, add_zero]
  · rw [K.mem_orthogonal]
    intro y hyK
    have hin : ⟪y, z.snd⟫_ℝ = -⟪y, z.snd⟫_ℝ := by
      calc ⟪y, z.snd⟫_ℝ = ⟪tomitaS K L hKL y, z.snd⟫_ℝ := by
            rw [tomitaS_apply_of_mem_left K L hKL hyK]
        _ = ⟪y, ((tomitaS K L hKL)†) z.snd⟫_ℝ := (adjoint_inner_right _ _ _).symm
        _ = -⟪y, z.snd⟫_ℝ := by rw [h2, inner_neg_right]
    linarith

/-- Anti-fixed-point characterization
$\mathscr{L}_\oplus = \{z \in \mathscr{H} : S_\oplus z = -z\}$ (`kms24v5.tex`, line 2126). -/
theorem mem_lPlus_iff_tomitaSPlus_eq_neg (z : ComplexifiedHilbert K L hKL) :
    z ∈ lPlus K L hKL ↔ tomitaSPlus K L hKL z = -z := by
  refine ⟨tomitaSPlus_apply_of_mem_lPlus K L hKL, fun hz ↦ ?_⟩
  have h1 : tomitaS K L hKL z.fst = -z.fst := by
    simpa using congrArg (ComplexifiedHilbert.fst K L hKL) hz
  have h2 : ((tomitaS K L hKL)†) z.snd = z.snd := by
    have hneg : -((tomitaS K L hKL)†) z.snd = -z.snd := by
      simpa using congrArg (ComplexifiedHilbert.snd K L hKL) hz
    exact neg_inj.1 hneg
  refine mem_lPlus_iff.2 ⟨?_, ?_⟩
  · obtain ⟨⟨y, w⟩, ⟨hyK, hwL, hzw⟩, _⟩ := existsUnique_add_mem_of_isCompl K L hKL z.fst
    have hSw : tomitaS K L hKL z.fst = y - w :=
      hzw ▸ tomitaS_apply_add_of_mem K L hKL hyK hwL
    rw [h1, hzw] at hSw
    have hy0 : y = 0 := by
      rw [neg_add, sub_eq_add_neg] at hSw
      have h' : y = -y := (add_right_cancel hSw).symm
      have h2y : (2 : ℝ) • y = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h'
      exact (smul_eq_zero.1 h2y).resolve_left two_ne_zero
    rwa [hzw, hy0, zero_add]
  · rw [L.mem_orthogonal]
    intro w hwL
    have hin : ⟪w, z.snd⟫_ℝ = -⟪w, z.snd⟫_ℝ := by
      calc ⟪w, z.snd⟫_ℝ = ⟪w, ((tomitaS K L hKL)†) z.snd⟫_ℝ := by rw [h2]
        _ = ⟪tomitaS K L hKL w, z.snd⟫_ℝ := adjoint_inner_right _ _ _
        _ = -⟪w, z.snd⟫_ℝ := by rw [tomitaS_apply_of_mem_right K L hKL hwL, inner_neg_left]
    linarith

/-- **Proposition 3.6 (first part)** (`kms24v5.tex`, line 2133):
$z \in \mathscr{K}_\oplus \iff \hat i z \in \mathscr{L}_\oplus$. -/
theorem mem_kPlus_iff_I_smul_mem_lPlus (z : ComplexifiedHilbert K L hKL) :
    z ∈ kPlus K L hKL ↔ (Complex.I : ℂ) • z ∈ lPlus K L hKL := by
  rw [mem_kPlus_iff_tomitaSPlus_eq_self, mem_lPlus_iff_tomitaSPlus_eq_neg,
    tomitaSPlus_apply K L hKL ((Complex.I : ℂ) • z), antilinearOp_I_smul,
    ← tomitaSPlus_apply, neg_inj]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by
    have hinv := congrArg (fun u ↦ (-Complex.I : ℂ) • u) h
    simpa [smul_smul] using hinv⟩

/-- **Proposition 3.6 (second part)** (`kms24v5.tex`, lines 2133--2134): for $x \in K$,
$[x, 0] \in \mathscr{K}_\oplus$ and $\hat i [x, 0] \in \mathscr{L}_\oplus$. -/
theorem mkComplexified_zero_mem_kPlus_and_I_smul_mem_lPlus {x : V} (hx : x ∈ K) :
    mkComplexified K L hKL x 0 ∈ kPlus K L hKL ∧
      (Complex.I : ℂ) • mkComplexified K L hKL x 0 ∈ lPlus K L hKL := by
  have hmem : mkComplexified K L hKL x 0 ∈ kPlus K L hKL := by simp [hx]
  exact ⟨hmem, (mem_kPlus_iff_I_smul_mem_lPlus K L hKL _).1 hmem⟩

end Proposition3_5_And_3_6

end Papers.arxiv_2501_04010
