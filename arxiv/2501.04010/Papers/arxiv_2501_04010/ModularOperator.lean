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

public import Papers.arxiv_2501_04010.SubspacePair
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# The Modular Operator and Tomita Involution for Complementary Subspaces

Formalization of Section 2.7 of Jan Naudts and Jun Zhang,
*Pairs of Subspaces, Split Quaternions and the Modular Operator* (`arXiv:2501.04010v2`),
under standard Lean axioms.

Given two closed complementary subspaces $K, L$ of a real Hilbert space $V$ (`IsCompl K L`) with
orthogonal projections $P = K.\mathrm{starProjection}$ and $Q = L.\mathrm{starProjection}$, this
module defines:
* the bounded modular operator $\Delta = f(P + Q)$ via the continuous functional calculus with
  $f(u) = (2 - u) / u$, proving that $\Delta$ is strictly positive and satisfies
  $\Delta (P + Q) = 2 - (P + Q)$ and $(P + Q)^{1/2} \Delta^{1/2} = (2 - (P + Q))^{1/2}$;
* the bounded linear involution $S$ satisfying $S(y + z) = y - z$ for $y \in K$ and $z \in L$;
* Rieffel and van Daele's algebraic relations among $S, P, Q, J, \Delta$, including
  $S^* S = \Delta$, $S^* J = J S$, the polar decomposition $S = J \Delta^{1/2}$, and the inverse
  and adjoint identities $\Delta^{-1/2} = J \Delta^{1/2} J$ and
  $S^* = \Delta^{1/2} J = J \Delta^{-1/2}$.

## Main declarations

* `Papers.arxiv_2501_04010.modularDelta`: the modular operator $\Delta = f(P + Q)$ with
  $f(u) = (2 - u) / u$.
* `Papers.arxiv_2501_04010.isStrictlyPositive_modularDelta`: strict positivity of $\Delta$.
* `Papers.arxiv_2501_04010.tomitaS`: the bounded Tomita involution $S(y + z) = y - z$
  ($y \in K$, $z \in L$).
* `Papers.arxiv_2501_04010.eq_tomitaS_iff`: unique characterization of $S$ on $K + L$.
* `Papers.arxiv_2501_04010.adjoint_tomitaS_mul_self`: the identity $S^\dagger S = \Delta$.
* `Papers.arxiv_2501_04010.adjoint_tomitaS_mul_opJ`: the intertwining relation
  $S^\dagger J = J S$.
* `Papers.arxiv_2501_04010.tomitaS_eq_opJ_mul_sqrt_modularDelta`,
  `Papers.arxiv_2501_04010.modulus_tomitaS`,
  `Papers.arxiv_2501_04010.polarFactor_tomitaS`: the polar decomposition $S = J \Delta^{1/2}$.
* `Papers.arxiv_2501_04010.modularOperator_props`: combined statement of all six properties of
  $S$, $J$, and $\Delta$.
* `Papers.arxiv_2501_04010.inv_sqrt_modularDelta_eq_conj_opJ`,
  `Papers.arxiv_2501_04010.adjoint_tomitaS_eq_sqrt_mul_opJ`,
  `Papers.arxiv_2501_04010.adjoint_tomitaS_eq_opJ_mul_inv_sqrt`: the identities
  $\Delta^{-1/2} = J \Delta^{1/2} J$ and $S^\dagger = \Delta^{1/2} J = J \Delta^{-1/2}$.

## Source correspondence

* Section 2.7 (`kms24v5.tex`, lines 830--965):
  `modularDelta`, `isStrictlyPositive_modularDelta`, `sqrt_modularDelta_mul_sqrt_add`,
  `tomitaS`, `tomitaS_apply_add_of_mem`, `eq_tomitaS_iff`, `tomitaS_sq`,
  `tomitaS_mul_starProjection_left`, `tomitaS_mul_starProjection_right`,
  `tomitaS_mul_add_starProjection`, `tomitaS_mul_sub_starProjection`,
  `tomitaS_eq_sub_mul_inv_add`, `adjoint_tomitaS_mul_self`, `two_sub_add_mul_tomitaS`,
  `adjoint_tomitaS_mul_opJ`, `tomitaS_eq_opJ_mul_sqrt_modularDelta`, `modulus_tomitaS`,
  `polarFactor_tomitaS`, `eq_of_isometry_mul_nonneg_eq_tomitaS`, `modularOperator_props`,
  `inv_sqrt_modularDelta_eq_conj_opJ`,
  `adjoint_tomitaS_eq_sqrt_mul_opJ`, `adjoint_tomitaS_eq_opJ_mul_inv_sqrt`,
  `tomitaS_mul_adjoint_tomitaS`, `opJ_mul_modularDelta_mul_opJ`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04010

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

section DecompositionHelper

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma exists_add_mem (K L : Submodule ℝ V) (hKL : IsCompl K L) (x : V) :
    ∃ y ∈ K, ∃ z ∈ L, x = y + z := by
  obtain ⟨⟨y, z⟩, ⟨hy, hz, h⟩, _⟩ := existsUnique_add_mem_of_isCompl K L hKL x
  exact ⟨y, hy, z, hz, h⟩

end DecompositionHelper

section ModularOperator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ### Definition and Spectral Positivity of the Modular Operator $\Delta$ -/

private lemma cfc_two_sub_add_starProjection (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    cfc (fun u : ℝ ↦ 2 - u) (K.starProjection + L.starProjection) =
      (2 : ℝ) • (1 : V →L[ℝ] V) - (K.starProjection + L.starProjection) := by
  let A : V →L[ℝ] V := K.starProjection + L.starProjection
  have hAsa : _root_.IsSelfAdjoint A :=
    (isStrictlyPositive_add_starProjection K L hKL).isSelfAdjoint
  rw [cfc_sub (fun _ : ℝ ↦ (2 : ℝ)) (fun u : ℝ ↦ u) A continuousOn_const continuousOn_id,
    cfc_const (2 : ℝ) A hAsa, cfc_id' ℝ A hAsa, Algebra.algebraMap_eq_smul_one]

private lemma spectrum_add_starProjection_pos_and_two_sub_pos (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L)
    {u : ℝ} (hu : u ∈ spectrum ℝ (K.starProjection + L.starProjection)) :
    0 < u ∧ 0 < 2 - u := by
  let A : V →L[ℝ] V := K.starProjection + L.starProjection
  have hpos1 : IsStrictlyPositive A := isStrictlyPositive_add_starProjection K L hKL
  have hpos2 : IsStrictlyPositive (cfc (fun v : ℝ ↦ 2 - v) A) := by
    rw [cfc_two_sub_add_starProjection K L hKL]
    exact isStrictlyPositive_two_sub_add_starProjection K L hKL
  exact ⟨(StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (R := ℝ) A hpos1.isSelfAdjoint).1
      hpos1 u hu,
    (cfc_isStrictlyPositive_iff (R := ℝ) (fun v : ℝ ↦ 2 - v) A
      (continuousOn_const.sub continuousOn_id) hpos1.isSelfAdjoint).1 hpos2 u hu⟩

private lemma continuousOn_two_sub_div_spectrum (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    ContinuousOn (fun u : ℝ ↦ (2 - u) / u)
      (spectrum ℝ (K.starProjection + L.starProjection)) :=
  (continuousOn_const.sub continuousOn_id).div continuousOn_id fun _ hu ↦
    (spectrum_add_starProjection_pos_and_two_sub_pos K L hKL hu).1.ne'

/-- The modular operator $\Delta = f(P + Q)$ associated with two closed complementary subspaces
$K, L \subseteq V$, defined via the continuous functional calculus of $P + Q$ on its strictly
positive spectrum with $f(u) = (2 - u) / u$. -/
def modularDelta (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) : V →L[ℝ] V :=
  cfcHom (isStrictlyPositive_add_starProjection K L hKL).isSelfAdjoint
    ⟨_, (continuousOn_two_sub_div_spectrum K L hKL).domRestrict⟩

theorem modularDelta_def (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    modularDelta K L hKL =
      cfc (fun u : ℝ ↦ (2 - u) / u) (K.starProjection + L.starProjection) := by
  exact (cfc_apply (fun u : ℝ ↦ (2 - u) / u) (K.starProjection + L.starProjection)
    (isStrictlyPositive_add_starProjection K L hKL).isSelfAdjoint
    (continuousOn_two_sub_div_spectrum K L hKL)).symm

/-- The modular operator $\Delta$ is self-adjoint. -/
@[simp]
theorem isSelfAdjoint_modularDelta (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    _root_.IsSelfAdjoint (modularDelta K L hKL) := by
  rw [modularDelta_def]
  exact cfc_predicate (fun u : ℝ ↦ (2 - u) / u) (K.starProjection + L.starProjection)

@[simp]
theorem adjoint_modularDelta (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (modularDelta K L hKL)† = modularDelta K L hKL :=
  isSelfAdjoint_modularDelta K L hKL

/-- For closed complementary subspaces $K, L$, the modular operator $\Delta$ is strictly
positive. -/
theorem isStrictlyPositive_modularDelta (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    IsStrictlyPositive (modularDelta K L hKL) := by
  have hAsa : _root_.IsSelfAdjoint (K.starProjection + L.starProjection) :=
    (isStrictlyPositive_add_starProjection K L hKL).isSelfAdjoint
  rw [modularDelta_def, cfc_isStrictlyPositive_iff (R := ℝ) (fun u : ℝ ↦ (2 - u) / u)
    (K.starProjection + L.starProjection) (continuousOn_two_sub_div_spectrum K L hKL) hAsa]
  intro u hu
  obtain ⟨hu1, hu2⟩ := spectrum_add_starProjection_pos_and_two_sub_pos K L hKL hu
  exact div_pos hu2 hu1

/-- The modular operator $\Delta$ is nonnegative in the Loewner order (`0 ≤ Δ`). -/
theorem modularDelta_nonneg (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    0 ≤ modularDelta K L hKL :=
  (isStrictlyPositive_modularDelta K L hKL).nonneg

/-- For closed complementary subspaces $K, L$, the modular operator $\Delta$ is invertible as a
bounded linear operator. -/
theorem isUnit_modularDelta (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    IsUnit (modularDelta K L hKL) :=
  (isStrictlyPositive_modularDelta K L hKL).isUnit

/-- Functional-calculus product identity $\Delta (P + Q) = 2 - (P + Q)$. -/
theorem modularDelta_mul_add_starProjection (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    modularDelta K L hKL * (K.starProjection + L.starProjection) =
      (2 : ℝ) • (1 : V →L[ℝ] V) - (K.starProjection + L.starProjection) := by
  let A : V →L[ℝ] V := K.starProjection + L.starProjection
  have hAsa : _root_.IsSelfAdjoint A :=
    (isStrictlyPositive_add_starProjection K L hKL).isSelfAdjoint
  calc
    modularDelta K L hKL * A
      = cfc (fun u : ℝ ↦ (2 - u) / u) A * cfc (fun u : ℝ ↦ u) A := by
        rw [modularDelta_def, cfc_id' ℝ A hAsa]
    _ = cfc (fun u : ℝ ↦ (2 - u) / u * u) A := by
        rw [← cfc_mul (fun u : ℝ ↦ (2 - u) / u) (fun u : ℝ ↦ u) A
          (continuousOn_two_sub_div_spectrum K L hKL) continuousOn_id]
    _ = cfc (fun u : ℝ ↦ 2 - u) A :=
        cfc_congr fun u hu ↦ div_mul_cancel₀ (2 - u)
          (spectrum_add_starProjection_pos_and_two_sub_pos K L hKL hu).1.ne'
    _ = (2 : ℝ) • (1 : V →L[ℝ] V) - A := cfc_two_sub_add_starProjection K L hKL

/-- Commutation of $P + Q$ and the modular operator $\Delta$. -/
theorem commute_add_starProjection_modularDelta (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    Commute (K.starProjection + L.starProjection) (modularDelta K L hKL) := by
  let A : V →L[ℝ] V := K.starProjection + L.starProjection
  have hAsa : _root_.IsSelfAdjoint A :=
    (isStrictlyPositive_add_starProjection K L hKL).isSelfAdjoint
  have h := cfc_commute_cfc (fun u : ℝ ↦ u) (fun u : ℝ ↦ (2 - u) / u) A
  rwa [cfc_id' ℝ A hAsa, ← modularDelta_def] at h

/-- Commuted functional-calculus product identity $(P + Q) \Delta = 2 - (P + Q)$. -/
theorem add_starProjection_mul_modularDelta (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (K.starProjection + L.starProjection) * modularDelta K L hKL =
      (2 : ℝ) • (1 : V →L[ℝ] V) - (K.starProjection + L.starProjection) := by
  rw [(commute_add_starProjection_modularDelta K L hKL).eq]
  exact modularDelta_mul_add_starProjection K L hKL

/-- Square-root factorization $(P + Q)^{1/2} \Delta^{1/2} = (2 - (P + Q))^{1/2}$ for closed
complementary subspaces $K, L$. -/
theorem sqrt_modularDelta_mul_sqrt_add (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    CFC.sqrt (K.starProjection + L.starProjection) * CFC.sqrt (modularDelta K L hKL) =
      CFC.sqrt ((2 : ℝ) • (1 : V →L[ℝ] V) - (K.starProjection + L.starProjection)) := by
  let A : V →L[ℝ] V := K.starProjection + L.starProjection
  let Δ : V →L[ℝ] V := modularDelta K L hKL
  let B : V →L[ℝ] V := (2 : ℝ) • (1 : V →L[ℝ] V) - A
  have hA0 : 0 ≤ A := (isStrictlyPositive_add_starProjection K L hKL).nonneg
  have hΔ0 : 0 ≤ Δ := modularDelta_nonneg K L hKL
  have hsqrt_comm : Commute (CFC.sqrt A) (CFC.sqrt Δ) := by
    rw [CFC.sqrt_eq_real_sqrt A hA0, CFC.sqrt_eq_real_sqrt Δ hΔ0]
    exact (((commute_add_starProjection_modularDelta K L hKL).cfcₙ_real
      Real.sqrt).symm.cfcₙ_real Real.sqrt).symm
  have hprod_nonneg : 0 ≤ CFC.sqrt A * CFC.sqrt Δ :=
    hsqrt_comm.mul_nonneg (CFC.sqrt_nonneg A) (CFC.sqrt_nonneg Δ)
  have hsq : (CFC.sqrt A * CFC.sqrt Δ) * (CFC.sqrt A * CFC.sqrt Δ) = B := by
    calc
      (CFC.sqrt A * CFC.sqrt Δ) * (CFC.sqrt A * CFC.sqrt Δ)
        = CFC.sqrt A * (CFC.sqrt Δ * CFC.sqrt A) * CFC.sqrt Δ := by noncomm_ring
      _ = CFC.sqrt A * (CFC.sqrt A * CFC.sqrt Δ) * CFC.sqrt Δ := by rw [hsqrt_comm.symm.eq]
      _ = (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt Δ * CFC.sqrt Δ) := by noncomm_ring
      _ = A * Δ := by rw [CFC.sqrt_mul_sqrt_self A hA0, CFC.sqrt_mul_sqrt_self Δ hΔ0]
      _ = B := add_starProjection_mul_modularDelta K L hKL
  exact (CFC.sqrt_unique hsq hprod_nonneg).symm

/-! ### Definition and Involution Properties of the Tomita Operator $S$ -/

/-- The bounded linear Tomita involution $S$ associated with closed complementary subspaces
$K, L \subseteq V$, acting as the identity on $K$ and minus the identity on $L$:
$S(y + z) = y - z$ for $y \in K$ and $z \in L$. -/
def tomitaS (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) : V →L[ℝ] V :=
  (2 : ℝ) • (K.subtypeL ∘L K.projectionOntoL L
    (Submodule.IsCompl.isTopCompl_of_isClosed hKL
      (Submodule.isClosed_of_hasOrthogonalProjection K)
      (Submodule.isClosed_of_hasOrthogonalProjection L))) - 1

theorem tomitaS_def (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    tomitaS K L hKL =
      (2 : ℝ) • (K.subtypeL ∘L K.projectionOntoL L
        (Submodule.IsCompl.isTopCompl_of_isClosed hKL
          (Submodule.isClosed_of_hasOrthogonalProjection K)
          (Submodule.isClosed_of_hasOrthogonalProjection L))) - 1 := by
  rfl

/-- On $K$, the operator $S$ acts as the identity: $S y = y$ for $y \in K$. -/
theorem tomitaS_apply_of_mem_left (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {y : V} (hy : y ∈ K) :
    tomitaS K L hKL y = y := by
  have hp : (K.subtypeL ∘L K.projectionOntoL L
      (Submodule.IsCompl.isTopCompl_of_isClosed hKL
        (Submodule.isClosed_of_hasOrthogonalProjection K)
        (Submodule.isClosed_of_hasOrthogonalProjection L))) y = y := by
    simp [Submodule.coe_projectionOntoL, Submodule.projectionOnto_apply_of_mem_left hKL hy]
  rw [tomitaS_def, sub_apply, smul_apply, hp, one_apply_eq_self, two_smul, add_sub_cancel_right]

/-- On $L$, the operator $S$ acts as negation: $S z = -z$ for $z \in L$. -/
theorem tomitaS_apply_of_mem_right (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {z : V} (hz : z ∈ L) :
    tomitaS K L hKL z = -z := by
  have h := Submodule.projectionOnto_apply_right hKL ⟨z, hz⟩
  simp [tomitaS_def, Submodule.coe_projectionOntoL, h]

/-- Defining action $S(y + z) = y - z$ for $y \in K$ and $z \in L$. -/
theorem tomitaS_apply_add_of_mem (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {y z : V} (hy : y ∈ K) (hz : z ∈ L) :
    tomitaS K L hKL (y + z) = y - z := by
  rw [map_add, tomitaS_apply_of_mem_left K L hKL hy, tomitaS_apply_of_mem_right K L hKL hz,
    sub_eq_add_neg]

/-- Unique characterization of $S$: a bounded linear operator $S'$ equals $S$ if and only if
$S'(y + z) = y - z$ for all $y \in K$ and $z \in L$. -/
theorem eq_tomitaS_iff (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {S' : V →L[ℝ] V} :
    S' = tomitaS K L hKL ↔ ∀ y ∈ K, ∀ z ∈ L, S' (y + z) = y - z := by
  refine ⟨fun h y hy z hz ↦ h ▸ tomitaS_apply_add_of_mem K L hKL hy hz, fun h ↦ ?_⟩
  ext x
  rcases exists_add_mem K L hKL x with ⟨y, hy, z, hz, rfl⟩
  rw [h y hy z hz, tomitaS_apply_add_of_mem K L hKL hy hz]

/-- Involution product identity $S \cdot S = 1$. -/
theorem tomitaS_mul_self (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    tomitaS K L hKL * tomitaS K L hKL = 1 := by
  ext x
  rcases exists_add_mem K L hKL x with ⟨y, hy, z, hz, rfl⟩
  change tomitaS K L hKL (tomitaS K L hKL (y + z)) = y + z
  rw [tomitaS_apply_add_of_mem K L hKL hy hz, sub_eq_add_neg,
    tomitaS_apply_add_of_mem K L hKL hy (L.neg_mem hz), sub_neg_eq_add]

@[simp]
theorem tomitaS_sq (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    tomitaS K L hKL ^ 2 = 1 := by
  rw [sq, tomitaS_mul_self K L hKL]

@[simp]
theorem tomitaS_apply_tomitaS_apply (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) (x : V) :
    tomitaS K L hKL (tomitaS K L hKL x) = x :=
  congr($(tomitaS_mul_self K L hKL) x)

/-- The involution $S$ is invertible as a bounded linear operator. -/
theorem isUnit_tomitaS (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    IsUnit (tomitaS K L hKL) :=
  ⟨⟨tomitaS K L hKL, tomitaS K L hKL, tomitaS_mul_self K L hKL, tomitaS_mul_self K L hKL⟩, rfl⟩

/-! ### Algebraic Identities, Intertwining, and Polar Decomposition of $S$ -/

/-- Projection absorption $S P = P$ on the left subspace $K$. -/
theorem tomitaS_mul_starProjection_left (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    tomitaS K L hKL * K.starProjection = K.starProjection := by
  ext x
  exact tomitaS_apply_of_mem_left K L hKL (Submodule.starProjection_apply_mem K x)

/-- Projection negation $S Q = -Q$ on the right subspace $L$. -/
theorem tomitaS_mul_starProjection_right (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    tomitaS K L hKL * L.starProjection = -L.starProjection := by
  ext x
  exact tomitaS_apply_of_mem_right K L hKL (Submodule.starProjection_apply_mem L x)

/-- Sum-to-difference identity $S (P + Q) = P - Q$. -/
theorem tomitaS_mul_add_starProjection (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    tomitaS K L hKL * (K.starProjection + L.starProjection) =
      K.starProjection - L.starProjection := by
  rw [mul_add, tomitaS_mul_starProjection_left K L hKL,
    tomitaS_mul_starProjection_right K L hKL, sub_eq_add_neg]

/-- Difference-to-sum identity $S (P - Q) = P + Q$. -/
theorem tomitaS_mul_sub_starProjection (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    tomitaS K L hKL * (K.starProjection - L.starProjection) =
      K.starProjection + L.starProjection := by
  rw [mul_sub, tomitaS_mul_starProjection_left K L hKL,
    tomitaS_mul_starProjection_right K L hKL, sub_neg_eq_add]

/-- Explicit inverse formula $S = (P - Q) (P + Q)^{-1}$ for closed complementary subspaces
$K, L$. -/
theorem tomitaS_eq_sub_mul_inv_add (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    tomitaS K L hKL =
      (K.starProjection - L.starProjection) *
        Ring.inverse (K.starProjection + L.starProjection) := by
  let A : V →L[ℝ] V := K.starProjection + L.starProjection
  have hunit : IsUnit A := (isStrictlyPositive_add_starProjection K L hKL).isUnit
  calc
    tomitaS K L hKL = tomitaS K L hKL * (A * Ring.inverse A) := by
      rw [Ring.mul_inverse_cancel A hunit, mul_one]
    _ = (tomitaS K L hKL * A) * Ring.inverse A := (mul_assoc _ _ _).symm
    _ = (K.starProjection - L.starProjection) * Ring.inverse A := by
      rw [tomitaS_mul_add_starProjection K L hKL]

/-- Intermediate Gram identity $S^\dagger S (P + Q) = 2 - (P + Q)$ established by decomposing
vectors along $K + L$. -/
theorem adjoint_tomitaS_mul_self_mul_add (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (tomitaS K L hKL)† * tomitaS K L hKL * (K.starProjection + L.starProjection) =
      (2 : ℝ) • (1 : V →L[ℝ] V) - (K.starProjection + L.starProjection) := by
  let P := K.starProjection
  let Q := L.starProjection
  let S := tomitaS K L hKL
  have hPs : P† = P := (isStarProjection_starProjection (E := V) (U := K)).isSelfAdjoint
  have hQs : Q† = Q := (isStarProjection_starProjection (E := V) (U := L)).isSelfAdjoint
  ext x
  refine ext_inner_right ℝ fun x' ↦ ?_
  rcases exists_add_mem K L hKL x with ⟨y, hy, z, hz, rfl⟩
  rcases exists_add_mem K L hKL x' with ⟨y', hy', z', hz', rfl⟩
  have hPy : P y = y := Submodule.starProjection_eq_self_iff.2 hy
  have hQz : Q z = z := Submodule.starProjection_eq_self_iff.2 hz
  have hPy' : P y' = y' := Submodule.starProjection_eq_self_iff.2 hy'
  have hQz' : Q z' = z' := Submodule.starProjection_eq_self_iff.2 hz'
  have hPzy' : ⟪P z, y'⟫_ℝ = ⟪z, y'⟫_ℝ := by rw [← hPs, adjoint_inner_left, hPy']
  have hQyz' : ⟪Q y, z'⟫_ℝ = ⟪y, z'⟫_ℝ := by rw [← hQs, adjoint_inner_left, hQz']
  have hlhs : ⟪(S† * S * (P + Q)) (y + z), y' + z'⟫_ℝ =
      ⟪y, y'⟫_ℝ + ⟪z, z'⟫_ℝ - ⟪P z, z'⟫_ℝ - ⟪Q y, y'⟫_ℝ := by
    have hstep1 : ⟪(S† * S * (P + Q)) (y + z), y' + z'⟫_ℝ =
        ⟪(P - Q) (y + z), S (y' + z')⟫_ℝ := by
      calc
        ⟪(S† * S * (P + Q)) (y + z), y' + z'⟫_ℝ
          = ⟪(S†) ((S * (P + Q)) (y + z)), y' + z'⟫_ℝ := by rw [mul_assoc]; rfl
        _ = ⟪(S * (P + Q)) (y + z), S (y' + z')⟫_ℝ :=
          adjoint_inner_left S (y' + z') ((S * (P + Q)) (y + z))
        _ = ⟪(P - Q) (y + z), S (y' + z')⟫_ℝ := by rw [tomitaS_mul_add_starProjection K L hKL]
    have hPQ : (P - Q) (y + z) = (y - z) + (P z - Q y) := by
      rw [sub_apply, map_add, map_add, hPy, hQz]
      abel
    rw [hstep1, hPQ, tomitaS_apply_add_of_mem K L hKL hy' hz']
    simp only [inner_add_left, inner_sub_left, inner_sub_right, hPzy', hQyz']
    ring
  have hrhs : ⟪((2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q)) (y + z), y' + z'⟫_ℝ =
      ⟪y, y'⟫_ℝ + ⟪z, z'⟫_ℝ - ⟪P z, z'⟫_ℝ - ⟪Q y, y'⟫_ℝ := by
    have h2PQ : ((2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q)) (y + z) = (y + z) - (P z + Q y) := by
      rw [sub_apply, smul_apply, one_apply_eq_self, add_apply, map_add, map_add, hPy, hQz,
        two_smul]
      abel
    rw [h2PQ]
    simp only [inner_add_left, inner_sub_left, inner_add_right, hPzy', hQyz']
    ring
  exact hlhs.trans hrhs.symm

/-- The Gram operator $S^\dagger S$ equals the modular operator $\Delta$. -/
theorem adjoint_tomitaS_mul_self (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (tomitaS K L hKL)† * tomitaS K L hKL = modularDelta K L hKL := by
  refine (isStrictlyPositive_add_starProjection K L hKL).isUnit.mul_right_cancel ?_
  rw [adjoint_tomitaS_mul_self_mul_add K L hKL, modularDelta_mul_add_starProjection K L hKL]

/-- Right action identity $(2 - (P + Q)) S = P - Q$. -/
theorem two_sub_add_mul_tomitaS (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    ((2 : ℝ) • (1 : V →L[ℝ] V) - (K.starProjection + L.starProjection)) * tomitaS K L hKL =
      K.starProjection - L.starProjection := by
  ext x
  rcases exists_add_mem K L hKL x with ⟨y, hy, z, hz, rfl⟩
  have hPy : K.starProjection y = y := Submodule.starProjection_eq_self_iff.2 hy
  have hQz : L.starProjection z = z := Submodule.starProjection_eq_self_iff.2 hz
  calc
    (((2 : ℝ) • (1 : V →L[ℝ] V) - (K.starProjection + L.starProjection)) * tomitaS K L hKL)
        (y + z)
      = ((2 : ℝ) • (1 : V →L[ℝ] V) - (K.starProjection + L.starProjection)) (y - z) :=
        congrArg ((2 : ℝ) • (1 : V →L[ℝ] V) - (K.starProjection + L.starProjection))
          (tomitaS_apply_add_of_mem K L hKL hy hz)
    _ = (2 : ℝ) • (y - z) - (K.starProjection (y - z) + L.starProjection (y - z)) := rfl
    _ = (y + K.starProjection z) - (L.starProjection y + z) := by
        rw [map_sub, map_sub, hPy, hQz, two_smul]
        abel
    _ = K.starProjection (y + z) - L.starProjection (y + z) := by
        rw [map_add, map_add, hPy, hQz]
    _ = (K.starProjection - L.starProjection) (y + z) := rfl

/-- Intertwining relation $S^\dagger J = J S$ between $S$, its adjoint, and the conjugation
isometry $J$. -/
theorem adjoint_tomitaS_mul_opJ (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (tomitaS K L hKL)† * opJ K.starProjection L.starProjection =
      opJ K.starProjection L.starProjection * tomitaS K L hKL := by
  let J := opJ K.starProjection L.starProjection
  let S := tomitaS K L hKL
  ext x
  refine ext_inner_right ℝ fun x' ↦ ?_
  rcases exists_add_mem K L hKL x with ⟨y, hy, z, hz, rfl⟩
  rcases exists_add_mem K L hKL x' with ⟨y', hy', z', hz', rfl⟩
  have hJyz' : ⟪J y, z'⟫_ℝ = 0 := (inner_opJ_eq_zero_of_mem K L hKL hy hz').1
  have hJzy' : ⟪J z, y'⟫_ℝ = 0 := (inner_opJ_eq_zero_of_mem K L hKL hy' hz).2
  have hlhs : ⟪(S† * J) (y + z), y' + z'⟫_ℝ = ⟪J y, y'⟫_ℝ - ⟪J z, z'⟫_ℝ := by
    calc
      ⟪(S† * J) (y + z), y' + z'⟫_ℝ
        = ⟪J (y + z), S (y' + z')⟫_ℝ := adjoint_inner_left S (y' + z') (J (y + z))
      _ = ⟪J y + J z, y' - z'⟫_ℝ := by
        rw [map_add, tomitaS_apply_add_of_mem K L hKL hy' hz']
      _ = ⟪J y, y'⟫_ℝ - ⟪J z, z'⟫_ℝ := by
        simp only [inner_add_left, inner_sub_right, hJyz', hJzy']
        ring
  have hrhs : ⟪(J * S) (y + z), y' + z'⟫_ℝ = ⟪J y, y'⟫_ℝ - ⟪J z, z'⟫_ℝ := by
    calc
      ⟪(J * S) (y + z), y' + z'⟫_ℝ = ⟪J (S (y + z)), y' + z'⟫_ℝ := rfl
      _ = ⟪J y - J z, y' + z'⟫_ℝ := by
        rw [tomitaS_apply_add_of_mem K L hKL hy hz, map_sub]
      _ = ⟪J y, y'⟫_ℝ - ⟪J z, z'⟫_ℝ := by
        simp only [inner_sub_left, inner_add_right, hJyz', hJzy']
        ring
  exact hlhs.trans hrhs.symm

/-- Conjugating $S$ by $J$ yields $S^\dagger$: $J S J = S^\dagger$. -/
theorem opJ_mul_tomitaS_mul_opJ (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    opJ K.starProjection L.starProjection * tomitaS K L hKL *
        opJ K.starProjection L.starProjection =
      (tomitaS K L hKL)† := by
  rw [← adjoint_tomitaS_mul_opJ K L hKL, mul_assoc, opJ_mul_opJ_eq_one K L hKL, mul_one]

/-- Conjugating $S^\dagger$ by $J$ yields $S$: $J S^\dagger J = S$. -/
theorem opJ_mul_adjoint_tomitaS_mul_opJ (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    opJ K.starProjection L.starProjection * (tomitaS K L hKL)† *
        opJ K.starProjection L.starProjection =
      tomitaS K L hKL := by
  rw [mul_assoc, adjoint_tomitaS_mul_opJ K L hKL, ← mul_assoc,
    opJ_mul_opJ_eq_one K L hKL, one_mul]

/-- Product identity $J S = \Delta^{1/2}$ derived via $T = (P + Q) J S$. -/
theorem opJ_mul_tomitaS (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    opJ K.starProjection L.starProjection * tomitaS K L hKL =
      CFC.sqrt (modularDelta K L hKL) := by
  let P := K.starProjection
  let Q := L.starProjection
  let J := opJ P Q
  let S := tomitaS K L hKL
  let A := P + Q
  let B := (2 : ℝ) • (1 : V →L[ℝ] V) - A
  have hP : IsStarProjection P := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection Q := isStarProjection_starProjection (E := V) (U := L)
  have hJB : J * B = A * J := by
    calc
      J * B = (2 : ℝ) • J - J * P - J * Q := by
        simp only [B, A]
        rw [mul_sub, mul_smul_comm, mul_one, mul_add]
        abel
      _ = (2 : ℝ) • J - (1 - Q) * J - (1 - P) * J := by
        rw [opJ_mul_starProjection_left K L hKL, opJ_mul_starProjection_right K L hKL]
      _ = A * J := by
        simp only [A, two_smul]
        noncomm_ring
  have hT_eq : opT P Q = A * (J * S) := by
    calc
      opT P Q = (J * J) * opT P Q := by rw [opJ_mul_opJ_eq_one K L hKL, one_mul]
      _ = J * (J * opT P Q) := mul_assoc J J (opT P Q)
      _ = J * (P - Q) := by rw [opJ_mul_opT]
      _ = J * (B * S) := by rw [← two_sub_add_mul_tomitaS K L hKL]
      _ = (J * B) * S := (mul_assoc J B S).symm
      _ = (A * J) * S := by rw [hJB]
      _ = A * (J * S) := mul_assoc A J S
  have hA0 : 0 ≤ A := (isStrictlyPositive_add_starProjection K L hKL).nonneg
  have hsqrt_unit : IsUnit (CFC.sqrt A) :=
    (isStrictlyPositive_add_starProjection K L hKL).isUnit_cfcSqrt
  have hstep1 : CFC.sqrt A * (J * S) = CFC.sqrt B := by
    refine hsqrt_unit.mul_left_cancel ?_
    calc
      CFC.sqrt A * (CFC.sqrt A * (J * S))
        = (CFC.sqrt A * CFC.sqrt A) * (J * S) := (mul_assoc _ _ _).symm
      _ = A * (J * S) := by rw [CFC.sqrt_mul_sqrt_self A hA0]
      _ = opT P Q := hT_eq.symm
      _ = CFC.sqrt A * CFC.sqrt B := opT_eq_sqrt_mul_sqrt hP hQ
  refine hsqrt_unit.mul_left_cancel ?_
  rw [hstep1, ← sqrt_modularDelta_mul_sqrt_add K L hKL]

/-- Polar decomposition formula $S = J \Delta^{1/2}$ for the Tomita involution $S$. -/
theorem tomitaS_eq_opJ_mul_sqrt_modularDelta (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    tomitaS K L hKL =
      opJ K.starProjection L.starProjection * CFC.sqrt (modularDelta K L hKL) := by
  rw [← opJ_mul_tomitaS K L hKL, ← mul_assoc, opJ_mul_opJ_eq_one K L hKL, one_mul]

/-- The operator modulus $|S|$ of $S$ equals $\Delta^{1/2}$. -/
@[simp]
theorem modulus_tomitaS (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (tomitaS K L hKL).modulus = CFC.sqrt (modularDelta K L hKL) := by
  refine (eq_modulus_iff.2 ⟨nonneg_iff_isPositive.1 (CFC.sqrt_nonneg _), ?_⟩).symm
  change CFC.sqrt (modularDelta K L hKL) * CFC.sqrt (modularDelta K L hKL) =
    (tomitaS K L hKL)† * tomitaS K L hKL
  rw [CFC.sqrt_mul_sqrt_self _ (modularDelta_nonneg K L hKL), adjoint_tomitaS_mul_self K L hKL]

/-- The canonical polar partial isometry of $S$ equals the conjugation isometry $J$. -/
@[simp]
theorem polarFactor_tomitaS (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (tomitaS K L hKL).polarFactor = opJ K.starProjection L.starProjection := by
  refine (eq_polarFactor ?_ ?_).symm
  · change opJ K.starProjection L.starProjection * (tomitaS K L hKL).modulus = tomitaS K L hKL
    rw [modulus_tomitaS K L hKL, ← tomitaS_eq_opJ_mul_sqrt_modularDelta K L hKL]
  · intro x hx
    have hx0 : tomitaS K L hKL x = 0 := LinearMap.mem_ker.1 hx
    have hxx : x = 0 := by
      rw [← tomitaS_apply_tomitaS_apply K L hKL x, hx0, map_zero]
    rw [hxx, map_zero]

/-- Combined statement of all six parts of the modular-operator proposition for closed
complementary subspaces $K, L$. -/
theorem modularOperator_props (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    let P := K.starProjection
    let Q := L.starProjection
    let S := tomitaS K L hKL
    let Δ := modularDelta K L hKL
    (S * P = P ∧ S * Q = -Q) ∧
      (S * (P + Q) = P - Q ∧ S * (P - Q) = P + Q) ∧
      S† * S = Δ ∧
      ((2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q)) * S = P - Q ∧
      S† * opJ P Q = opJ P Q * S ∧
      (S = opJ P Q * CFC.sqrt Δ ∧ S.modulus = CFC.sqrt Δ ∧ S.polarFactor = opJ P Q) :=
  ⟨⟨tomitaS_mul_starProjection_left K L hKL, tomitaS_mul_starProjection_right K L hKL⟩,
    ⟨tomitaS_mul_add_starProjection K L hKL, tomitaS_mul_sub_starProjection K L hKL⟩,
    adjoint_tomitaS_mul_self K L hKL,
    two_sub_add_mul_tomitaS K L hKL,
    adjoint_tomitaS_mul_opJ K L hKL,
    ⟨tomitaS_eq_opJ_mul_sqrt_modularDelta K L hKL,
      modulus_tomitaS K L hKL, polarFactor_tomitaS K L hKL⟩⟩

/-! ### Inverse and Adjoint Identities for $\Delta^{1/2}$, $\Delta$, and $S^\dagger$ -/

/-- The square root $\Delta^{1/2}$ of the modular operator is strictly positive. -/
theorem isStrictlyPositive_sqrt_modularDelta (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    IsStrictlyPositive (CFC.sqrt (modularDelta K L hKL)) :=
  (isStrictlyPositive_modularDelta K L hKL).sqrt

/-- The square root $\Delta^{1/2}$ of the modular operator is invertible as a bounded linear
operator. -/
theorem isUnit_sqrt_modularDelta (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    IsUnit (CFC.sqrt (modularDelta K L hKL)) :=
  (isStrictlyPositive_modularDelta K L hKL).isUnit_cfcSqrt

/-- Uniqueness of the polar decomposition $S = U M$ of the Tomita operator when $U$ is an isometry
and $M \ge 0$: necessarily $M = \Delta^{1/2}$ and $U = J$. -/
theorem eq_of_isometry_mul_nonneg_eq_tomitaS (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {U M : V →L[ℝ] V}
    (hU : Isometry U) (hM : 0 ≤ M) (hUM : U * M = tomitaS K L hKL) :
    M = CFC.sqrt (modularDelta K L hKL) ∧ U = opJ K.starProjection L.starProjection := by
  have hU_adj : U† * U = 1 :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self U).1 hU
  have hM_adj : M† = M := IsSelfAdjoint.of_nonneg hM
  have hM_sq : M ∘L M = (tomitaS K L hKL)† ∘L tomitaS K L hKL := by
    change M * M = (tomitaS K L hKL)† * tomitaS K L hKL
    calc
      M * M = M† * (1 * M) := by rw [hM_adj, one_mul]
      _ = M† * ((U† * U) * M) := by rw [hU_adj]
      _ = (M† * U†) * (U * M) := by noncomm_ring
      _ = (U * M)† * (U * M) := by
        have hstar : (U * M)† = M† * U† := star_mul U M
        rw [hstar]
      _ = (tomitaS K L hKL)† * tomitaS K L hKL := by rw [hUM]
  have hM_eq : M = CFC.sqrt (modularDelta K L hKL) := by
    rw [← modulus_tomitaS K L hKL]
    exact eq_modulus_iff.2 ⟨nonneg_iff_isPositive.1 hM, hM_sq⟩
  refine ⟨hM_eq, ?_⟩
  refine (isUnit_sqrt_modularDelta K L hKL).mul_right_cancel ?_
  rw [← hM_eq, hUM, tomitaS_eq_opJ_mul_sqrt_modularDelta K L hKL, hM_eq]

/-- Left inverse identity $(J \Delta^{1/2} J) \Delta^{1/2} = 1$ derived from $S^2 = 1$. -/
theorem conj_opJ_sqrt_modularDelta_mul_sqrt (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (opJ K.starProjection L.starProjection * CFC.sqrt (modularDelta K L hKL) *
        opJ K.starProjection L.starProjection) *
      CFC.sqrt (modularDelta K L hKL) = 1 := by
  calc
    (opJ K.starProjection L.starProjection * CFC.sqrt (modularDelta K L hKL) *
        opJ K.starProjection L.starProjection) *
      CFC.sqrt (modularDelta K L hKL)
      = (opJ K.starProjection L.starProjection * CFC.sqrt (modularDelta K L hKL)) *
          (opJ K.starProjection L.starProjection * CFC.sqrt (modularDelta K L hKL)) := by
        noncomm_ring
    _ = tomitaS K L hKL * tomitaS K L hKL := by
        rw [← tomitaS_eq_opJ_mul_sqrt_modularDelta K L hKL]
    _ = 1 := tomitaS_mul_self K L hKL

/-- Right inverse identity $\Delta^{1/2} (J \Delta^{1/2} J) = 1$. -/
theorem sqrt_modularDelta_mul_conj_opJ_sqrt (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    CFC.sqrt (modularDelta K L hKL) *
      (opJ K.starProjection L.starProjection * CFC.sqrt (modularDelta K L hKL) *
        opJ K.starProjection L.starProjection) = 1 := by
  let J := opJ K.starProjection L.starProjection
  let D := CFC.sqrt (modularDelta K L hKL)
  have h1 := congrArg (fun X ↦ J * X * J) (conj_opJ_sqrt_modularDelta_mul_sqrt K L hKL)
  calc
    D * (J * D * J) = (J * J) * D * J * D * J := by
      rw [opJ_mul_opJ_eq_one K L hKL]
      noncomm_ring
    _ = J * ((J * D * J) * D) * J := by noncomm_ring
    _ = J * 1 * J := h1
    _ = 1 := by rw [mul_one, opJ_mul_opJ_eq_one K L hKL]

/-- Conjugation formula $\Delta^{-1/2} = J \Delta^{1/2} J$ for the inverse square root of the
modular operator. -/
theorem inv_sqrt_modularDelta_eq_conj_opJ (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    Ring.inverse (CFC.sqrt (modularDelta K L hKL)) =
      opJ K.starProjection L.starProjection * CFC.sqrt (modularDelta K L hKL) *
        opJ K.starProjection L.starProjection := by
  let u : (V →L[ℝ] V)ˣ :=
    ⟨CFC.sqrt (modularDelta K L hKL),
      opJ K.starProjection L.starProjection * CFC.sqrt (modularDelta K L hKL) *
        opJ K.starProjection L.starProjection,
      sqrt_modularDelta_mul_conj_opJ_sqrt K L hKL,
      conj_opJ_sqrt_modularDelta_mul_sqrt K L hKL⟩
  exact Ring.inverse_unit u

/-- Product identity $S J = \Delta^{-1/2}$. -/
theorem tomitaS_mul_opJ (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    tomitaS K L hKL * opJ K.starProjection L.starProjection =
      Ring.inverse (CFC.sqrt (modularDelta K L hKL)) := by
  rw [inv_sqrt_modularDelta_eq_conj_opJ K L hKL, ← tomitaS_eq_opJ_mul_sqrt_modularDelta K L hKL]

/-- First adjoint formula $S^\dagger = \Delta^{1/2} J$. -/
theorem adjoint_tomitaS_eq_sqrt_mul_opJ (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (tomitaS K L hKL)† =
      CFC.sqrt (modularDelta K L hKL) * opJ K.starProjection L.starProjection := by
  have hP : IsStarProjection K.starProjection := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection L.starProjection := isStarProjection_starProjection (E := V) (U := L)
  have hJsa : (opJ K.starProjection L.starProjection)† =
      opJ K.starProjection L.starProjection :=
    adjoint_opJ hP.isSelfAdjoint hQ.isSelfAdjoint
  have hDsa : (CFC.sqrt (modularDelta K L hKL))† = CFC.sqrt (modularDelta K L hKL) :=
    IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (modularDelta K L hKL))
  have hadj := congrArg ContinuousLinearMap.adjoint (tomitaS_eq_opJ_mul_sqrt_modularDelta K L hKL)
  change (tomitaS K L hKL)† =
    star (opJ K.starProjection L.starProjection * CFC.sqrt (modularDelta K L hKL)) at hadj
  rw [star_mul] at hadj
  exact hadj.trans (congrArg₂ (· * ·) hDsa hJsa)

/-- Second adjoint formula $S^\dagger = J \Delta^{-1/2}$. -/
theorem adjoint_tomitaS_eq_opJ_mul_inv_sqrt (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (tomitaS K L hKL)† =
      opJ K.starProjection L.starProjection *
        Ring.inverse (CFC.sqrt (modularDelta K L hKL)) := by
  rw [inv_sqrt_modularDelta_eq_conj_opJ K L hKL, ← mul_assoc, ← mul_assoc,
    opJ_mul_opJ_eq_one K L hKL, one_mul, ← adjoint_tomitaS_eq_sqrt_mul_opJ K L hKL]

/-- Conjugating the modular operator $\Delta$ by $J$ yields its inverse:
$J \Delta J = \Delta^{-1}$. -/
theorem opJ_mul_modularDelta_mul_opJ (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    opJ K.starProjection L.starProjection * modularDelta K L hKL *
        opJ K.starProjection L.starProjection =
      Ring.inverse (modularDelta K L hKL) := by
  let J := opJ K.starProjection L.starProjection
  let Δ := modularDelta K L hKL
  let D := CFC.sqrt Δ
  have hΔ : Δ = D * D := (CFC.sqrt_mul_sqrt_self Δ (modularDelta_nonneg K L hKL)).symm
  have hJΔJ : J * Δ * J = (J * D * J) * (J * D * J) := by
    calc
      J * Δ * J = J * (D * D) * J := by rw [hΔ]
      _ = J * D * (J * J) * D * J := by
        rw [opJ_mul_opJ_eq_one K L hKL]
        noncomm_ring
      _ = (J * D * J) * (J * D * J) := by noncomm_ring
  have hright : Δ * (J * Δ * J) = 1 := by
    calc
      Δ * (J * Δ * J) = (D * D) * ((J * D * J) * (J * D * J)) := by rw [hJΔJ, hΔ]
      _ = D * (D * (J * D * J)) * (J * D * J) := by noncomm_ring
      _ = D * 1 * (J * D * J) := by rw [sqrt_modularDelta_mul_conj_opJ_sqrt K L hKL]
      _ = D * (J * D * J) := by rw [mul_one]
      _ = 1 := sqrt_modularDelta_mul_conj_opJ_sqrt K L hKL
  have hleft : (J * Δ * J) * Δ = 1 := by
    calc
      (J * Δ * J) * Δ = ((J * D * J) * (J * D * J)) * (D * D) := by rw [hJΔJ, hΔ]
      _ = (J * D * J) * ((J * D * J) * D) * D := by noncomm_ring
      _ = (J * D * J) * 1 * D := by rw [conj_opJ_sqrt_modularDelta_mul_sqrt K L hKL]
      _ = (J * D * J) * D := by rw [mul_one]
      _ = 1 := conj_opJ_sqrt_modularDelta_mul_sqrt K L hKL
  let u : (V →L[ℝ] V)ˣ := ⟨Δ, J * Δ * J, hright, hleft⟩
  exact (Ring.inverse_unit u).symm

/-- Co-Gram identity $S S^\dagger = \Delta^{-1}$. -/
theorem tomitaS_mul_adjoint_tomitaS (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    tomitaS K L hKL * (tomitaS K L hKL)† = Ring.inverse (modularDelta K L hKL) := by
  calc
    tomitaS K L hKL * (tomitaS K L hKL)†
      = (opJ K.starProjection L.starProjection * CFC.sqrt (modularDelta K L hKL)) *
          (CFC.sqrt (modularDelta K L hKL) * opJ K.starProjection L.starProjection) := by
        rw [adjoint_tomitaS_eq_sqrt_mul_opJ K L hKL,
          tomitaS_eq_opJ_mul_sqrt_modularDelta K L hKL]
    _ = opJ K.starProjection L.starProjection *
          (CFC.sqrt (modularDelta K L hKL) * CFC.sqrt (modularDelta K L hKL)) *
          opJ K.starProjection L.starProjection := by noncomm_ring
    _ = opJ K.starProjection L.starProjection * modularDelta K L hKL *
          opJ K.starProjection L.starProjection := by
        rw [CFC.sqrt_mul_sqrt_self _ (modularDelta_nonneg K L hKL)]
    _ = Ring.inverse (modularDelta K L hKL) := opJ_mul_modularDelta_mul_opJ K L hKL

/-- On $L^\perp$, the adjoint $S^\dagger$ acts as the identity: $S^\dagger w = w$ for
$w \in L^\perp$. -/
theorem adjoint_tomitaS_apply_of_mem_orthogonal_right (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L)
    {w : V} (hw : w ∈ Lᗮ) :
    ((tomitaS K L hKL)†) w = w := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rcases exists_add_mem K L hKL x with ⟨y, hy, z, hz, rfl⟩
  have hwz : ⟪w, z⟫_ℝ = 0 := (L.mem_orthogonal' w).1 hw z hz
  rw [adjoint_inner_left, tomitaS_apply_add_of_mem K L hKL hy hz,
    inner_sub_right, inner_add_right, hwz, sub_zero, add_zero]

/-- On $K^\perp$, the adjoint $S^\dagger$ acts as negation: $S^\dagger w = -w$ for
$w \in K^\perp$. -/
theorem adjoint_tomitaS_apply_of_mem_orthogonal_left (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L)
    {w : V} (hw : w ∈ Kᗮ) :
    ((tomitaS K L hKL)†) w = -w := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rcases exists_add_mem K L hKL x with ⟨y, hy, z, hz, rfl⟩
  have hwy : ⟪w, y⟫_ℝ = 0 := (K.mem_orthogonal' w).1 hw y hy
  rw [adjoint_inner_left, tomitaS_apply_add_of_mem K L hKL hy hz,
    inner_sub_right, inner_neg_left, inner_add_right, hwy, zero_sub, zero_add]

end ModularOperator

end Papers.arxiv_2501_04010
