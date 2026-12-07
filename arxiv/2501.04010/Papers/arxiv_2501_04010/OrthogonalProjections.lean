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

public import TauCeti.Analysis.InnerProductSpace.PartialIsometry
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Pairs of Orthogonal Projections and Anti-Commuting Partial Isometries

Formalization of Sections 2.1, 2.2, and 2.3 of Jan Naudts and Jun Zhang,
*Pairs of Subspaces, Split Quaternions and the Modular Operator* (`arXiv:2501.04010v2`),
under standard Lean axioms.

Given any pair of orthogonal projections $P, Q$ on a real Hilbert space $V$, this module defines
the moduli $T = |P - Q|$ and $C = |P + Q - 1|$ together with their canonical polar partial
isometries $J$ and $K$ satisfying $P - Q = J T$ and $P + Q - 1 = K C$, establishes the algebraic
and spectral identities among $P, Q, T, C, J, K$, proves that $P Q - Q P$ commutes with $C$ and
$T$ and anti-commutes with $J$ and $K$, proves that $|P Q - Q P|$ commutes with $C, T, P - Q,$
and $P + Q - 1$, and proves the anti-commutation relation $K J + J K = 0$.

## Main declarations

* `Papers.arxiv_2501_04010.opT`, `Papers.arxiv_2501_04010.opC`: the positive operators
  $T = \sqrt{(P - Q)^2}$ and $C = \sqrt{(P + Q - 1)^2}$.
* `Papers.arxiv_2501_04010.opJ`, `Papers.arxiv_2501_04010.opK`: the self-adjoint partial
  isometries $J$ and $K$ from the polar decompositions $P - Q = J T$ and $P + Q - 1 = K C$.
* `Papers.arxiv_2501_04010.opT_sq_add_opC_sq`: the Pythagorean identity $T^2 + C^2 = 1$.
* `Papers.arxiv_2501_04010.opJ_sq_eq_range_starProjection`,
  `Papers.arxiv_2501_04010.opK_sq_eq_range_starProjection`: finite-dimensional exact-range
  identities $J^2 = P_{\mathrm{ran}(T)}$ and $K^2 = P_{\mathrm{ran}(C)}$.
* `Papers.arxiv_2501_04010.opT_sq_eq_sandwich`, `Papers.arxiv_2501_04010.opC_sq_eq_sandwich`:
  sandwich decompositions of $T^2$ and $C^2$.
* `Papers.arxiv_2501_04010.commute_commutator_opC`,
  `Papers.arxiv_2501_04010.commute_commutator_opT`,
  `Papers.arxiv_2501_04010.commutator_mul_opJ`,
  `Papers.arxiv_2501_04010.commutator_mul_opK`,
  `Papers.arxiv_2501_04010.commute_modulus_commutator`: commutation of $P Q - Q P$ with $C, T$,
  anti-commutation with $J, K$, and commutation of $|P Q - Q P|$ with $C, T, P - Q, P + Q - 1$.
* `Papers.arxiv_2501_04010.opK_opJ_add_opJ_opK_eq_zero_of_mem_ker`: vanishing of
  $(K J + J K) x$ on $\ker T \cup \ker C$.
* `Papers.arxiv_2501_04010.opK_mul_opJ_add_opJ_mul_opK`: the anti-commutation identity
  $K J + J K = 0$.

## Source correspondence

* Section 2.1 (`kms24v5.tex`, lines 210--256, `\label{polar1}`--`\label{polar2}`):
  `opT`, `opC`, `opJ`, `opK`, `opJ_mul_opT`, `opK_mul_opC`, `isPartialIsometry_opJ`,
  `isPartialIsometry_opK`, `isSelfAdjoint_opJ`, `isSelfAdjoint_opK`, `commute_opJ_opT`,
  `commute_opK_opC`, `opT_sq`, `opC_sq`, `opT_sq_add_opC_sq`, `opJ_sq_eq_starProjection`,
  `opK_sq_eq_starProjection`, `opJ_sq_eq_range_starProjection`,
  `opK_sq_eq_range_starProjection`.
* Section 2.2 (`kms24v5.tex`, lines 257--308):
  `opT_sq_eq_sandwich`, `opC_sq_eq_sandwich`, `sub_mul_add_sub_one`,
  `add_sub_one_mul_sub`, `sub_anticomm_add_sub_one`, `commute_commutator_opC`,
  `commute_commutator_opT`, `commutator_mul_opJ`, `commutator_mul_opK`,
  `commutator_comm_and_anticomm`, `commute_modulus_commutator`.
* Section 2.3 (`kms24v5.tex`, lines 314--393):
  `opK_opJ_add_opJ_opK_eq_zero_of_mem_ker`, `opK_mul_opJ_add_opJ_mul_opK`.

## Formalization Notes

In `kms24v5.tex` line 262 (Equation (4) in Section 2.2), $C^2$ is printed as
$P Q P + (1 - Q)(1 - P)(1 - Q)$, which equals $C^2 + P Q P - Q P Q$; the symmetric identities
$C^2 = Q P Q + (1 - Q)(1 - P)(1 - Q) = P Q P + (1 - P)(1 - Q)(1 - P)$ are proved here as
`opC_sq_eq_sandwich` and `opC_sq_eq_sandwich'`, and a concrete counterexample to the asymmetric
expression on $\mathbb{R}^3$ is recorded in `EuclideanExample.lean` and
`Papers/arxiv_2501_04010/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04010

open ContinuousLinearMap
open scoped InnerProduct

section IdempotentIdentities

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For idempotent operators $P$ and $Q$, $(P - Q)(P + Q - 1) = P Q - Q P$. -/
theorem sub_mul_add_sub_one {P Q : V →L[ℝ] V} (hP : IsIdempotentElem P)
    (hQ : IsIdempotentElem Q) : (P - Q) * (P + Q - 1) = P * Q - Q * P := by
  calc
    (P - Q) * (P + Q - 1) = P * P + P * Q - P - Q * P - Q * Q + Q := by noncomm_ring
    _ = P * Q - Q * P := by
      rw [hP.eq, hQ.eq]
      noncomm_ring

/-- For idempotent operators $P$ and $Q$, $(P + Q - 1)(P - Q) = -(P Q - Q P)$, so $P - Q$ and
$P + Q - 1$ anti-commute. -/
theorem add_sub_one_mul_sub {P Q : V →L[ℝ] V} (hP : IsIdempotentElem P)
    (hQ : IsIdempotentElem Q) : (P + Q - 1) * (P - Q) = -(P * Q - Q * P) := by
  calc
    (P + Q - 1) * (P - Q) = P * P - P * Q + Q * P - Q * Q - P + Q := by noncomm_ring
    _ = -(P * Q - Q * P) := by
      rw [hP.eq, hQ.eq]
      noncomm_ring

/-- The operators $P - Q$ and $P + Q - 1$ anti-commute whenever $P$ and $Q$ are idempotent
(`kms24v5.tex`, Section 2.2, line 264). -/
theorem sub_anticomm_add_sub_one {P Q : V →L[ℝ] V} (hP : IsIdempotentElem P)
    (hQ : IsIdempotentElem Q) :
    (P - Q) * (P + Q - 1) + (P + Q - 1) * (P - Q) = 0 := by
  rw [sub_mul_add_sub_one hP hQ, add_sub_one_mul_sub hP hQ, add_neg_cancel]

/-- The commutator $P Q - Q P$ anti-commutes with $P - Q$ whenever $P$ and $Q$ are idempotent. -/
theorem commutator_mul_sub {P Q : V →L[ℝ] V} (hP : IsIdempotentElem P)
    (hQ : IsIdempotentElem Q) : (P * Q - Q * P) * (P - Q) = -(P - Q) * (P * Q - Q * P) := by
  calc
    (P * Q - Q * P) * (P - Q)
      = P * Q * P - P * (Q * Q) - Q * (P * P) + Q * P * Q := by noncomm_ring
    _ = P * Q * P - P * Q - Q * P + Q * P * Q := by rw [hP.eq, hQ.eq]
    _ = -(P * P) * Q + P * Q * P + Q * P * Q - (Q * Q) * P := by
      rw [hP.eq, hQ.eq]
      noncomm_ring
    _ = -(P - Q) * (P * Q - Q * P) := by noncomm_ring

/-- The commutator $P Q - Q P$ anti-commutes with $P + Q - 1$ whenever $P$ and $Q$ are
idempotent. -/
theorem commutator_mul_add_sub_one {P Q : V →L[ℝ] V} (hP : IsIdempotentElem P)
    (hQ : IsIdempotentElem Q) :
    (P * Q - Q * P) * (P + Q - 1) = -(P + Q - 1) * (P * Q - Q * P) := by
  calc
    (P * Q - Q * P) * (P + Q - 1)
      = P * Q * P + P * (Q * Q) - P * Q - Q * (P * P) - Q * P * Q + Q * P := by noncomm_ring
    _ = P * Q * P - Q * P * Q := by
      rw [hP.eq, hQ.eq]
      noncomm_ring
    _ = -(P * P) * Q + P * Q * P - Q * P * Q + (Q * Q) * P + P * Q - Q * P := by
      rw [hP.eq, hQ.eq]
      noncomm_ring
    _ = -(P + Q - 1) * (P * Q - Q * P) := by noncomm_ring

private lemma starProjection_congr {U W : Submodule ℝ V} [U.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (h : U = W) : U.starProjection = W.starProjection := by
  subst h
  rfl

end IdempotentIdentities

section GeneralProjections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ### Section 2.1: Moduli and Polar Factors of $P - Q$ and $P + Q - 1$ -/

/-- The positive operator $T = |P - Q| = \sqrt{(P - Q)^2}$ associated with two bounded operators
$P$ and $Q$ on a real Hilbert space $V$. -/
def opT (P Q : V →L[ℝ] V) : V →L[ℝ] V :=
  (P - Q).modulus

theorem opT_def (P Q : V →L[ℝ] V) : opT P Q = (P - Q).modulus := by rfl

/-- The positive operator $C = |P + Q - 1| = \sqrt{(P + Q - 1)^2}$ associated with two bounded
operators $P$ and $Q$ on a real Hilbert space $V$. -/
def opC (P Q : V →L[ℝ] V) : V →L[ℝ] V :=
  (P + Q - 1).modulus

theorem opC_def (P Q : V →L[ℝ] V) : opC P Q = (P + Q - 1).modulus := by rfl

/-- The canonical polar partial isometry $J$ in the polar decomposition $P - Q = J T$. -/
def opJ (P Q : V →L[ℝ] V) : V →L[ℝ] V :=
  (P - Q).polarFactor

theorem opJ_def (P Q : V →L[ℝ] V) : opJ P Q = (P - Q).polarFactor := by rfl

/-- The canonical polar partial isometry $K$ in the polar decomposition $P + Q - 1 = K C$. -/
def opK (P Q : V →L[ℝ] V) : V →L[ℝ] V :=
  (P + Q - 1).polarFactor

theorem opK_def (P Q : V →L[ℝ] V) : opK P Q = (P + Q - 1).polarFactor := by rfl

/-- Polar decomposition $J T = P - Q$ of $P - Q$. -/
@[simp]
theorem opJ_mul_opT (P Q : V →L[ℝ] V) : opJ P Q * opT P Q = P - Q :=
  (P - Q).polarFactor_comp_modulus

@[simp]
theorem opJ_comp_opT (P Q : V →L[ℝ] V) : opJ P Q ∘L opT P Q = P - Q :=
  (P - Q).polarFactor_comp_modulus

@[simp]
theorem opJ_opT_apply (P Q : V →L[ℝ] V) (x : V) : opJ P Q (opT P Q x) = (P - Q) x :=
  (P - Q).polarFactor_modulus_apply x

/-- Polar decomposition $K C = P + Q - 1$ of $P + Q - 1$. -/
@[simp]
theorem opK_mul_opC (P Q : V →L[ℝ] V) : opK P Q * opC P Q = P + Q - 1 :=
  (P + Q - 1).polarFactor_comp_modulus

@[simp]
theorem opK_comp_opC (P Q : V →L[ℝ] V) : opK P Q ∘L opC P Q = P + Q - 1 :=
  (P + Q - 1).polarFactor_comp_modulus

@[simp]
theorem opK_opC_apply (P Q : V →L[ℝ] V) (x : V) : opK P Q (opC P Q x) = (P + Q - 1) x :=
  (P + Q - 1).polarFactor_modulus_apply x

/-- The operator $J$ is a partial isometry on $V$. -/
@[simp]
theorem isPartialIsometry_opJ (P Q : V →L[ℝ] V) : (opJ P Q).IsPartialIsometry :=
  (P - Q).isPartialIsometry_polarFactor

/-- The operator $K$ is a partial isometry on $V$. -/
@[simp]
theorem isPartialIsometry_opK (P Q : V →L[ℝ] V) : (opK P Q).IsPartialIsometry :=
  (P + Q - 1).isPartialIsometry_polarFactor

/-- The operator $T$ is nonnegative in the Loewner order. -/
theorem opT_nonneg (P Q : V →L[ℝ] V) : 0 ≤ opT P Q :=
  (P - Q).modulus_nonneg

/-- The operator $C$ is nonnegative in the Loewner order. -/
theorem opC_nonneg (P Q : V →L[ℝ] V) : 0 ≤ opC P Q :=
  (P + Q - 1).modulus_nonneg

/-- The operator $T$ is positive. -/
theorem isPositive_opT (P Q : V →L[ℝ] V) : (opT P Q).IsPositive :=
  (P - Q).isPositive_modulus

/-- The operator $C$ is positive. -/
theorem isPositive_opC (P Q : V →L[ℝ] V) : (opC P Q).IsPositive :=
  (P + Q - 1).isPositive_modulus

/-- The operator $T$ is self-adjoint. -/
@[simp]
theorem isSelfAdjoint_opT (P Q : V →L[ℝ] V) : _root_.IsSelfAdjoint (opT P Q) :=
  (P - Q).isSelfAdjoint_modulus

/-- The operator $C$ is self-adjoint. -/
@[simp]
theorem isSelfAdjoint_opC (P Q : V →L[ℝ] V) : _root_.IsSelfAdjoint (opC P Q) :=
  (P + Q - 1).isSelfAdjoint_modulus

@[simp]
theorem adjoint_opT (P Q : V →L[ℝ] V) : (opT P Q)† = opT P Q :=
  (P - Q).adjoint_modulus

@[simp]
theorem adjoint_opC (P Q : V →L[ℝ] V) : (opC P Q)† = opC P Q :=
  (P + Q - 1).adjoint_modulus

@[simp]
theorem ker_opT (P Q : V →L[ℝ] V) : (opT P Q).ker = (P - Q).ker :=
  (P - Q).ker_modulus

@[simp]
theorem ker_opC (P Q : V →L[ℝ] V) : (opC P Q).ker = (P + Q - 1).ker :=
  (P + Q - 1).ker_modulus

@[simp]
theorem ker_opJ (P Q : V →L[ℝ] V) : (opJ P Q).ker = (P - Q).ker :=
  (P - Q).ker_polarFactor

@[simp]
theorem ker_opK (P Q : V →L[ℝ] V) : (opK P Q).ker = (P + Q - 1).ker :=
  (P + Q - 1).ker_polarFactor

/-- Expressing $T$ as `CFC.sqrt ((P - Q)^2)` when $P$ and $Q$ are self-adjoint. -/
theorem opT_eq_sqrt {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) : opT P Q = CFC.sqrt ((P - Q) ^ 2) := by
  have hsub : (P - Q)† = P - Q := by
    change star (P - Q) = P - Q
    exact hP.sub hQ
  rw [opT_def, modulus_eq_sqrt, hsub, sq]
  rfl

/-- Expressing $C$ as `CFC.sqrt ((P + Q - 1)^2)` when $P$ and $Q$ are self-adjoint. -/
theorem opC_eq_sqrt {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) : opC P Q = CFC.sqrt ((P + Q - 1) ^ 2) := by
  have hcomb : (P + Q - 1)† = P + Q - 1 := by
    change star (P + Q - 1) = P + Q - 1
    exact (hP.add hQ).sub (IsSelfAdjoint.one _)
  rw [opC_def, modulus_eq_sqrt, hcomb, sq]
  rfl

private lemma isSelfAdjoint_polarFactor_of_isSelfAdjoint {A : V →L[ℝ] V}
    (hA : _root_.IsSelfAdjoint A) : _root_.IsSelfAdjoint A.polarFactor := by
  change A.polarFactor† = A.polarFactor
  rw [← A.polarFactor_adjoint]
  have hA' : A† = A := hA
  rw [hA']

private lemma commute_polarFactor_modulus_of_isSelfAdjoint {A : V →L[ℝ] V}
    (hA : _root_.IsSelfAdjoint A) : Commute A.polarFactor A.modulus := by
  have hU : A.polarFactor† = A.polarFactor := isSelfAdjoint_polarFactor_of_isSelfAdjoint hA
  change A.polarFactor ∘L A.modulus = A.modulus ∘L A.polarFactor
  rw [A.polarFactor_comp_modulus, ← hU, A.modulus_comp_adjoint_polarFactor]
  exact (show A† = A from hA).symm

/-- When $P$ and $Q$ are self-adjoint, $J$ is self-adjoint. -/
theorem isSelfAdjoint_opJ {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) : _root_.IsSelfAdjoint (opJ P Q) :=
  isSelfAdjoint_polarFactor_of_isSelfAdjoint (hP.sub hQ)

/-- When $P$ and $Q$ are self-adjoint, $K$ is self-adjoint. -/
theorem isSelfAdjoint_opK {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) : _root_.IsSelfAdjoint (opK P Q) :=
  isSelfAdjoint_polarFactor_of_isSelfAdjoint ((hP.add hQ).sub (IsSelfAdjoint.one _))

/-- Adjoint identity $J^\dagger = J$ when $P$ and $Q$ are self-adjoint. -/
theorem adjoint_opJ {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) : (opJ P Q)† = opJ P Q :=
  isSelfAdjoint_opJ hP hQ

/-- Adjoint identity $K^\dagger = K$ when $P$ and $Q$ are self-adjoint. -/
theorem adjoint_opK {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) : (opK P Q)† = opK P Q :=
  isSelfAdjoint_opK hP hQ

/-- When $P$ and $Q$ are self-adjoint, $J$ and $T$ commute ($J T = T J = P - Q$). -/
theorem commute_opJ_opT {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) : Commute (opJ P Q) (opT P Q) :=
  commute_polarFactor_modulus_of_isSelfAdjoint (hP.sub hQ)

/-- Right polar identity $T J = P - Q$ when $P$ and $Q$ are self-adjoint. -/
theorem opT_mul_opJ {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) : opT P Q * opJ P Q = P - Q := by
  rw [← (commute_opJ_opT hP hQ).eq, opJ_mul_opT]

/-- When $P$ and $Q$ are self-adjoint, $K$ and $C$ commute ($K C = C K = P + Q - 1$). -/
theorem commute_opK_opC {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) : Commute (opK P Q) (opC P Q) :=
  commute_polarFactor_modulus_of_isSelfAdjoint ((hP.add hQ).sub (IsSelfAdjoint.one _))

/-- Right polar identity $C K = P + Q - 1$ when $P$ and $Q$ are self-adjoint. -/
theorem opC_mul_opK {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) : opC P Q * opK P Q = P + Q - 1 := by
  rw [← (commute_opK_opC hP hQ).eq, opK_mul_opC]

/-- For self-adjoint $P, Q$, $T^2 = (P - Q)^2$. -/
theorem opT_sq_eq_sub_sq {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) : opT P Q ^ 2 = (P - Q) ^ 2 := by
  have hsub : (P - Q)† = P - Q := hP.sub hQ
  calc
    opT P Q ^ 2 = (P - Q).modulus ∘L (P - Q).modulus := by rw [opT_def, sq]; rfl
    _ = (P - Q)† ∘L (P - Q) := (P - Q).modulus_comp_modulus
    _ = (P - Q) ^ 2 := by rw [hsub, sq]; rfl

/-- For orthogonal projections $P, Q$, $T^2 = P + Q - P Q - Q P$. -/
theorem opT_sq {P Q : V →L[ℝ] V} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    opT P Q ^ 2 = P + Q - P * Q - Q * P := by
  rw [opT_sq_eq_sub_sq hP.isSelfAdjoint hQ.isSelfAdjoint, sq]
  calc
    (P - Q) * (P - Q) = P * P - P * Q - Q * P + Q * Q := by noncomm_ring
    _ = P + Q - P * Q - Q * P := by
      rw [hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]
      noncomm_ring

/-- For self-adjoint $P, Q$, $C^2 = (P + Q - 1)^2$. -/
theorem opC_sq_eq_add_sub_one_sq {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) : opC P Q ^ 2 = (P + Q - 1) ^ 2 := by
  have hcomb : (P + Q - 1)† = P + Q - 1 := (hP.add hQ).sub (IsSelfAdjoint.one _)
  calc
    opC P Q ^ 2 = (P + Q - 1).modulus ∘L (P + Q - 1).modulus := by rw [opC_def, sq]; rfl
    _ = (P + Q - 1)† ∘L (P + Q - 1) := (P + Q - 1).modulus_comp_modulus
    _ = (P + Q - 1) ^ 2 := by rw [hcomb, sq]; rfl

/-- For orthogonal projections $P, Q$, $C^2 = 1 + P Q + Q P - (P + Q)$. -/
theorem opC_sq {P Q : V →L[ℝ] V} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    opC P Q ^ 2 = 1 + P * Q + Q * P - (P + Q) := by
  rw [opC_sq_eq_add_sub_one_sq hP.isSelfAdjoint hQ.isSelfAdjoint, sq]
  calc
    (P + Q - 1) * (P + Q - 1) = P * P + P * Q + Q * P + Q * Q - 2 • P - 2 • Q + 1 := by
      noncomm_ring
    _ = 1 + P * Q + Q * P - (P + Q) := by
      rw [hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]
      noncomm_ring

/-- Pythagorean identity $T^2 + C^2 = 1$ for any pair of orthogonal projections $P, Q$. -/
theorem opT_sq_add_opC_sq {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : opT P Q ^ 2 + opC P Q ^ 2 = 1 := by
  rw [opT_sq hP hQ, opC_sq hP hQ]
  noncomm_ring

/-- For self-adjoint $P, Q$, $J^2$ is the orthogonal projection onto the closure of the range of
$T$ (equivalently, onto $(\ker T)^\perp$). -/
theorem opJ_sq_eq_starProjection {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) :
    opJ P Q ^ 2 = (opT P Q).range.topologicalClosure.starProjection := by
  rw [sq, show opJ P Q * opJ P Q = (opJ P Q)† ∘L opJ P Q by rw [adjoint_opJ hP hQ]; rfl,
    opJ_def, adjoint_polarFactor_comp_polarFactor]
  exact starProjection_congr (by rw [opT_def, topologicalClosure_range_modulus])

/-- For self-adjoint $P, Q$, $K^2$ is the orthogonal projection onto the closure of the range of
$C$ (equivalently, onto $(\ker C)^\perp$). -/
theorem opK_sq_eq_starProjection {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) :
    opK P Q ^ 2 = (opC P Q).range.topologicalClosure.starProjection := by
  rw [sq, show opK P Q * opK P Q = (opK P Q)† ∘L opK P Q by rw [adjoint_opK hP hQ]; rfl,
    opK_def, adjoint_polarFactor_comp_polarFactor]
  exact starProjection_congr (by rw [opC_def, topologicalClosure_range_modulus])

/-! ### Section 2.2: Algebraic Identities and Commutation with $P Q - Q P$ -/

/-- Sandwich decomposition $T^2 = Q (1 - P) Q + (1 - Q) P (1 - Q)$ for orthogonal projections
$P$ and $Q$. -/
theorem opT_sq_eq_sandwich {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    opT P Q ^ 2 = Q * (1 - P) * Q + (1 - Q) * P * (1 - Q) := by
  rw [opT_sq hP hQ]
  calc
    P + Q - P * Q - Q * P
      = (Q * Q - Q * P * Q) + (P - Q * P - P * Q + Q * P * Q) := by
        rw [hQ.isIdempotentElem.eq]
        noncomm_ring
    _ = Q * (1 - P) * Q + (1 - Q) * P * (1 - Q) := by noncomm_ring

/-- Symmetric sandwich decomposition $C^2 = Q P Q + (1 - Q)(1 - P)(1 - Q)$ for orthogonal
projections $P$ and $Q$. -/
theorem opC_sq_eq_sandwich {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    opC P Q ^ 2 = Q * P * Q + (1 - Q) * (1 - P) * (1 - Q) := by
  rw [opC_sq hP hQ]
  calc
    1 + P * Q + Q * P - (P + Q)
      = Q * P * Q + (1 - 2 • Q + Q * Q - P + P * Q + Q * P - Q * P * Q) := by
        rw [hQ.isIdempotentElem.eq]
        noncomm_ring
    _ = Q * P * Q + (1 - Q) * (1 - P) * (1 - Q) := by noncomm_ring

/-- Dual symmetric sandwich decomposition $C^2 = P Q P + (1 - P)(1 - Q)(1 - P)$ for orthogonal
projections $P$ and $Q$. -/
theorem opC_sq_eq_sandwich' {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    opC P Q ^ 2 = P * Q * P + (1 - P) * (1 - Q) * (1 - P) := by
  rw [opC_sq hP hQ]
  calc
    1 + P * Q + Q * P - (P + Q)
      = P * Q * P + (1 - 2 • P + P * P - Q + P * Q + Q * P - P * Q * P) := by
        rw [hP.isIdempotentElem.eq]
        noncomm_ring
    _ = P * Q * P + (1 - P) * (1 - Q) * (1 - P) := by noncomm_ring

private lemma commute_modulus_and_anticommute_polarFactor {A M : V →L[ℝ] V}
    (hA : _root_.IsSelfAdjoint A) (hanti : M * A = -A * M) :
    Commute M A.modulus ∧ M * A.polarFactor = -A.polarFactor * M := by
  have hAsa : A† = A := hA
  have hcomm_sq : Commute M (A† ∘L A) := by
    change M * (A† * A) = (A† * A) * M
    rw [hAsa]
    calc
      M * (A * A) = (M * A) * A := (mul_assoc M A A).symm
      _ = (-A * M) * A := by rw [hanti]
      _ = -A * (M * A) := mul_assoc (-A) M A
      _ = -A * (-A * M) := by rw [hanti]
      _ = (A * A) * M := by noncomm_ring
  have hcomm : Commute M A.modulus := commute_modulus_of_commute hcomm_sq
  refine ⟨hcomm, ?_⟩
  suffices hsum : M ∘L A.polarFactor + A.polarFactor ∘L M = 0 by
    have h1 : M * A.polarFactor + A.polarFactor * M = 0 := hsum
    exact eq_neg_of_add_eq_zero_left (by simpa [neg_mul] using h1)
  have hker : ∀ x ∈ A.ker, (M ∘L A.polarFactor + A.polarFactor ∘L M) x = 0 := by
    intro x hx
    have hJx : A.polarFactor x = 0 := A.polarFactor_apply_of_mem_ker hx
    have hMx : M x ∈ A.ker := by
      rw [← A.ker_modulus] at hx ⊢
      simp only [LinearMap.mem_ker, coe_coe] at hx ⊢
      have hMT : A.modulus (M x) = M (A.modulus x) := congr($(hcomm.symm.eq) x)
      rw [hMT, hx, map_zero]
    have hJMx : A.polarFactor (M x) = 0 := A.polarFactor_apply_of_mem_ker hMx
    simp [hJx, hJMx]
  have hran : ∀ u : V, (M ∘L A.polarFactor + A.polarFactor ∘L M) (A.modulus u) = 0 := by
    intro u
    have hMT : A.modulus (M u) = M (A.modulus u) := congr($(hcomm.symm.eq) u)
    have hMA : M (A u) = -(A (M u)) := by
      have h := congr($(hanti) u)
      simpa [mul_apply, neg_apply] using h
    calc
      (M ∘L A.polarFactor + A.polarFactor ∘L M) (A.modulus u)
        = M (A.polarFactor (A.modulus u)) + A.polarFactor (M (A.modulus u)) := rfl
      _ = M (A u) + A.polarFactor (A.modulus (M u)) := by
        rw [A.polarFactor_modulus_apply, ← hMT]
      _ = -(A (M u)) + A (M u) := by rw [hMA, A.polarFactor_modulus_apply]
      _ = 0 := neg_add_cancel _
  have horth : ∀ x ∈ A.kerᗮ, (M ∘L A.polarFactor + A.polarFactor ∘L M) x = 0 := by
    rw [← A.topologicalClosure_range_modulus]
    intro x hx
    refine Submodule.topologicalClosure_minimal (s := A.modulus.range)
      (t := (M ∘L A.polarFactor + A.polarFactor ∘L M).ker) ?_
      (isClosed_ker _) hx
    rintro _ ⟨u, rfl⟩
    exact LinearMap.mem_ker.2 (hran u)
  ext x
  have hdecomp : x = A.ker.starProjection x + A.kerᗮ.starProjection x := by
    rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
  rw [zero_apply, hdecomp, map_add,
    hker _ (Submodule.starProjection_apply_mem _ _),
    horth _ (Submodule.starProjection_apply_mem _ _), add_zero]

/-- The commutator $P Q - Q P$ commutes with the positive operator $T$. -/
theorem commute_commutator_opT {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : Commute (P * Q - Q * P) (opT P Q) :=
  (commute_modulus_and_anticommute_polarFactor (hP.isSelfAdjoint.sub hQ.isSelfAdjoint)
    (commutator_mul_sub hP.isIdempotentElem hQ.isIdempotentElem)).1

/-- The commutator $P Q - Q P$ commutes with the positive operator $C$. -/
theorem commute_commutator_opC {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : Commute (P * Q - Q * P) (opC P Q) :=
  (commute_modulus_and_anticommute_polarFactor
    ((hP.isSelfAdjoint.add hQ.isSelfAdjoint).sub (IsSelfAdjoint.one _))
    (commutator_mul_add_sub_one hP.isIdempotentElem hQ.isIdempotentElem)).1

/-- The commutator $P Q - Q P$ anti-commutes with the partial isometry $J$. -/
theorem commutator_mul_opJ {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : (P * Q - Q * P) * opJ P Q = -opJ P Q * (P * Q - Q * P) :=
  (commute_modulus_and_anticommute_polarFactor (hP.isSelfAdjoint.sub hQ.isSelfAdjoint)
    (commutator_mul_sub hP.isIdempotentElem hQ.isIdempotentElem)).2

/-- The commutator $P Q - Q P$ anti-commutes with the partial isometry $K$. -/
theorem commutator_mul_opK {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : (P * Q - Q * P) * opK P Q = -opK P Q * (P * Q - Q * P) :=
  (commute_modulus_and_anticommute_polarFactor
    ((hP.isSelfAdjoint.add hQ.isSelfAdjoint).sub (IsSelfAdjoint.one _))
    (commutator_mul_add_sub_one hP.isIdempotentElem hQ.isIdempotentElem)).2

/-- The commutator $P Q - Q P$ commutes with both positive operators $C$ and $T$ and anti-commutes
with both partial isometries $J$ and $K$. -/
theorem commutator_comm_and_anticomm {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    Commute (P * Q - Q * P) (opC P Q) ∧
      Commute (P * Q - Q * P) (opT P Q) ∧
      (P * Q - Q * P) * opJ P Q = -opJ P Q * (P * Q - Q * P) ∧
      (P * Q - Q * P) * opK P Q = -opK P Q * (P * Q - Q * P) :=
  ⟨commute_commutator_opC hP hQ, commute_commutator_opT hP hQ,
    commutator_mul_opJ hP hQ, commutator_mul_opK hP hQ⟩

private lemma commute_modulus_of_skew_anticommute {A B : V →L[ℝ] V}
    (hA : A† = -A) (hanti : A * B = -B * A) : Commute A.modulus B := by
  have hBA : B * A = -A * B := by
    calc
      B * A = -(-B * A) := by noncomm_ring
      _ = -(A * B) := by rw [← hanti]
      _ = -A * B := by noncomm_ring
  have hcomm_sq : Commute B (A† ∘L A) := by
    change B * (A† * A) = (A† * A) * B
    rw [hA]
    calc
      B * (-A * A) = -((B * A) * A) := by noncomm_ring
      _ = -((-A * B) * A) := by rw [hBA]
      _ = A * (B * A) := by noncomm_ring
      _ = A * (-A * B) := by rw [hBA]
      _ = (-A * A) * B := by noncomm_ring
  exact (commute_modulus_of_commute hcomm_sq).symm

/-- The modulus $|P Q - Q P|$ commutes with $C$, $T$, $P - Q$, and $P + Q - 1$. -/
theorem commute_modulus_commutator {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    Commute (P * Q - Q * P).modulus (opC P Q) ∧
      Commute (P * Q - Q * P).modulus (opT P Q) ∧
      Commute (P * Q - Q * P).modulus (P - Q) ∧
      Commute (P * Q - Q * P).modulus (P + Q - 1) := by
  have hadj : (P * Q - Q * P)† = -(P * Q - Q * P) := by
    change star (P * Q - Q * P) = -(P * Q - Q * P)
    rw [star_sub, star_mul, star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
    noncomm_ring
  have hsub : Commute (P * Q - Q * P).modulus (P - Q) :=
    commute_modulus_of_skew_anticommute hadj
      (commutator_mul_sub hP.isIdempotentElem hQ.isIdempotentElem)
  have hadd : Commute (P * Q - Q * P).modulus (P + Q - 1) :=
    commute_modulus_of_skew_anticommute hadj
      (commutator_mul_add_sub_one hP.isIdempotentElem hQ.isIdempotentElem)
  have hT : Commute (P * Q - Q * P).modulus (opT P Q) := by
    have hsq : (P - Q)† ∘L (P - Q) = (P - Q) * (P - Q) := by
      have hsa : (P - Q)† = P - Q := hP.isSelfAdjoint.sub hQ.isSelfAdjoint
      change (P - Q)† * (P - Q) = (P - Q) * (P - Q)
      rw [hsa]
    exact commute_modulus_of_commute (by rw [hsq]; exact hsub.mul_right hsub)
  have hC : Commute (P * Q - Q * P).modulus (opC P Q) := by
    have hsq : (P + Q - 1)† ∘L (P + Q - 1) = (P + Q - 1) * (P + Q - 1) := by
      have hsa : (P + Q - 1)† = P + Q - 1 :=
        (hP.isSelfAdjoint.add hQ.isSelfAdjoint).sub (IsSelfAdjoint.one _)
      change (P + Q - 1)† * (P + Q - 1) = (P + Q - 1) * (P + Q - 1)
      rw [hsa]
    exact commute_modulus_of_commute (by rw [hsq]; exact hadd.mul_right hadd)
  exact ⟨hC, hT, hsub, hadd⟩

/-! ### Section 2.3: Anti-Commuting Partial Isometries $J$ and $K$ -/

/-- The positive operators $T$ and $C$ commute with each other. -/
theorem commute_opT_opC {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : Commute (opT P Q) (opC P Q) := by
  have h1 : opC P Q ^ 2 = 1 - opT P Q ^ 2 :=
    eq_sub_of_add_eq' (opT_sq_add_opC_sq hP hQ)
  have h2 : Commute (opT P Q) ((P + Q - 1)† ∘L (P + Q - 1)) := by
    have hsq : (P + Q - 1)† ∘L (P + Q - 1) = opC P Q ^ 2 := by
      rw [← (P + Q - 1).modulus_comp_modulus, opC_def, sq]
      rfl
    rw [hsq, h1]
    exact (Commute.one_right _).sub_right (Commute.pow_right (Commute.refl _) 2)
  exact commute_modulus_of_commute h2

/-- The partial isometry $J$ commutes with $C$. -/
theorem commute_opJ_opC {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : Commute (opJ P Q) (opC P Q) := by
  have h1 : opC P Q ^ 2 = 1 - opT P Q ^ 2 :=
    eq_sub_of_add_eq' (opT_sq_add_opC_sq hP hQ)
  have h2 : Commute (opJ P Q) ((P + Q - 1)† ∘L (P + Q - 1)) := by
    have hsq : (P + Q - 1)† ∘L (P + Q - 1) = opC P Q ^ 2 := by
      rw [← (P + Q - 1).modulus_comp_modulus, opC_def, sq]
      rfl
    rw [hsq, h1]
    exact (Commute.one_right _).sub_right
      ((commute_opJ_opT hP.isSelfAdjoint hQ.isSelfAdjoint).pow_right 2)
  exact commute_modulus_of_commute h2

/-- The partial isometry $K$ commutes with $T$. -/
theorem commute_opK_opT {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : Commute (opK P Q) (opT P Q) := by
  have h1 : opT P Q ^ 2 = 1 - opC P Q ^ 2 :=
    eq_sub_of_add_eq (opT_sq_add_opC_sq hP hQ)
  have h2 : Commute (opK P Q) ((P - Q)† ∘L (P - Q)) := by
    have hsq : (P - Q)† ∘L (P - Q) = opT P Q ^ 2 := by
      rw [← (P - Q).modulus_comp_modulus, opT_def, sq]
      rfl
    rw [hsq, h1]
    exact (Commute.one_right _).sub_right
      ((commute_opK_opC hP.isSelfAdjoint hQ.isSelfAdjoint).pow_right 2)
  exact commute_modulus_of_commute h2

/-- Any vector $x$ belonging to the null space of $T$ or of $C$ satisfies $(K J + J K) x = 0$. -/
theorem opK_opJ_add_opJ_opK_eq_zero_of_mem_ker {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) {x : V}
    (hx : x ∈ (opT P Q).ker ∨ x ∈ (opC P Q).ker) :
    (opK P Q * opJ P Q + opJ P Q * opK P Q) x = 0 := by
  rcases hx with hxT | hxC
  · have hxP : x ∈ (P - Q).ker := by rwa [ker_opT] at hxT
    have hxJ : opJ P Q x = 0 := (P - Q).polarFactor_apply_of_mem_ker hxP
    have hKx_mem : opK P Q x ∈ (P - Q).ker := by
      rw [← ker_opT]
      simp only [LinearMap.mem_ker, coe_coe] at hxT ⊢
      have hKT : opT P Q (opK P Q x) = opK P Q (opT P Q x) :=
        congr($((commute_opK_opT hP hQ).symm.eq) x)
      rw [hKT, hxT, map_zero]
    have hJKx : opJ P Q (opK P Q x) = 0 := (P - Q).polarFactor_apply_of_mem_ker hKx_mem
    simp [hxJ, hJKx]
  · have hxP : x ∈ (P + Q - 1).ker := by rwa [ker_opC] at hxC
    have hxK : opK P Q x = 0 := (P + Q - 1).polarFactor_apply_of_mem_ker hxP
    have hJx_mem : opJ P Q x ∈ (P + Q - 1).ker := by
      rw [← ker_opC]
      simp only [LinearMap.mem_ker, coe_coe] at hxC ⊢
      have hJC : opC P Q (opJ P Q x) = opJ P Q (opC P Q x) :=
        congr($((commute_opJ_opC hP hQ).symm.eq) x)
      rw [hJC, hxC, map_zero]
    have hKJx : opK P Q (opJ P Q x) = 0 := (P + Q - 1).polarFactor_apply_of_mem_ker hJx_mem
    simp [hxK, hKJx]

/-- The partial isometries $J$ and $K$ satisfy the anti-commutation relation $K J + J K = 0$. -/
theorem opK_mul_opJ_add_opJ_mul_opK {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : opK P Q * opJ P Q + opJ P Q * opK P Q = 0 := by
  let D : V →L[ℝ] V := opK P Q * opJ P Q + opJ P Q * opK P Q
  have hDTC : D * opT P Q * opC P Q = 0 := by
    change (opK P Q * opJ P Q + opJ P Q * opK P Q) * opT P Q * opC P Q = 0
    calc
      (opK P Q * opJ P Q + opJ P Q * opK P Q) * opT P Q * opC P Q
        = opK P Q * (opJ P Q * opT P Q) * opC P Q +
            opJ P Q * (opK P Q * opT P Q) * opC P Q := by noncomm_ring
      _ = opK P Q * (P - Q) * opC P Q +
            opJ P Q * (opT P Q * opK P Q) * opC P Q := by
        rw [opJ_mul_opT, (commute_opK_opT hP hQ).eq]
      _ = opK P Q * opC P Q * (P - Q) +
            (opJ P Q * opT P Q) * (opK P Q * opC P Q) := by
        have hPC : (P - Q) * opC P Q = opC P Q * (P - Q) := by
          calc
            (P - Q) * opC P Q = opJ P Q * opT P Q * opC P Q := by rw [opJ_mul_opT]
            _ = opJ P Q * (opT P Q * opC P Q) := mul_assoc _ _ _
            _ = opJ P Q * (opC P Q * opT P Q) := by rw [(commute_opT_opC hP hQ).eq]
            _ = (opJ P Q * opC P Q) * opT P Q := (mul_assoc _ _ _).symm
            _ = (opC P Q * opJ P Q) * opT P Q := by rw [(commute_opJ_opC hP hQ).eq]
            _ = opC P Q * (opJ P Q * opT P Q) := mul_assoc _ _ _
            _ = opC P Q * (P - Q) := by rw [opJ_mul_opT]
        calc
          opK P Q * (P - Q) * opC P Q + opJ P Q * (opT P Q * opK P Q) * opC P Q
            = opK P Q * ((P - Q) * opC P Q) + (opJ P Q * opT P Q) * (opK P Q * opC P Q) := by
              noncomm_ring
          _ = opK P Q * (opC P Q * (P - Q)) + (opJ P Q * opT P Q) * (opK P Q * opC P Q) := by
              rw [hPC]
          _ = opK P Q * opC P Q * (P - Q) + (opJ P Q * opT P Q) * (opK P Q * opC P Q) := by
              noncomm_ring
      _ = (P + Q - 1) * (P - Q) + (P - Q) * (P + Q - 1) := by
        rw [opK_mul_opC, opJ_mul_opT]
      _ = -(P * Q - Q * P) + (P * Q - Q * P) := by
        rw [add_sub_one_mul_sub hP.isIdempotentElem hQ.isIdempotentElem,
          sub_mul_add_sub_one hP.isIdempotentElem hQ.isIdempotentElem]
      _ = 0 := neg_add_cancel _
  have hDC : D ∘L opC P Q = 0 := by
    have hkerT : ∀ y ∈ (P - Q).ker, (D ∘L opC P Q) y = 0 := by
      intro y hy
      have hyT : opT P Q y = 0 := by
        have hy' : y ∈ (opT P Q).ker := by rwa [ker_opT]
        simpa only [LinearMap.mem_ker, coe_coe] using hy'
      have hCy : opC P Q y ∈ (opT P Q).ker := by
        simp only [LinearMap.mem_ker, coe_coe]
        have hTC : opT P Q (opC P Q y) = opC P Q (opT P Q y) :=
          congr($((commute_opT_opC hP hQ).eq) y)
        rw [hTC, hyT, map_zero]
      exact opK_opJ_add_opJ_opK_eq_zero_of_mem_ker hP hQ (Or.inl hCy)
    have horthT : ∀ y ∈ (P - Q).kerᗮ, (D ∘L opC P Q) y = 0 := by
      rw [← (P - Q).topologicalClosure_range_modulus, ← opT_def]
      intro y hy
      refine Submodule.topologicalClosure_minimal (s := (opT P Q).range)
        (t := (D ∘L opC P Q).ker) ?_ (isClosed_ker _) hy
      rintro _ ⟨z, rfl⟩
      simp only [LinearMap.mem_ker, coe_coe]
      have hCT : opC P Q (opT P Q z) = opT P Q (opC P Q z) :=
        congr($((commute_opT_opC hP hQ).symm.eq) z)
      change D (opC P Q (opT P Q z)) = 0
      rw [hCT]
      exact congr($(hDTC) z)
    ext y
    have hdecomp : y = (P - Q).ker.starProjection y + (P - Q).kerᗮ.starProjection y := by
      rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
    rw [zero_apply, hdecomp, map_add,
      hkerT _ (Submodule.starProjection_apply_mem _ _),
      horthT _ (Submodule.starProjection_apply_mem _ _), add_zero]
  have horthC : ∀ x ∈ (P + Q - 1).kerᗮ, D x = 0 := by
    rw [← (P + Q - 1).topologicalClosure_range_modulus, ← opC_def]
    intro x hx
    refine Submodule.topologicalClosure_minimal (s := (opC P Q).range)
      (t := D.ker) ?_ (isClosed_ker _) hx
    rintro _ ⟨y, rfl⟩
    exact LinearMap.mem_ker.2 congr($(hDC) y)
  ext x
  have hdecomp : x = (P + Q - 1).ker.starProjection x + (P + Q - 1).kerᗮ.starProjection x := by
    rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
  have hkerC : D ((P + Q - 1).ker.starProjection x) = 0 := by
    refine opK_opJ_add_opJ_opK_eq_zero_of_mem_ker hP hQ (Or.inr ?_)
    rw [ker_opC]
    exact Submodule.starProjection_apply_mem _ _
  change D x = 0
  rw [hdecomp, map_add, hkerC, horthC _ (Submodule.starProjection_apply_mem _ _), add_zero]

/-- Equivalent form of the anti-commutation relation: $J K = -K J$. -/
theorem opJ_mul_opK_eq_neg {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : opJ P Q * opK P Q = -(opK P Q * opJ P Q) :=
  eq_neg_of_add_eq_zero_right (opK_mul_opJ_add_opJ_mul_opK hP hQ)

end GeneralProjections

section FiniteDimensionalProjections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- When $V$ is finite-dimensional and $P, Q$ are self-adjoint, $J^2$ is the orthogonal
projection onto $\mathrm{ran}(T)$. -/
theorem opJ_sq_eq_range_starProjection {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) :
    opJ P Q ^ 2 = (opT P Q).range.starProjection := by
  rw [opJ_sq_eq_starProjection hP hQ]
  exact starProjection_congr
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq

/-- When $V$ is finite-dimensional and $P, Q$ are self-adjoint, $K^2$ is the orthogonal
projection onto $\mathrm{ran}(C)$. -/
theorem opK_sq_eq_range_starProjection {P Q : V →L[ℝ] V} (hP : _root_.IsSelfAdjoint P)
    (hQ : _root_.IsSelfAdjoint Q) :
    opK P Q ^ 2 = (opC P Q).range.starProjection := by
  rw [opK_sq_eq_starProjection hP hQ]
  exact starProjection_congr
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq

end FiniteDimensionalProjections

end Papers.arxiv_2501_04010
