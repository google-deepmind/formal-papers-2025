module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schleppy, Emina Soljanin, "Winning
   Rates of $(n,k)$ Quantum Coset Monogamy Games", arXiv:2501.17736 (v2),
   https://arxiv.org/abs/2501.17736v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2501_17736.QuantumDilation
public import Papers.arxiv_2501_17736.OperatorNormSum
public import Papers.arxiv_2501_17736.WinningRateBounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The $(n, k)$ Quantum Coset Monogamy Game: Definition and Pure-State PVM Reduction

This module formalizes Section 3 and the strategy-reduction machinery of Schleppy and Soljanin
(`arXiv:2501.17736v2`, *Winning Rates of $(n,k)$ Quantum Coset Monogamy Games*):

1. **Finite POVM and PVM Families (`FinsetPOVMAndPVM`)**:
   - Defines finset-indexed POVMs (`IsPOVMOn`, `isPOVMOn_def`) and orthogonal projector families
     (`IsPVMOn`, `isPVMOn_def`), proving orthogonality closure under finite sums
     (`isStarProjection_sum_of_pairwise_orthogonal`).
2. **Protocol 1, Expectation Formula, and Purification / Naimark Reduction
   (`GameDefinitionAndReduction`)**:
   - Models $(n, k)$ Coset Monogamy Game strategies (`CosetMonogamyStrategy`) with a CPTP channel
     `Φ` on $n$ qubits and POVM families $B, C$ for Bob and Charlie.
   - Defines the trace-form winning probability `cosetGameWinProb` (Eq. (5)), the uniform-sampling
     game procedure `protocolGameWinProb` (Protocol 1 / `\label{alg:game}`), the Choi–Jamiołkowski
     extended non-local game form `extendedGameWinProb`, and the pure-state PVM form
     `purePVMGameWinProb`.
   - Proves `cosetGameWinProb_eq_protocol_expectation`, `cosetGameWinProb_eq_extendedGameWinProb`,
     and `extendedGameWinProb_eq_purePVMGameWinProb` (purification and Naimark dilation).

## Main declarations

- `Papers.arxiv_2501_17736.CosetMonogamyStrategy`: CPTP channel and POVM strategy bundle.
- `Papers.arxiv_2501_17736.cosetGameWinProb`,
  `Papers.arxiv_2501_17736.protocolGameWinProb`,
  `Papers.arxiv_2501_17736.extendedGameWinProb`,
  `Papers.arxiv_2501_17736.purePVMGameWinProb`: equivalent game winning-probability formulas.
- `Papers.arxiv_2501_17736.cosetGameWinProb_eq_protocol_expectation`: equivalence with Protocol 1.
- `Papers.arxiv_2501_17736.extendedGameWinProb_eq_purePVMGameWinProb`: reduction of arbitrary
  mixed-state POVM strategies to pure unit states and projective measurements.

## Source correspondence

- `Allerton2025.tex`:
  - Section 3 (`\label{sec:def}`, `\label{alg:game}` — Protocol 1) & Eq. (5):
    `CosetMonogamyStrategy`, `cosetGameWinProb`, `protocolGameWinProb`,
    `cosetGameWinProb_eq_protocol_expectation`, `exists_strategy_of_isCosetRepSet`
  - Section 4 & Eq. (6) (`\label{eq:NLG}`, purification & Naimark dilation):
    `extendedGameWinProb`, `cosetGameWinProb_eq_extendedGameWinProb`,
    `purePVMGameWinProb`, `extendedGameWinProb_eq_purePVMGameWinProb`

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace InnerProduct TensorProduct ComplexOrder Papers.arxiv_2501_17736

namespace Papers.arxiv_2501_17736

universe u v

section FinsetPOVMAndPVM

/-- A family of operators $E : \iota \to \mathcal{L}(H)$ is a POVM supported on $s \subseteq \iota$
if each $E_i$ ($i \in s$) is positive semidefinite and $\sum_{i \in s} E_i = \mathrm{Id}_H$. -/
def IsPOVMOn {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (E : ι → (H →L[ℂ] H)) : Prop :=
  (∀ i ∈ s, 0 ≤ E i) ∧ ∑ i ∈ s, E i = ContinuousLinearMap.id ℂ H

theorem isPOVMOn_def {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (E : ι → (H →L[ℂ] H)) :
    IsPOVMOn s E ↔ (∀ i ∈ s, 0 ≤ E i) ∧ ∑ i ∈ s, E i = ContinuousLinearMap.id ℂ H :=
  Iff.rfl

/-- A family of operators $P : \iota \to \mathcal{L}(H)$ is a PVM supported on $s \subseteq \iota$
if each $P_i$ ($i \in s$) is an orthogonal projection, distinct elements of $s$ give orthogonal
projections, and $\sum_{i \in s} P_i = \mathrm{Id}_H$. -/
def IsPVMOn {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : Finset ι) (P : ι → (H →L[ℂ] H)) : Prop :=
  (∀ i ∈ s, IsStarProjection (P i)) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i ∘L P j = 0) ∧
    ∑ i ∈ s, P i = ContinuousLinearMap.id ℂ H

theorem isPVMOn_def {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : Finset ι) (P : ι → (H →L[ℂ] H)) :
    IsPVMOn s P ↔
      (∀ i ∈ s, IsStarProjection (P i)) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i ∘L P j = 0) ∧
      ∑ i ∈ s, P i = ContinuousLinearMap.id ℂ H :=
  Iff.rfl

theorem IsPOVMOn.isPOVM_coe {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s : Finset ι} {E : ι → (H →L[ℂ] H)} (hE : IsPOVMOn s E) :
    IsPOVM (fun x : s ↦ E x.1) := by
  refine ⟨fun x ↦ hE.1 x.1 x.2, ?_⟩
  rw [Finset.sum_coe_sort s E]
  exact hE.2

theorem isStarProjection_sum_of_pairwise_orthogonal {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (s : Finset ι) (T : ι → (H →L[ℂ] H))
    (hproj : ∀ i ∈ s, IsStarProjection (T i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → T i ∘L T j = 0) :
    IsStarProjection (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨IsIdempotentElem.zero, IsSelfAdjoint.zero _⟩
  | insert a s ha ih =>
    have hproj_s : IsStarProjection (∑ i ∈ s, T i) :=
      ih (fun i hi ↦ hproj i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦
          horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    have hproj_a : IsStarProjection (T a) := hproj a (Finset.mem_insert_self a s)
    have haS : T a ∘L (∑ i ∈ s, T i) = 0 := by
      change T a * ∑ i ∈ s, T i = 0
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exact horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun heq ↦ ha (heq ▸ hi))
    have hSa : (∑ i ∈ s, T i) ∘L T a = 0 := by
      change (∑ i ∈ s, T i) * T a = 0
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exact horth i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s)
        (fun heq ↦ ha (heq.symm ▸ hi))
    rw [Finset.sum_insert ha]
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]
      change (T a + ∑ i ∈ s, T i) * (T a + ∑ i ∈ s, T i) = T a + ∑ i ∈ s, T i
      have haa : T a * T a = T a := hproj_a.isIdempotentElem.eq
      have hSS : (∑ i ∈ s, T i) * (∑ i ∈ s, T i) = ∑ i ∈ s, T i := hproj_s.isIdempotentElem.eq
      have haS' : T a * (∑ i ∈ s, T i) = 0 := haS
      have hSa' : (∑ i ∈ s, T i) * T a = 0 := hSa
      rw [mul_add, add_mul, add_mul, haa, hSS, haS', hSa', add_zero, zero_add]
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_add,
        hproj_a.isSelfAdjoint.adjoint_eq, hproj_s.isSelfAdjoint.adjoint_eq]

end FinsetPOVMAndPVM

section GameDefinitionAndReduction

/-- A strategy $(\mathcal{H}_B, \mathcal{H}_C, \Phi, \mathcal{B}, \mathcal{C})$ for the
$(n, k)$ Quantum Coset Monogamy Game. -/
structure CosetMonogamyStrategy (H_B H_C : Type*)
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    (n k : ℕ) where
  /-- Quantum channel $\Phi : \mathcal{L}((\mathbb{C}^2)^{\otimes n}) \to
  \mathcal{L}(\mathcal{H}_B \otimes \mathcal{H}_C)$ used by Alice to distribute the state. -/
  Φ : (QubitVec n →L[ℂ] QubitVec n) →ₗ[ℂ] ((H_B ⊗[ℂ] H_C) →L[ℂ] (H_B ⊗[ℂ] H_C))
  /-- Complete positivity and trace preservation of $\Phi$. -/
  isChannel : IsQuantumChannel Φ
  /-- Bob's POVMs $\{B_x^W\}_{x \in \mathrm{CS}(W)}$ on $\mathcal{H}_B$. -/
  B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B)
  /-- POVM validity for Bob's measurements. -/
  isPOVM_B : ∀ W, IsPOVMOn (cosetReps W.submodule) (B W)
  /-- Charlie's POVMs $\{C_z^W\}_{z \in \mathrm{CS}(W^\perp)}$ on $\mathcal{H}_C$. -/
  C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)
  /-- POVM validity for Charlie's measurements. -/
  isPOVM_C : ∀ W, IsPOVMOn (cosetReps (dualSubmodule W.submodule)) (C W)

/-- Winning probability $p_{\mathrm{win}}$ of a strategy $S$ in the $(n, k)$ Coset Monogamy Game:
$$p_{\mathrm{win}} = \underset{\substack{W \in \mathrm{Gr}_2(n, k) \\ x \in \mathrm{CS}(W) \\
  z \in \mathrm{CS}(W^\perp)}}{\mathbb{E}}
  \mathrm{Tr}\!\left[(B_x^W \otimes C_z^W) \Phi(\ket{W_{x, z}}\bra{W_{x, z}})\right].$$ -/
noncomputable def cosetGameWinProb {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (S : CosetMonogamyStrategy H_B H_C n k) : ℝ :=
  ((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)⁻¹ *
    ∑ W : BinSubspace n k,
      ∑ x ∈ cosetReps W.submodule,
        ∑ z ∈ cosetReps (dualSubmodule W.submodule),
          (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
            (TensorProduct.mapL (S.B W x) (S.C W z) ∘L
              S.Φ (InnerProductSpace.rankOne ℂ
                (cosetState W x z) (cosetState W x z))).toLinearMap).re

theorem cosetGameWinProb_def {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (S : CosetMonogamyStrategy H_B H_C n k) :
    cosetGameWinProb S =
      ((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)⁻¹ *
        ∑ W : BinSubspace n k,
          ∑ x ∈ cosetReps W.submodule,
            ∑ z ∈ cosetReps (dualSubmodule W.submodule),
              (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                (TensorProduct.mapL (S.B W x) (S.C W z) ∘L
                  S.Φ (InnerProductSpace.rankOne ℂ
                    (cosetState W x z) (cosetState W x z))).toLinearMap).re :=
  rfl

/-- Uniform-sampling winning probability of the $(n, k)$ Coset Monogamy Game: Alice samples
$W \in \mathrm{Gr}_2(n, k)$ and $x, z \in \mathbb{F}_2^n$ uniformly at random, sends
$\ket{W_{x, z}}$ through $\Phi$, and Bob and Charlie win when their outcomes
$x' \in \mathrm{CS}(W), z' \in \mathrm{CS}(W^\perp)$ satisfy $x - x' \in W$ and
$z - z' \in W^\perp$. -/
noncomputable def protocolGameWinProb {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (S : CosetMonogamyStrategy H_B H_C n k) : ℝ := by
  classical
  exact ((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ((2 ^ (2 * n) : ℕ) : ℝ)⁻¹ *
    ∑ W : BinSubspace n k,
      ∑ x : Fin n → ZMod 2,
        ∑ z : Fin n → ZMod 2,
          ∑ x' ∈ cosetReps W.submodule,
            ∑ z' ∈ cosetReps (dualSubmodule W.submodule),
              (if x - x' ∈ W.submodule ∧ z - z' ∈ dualSubmodule W.submodule then
                (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                  (TensorProduct.mapL (S.B W x') (S.C W z') ∘L
                    S.Φ (InnerProductSpace.rankOne ℂ
                      (cosetState W x z) (cosetState W x z))).toLinearMap).re
              else 0)

theorem protocolGameWinProb_def {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (S : CosetMonogamyStrategy H_B H_C n k) :
    protocolGameWinProb S = by
      classical
      exact ((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ((2 ^ (2 * n) : ℕ) : ℝ)⁻¹ *
        ∑ W : BinSubspace n k,
          ∑ x : Fin n → ZMod 2,
            ∑ z : Fin n → ZMod 2,
              ∑ x' ∈ cosetReps W.submodule,
                ∑ z' ∈ cosetReps (dualSubmodule W.submodule),
                  (if x - x' ∈ W.submodule ∧ z - z' ∈ dualSubmodule W.submodule then
                    (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                      (TensorProduct.mapL (S.B W x') (S.C W z') ∘L
                        S.Φ (InnerProductSpace.rankOne ℂ
                          (cosetState W x z) (cosetState W x z))).toLinearMap).re
                  else 0) :=
  rfl

/-- Equivalence between uniform sampling of $x, z \in \mathbb{F}_2^n$ (winning when
$x - x' \in W$ and $z - z' \in W^\perp$) and the coset-representative expectation. -/
theorem cosetGameWinProb_eq_protocol_expectation {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (hkn : k ≤ n) (S : CosetMonogamyStrategy H_B H_C n k) :
    protocolGameWinProb S = cosetGameWinProb S := by
  classical
  rw [protocolGameWinProb_def]
  have hW_sum : ∀ W : BinSubspace n k,
      (∑ x : Fin n → ZMod 2,
        ∑ z : Fin n → ZMod 2,
          ∑ x' ∈ cosetReps W.submodule,
            ∑ z' ∈ cosetReps (dualSubmodule W.submodule),
              (if x - x' ∈ W.submodule ∧ z - z' ∈ dualSubmodule W.submodule then
                (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                  (TensorProduct.mapL (S.B W x') (S.C W z') ∘L
                    S.Φ (InnerProductSpace.rankOne ℂ
                      (cosetState W x z) (cosetState W x z))).toLinearMap).re
              else 0)) =
        ((2 ^ n : ℕ) : ℝ) *
          ∑ x' ∈ cosetReps W.submodule,
            ∑ z' ∈ cosetReps (dualSubmodule W.submodule),
              (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                (TensorProduct.mapL (S.B W x') (S.C W z') ∘L
                  S.Φ (InnerProductSpace.rankOne ℂ
                    (cosetState W x' z') (cosetState W x' z'))).toLinearMap).re := by
    intro W
    rw [sum_univ_eq_sum_cosetRepSet_sum_submodule (isCosetRepSet_cosetReps W.submodule)]
    have hinner_z : ∀ (x₀ : Fin n → ZMod 2) (u : W.submodule),
        (∑ z : Fin n → ZMod 2,
          ∑ x' ∈ cosetReps W.submodule,
            ∑ z' ∈ cosetReps (dualSubmodule W.submodule),
              (if (x₀ + u.1) - x' ∈ W.submodule ∧ z - z' ∈ dualSubmodule W.submodule then
                (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                  (TensorProduct.mapL (S.B W x') (S.C W z') ∘L
                    S.Φ (InnerProductSpace.rankOne ℂ
                      (cosetState W (x₀ + u.1) z) (cosetState W (x₀ + u.1) z))).toLinearMap).re
              else 0)) =
          ∑ z₀ ∈ cosetReps (dualSubmodule W.submodule),
            ∑ v : dualSubmodule W.submodule,
              ∑ x' ∈ cosetReps W.submodule,
                ∑ z' ∈ cosetReps (dualSubmodule W.submodule),
                  (if (x₀ + u.1) - x' ∈ W.submodule ∧
                      (z₀ + v.1) - z' ∈ dualSubmodule W.submodule then
                    (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                      (TensorProduct.mapL (S.B W x') (S.C W z') ∘L
                        S.Φ (InnerProductSpace.rankOne ℂ
                          (cosetState W (x₀ + u.1) (z₀ + v.1))
                          (cosetState W (x₀ + u.1) (z₀ + v.1)))).toLinearMap).re
                  else 0) := fun x₀ u ↦
      sum_univ_eq_sum_cosetRepSet_sum_submodule
        (isCosetRepSet_cosetReps (dualSubmodule W.submodule)) _
    simp_rw [hinner_z]
    have hcollapse :
        ∀ (x₀ : Fin n → ZMod 2) (hx₀ : x₀ ∈ cosetReps W.submodule)
          (u : W.submodule)
          (z₀ : Fin n → ZMod 2) (hz₀ : z₀ ∈ cosetReps (dualSubmodule W.submodule))
          (v : dualSubmodule W.submodule),
          (∑ x' ∈ cosetReps W.submodule,
            ∑ z' ∈ cosetReps (dualSubmodule W.submodule),
              (if (x₀ + u.1) - x' ∈ W.submodule ∧
                  (z₀ + v.1) - z' ∈ dualSubmodule W.submodule then
                (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                  (TensorProduct.mapL (S.B W x') (S.C W z') ∘L
                    S.Φ (InnerProductSpace.rankOne ℂ
                      (cosetState W (x₀ + u.1) (z₀ + v.1))
                      (cosetState W (x₀ + u.1) (z₀ + v.1)))).toLinearMap).re
              else 0)) =
            (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
              (TensorProduct.mapL (S.B W x₀) (S.C W z₀) ∘L
                S.Φ (InnerProductSpace.rankOne ℂ
                  (cosetState W x₀ z₀) (cosetState W x₀ z₀))).toLinearMap).re := by
      intro x₀ hx₀ u z₀ hz₀ v
      rw [Finset.sum_eq_single x₀, Finset.sum_eq_single z₀]
      · have hxmem : (x₀ + u.1) - x₀ ∈ W.submodule := by
          rw [add_sub_cancel_left]
          exact u.2
        have hzmem : (z₀ + v.1) - z₀ ∈ dualSubmodule W.submodule := by
          rw [add_sub_cancel_left]
          exact v.2
        rw [ite_eq_left ⟨hxmem, hzmem⟩, rankOne_cosetState_add_mem W x₀ z₀ u.2 v.2]
      · intro z' hz' hzne
        refine ite_eq_right fun ⟨_, hmem⟩ ↦ False.elim (hzne ?_)
        have hzsub : z₀ - z' ∈ dualSubmodule W.submodule := by
          have h1 : ((z₀ + v.1) - z') - v.1 ∈ dualSubmodule W.submodule :=
            Submodule.sub_mem _ hmem v.2
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
        have hq :
            (QuotientAddGroup.mk z' : (Fin n → ZMod 2) ⧸ dualSubmodule W.submodule) =
              QuotientAddGroup.mk z₀ :=
          (QuotientAddGroup.eq_iff_sub_mem).mpr (by simpa using Submodule.neg_mem _ hzsub)
        exact ((isCosetRepSet_cosetReps (dualSubmodule W.submodule))
          (QuotientAddGroup.mk z₀)).unique ⟨hz', hq⟩ ⟨hz₀, rfl⟩
      · intro hmem
        exact False.elim (hmem hz₀)
      · intro x' hx' hxne
        refine Finset.sum_eq_zero fun z' _ ↦ ite_eq_right fun ⟨hmem, _⟩ ↦ False.elim (hxne ?_)
        have hxsub : x₀ - x' ∈ W.submodule := by
          have h1 : ((x₀ + u.1) - x') - u.1 ∈ W.submodule := Submodule.sub_mem _ hmem u.2
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
        have hq :
            (QuotientAddGroup.mk x' : (Fin n → ZMod 2) ⧸ W.submodule) =
              QuotientAddGroup.mk x₀ :=
          (QuotientAddGroup.eq_iff_sub_mem).mpr (by simpa using Submodule.neg_mem _ hxsub)
        exact ((isCosetRepSet_cosetReps W.submodule)
          (QuotientAddGroup.mk x₀)).unique ⟨hx', hq⟩ ⟨hx₀, rfl⟩
      · intro hmem
        exact False.elim (hmem hx₀)
    have hsum_uv :
        (∑ x₀ ∈ cosetReps W.submodule,
          ∑ u : W.submodule,
            ∑ z₀ ∈ cosetReps (dualSubmodule W.submodule),
              ∑ v : dualSubmodule W.submodule,
                ∑ x' ∈ cosetReps W.submodule,
                  ∑ z' ∈ cosetReps (dualSubmodule W.submodule),
                    (if (x₀ + u.1) - x' ∈ W.submodule ∧
                        (z₀ + v.1) - z' ∈ dualSubmodule W.submodule then
                      (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                        (TensorProduct.mapL (S.B W x') (S.C W z') ∘L
                          S.Φ (InnerProductSpace.rankOne ℂ
                            (cosetState W (x₀ + u.1) (z₀ + v.1))
                            (cosetState W (x₀ + u.1) (z₀ + v.1)))).toLinearMap).re
                    else 0)) =
          ∑ x₀ ∈ cosetReps W.submodule,
            ∑ z₀ ∈ cosetReps (dualSubmodule W.submodule),
              ((2 ^ n : ℕ) : ℝ) *
                (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                  (TensorProduct.mapL (S.B W x₀) (S.C W z₀) ∘L
                    S.Φ (InnerProductSpace.rankOne ℂ
                      (cosetState W x₀ z₀) (cosetState W x₀ z₀))).toLinearMap).re := by
      refine Finset.sum_congr rfl fun x₀ hx₀ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₀ hz₀ ↦ ?_
      have hconst :
          (∑ u : W.submodule, ∑ v : dualSubmodule W.submodule,
            ∑ x' ∈ cosetReps W.submodule,
              ∑ z' ∈ cosetReps (dualSubmodule W.submodule),
                (if (x₀ + u.1) - x' ∈ W.submodule ∧
                    (z₀ + v.1) - z' ∈ dualSubmodule W.submodule then
                  (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                    (TensorProduct.mapL (S.B W x') (S.C W z') ∘L
                      S.Φ (InnerProductSpace.rankOne ℂ
                        (cosetState W (x₀ + u.1) (z₀ + v.1))
                        (cosetState W (x₀ + u.1) (z₀ + v.1)))).toLinearMap).re
                else 0)) =
            ∑ _u : W.submodule, ∑ _v : dualSubmodule W.submodule,
              (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                (TensorProduct.mapL (S.B W x₀) (S.C W z₀) ∘L
                  S.Φ (InnerProductSpace.rankOne ℂ
                    (cosetState W x₀ z₀) (cosetState W x₀ z₀))).toLinearMap).re := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        exact hcollapse x₀ hx₀ u z₀ hz₀ v
      rw [hconst]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hW_card : Fintype.card W.submodule = 2 ^ k := by
        have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := W.submodule)
        rwa [ZMod.card, W.finrank_submodule] at h
      have hWdual_card : Fintype.card (dualSubmodule W.submodule) = 2 ^ (n - k) := by
        have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := dualSubmodule W.submodule)
        rwa [ZMod.card, finrank_dualSubmodule, W.finrank_submodule] at h
      rw [hW_card, hWdual_card, ← mul_assoc]
      congr 1
      norm_cast
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    rw [hsum_uv]
    simp_rw [← Finset.mul_sum]
  simp_rw [hW_sum, ← Finset.mul_sum]
  rw [cosetGameWinProb_def]
  have h2n : ((2 ^ (2 * n) : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
    have h2n_eq : (2 ^ (2 * n) : ℕ) = 2 ^ n * 2 ^ n := by
      rw [two_mul, pow_add]
    rw [h2n_eq, Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  calc
    ((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ((2 ^ (2 * n) : ℕ) : ℝ)⁻¹ *
        (((2 ^ n : ℕ) : ℝ) *
          ∑ W : BinSubspace n k,
            ∑ x ∈ cosetReps W.submodule,
              ∑ z ∈ cosetReps (dualSubmodule W.submodule),
                (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                  (TensorProduct.mapL (S.B W x) (S.C W z) ∘L
                    S.Φ (InnerProductSpace.rankOne ℂ
                      (cosetState W x z) (cosetState W x z))).toLinearMap).re)
        = ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
            (((2 ^ (2 * n) : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)) *
            ∑ W : BinSubspace n k,
              ∑ x ∈ cosetReps W.submodule,
                ∑ z ∈ cosetReps (dualSubmodule W.submodule),
                  (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                    (TensorProduct.mapL (S.B W x) (S.C W z) ∘L
                      S.Φ (InnerProductSpace.rankOne ℂ
                        (cosetState W x z) (cosetState W x z))).toLinearMap).re := by
          ring
    _ = ((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ W : BinSubspace n k,
            ∑ x ∈ cosetReps W.submodule,
              ∑ z ∈ cosetReps (dualSubmodule W.submodule),
                (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                  (TensorProduct.mapL (S.B W x) (S.C W z) ∘L
                    S.Φ (InnerProductSpace.rankOne ℂ
                      (cosetState W x z) (cosetState W x z))).toLinearMap).re := by
          rw [h2n]

private lemma exists_strategy_of_isCosetRepSet_sum_eq {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    {n k : ℕ} (W : BinSubspace n k)
    {S_B S_C : Finset (Fin n → ZMod 2)}
    (hSB : IsCosetRepSet W.submodule S_B)
    (hSC : IsCosetRepSet (dualSubmodule W.submodule) S_C)
    (repB repC : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hrepB_sub : ∀ x, repB x - x ∈ W.submodule)
    (hrepC_sub : ∀ z, repC z - z ∈ dualSubmodule W.submodule)
    (hrepB_add : ∀ x u, u ∈ W.submodule → repB (x + u) = repB x)
    (hrepC_add : ∀ z v, v ∈ dualSubmodule W.submodule → repC (z + v) = repC z)
    (hrepB_self : ∀ x ∈ S_B, repB x = x)
    (hrepC_self : ∀ z ∈ S_C, repC z = z)
    (Φ : (QubitVec n →L[ℂ] QubitVec n) →ₗ[ℂ] ((H_B ⊗[ℂ] H_C) →L[ℂ] (H_B ⊗[ℂ] H_C)))
    (B' : (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
    (C' : (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)) :
    (∑ x ∈ cosetReps W.submodule,
      ∑ z ∈ cosetReps (dualSubmodule W.submodule),
        (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
          (TensorProduct.mapL (B' (repB x)) (C' (repC z)) ∘L
            Φ (InnerProductSpace.rankOne ℂ
              (cosetState W x z) (cosetState W x z))).toLinearMap).re) =
      ∑ x ∈ S_B,
        ∑ z ∈ S_C,
          (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
            (TensorProduct.mapL (B' x) (C' z) ∘L
              Φ (InnerProductSpace.rankOne ℂ
                (cosetState W x z) (cosetState W x z))).toLinearMap).re := by
  let term : (Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → ℝ :=
    fun bx cz x z ↦
      (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
        (TensorProduct.mapL (B' bx) (C' cz) ∘L
          Φ (InnerProductSpace.rankOne ℂ
            (cosetState W x z) (cosetState W x z))).toLinearMap).re
  change (∑ x ∈ cosetReps W.submodule,
      ∑ z ∈ cosetReps (dualSubmodule W.submodule), term (repB x) (repC z) x z) =
    ∑ x ∈ S_B, ∑ z ∈ S_C, term x z x z
  have hinv : ∀ x z bx cz,
      term bx cz (repB x) (repC z) = term bx cz x z := by
    intro x z bx cz
    dsimp only [term]
    have hx_eq : x + (repB x - x) = repB x := add_sub_cancel x (repB x)
    have hz_eq : z + (repC z - z) = repC z := add_sub_cancel z (repC z)
    have hrank :
        InnerProductSpace.rankOne ℂ (cosetState W (repB x) (repC z))
            (cosetState W (repB x) (repC z)) =
          InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z) := by
      rw [← hx_eq, ← hz_eq]
      exact rankOne_cosetState_add_mem W x z (hrepB_sub x) (hrepC_sub z)
    rw [hrank]
  have hinv_x : ∀ x z bx cz,
      term bx cz (repB x) z = term bx cz x z := by
    intro x z bx cz
    dsimp only [term]
    have hx_eq : x + (repB x - x) = repB x := add_sub_cancel x (repB x)
    have hrank :
        InnerProductSpace.rankOne ℂ (cosetState W (repB x) z) (cosetState W (repB x) z) =
          InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z) := by
      nth_rw 1 2 [← hx_eq]
      have h := rankOne_cosetState_add_mem W x z (hrepB_sub x) (Submodule.zero_mem _)
      rwa [add_zero] at h
    rw [hrank]
  have hinner_sum : ∀ x : Fin n → ZMod 2,
      (∑ z ∈ cosetReps (dualSubmodule W.submodule), term (repB x) (repC z) x z) =
        ∑ z ∈ S_C, term (repB x) z x z := by
    intro x
    have h1 :
        (∑ z ∈ cosetReps (dualSubmodule W.submodule), term (repB x) (repC z) x z) =
          ∑ z ∈ cosetReps (dualSubmodule W.submodule),
            term (repB x) (repC z) (repB x) (repC z) :=
      Finset.sum_congr rfl fun z _ ↦ (hinv x z (repB x) (repC z)).symm
    rw [h1, ← sum_cosetRepSet_eq hSC (fun z ↦ term (repB x) (repC z) (repB x) (repC z))
      (fun z v hv ↦ by rw [hrepC_add z v hv])]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [hrepC_self z hz, hinv_x x z (repB x) z]
  simp_rw [hinner_sum]
  have houter_inv :
      (∑ x ∈ cosetReps W.submodule, ∑ z ∈ S_C, term (repB x) z x z) =
        ∑ x ∈ cosetReps W.submodule, ∑ z ∈ S_C, term (repB x) z (repB x) z :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ (hinv_x x z (repB x) z).symm
  rw [houter_inv, ← sum_cosetRepSet_eq hSB (fun x ↦ ∑ z ∈ S_C, term (repB x) z (repB x) z)
    (fun x u hu ↦ by simp only [hrepB_add x u hu])]
  refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hrepB_self x hx]

private noncomputable def cosetRepMap {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    {S : Finset (Fin n → ZMod 2)} (hS : IsCosetRepSet U S) (x : Fin n → ZMod 2) :
    Fin n → ZMod 2 := by
  classical
  exact Classical.choose (hS (QuotientAddGroup.mk x)).exists

private lemma cosetRepMap_mem {n : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {S : Finset (Fin n → ZMod 2)} (hS : IsCosetRepSet U S) (x : Fin n → ZMod 2) :
    cosetRepMap U hS x ∈ S := by
  classical
  exact (Classical.choose_spec (hS (QuotientAddGroup.mk x)).exists).1

private lemma cosetRepMap_sub_mem {n : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {S : Finset (Fin n → ZMod 2)} (hS : IsCosetRepSet U S) (x : Fin n → ZMod 2) :
    cosetRepMap U hS x - x ∈ U := by
  classical
  change cosetRepMap U hS x - x ∈ U.toAddSubgroup
  rw [← QuotientAddGroup.eq_iff_sub_mem]
  exact (Classical.choose_spec (hS (QuotientAddGroup.mk x)).exists).2

private lemma cosetRepMap_add_mem {n : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {S : Finset (Fin n → ZMod 2)} (hS : IsCosetRepSet U S) (x u : Fin n → ZMod 2)
    (hu : u ∈ U) :
    cosetRepMap U hS (x + u) = cosetRepMap U hS x := by
  classical
  have hq : (QuotientAddGroup.mk (x + u) : (Fin n → ZMod 2) ⧸ U) = QuotientAddGroup.mk x := by
    rw [QuotientAddGroup.eq_iff_sub_mem, add_sub_cancel_left]
    exact hu
  simp only [cosetRepMap, hq]

private lemma cosetRepMap_self {n : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {S : Finset (Fin n → ZMod 2)} (hS : IsCosetRepSet U S) {x : Fin n → ZMod 2} (hx : x ∈ S) :
    cosetRepMap U hS x = x := by
  classical
  exact (hS (QuotientAddGroup.mk x)).unique
    (Classical.choose_spec (hS (QuotientAddGroup.mk x)).exists) ⟨hx, rfl⟩

private lemma isPOVMOn_cosetReps_comp_cosetRepMap {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {S : Finset (Fin n → ZMod 2)} (hS : IsCosetRepSet U S)
    {M : (Fin n → ZMod 2) → (H →L[ℂ] H)} (hM : IsPOVMOn S M) :
    IsPOVMOn (cosetReps U) (fun x ↦ M (cosetRepMap U hS x)) := by
  refine ⟨fun x _ ↦ hM.1 (cosetRepMap U hS x) (cosetRepMap_mem hS x), ?_⟩
  rw [← sum_cosetRepSet_eq hS (fun x ↦ M (cosetRepMap U hS x))
    (fun x u hu ↦ by rw [cosetRepMap_add_mem hS x u hu])]
  calc
    ∑ x ∈ S, M (cosetRepMap U hS x)
        = ∑ x ∈ S, M x := Finset.sum_congr rfl fun x hx ↦ by rw [cosetRepMap_self hS hx]
    _ = ContinuousLinearMap.id ℂ H := hM.2

/-- Representative invariance of strategies: any quantum channel $\Phi$ together with POVM
families $\{B'_x{}^W\}_{x \in S_B(W)}$ and $\{C'_z{}^W\}_{z \in S_C(W)}$ indexed by arbitrary
complete coset representative sets $S_B(W)$ of $W$ and $S_C(W)$ of $W^\perp$ induces a canonical
strategy `S : CosetMonogamyStrategy H_B H_C n k` achieving the exact same winning probability. -/
theorem exists_strategy_of_isCosetRepSet {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ}
    {S_B S_C : BinSubspace n k → Finset (Fin n → ZMod 2)}
    (hSB : ∀ W, IsCosetRepSet W.submodule (S_B W))
    (hSC : ∀ W, IsCosetRepSet (dualSubmodule W.submodule) (S_C W))
    (Φ : (QubitVec n →L[ℂ] QubitVec n) →ₗ[ℂ] ((H_B ⊗[ℂ] H_C) →L[ℂ] (H_B ⊗[ℂ] H_C)))
    (hΦ : IsQuantumChannel Φ)
    (B' : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
    (hB' : ∀ W, IsPOVMOn (S_B W) (B' W))
    (C' : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C))
    (hC' : ∀ W, IsPOVMOn (S_C W) (C' W)) :
    ∃ S : CosetMonogamyStrategy H_B H_C n k,
      cosetGameWinProb S =
        ((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ W : BinSubspace n k,
            ∑ x ∈ S_B W,
              ∑ z ∈ S_C W,
                (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
                  (TensorProduct.mapL (B' W x) (C' W z) ∘L
                    Φ (InnerProductSpace.rankOne ℂ
                      (cosetState W x z) (cosetState W x z))).toLinearMap).re := by
  refine ⟨
    { Φ := Φ
      isChannel := hΦ
      B := fun W x ↦ B' W (cosetRepMap W.submodule (hSB W) x)
      isPOVM_B := fun W ↦ isPOVMOn_cosetReps_comp_cosetRepMap (hSB W) (hB' W)
      C := fun W z ↦ C' W (cosetRepMap (dualSubmodule W.submodule) (hSC W) z)
      isPOVM_C := fun W ↦ isPOVMOn_cosetReps_comp_cosetRepMap (hSC W) (hC' W) }, ?_⟩
  rw [cosetGameWinProb_def]
  refine congrArg ((((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)⁻¹) * ·) ?_
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  exact exists_strategy_of_isCosetRepSet_sum_eq W (hSB W) (hSC W)
    (cosetRepMap W.submodule (hSB W)) (cosetRepMap (dualSubmodule W.submodule) (hSC W))
    (cosetRepMap_sub_mem (hSB W)) (cosetRepMap_sub_mem (hSC W))
    (cosetRepMap_add_mem (hSB W)) (cosetRepMap_add_mem (hSC W))
    (fun _ hx ↦ cosetRepMap_self (hSB W) hx) (fun _ hz ↦ cosetRepMap_self (hSC W) hz)
    Φ (B' W) (C' W)

/-- Extended non-local game winning probability for a tripartite operator $\rho$ on
$(\mathbb{C}^2)^{\otimes n} \otimes \mathcal{H}_B \otimes \mathcal{H}_C$ and measurement
families $B, C$. -/
noncomputable def extendedGameWinProb {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    {n k : ℕ}
    (ρ : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)))
    (B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
    (C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)) : ℝ :=
  ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
    ∑ W : BinSubspace n k,
      ∑ x ∈ cosetReps W.submodule,
        ∑ z ∈ cosetReps (dualSubmodule W.submodule),
          (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
            (TensorProduct.mapL
              (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
              (TensorProduct.mapL (B W x) (C W z)) ∘L ρ).toLinearMap).re

theorem extendedGameWinProb_def {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    {n k : ℕ}
    (ρ : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)))
    (B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
    (C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)) :
    extendedGameWinProb ρ B C =
      ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
        ∑ W : BinSubspace n k,
          ∑ x ∈ cosetReps W.submodule,
            ∑ z ∈ cosetReps (dualSubmodule W.submodule),
              (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
                (TensorProduct.mapL
                  (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
                  (TensorProduct.mapL (B W x) (C W z)) ∘L ρ).toLinearMap).re :=
  rfl

/-- Choi–Jamiołkowski equivalence:
$p_{\mathrm{win}}(S) = \mathrm{extendedGameWinProb}(\rho_\Phi, \mathcal{B}, \mathcal{C})$. -/
theorem cosetGameWinProb_eq_extendedGameWinProb {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (S : CosetMonogamyStrategy H_B H_C n k) :
    cosetGameWinProb S = extendedGameWinProb (choiState S.Φ) S.B S.C := by
  rw [cosetGameWinProb_def, extendedGameWinProb_def]
  have hterm : ∀ W x z,
      (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
        (TensorProduct.mapL
          (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
          (TensorProduct.mapL (S.B W x) (S.C W z)) ∘L choiState S.Φ).toLinearMap).re =
        ((2 ^ n : ℕ) : ℝ)⁻¹ *
          (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
            (TensorProduct.mapL (S.B W x) (S.C W z) ∘L
              S.Φ (InnerProductSpace.rankOne ℂ
                (cosetState W x z) (cosetState W x z))).toLinearMap).re := by
    intro W x z
    rw [choiJamiolkowski_coset_eq S.Φ W x z (TensorProduct.mapL (S.B W x) (S.C W z))]
    have hre :
        (((2 ^ n : ℂ)⁻¹) *
          LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
            (TensorProduct.mapL (S.B W x) (S.C W z) ∘L
              S.Φ (InnerProductSpace.rankOne ℂ
                (cosetState W x z) (cosetState W x z))).toLinearMap).re =
          ((2 ^ n : ℕ) : ℝ)⁻¹ *
            (LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
              (TensorProduct.mapL (S.B W x) (S.C W z) ∘L
                S.Φ (InnerProductSpace.rankOne ℂ
                  (cosetState W x z) (cosetState W x z))).toLinearMap).re := by
      have hcast : ((2 ^ n : ℂ)⁻¹) = (((((2 ^ n : ℕ) : ℝ)⁻¹ : ℝ)) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.re_ofReal_mul]
    exact hre
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Pure-state PVM winning probability for a tripartite state $\ket{\Psi}$ on
$(\mathbb{C}^2)^{\otimes n} \otimes \mathcal{H}_B \otimes \mathcal{H}_C$ and PVM collections
$B, C$. -/
noncomputable def purePVMGameWinProb {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    {n k : ℕ}
    (Ψ : QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
    (B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
    (C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)) : ℝ :=
  ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
    ∑ W : BinSubspace n k,
      ∑ x ∈ cosetReps W.submodule,
        ∑ z ∈ cosetReps (dualSubmodule W.submodule),
          (⟪Ψ,
            (TensorProduct.mapL
              (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
              (TensorProduct.mapL (B W x) (C W z))) Ψ⟫_ℂ).re

theorem purePVMGameWinProb_def {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    {n k : ℕ}
    (Ψ : QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
    (B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
    (C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)) :
    purePVMGameWinProb Ψ B C =
      ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
        ∑ W : BinSubspace n k,
          ∑ x ∈ cosetReps W.submodule,
            ∑ z ∈ cosetReps (dualSubmodule W.submodule),
              (⟪Ψ,
                (TensorProduct.mapL
                  (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
                  (TensorProduct.mapL (B W x) (C W z))) Ψ⟫_ℂ).re :=
  rfl

private lemma mapL_inner_tensor_ancilla
    (Q H_B AncB ESpace H_C AncC : Type*)
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup AncB] [InnerProductSpace ℂ AncB]
    [NormedAddCommGroup ESpace] [InnerProductSpace ℂ ESpace]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    [NormedAddCommGroup AncC] [InnerProductSpace ℂ AncC]
    (MA : Q →L[ℂ] Q) (Bop : H_B →L[ℂ] H_B) (Cop : H_C →L[ℂ] H_C)
    (PBop : (H_B ⊗[ℂ] AncB) →L[ℂ] (H_B ⊗[ℂ] AncB))
    (QCop : (H_C ⊗[ℂ] AncC) →L[ℂ] (H_C ⊗[ℂ] AncC))
    (ket0B : AncB) (ket0C : AncC)
    (hPB : ∀ ϕ₁ ϕ₂ : H_B, ⟪ϕ₁ ⊗ₜ[ℂ] ket0B, PBop (ϕ₂ ⊗ₜ[ℂ] ket0B)⟫_ℂ = ⟪ϕ₁, Bop ϕ₂⟫_ℂ)
    (hQC : ∀ ψ₁ ψ₂ : H_C, ⟪ψ₁ ⊗ₜ[ℂ] ket0C, QCop (ψ₂ ⊗ₜ[ℂ] ket0C)⟫_ℂ = ⟪ψ₁, Cop ψ₂⟫_ℂ)
    (a₁ a₂ : Q) (b₁ b₂ : H_B) (c₁ c₂ : H_C) (e₁ e₂ : ESpace) :
    ⟪((a₁ ⊗ₜ[ℂ] (b₁ ⊗ₜ[ℂ] c₁)) ⊗ₜ[ℂ] e₁),
      (TensorProduct.mapL (TensorProduct.mapL MA (TensorProduct.mapL Bop Cop))
        (ContinuousLinearMap.id ℂ ESpace))
        ((a₂ ⊗ₜ[ℂ] (b₂ ⊗ₜ[ℂ] c₂)) ⊗ₜ[ℂ] e₂)⟫_ℂ =
      ⟪a₁ ⊗ₜ[ℂ] (((b₁ ⊗ₜ[ℂ] ket0B) ⊗ₜ[ℂ] e₁) ⊗ₜ[ℂ] (c₁ ⊗ₜ[ℂ] ket0C)),
        (TensorProduct.mapL MA
          (TensorProduct.mapL (TensorProduct.mapL PBop (ContinuousLinearMap.id ℂ ESpace)) QCop))
          (a₂ ⊗ₜ[ℂ] (((b₂ ⊗ₜ[ℂ] ket0B) ⊗ₜ[ℂ] e₂) ⊗ₜ[ℂ] (c₂ ⊗ₜ[ℂ] ket0C)))⟫_ℂ := by
  simp only [TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply, TensorProduct.inner_tmul,
    hPB b₁ b₂, hQC c₁ c₂]
  ring

private lemma exists_naimarkEmbedVec
    {ιQ ιB ιC ιE : Type*} [Fintype ιQ] [Fintype ιB] [Fintype ιC] [Fintype ιE]
    (Q H_B AncB ESpace H_C AncC : Type*)
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup AncB] [InnerProductSpace ℂ AncB]
    [NormedAddCommGroup ESpace] [InnerProductSpace ℂ ESpace]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    [NormedAddCommGroup AncC] [InnerProductSpace ℂ AncC]
    (eA : OrthonormalBasis ιQ ℂ Q)
    (eB : OrthonormalBasis ιB ℂ H_B)
    (eC : OrthonormalBasis ιC ℂ H_C)
    (eE : OrthonormalBasis ιE ℂ ESpace)
    (ket0B : AncB) (ket0C : AncC) (hket0B : ‖ket0B‖ = 1) (hket0C : ‖ket0C‖ = 1)
    (Ψ : (Q ⊗[ℂ] (H_B ⊗[ℂ] H_C)) ⊗[ℂ] ESpace) :
    ∃ Ψ' : (Q ⊗[ℂ] (((H_B ⊗[ℂ] AncB) ⊗[ℂ] ESpace) ⊗[ℂ] (H_C ⊗[ℂ] AncC))),
      ⟪Ψ', Ψ'⟫_ℂ = ⟪Ψ, Ψ⟫_ℂ ∧
      ∀ (MA : Q →L[ℂ] Q) (Bop : H_B →L[ℂ] H_B) (Cop : H_C →L[ℂ] H_C)
        (PBop : (H_B ⊗[ℂ] AncB) →L[ℂ] (H_B ⊗[ℂ] AncB))
        (QCop : (H_C ⊗[ℂ] AncC) →L[ℂ] (H_C ⊗[ℂ] AncC)),
        (∀ ϕ₁ ϕ₂ : H_B, ⟪ϕ₁ ⊗ₜ[ℂ] ket0B, PBop (ϕ₂ ⊗ₜ[ℂ] ket0B)⟫_ℂ = ⟪ϕ₁, Bop ϕ₂⟫_ℂ) →
        (∀ ψ₁ ψ₂ : H_C, ⟪ψ₁ ⊗ₜ[ℂ] ket0C, QCop (ψ₂ ⊗ₜ[ℂ] ket0C)⟫_ℂ = ⟪ψ₁, Cop ψ₂⟫_ℂ) →
        ⟪Ψ, (TensorProduct.mapL (TensorProduct.mapL MA (TensorProduct.mapL Bop Cop))
            (ContinuousLinearMap.id ℂ ESpace)) Ψ⟫_ℂ =
          ⟪Ψ', (TensorProduct.mapL MA
            (TensorProduct.mapL (TensorProduct.mapL PBop (ContinuousLinearMap.id ℂ ESpace)) QCop))
            Ψ'⟫_ℂ := by
  classical
  let bSrc := (eA.tensorProduct (eB.tensorProduct eC)).tensorProduct eE
  let Tgt := Q ⊗[ℂ] (((H_B ⊗[ℂ] AncB) ⊗[ℂ] ESpace) ⊗[ℂ] (H_C ⊗[ℂ] AncC))
  let embedFun : ((ιQ × (ιB × ιC)) × ιE) → Tgt := fun p ↦
    (eA p.1.1) ⊗ₜ[ℂ]
      (((eB p.1.2.1 ⊗ₜ[ℂ] ket0B) ⊗ₜ[ℂ] eE p.2) ⊗ₜ[ℂ] (eC p.1.2.2 ⊗ₜ[ℂ] ket0C))
  have hembed_orth : Orthonormal ℂ embedFun := by
    rw [orthonormal_iff_ite]
    rintro ⟨⟨a₁, ⟨b₁, c₁⟩⟩, e₁⟩ ⟨⟨a₂, ⟨b₂, c₂⟩⟩, e₂⟩
    dsimp only [embedFun]
    rw [TensorProduct.inner_tmul, TensorProduct.inner_tmul, TensorProduct.inner_tmul,
      TensorProduct.inner_tmul, TensorProduct.inner_tmul,
      eA.inner_eq_ite, eB.inner_eq_ite, eE.inner_eq_ite, eC.inner_eq_ite]
    have h0B : ⟪ket0B, ket0B⟫_ℂ = 1 := by
      have h : ⟪ket0B, ket0B⟫_ℂ = (‖ket0B‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K ket0B
      rw [h, hket0B, Complex.ofReal_one, one_pow]
    have h0C : ⟪ket0C, ket0C⟫_ℂ = 1 := by
      have h : ⟪ket0C, ket0C⟫_ℂ = (‖ket0C‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K ket0C
      rw [h, hket0C, Complex.ofReal_one, one_pow]
    rw [h0B, h0C]
    by_cases h : ((a₁, (b₁, c₁)), e₁) = ((a₂, (b₂, c₂)), e₂)
    · rcases h with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
      simp
    · rw [ite_eq_right h]
      simp only [Prod.mk.injEq, not_and] at h
      by_cases ha : a₁ = a₂
      · by_cases hb : b₁ = b₂
        · by_cases hc : c₁ = c₂
          · have he : e₁ ≠ e₂ := fun heq ↦ h ⟨ha, hb, hc⟩ heq
            simp [he]
          · simp [hc]
        · simp [hb]
      · simp [ha]
  have hsum_inner : ∀ (f : ((ιQ × (ιB × ιC)) × ιE) → Tgt) (y : Tgt),
      ⟪∑ p, f p, y⟫_ℂ = ∑ p, ⟪f p, y⟫_ℂ :=
    fun f y ↦ sum_inner (𝕜 := ℂ) Finset.univ f y
  have hinner_sum : ∀ (x : Tgt) (g : ((ιQ × (ιB × ιC)) × ιE) → Tgt),
      ⟪x, ∑ q, g q⟫_ℂ = ∑ q, ⟪x, g q⟫_ℂ :=
    fun x g ↦ inner_sum (𝕜 := ℂ) Finset.univ g x
  have hsmul_inner : ∀ (r s : ℂ) (x y : Tgt),
      ⟪r • x, s • y⟫_ℂ = starRingEnd ℂ r * s * ⟪x, y⟫_ℂ := by
    intro r s x y
    exact (inner_smul_left x (s • y) r).trans (by rw [inner_smul_right x y s, mul_assoc])
  let Ψ' : Tgt := ∑ p, ⟪bSrc p, Ψ⟫_ℂ • embedFun p
  have hΨ'_eq : Ψ' = ∑ p, ⟪bSrc p, Ψ⟫_ℂ • embedFun p := rfl
  refine ⟨Ψ', ?_, ?_⟩
  · have h1 : ⟪Ψ', Ψ'⟫_ℂ =
        ∑ p, ∑ q, starRingEnd ℂ ⟪bSrc p, Ψ⟫_ℂ * ⟪bSrc q, Ψ⟫_ℂ *
          (if p = q then (1 : ℂ) else 0) := by
      rw [hΨ'_eq, hsum_inner]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hinner_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hsmul_inner, orthonormal_iff_ite.mp hembed_orth]
    have h2 : ⟪Ψ, Ψ⟫_ℂ =
        ∑ p, ∑ q, starRingEnd ℂ ⟪bSrc p, Ψ⟫_ℂ * ⟪bSrc q, Ψ⟫_ℂ *
          (if p = q then (1 : ℂ) else 0) := by
      conv_lhs =>
        rw [← bSrc.sum_repr Ψ]
        simp only [bSrc.repr_apply_apply, sum_inner (𝕜 := ℂ), inner_sum (𝕜 := ℂ),
          inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ),
          orthonormal_iff_ite.mp bSrc.orthonormal]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    exact h1.trans h2.symm
  · intro MA Bop Cop PBop QCop hPB hQC
    let Msrc := TensorProduct.mapL (TensorProduct.mapL MA (TensorProduct.mapL Bop Cop))
      (ContinuousLinearMap.id ℂ ESpace)
    let Mtgt := TensorProduct.mapL MA
      (TensorProduct.mapL (TensorProduct.mapL PBop (ContinuousLinearMap.id ℂ ESpace)) QCop)
    have hΨ_rep : Ψ = ∑ p, ⟪bSrc p, Ψ⟫_ℂ • bSrc p := by
      conv_lhs => rw [← bSrc.sum_repr Ψ]
      simp_rw [bSrc.repr_apply_apply]
    have h1 :
        ⟪Ψ, Msrc Ψ⟫_ℂ =
          ∑ p₁, ∑ p₂, starRingEnd ℂ ⟪bSrc p₁, Ψ⟫_ℂ * ⟪bSrc p₂, Ψ⟫_ℂ *
            ⟪bSrc p₁, Msrc (bSrc p₂)⟫_ℂ := by
      have hM : Msrc Ψ = ∑ p₂, ⟪bSrc p₂, Ψ⟫_ℂ • Msrc (bSrc p₂) := by
        conv_lhs => rw [hΨ_rep, map_sum]
        refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
        rw [map_smul]
      rw [hM]
      nth_rw 1 [hΨ_rep]
      rw [sum_inner (𝕜 := ℂ) Finset.univ]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [inner_sum (𝕜 := ℂ) Finset.univ]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      exact (inner_smul_left (bSrc p₁) (⟪bSrc p₂, Ψ⟫_ℂ • Msrc (bSrc p₂)) ⟪bSrc p₁, Ψ⟫_ℂ).trans
        (by rw [inner_smul_right (bSrc p₁) (Msrc (bSrc p₂)) ⟪bSrc p₂, Ψ⟫_ℂ, mul_assoc])
    have h2 :
        ⟪Ψ', Mtgt Ψ'⟫_ℂ =
          ∑ p₁, ∑ p₂, starRingEnd ℂ ⟪bSrc p₁, Ψ⟫_ℂ * ⟪bSrc p₂, Ψ⟫_ℂ *
            ⟪embedFun p₁, Mtgt (embedFun p₂)⟫_ℂ := by
      have hM' : Mtgt Ψ' = ∑ p₂, ⟪bSrc p₂, Ψ⟫_ℂ • Mtgt (embedFun p₂) := by
        rw [hΨ'_eq, map_sum]
        refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
        rw [map_smul]
      rw [hΨ'_eq, hM', hsum_inner]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [hinner_sum]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      exact hsmul_inner _ _ _ _
    change ⟪Ψ, Msrc Ψ⟫_ℂ = ⟪Ψ', Mtgt Ψ'⟫_ℂ
    rw [h1, h2]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rcases p₁ with ⟨⟨a₁, ⟨b₁, c₁⟩⟩, e₁⟩
    rcases p₂ with ⟨⟨a₂, ⟨b₂, c₂⟩⟩, e₂⟩
    have hb1 : bSrc ((a₁, (b₁, c₁)), e₁) =
        ((eA a₁) ⊗ₜ[ℂ] (eB b₁ ⊗ₜ[ℂ] eC c₁)) ⊗ₜ[ℂ] eE e₁ := by
      dsimp only [bSrc]
      rw [OrthonormalBasis.tensorProduct_apply' (eA.tensorProduct (eB.tensorProduct eC)),
        OrthonormalBasis.tensorProduct_apply' eA, OrthonormalBasis.tensorProduct_apply' eB]
    have hb2 : bSrc ((a₂, (b₂, c₂)), e₂) =
        ((eA a₂) ⊗ₜ[ℂ] (eB b₂ ⊗ₜ[ℂ] eC c₂)) ⊗ₜ[ℂ] eE e₂ := by
      dsimp only [bSrc]
      rw [OrthonormalBasis.tensorProduct_apply' (eA.tensorProduct (eB.tensorProduct eC)),
        OrthonormalBasis.tensorProduct_apply' eA, OrthonormalBasis.tensorProduct_apply' eB]
    rw [hb1, hb2]
    exact congrArg (HMul.hMul _)
      (mapL_inner_tensor_ancilla Q H_B AncB ESpace H_C AncC MA Bop Cop PBop QCop
        ket0B ket0C hPB hQC (eA a₁) (eA a₂) (eB b₁) (eB b₂) (eC c₁) (eC c₂) (eE e₁) (eE e₂))

private lemma purePVM_reduction_from_dilations
    (H_B : Type u) (H_C : Type v) (H_B' : Type u) (H_C' : Type v)
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    [NormedAddCommGroup H_B'] [InnerProductSpace ℂ H_B'] [FiniteDimensional ℂ H_B']
    [NormedAddCommGroup H_C'] [InnerProductSpace ℂ H_C'] [FiniteDimensional ℂ H_C']
    (n k : ℕ)
    (ρ : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)))
    (B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
    (C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C))
    (Ψ' : QubitVec n ⊗[ℂ] (H_B' ⊗[ℂ] H_C'))
    (B' : BinSubspace n k → (Fin n → ZMod 2) → (H_B' →L[ℂ] H_B'))
    (C' : BinSubspace n k → (Fin n → ZMod 2) → (H_C' →L[ℂ] H_C'))
    (h1 : ⟪Ψ', Ψ'⟫_ℂ = 1)
    (h2 : ∀ W, IsPVMOn (cosetReps W.submodule) (B' W))
    (h3 : ∀ W, IsPVMOn (cosetReps (dualSubmodule W.submodule)) (C' W))
    (h4 : ∀ (W : BinSubspace n k) (x z : Fin n → ZMod 2),
      x ∈ cosetReps W.submodule → z ∈ cosetReps (dualSubmodule W.submodule) →
      (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))) ↑((TensorProduct.mapL
        (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
        (TensorProduct.mapL (B W x) (C W z))) ∘SL ρ) =
        ⟪Ψ', (TensorProduct.mapL
          (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
          (TensorProduct.mapL (B' W x) (C' W z))) Ψ'⟫_ℂ) :
    ∃ (H_B'' : Type u) (H_C'' : Type v)
      (_ : NormedAddCommGroup H_B'') (_ : InnerProductSpace ℂ H_B'')
      (_ : FiniteDimensional ℂ H_B'')
      (_ : NormedAddCommGroup H_C'') (_ : InnerProductSpace ℂ H_C'')
      (_ : FiniteDimensional ℂ H_C'')
      (Ψ'' : QubitVec n ⊗[ℂ] (H_B'' ⊗[ℂ] H_C''))
      (B'' : BinSubspace n k → (Fin n → ZMod 2) → (H_B'' →L[ℂ] H_B''))
      (C'' : BinSubspace n k → (Fin n → ZMod 2) → (H_C'' →L[ℂ] H_C'')),
      ‖Ψ''‖ = 1 ∧
      (∀ W, IsPVMOn (cosetReps W.submodule) (B'' W)) ∧
      (∀ W, IsPVMOn (cosetReps (dualSubmodule W.submodule)) (C'' W)) ∧
      extendedGameWinProb ρ B C = purePVMGameWinProb Ψ'' B'' C'' := by
  classical
  have h1norm : ‖Ψ'‖ = 1 := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) Ψ', h1]
    simp
  refine ⟨H_B', H_C', inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Ψ', B', C',
    h1norm, h2, h3, ?_⟩
  rw [extendedGameWinProb_def, purePVMGameWinProb_def]
  congr 1
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  exact congrArg Complex.re (h4 W x z hx hz)

private lemma exists_dilated_B_PVM {H_B : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    {n k dB m : ℕ} (hdB : 0 < dB) (hdB_eq : dB = 2 ^ (n - k))
    (B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
    (hB : ∀ W, IsPOVMOn (cosetReps W.submodule) (B W)) :
    ∃ (PB : (W : BinSubspace n k) → ↥(cosetReps W.submodule) →
        ((H_B ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) →L[ℂ] (H_B ⊗[ℂ] EuclideanSpace ℂ (Fin dB))))
      (B' : BinSubspace n k → (Fin n → ZMod 2) →
        (((H_B ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) ⊗[ℂ] EuclideanSpace ℂ (Fin m)) →L[ℂ]
          ((H_B ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) ⊗[ℂ] EuclideanSpace ℂ (Fin m)))),
      (∀ W, IsPVMOn (cosetReps W.submodule) (B' W)) ∧
      (∀ (W : BinSubspace n k) (x : Fin n → ZMod 2) (hx : x ∈ cosetReps W.submodule),
        B' W x =
          TensorProduct.mapL (PB W ⟨x, hx⟩) (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))) ∧
      (∀ (W : BinSubspace n k) (x : ↥(cosetReps W.submodule)) (ϕ₁ ϕ₂ : H_B),
        ⟪ϕ₁ ⊗ₜ[ℂ] ((EuclideanSpace.basisFun (Fin dB) ℂ) ⟨0, hdB⟩),
          PB W x (ϕ₂ ⊗ₜ[ℂ] ((EuclideanSpace.basisFun (Fin dB) ℂ) ⟨0, hdB⟩))⟫_ℂ =
          ⟪ϕ₁, B W x.1 ϕ₂⟫_ℂ) := by
  classical
  let AncB := EuclideanSpace ℂ (Fin dB)
  let ESpace := EuclideanSpace ℂ (Fin m)
  let H_B' := (H_B ⊗[ℂ] AncB) ⊗[ℂ] ESpace
  let ket0B := (EuclideanSpace.basisFun (Fin dB) ℂ) ⟨0, hdB⟩
  have hB_dil : ∀ W : BinSubspace n k,
      ∃ P : ↥(cosetReps W.submodule) → ((H_B ⊗[ℂ] AncB) →L[ℂ] (H_B ⊗[ℂ] AncB)),
        IsPVM P ∧
        ∀ (x : ↥(cosetReps W.submodule)) (ϕ₁ ϕ₂ : H_B),
          ⟪ϕ₁ ⊗ₜ[ℂ] ket0B, P x (ϕ₂ ⊗ₜ[ℂ] ket0B)⟫_ℂ = ⟪ϕ₁, B W x.1 ϕ₂⟫_ℂ := by
    intro W
    have hcard : Fintype.card ↥(cosetReps W.submodule) = dB := by
      rw [Fintype.card_coe, card_cosetReps, W.finrank_submodule, hdB_eq]
    let eW : ↥(cosetReps W.submodule) ≃ Fin dB := Fintype.equivFinOfCardEq hcard
    obtain ⟨U, hU_pvm, hU_exp⟩ := exists_unitary_naimark_dilation hdB eW (hB W).isPOVM_coe
    exact ⟨_, hU_pvm, hU_exp⟩
  choose PB hPB_pvm hPB_exp using hB_dil
  let B' : BinSubspace n k → (Fin n → ZMod 2) → (H_B' →L[ℂ] H_B') := fun W x ↦
    if hx : x ∈ cosetReps W.submodule then
      TensorProduct.mapL (PB W ⟨x, hx⟩) (ContinuousLinearMap.id ℂ ESpace)
    else 0
  refine ⟨PB, B', ?_, fun W x hx ↦ dite_eq_left hx, hPB_exp⟩
  intro W
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    dsimp only [B']
    rw [dite_eq_left hx]
    exact isStarProjection_mapL ((hPB_pvm W).1 ⟨x, hx⟩) (isStarProjection_id ESpace)
  · intro x hx x' hx' hne
    dsimp only [B']
    rw [dite_eq_left hx, dite_eq_left hx',
      ← TensorProduct.mapL_comp,
      (hPB_pvm W).2.1 ⟨x, hx⟩ ⟨x', hx'⟩ (fun h ↦ hne (congrArg Subtype.val h))]
    exact TensorProduct.mapL_zero_left
      ((ContinuousLinearMap.id ℂ ESpace).comp (ContinuousLinearMap.id ℂ ESpace))
  · have hsum1 :
        (∑ x ∈ cosetReps W.submodule, B' W x) =
          ∑ x : ↥(cosetReps W.submodule),
            TensorProduct.mapL (PB W x) (ContinuousLinearMap.id ℂ ESpace) := by
      rw [← Finset.sum_coe_sort (cosetReps W.submodule) (B' W)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [B']
      exact dite_eq_left x.2
    have hsum2 :
        (∑ x : ↥(cosetReps W.submodule),
          TensorProduct.mapL (PB W x) (ContinuousLinearMap.id ℂ ESpace)) =
          TensorProduct.mapL (∑ x : ↥(cosetReps W.submodule), PB W x)
            (ContinuousLinearMap.id ℂ ESpace) := by
      symm
      induction (Finset.univ : Finset ↥(cosetReps W.submodule)) using Finset.induction_on with
      | empty =>
        ext
        simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.mapL_add_left, ih]
    rw [hsum1, hsum2, (hPB_pvm W).2.2, TensorProduct.mapL_id_id]

private lemma exists_dilated_C_PVM {H_C : Type*}
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k dC : ℕ} (hkn : k ≤ n) (hdC : 0 < dC) (hdC_eq : dC = 2 ^ k)
    (C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C))
    (hC : ∀ W, IsPOVMOn (cosetReps (dualSubmodule W.submodule)) (C W)) :
    ∃ (QC : (W : BinSubspace n k) → ↥(cosetReps (dualSubmodule W.submodule)) →
        ((H_C ⊗[ℂ] EuclideanSpace ℂ (Fin dC)) →L[ℂ] (H_C ⊗[ℂ] EuclideanSpace ℂ (Fin dC))))
      (C' : BinSubspace n k → (Fin n → ZMod 2) →
        ((H_C ⊗[ℂ] EuclideanSpace ℂ (Fin dC)) →L[ℂ] (H_C ⊗[ℂ] EuclideanSpace ℂ (Fin dC)))),
      (∀ W, IsPVMOn (cosetReps (dualSubmodule W.submodule)) (C' W)) ∧
      (∀ (W : BinSubspace n k) (z : Fin n → ZMod 2)
        (hz : z ∈ cosetReps (dualSubmodule W.submodule)),
        C' W z = QC W ⟨z, hz⟩) ∧
      (∀ (W : BinSubspace n k) (z : ↥(cosetReps (dualSubmodule W.submodule))) (ψ₁ ψ₂ : H_C),
        ⟪ψ₁ ⊗ₜ[ℂ] ((EuclideanSpace.basisFun (Fin dC) ℂ) ⟨0, hdC⟩),
          QC W z (ψ₂ ⊗ₜ[ℂ] ((EuclideanSpace.basisFun (Fin dC) ℂ) ⟨0, hdC⟩))⟫_ℂ =
          ⟪ψ₁, C W z.1 ψ₂⟫_ℂ) := by
  classical
  let AncC := EuclideanSpace ℂ (Fin dC)
  let H_C' := H_C ⊗[ℂ] AncC
  let ket0C := (EuclideanSpace.basisFun (Fin dC) ℂ) ⟨0, hdC⟩
  have hC_dil : ∀ W : BinSubspace n k,
      ∃ Q : ↥(cosetReps (dualSubmodule W.submodule)) → ((H_C ⊗[ℂ] AncC) →L[ℂ] (H_C ⊗[ℂ] AncC)),
        IsPVM Q ∧
        ∀ (z : ↥(cosetReps (dualSubmodule W.submodule))) (ψ₁ ψ₂ : H_C),
          ⟪ψ₁ ⊗ₜ[ℂ] ket0C, Q z (ψ₂ ⊗ₜ[ℂ] ket0C)⟫_ℂ = ⟪ψ₁, C W z.1 ψ₂⟫_ℂ := by
    intro W
    have hcard : Fintype.card ↥(cosetReps (dualSubmodule W.submodule)) = dC := by
      rw [Fintype.card_coe, card_cosetReps_dual hkn W, hdC_eq]
    let eW : ↥(cosetReps (dualSubmodule W.submodule)) ≃ Fin dC := Fintype.equivFinOfCardEq hcard
    obtain ⟨U, hU_pvm, hU_exp⟩ := exists_unitary_naimark_dilation hdC eW (hC W).isPOVM_coe
    exact ⟨_, hU_pvm, hU_exp⟩
  choose QC hQC_pvm hQC_exp using hC_dil
  let C' : BinSubspace n k → (Fin n → ZMod 2) → (H_C' →L[ℂ] H_C') := fun W z ↦
    if hz : z ∈ cosetReps (dualSubmodule W.submodule) then QC W ⟨z, hz⟩ else 0
  refine ⟨QC, C', ?_, fun W z hz ↦ dite_eq_left hz, hQC_exp⟩
  intro W
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    dsimp only [C']
    rw [dite_eq_left hz]
    exact (hQC_pvm W).1 ⟨z, hz⟩
  · intro z hz z' hz' hne
    dsimp only [C']
    rw [dite_eq_left hz, dite_eq_left hz']
    exact (hQC_pvm W).2.1 ⟨z, hz⟩ ⟨z', hz'⟩ (fun h ↦ hne (congrArg Subtype.val h))
  · have hsum1 :
        (∑ z ∈ cosetReps (dualSubmodule W.submodule), C' W z) =
          ∑ z : ↥(cosetReps (dualSubmodule W.submodule)), QC W z := by
      rw [← Finset.sum_coe_sort (cosetReps (dualSubmodule W.submodule)) (C' W)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [C']
      exact dite_eq_left z.2
    rw [hsum1, (hQC_pvm W).2.2]

private lemma purePVM_embed_and_reduce
    (H_B : Type u) (H_C : Type v) (AncB AncC ESpace : Type)
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    [NormedAddCommGroup AncB] [InnerProductSpace ℂ AncB] [FiniteDimensional ℂ AncB]
    [NormedAddCommGroup AncC] [InnerProductSpace ℂ AncC] [FiniteDimensional ℂ AncC]
    [NormedAddCommGroup ESpace] [InnerProductSpace ℂ ESpace] [FiniteDimensional ℂ ESpace]
    (n k : ℕ) (ket0B : AncB) (ket0C : AncC) (hket0B : ‖ket0B‖ = 1) (hket0C : ‖ket0C‖ = 1)
    (ρ : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)))
    (B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
    (C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C))
    (PB : (W : BinSubspace n k) → ↥(cosetReps W.submodule) →
      ((H_B ⊗[ℂ] AncB) →L[ℂ] (H_B ⊗[ℂ] AncB)))
    (B' : BinSubspace n k → (Fin n → ZMod 2) →
      (((H_B ⊗[ℂ] AncB) ⊗[ℂ] ESpace) →L[ℂ] ((H_B ⊗[ℂ] AncB) ⊗[ℂ] ESpace)))
    (hB'_pvm : ∀ W, IsPVMOn (cosetReps W.submodule) (B' W))
    (hB'_eq : ∀ (W : BinSubspace n k) (x : Fin n → ZMod 2) (hx : x ∈ cosetReps W.submodule),
      B' W x = TensorProduct.mapL (PB W ⟨x, hx⟩) (ContinuousLinearMap.id ℂ ESpace))
    (hPB_exp : ∀ (W : BinSubspace n k) (x : ↥(cosetReps W.submodule)) (ϕ₁ ϕ₂ : H_B),
      ⟪ϕ₁ ⊗ₜ[ℂ] ket0B, PB W x (ϕ₂ ⊗ₜ[ℂ] ket0B)⟫_ℂ = ⟪ϕ₁, B W x.1 ϕ₂⟫_ℂ)
    (QC : (W : BinSubspace n k) → ↥(cosetReps (dualSubmodule W.submodule)) →
      ((H_C ⊗[ℂ] AncC) →L[ℂ] (H_C ⊗[ℂ] AncC)))
    (C' : BinSubspace n k → (Fin n → ZMod 2) →
      ((H_C ⊗[ℂ] AncC) →L[ℂ] (H_C ⊗[ℂ] AncC)))
    (hC'_pvm : ∀ W, IsPVMOn (cosetReps (dualSubmodule W.submodule)) (C' W))
    (hC'_eq : ∀ (W : BinSubspace n k) (z : Fin n → ZMod 2)
      (hz : z ∈ cosetReps (dualSubmodule W.submodule)), C' W z = QC W ⟨z, hz⟩)
    (hQC_exp : ∀ (W : BinSubspace n k) (z : ↥(cosetReps (dualSubmodule W.submodule))) (ψ₁ ψ₂ : H_C),
      ⟪ψ₁ ⊗ₜ[ℂ] ket0C, QC W z (ψ₂ ⊗ₜ[ℂ] ket0C)⟫_ℂ = ⟪ψ₁, C W z.1 ψ₂⟫_ℂ)
    (Ψ : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) ⊗[ℂ] ESpace)
    (hΨ_norm : ‖Ψ‖ = 1)
    (hΨ_exp : ∀ M : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)),
      LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) (M ∘SL ρ).toLinearMap =
        ⟪Ψ, (TensorProduct.mapL M (ContinuousLinearMap.id ℂ ESpace)) Ψ⟫_ℂ) :
    ∃ (H_B' : Type u) (H_C' : Type v)
      (_ : NormedAddCommGroup H_B') (_ : InnerProductSpace ℂ H_B') (_ : FiniteDimensional ℂ H_B')
      (_ : NormedAddCommGroup H_C') (_ : InnerProductSpace ℂ H_C') (_ : FiniteDimensional ℂ H_C')
      (Ψ' : QubitVec n ⊗[ℂ] (H_B' ⊗[ℂ] H_C'))
      (B' : BinSubspace n k → (Fin n → ZMod 2) → (H_B' →L[ℂ] H_B'))
      (C' : BinSubspace n k → (Fin n → ZMod 2) → (H_C' →L[ℂ] H_C')),
      ‖Ψ'‖ = 1 ∧
      (∀ W, IsPVMOn (cosetReps W.submodule) (B' W)) ∧
      (∀ W, IsPVMOn (cosetReps (dualSubmodule W.submodule)) (C' W)) ∧
      extendedGameWinProb ρ B C = purePVMGameWinProb Ψ' B' C' := by
  classical
  obtain ⟨Ψ', hΨ'_inner_eq, hΨ'_exp⟩ := exists_naimarkEmbedVec (QubitVec n) H_B AncB ESpace H_C AncC
    (compBasis n) (stdOrthonormalBasis ℂ H_B) (stdOrthonormalBasis ℂ H_C)
    (stdOrthonormalBasis ℂ ESpace) ket0B ket0C hket0B hket0C Ψ
  have hΨ_inner : ⟪Ψ, Ψ⟫_ℂ = 1 := by
    have h : ⟪Ψ, Ψ⟫_ℂ = (‖Ψ‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K Ψ
    rw [h, hΨ_norm, Complex.ofReal_one, one_pow]
  refine purePVM_reduction_from_dilations H_B H_C ((H_B ⊗[ℂ] AncB) ⊗[ℂ] ESpace) (H_C ⊗[ℂ] AncC)
    n k ρ B C Ψ' B' C' (hΨ'_inner_eq.trans hΨ_inner) hB'_pvm hC'_pvm ?_
  intro W x z hx hz
  rw [hB'_eq W x hx, hC'_eq W z hz, hΨ_exp (TensorProduct.mapL
    (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
    (TensorProduct.mapL (B W x) (C W z)))]
  exact hΨ'_exp (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
    (B W x) (C W z) (PB W ⟨x, hx⟩) (QC W ⟨z, hz⟩) (hPB_exp W ⟨x, hx⟩) (hQC_exp W ⟨z, hz⟩)

private lemma extendedGameWinProb_eq_purePVMGameWinProb_aux {H_B : Type u} {H_C : Type v}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k dB dC m : ℕ} (hkn : k ≤ n)
    (hdB : 0 < dB) (hdC : 0 < dC) (hdB_eq : dB = 2 ^ (n - k)) (hdC_eq : dC = 2 ^ k)
    (ρ : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)))
    (B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
    (hB : ∀ W, IsPOVMOn (cosetReps W.submodule) (B W))
    (C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C))
    (hC : ∀ W, IsPOVMOn (cosetReps (dualSubmodule W.submodule)) (C W))
    (Ψ : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) ⊗[ℂ] EuclideanSpace ℂ (Fin m))
    (hΨ_norm : ‖Ψ‖ = 1)
    (hΨ_exp : ∀ M : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)),
      LinearMap.trace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) (M ∘SL ρ).toLinearMap =
        ⟪Ψ, (TensorProduct.mapL M (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))) Ψ⟫_ℂ) :
    ∃ (H_B' : Type u) (H_C' : Type v)
      (_ : NormedAddCommGroup H_B') (_ : InnerProductSpace ℂ H_B') (_ : FiniteDimensional ℂ H_B')
      (_ : NormedAddCommGroup H_C') (_ : InnerProductSpace ℂ H_C') (_ : FiniteDimensional ℂ H_C')
      (Ψ' : QubitVec n ⊗[ℂ] (H_B' ⊗[ℂ] H_C'))
      (B' : BinSubspace n k → (Fin n → ZMod 2) → (H_B' →L[ℂ] H_B'))
      (C' : BinSubspace n k → (Fin n → ZMod 2) → (H_C' →L[ℂ] H_C')),
      ‖Ψ'‖ = 1 ∧
      (∀ W, IsPVMOn (cosetReps W.submodule) (B' W)) ∧
      (∀ W, IsPVMOn (cosetReps (dualSubmodule W.submodule)) (C' W)) ∧
      extendedGameWinProb ρ B C = purePVMGameWinProb Ψ' B' C' := by
  classical
  let eAncB := EuclideanSpace.basisFun (Fin dB) ℂ
  let eAncC := EuclideanSpace.basisFun (Fin dC) ℂ
  let ket0B := eAncB ⟨0, hdB⟩
  let ket0C := eAncC ⟨0, hdC⟩
  let AncB := EuclideanSpace ℂ (Fin dB)
  let AncC := EuclideanSpace ℂ (Fin dC)
  let ESpace := EuclideanSpace ℂ (Fin m)
  obtain ⟨PB, B', hB'_pvm, hB'_eq, hPB_exp⟩ :=
    exists_dilated_B_PVM (m := m) hdB hdB_eq B hB
  obtain ⟨QC, C', hC'_pvm, hC'_eq, hQC_exp⟩ :=
    exists_dilated_C_PVM hkn hdC hdC_eq C hC
  exact purePVM_embed_and_reduce H_B H_C AncB AncC ESpace n k ket0B ket0C
    (eAncB.orthonormal.norm_eq_one _) (eAncC.orthonormal.norm_eq_one _)
    ρ B C PB B' hB'_pvm hB'_eq hPB_exp QC C' hC'_pvm hC'_eq hQC_exp Ψ hΨ_norm hΨ_exp

/-- Purification and Naimark dilation reduction: every extended non-local game strategy with
density operator $\rho$ and POVM families $B, C$ attains the exact same winning probability as a
pure unit state $\ket{\Psi'}$ (`‖Ψ'‖ = 1`) and PVM families $B', C'$. -/
theorem extendedGameWinProb_eq_purePVMGameWinProb {H_B : Type u} {H_C : Type v}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (hkn : k ≤ n)
    {ρ : (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))}
    (hρ : IsDensityOp ρ)
    {B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B)}
    (hB : ∀ W, IsPOVMOn (cosetReps W.submodule) (B W))
    {C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)}
    (hC : ∀ W, IsPOVMOn (cosetReps (dualSubmodule W.submodule)) (C W)) :
    ∃ (H_B' : Type u) (H_C' : Type v)
      (_ : NormedAddCommGroup H_B') (_ : InnerProductSpace ℂ H_B') (_ : FiniteDimensional ℂ H_B')
      (_ : NormedAddCommGroup H_C') (_ : InnerProductSpace ℂ H_C') (_ : FiniteDimensional ℂ H_C')
      (Ψ' : QubitVec n ⊗[ℂ] (H_B' ⊗[ℂ] H_C'))
      (B' : BinSubspace n k → (Fin n → ZMod 2) → (H_B' →L[ℂ] H_B'))
      (C' : BinSubspace n k → (Fin n → ZMod 2) → (H_C' →L[ℂ] H_C')),
      ‖Ψ'‖ = 1 ∧
      (∀ W, IsPVMOn (cosetReps W.submodule) (B' W)) ∧
      (∀ W, IsPVMOn (cosetReps (dualSubmodule W.submodule)) (C' W)) ∧
      extendedGameWinProb ρ B C = purePVMGameWinProb Ψ' B' C' := by
  classical
  obtain ⟨m, Ψ, hΨ_norm, hΨ_exp⟩ := exists_purification hρ
  exact extendedGameWinProb_eq_purePVMGameWinProb_aux hkn
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) rfl rfl
    ρ B hB C hC Ψ hΨ_norm hΨ_exp

end GameDefinitionAndReduction

end Papers.arxiv_2501_17736
