module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Herrera, U. A. Rozikov, M. V. Velasco,
   "Ising Models with Hidden Markov Structure: Applications to Probabilistic Inference in
   Machine Learning", arXiv:2504.13927 (v2), https://arxiv.org/abs/2504.13927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13927.AsymmetricChannels
public import Papers.arxiv_2504_13927.Compatibility

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary-Law Tree Recursion Equations and Translation-Invariant SGMs

This module formalizes Theorem 1 (`\label{ep}`, `\label{p***}`–`\label{zt}`) and the construction
of translation-invariant splitting Gibbs measures on the Cayley tree $\Gamma^k$ from Sections 3–4
of F. Herrera, U. A. Rozikov, and M. V. Velasco, *Ising Models with Hidden Markov Structure:
Applications to Probabilistic Inference in Machine Learning* (`arXiv:2504.13927v2`):

1. **Tree recursion characterization (`channelParamA`, `channelParamB`, `channelParamC`,
   `boundaryRatio`, `SatisfiesCompatibilityEqAt`, `areMeasuresCompatibleAt_iff`,
   `areMeasuresCompatible_iff`, `areMeasuresCompatible_from_one_iff`)**: equivalence between
   marginal compatibility of $\mu_{n+1} \to \mu_n$ and the nonlinear boundary-law recursion
   equations (\ref{p***})–(\ref{zu}) on $W_n$ (Theorem 1).
2. **Translation-invariant SGMs on $\Gamma^k$ (`tiBoundaryField`, `tiBoundaryField_compatible`,
   `tiSplittingGibbsMeasure`, `tiSplittingGibbsMeasure_ne_of_ne`)**: construction of a distinct
   splitting Gibbs measure on `cayleyTreeGraph k` from every positive solution of `IsTIFixedPoint`.

## Main declarations

* `Papers.arxiv_2504_13927.channelParamA`, `Papers.arxiv_2504_13927.channelParamB`,
  `Papers.arxiv_2504_13927.channelParamC`, `Papers.arxiv_2504_13927.boundaryRatio`,
  `Papers.arxiv_2504_13927.SatisfiesCompatibilityEqAt`,
  `Papers.arxiv_2504_13927.areMeasuresCompatibleAt_iff`,
  `Papers.arxiv_2504_13927.areMeasuresCompatible_iff`,
  `Papers.arxiv_2504_13927.areMeasuresCompatible_from_one_iff`.
* `Papers.arxiv_2504_13927.tiBoundaryField`,
  `Papers.arxiv_2504_13927.tiBoundaryField_compatible`,
  `Papers.arxiv_2504_13927.tiSplittingGibbsMeasure`,
  `Papers.arxiv_2504_13927.tiSplittingGibbsMeasure_ne_of_ne`.

## Source correspondence

Compiled source `HRV-GibbsML-revised.tex` (`arXiv:2504.13927v2`,
Section 3 and Section 4 setup):
* Theorem 1 (`\label{ep}`, lines 254–326):
  `SatisfiesCompatibilityEqAt`, `areMeasuresCompatibleAt_iff`, `areMeasuresCompatible_iff`,
  `areMeasuresCompatible_from_one_iff`.
* Translation-invariant boundary fields (`\label{ze}`, lines 337–354):
  `tiBoundaryField`, `tiBoundaryField_compatible`, `tiSplittingGibbsMeasure`,
  `tiSplittingGibbsMeasure_ne_of_ne`.

## Formalization Notes

1. In Theorem 1 (line 256), compatibility of $\mu_n$ for all $n \ge 1$ requires
   (\ref{p***})–(\ref{zu}) at every $x \in V$ including the root $x_0$ (proven in
   `areMeasuresCompatible_iff`), whereas $x \in V \setminus \{x_0\}$ characterizes compatibility
   for $n \ge 2$ (`areMeasuresCompatible_from_one_iff`).
2. In Theorem 1 (lines 272–273), the definitions of $a$ and $b$ have $p(-1 \mid 1)$ and
   $p(1 \mid -1)$ swapped relative to the weights of $z_{-1, 1, y}$ and $z_{1, -1, y}$;
   `channelParamA` and `channelParamB` record the exact coefficients matching
   (\ref{p***})–(\ref{zu}).
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13927

open Finset MeasureTheory SimpleGraph ProbabilityTheory

section CompatibilityRecursionEquations

variable {V : Type*} {G : SimpleGraph V}

/-- Channel parameter $a = \exp[\beta(p(1 \mid -1) - p(-1 \mid -1))]$ weighting $z_{-1, 1, y}$. -/
noncomputable def channelParamA (β : ℝ) (p : Bool → Bool → ℝ) : ℝ :=
  Real.exp (β * (p false true - p false false))

/-- Definitional unfolding of `channelParamA`. -/
theorem channelParamA_def (β : ℝ) (p : Bool → Bool → ℝ) :
    channelParamA β p = Real.exp (β * (p false true - p false false)) :=
  rfl

/-- Channel parameter $b = \exp[\beta(p(-1 \mid 1) - p(-1 \mid -1))]$ weighting $z_{1, -1, y}$. -/
noncomputable def channelParamB (β : ℝ) (p : Bool → Bool → ℝ) : ℝ :=
  Real.exp (β * (p true false - p false false))

/-- Definitional unfolding of `channelParamB`. -/
theorem channelParamB_def (β : ℝ) (p : Bool → Bool → ℝ) :
    channelParamB β p = Real.exp (β * (p true false - p false false)) :=
  rfl

/-- Channel parameter $c = \exp[\beta(p(1 \mid 1) - p(-1 \mid -1))]$ weighting $z_{1, 1, y}$. -/
noncomputable def channelParamC (β : ℝ) (p : Bool → Bool → ℝ) : ℝ :=
  Real.exp (β * (p true true - p false false))

/-- Definitional unfolding of `channelParamC`. -/
theorem channelParamC_def (β : ℝ) (p : Bool → Bool → ℝ) :
    channelParamC β p = Real.exp (β * (p true true - p false false)) :=
  rfl

/-- Boundary-law ratio $z_{\epsilon, \delta, x} = \exp(h_{\epsilon, \delta, x} - h_{-1, -1, x})$. -/
noncomputable def boundaryRatio (h : V → Bool → Bool → ℝ) (x : V) (ε δ : Bool) : ℝ :=
  Real.exp (h x ε δ - h x false false)

/-- Definitional unfolding of `boundaryRatio`. -/
theorem boundaryRatio_def (h : V → Bool → Bool → ℝ) (x : V) (ε δ : Bool) :
    boundaryRatio h x ε δ = Real.exp (h x ε δ - h x false false) :=
  rfl

@[simp]
theorem boundaryRatio_false_false (h : V → Bool → Bool → ℝ) (x : V) :
    boundaryRatio h x false false = 1 := by
  simp [boundaryRatio]

theorem boundaryRatio_pos (h : V → Bool → Bool → ℝ) (x : V) (ε δ : Bool) :
    0 < boundaryRatio h x ε δ :=
  Real.exp_pos _

/-- Nonlinear tree compatibility system (\ref{p***})–(\ref{zu}) at vertex $x \in V$ for
$\theta = \exp(2 J \beta)$ and channel ratios $(a, b, c)$. -/
def SatisfiesCompatibilityEqAt (hG : G.IsTree) [G.LocallyFinite]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (x : V) : Prop :=
  let θ : ℝ := Real.exp (2 * J * β)
  let a : ℝ := channelParamA β p
  let b : ℝ := channelParamB β p
  let c : ℝ := channelParamC β p
  boundaryRatio h x false true =
    ∏ y ∈ directSuccessors hG x₀ x,
      (θ + a * boundaryRatio h y false true + b * boundaryRatio h y true false +
        θ⁻¹ * c * boundaryRatio h y true true) /
      tiDenom θ (a * boundaryRatio h y false true) (b * boundaryRatio h y true false)
        (c * boundaryRatio h y true true) ∧
  boundaryRatio h x true false =
    ∏ y ∈ directSuccessors hG x₀ x,
      (θ⁻¹ + a * boundaryRatio h y false true + b * boundaryRatio h y true false +
        θ * c * boundaryRatio h y true true) /
      tiDenom θ (a * boundaryRatio h y false true) (b * boundaryRatio h y true false)
        (c * boundaryRatio h y true true) ∧
  boundaryRatio h x true true =
    ∏ y ∈ directSuccessors hG x₀ x,
      (1 + θ⁻¹ * a * boundaryRatio h y false true + θ * b * boundaryRatio h y true false +
        c * boundaryRatio h y true true) /
      tiDenom θ (a * boundaryRatio h y false true) (b * boundaryRatio h y true false)
        (c * boundaryRatio h y true true)

/-- Definitional unfolding of `SatisfiesCompatibilityEqAt`. -/
theorem satisfiesCompatibilityEqAt_def (hG : G.IsTree) [G.LocallyFinite]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (x : V) :
    SatisfiesCompatibilityEqAt hG x₀ β J p h x ↔
      (let θ : ℝ := Real.exp (2 * J * β)
      let a : ℝ := channelParamA β p
      let b : ℝ := channelParamB β p
      let c : ℝ := channelParamC β p
      boundaryRatio h x false true =
        ∏ y ∈ directSuccessors hG x₀ x,
          (θ + a * boundaryRatio h y false true + b * boundaryRatio h y true false +
            θ⁻¹ * c * boundaryRatio h y true true) /
          tiDenom θ (a * boundaryRatio h y false true) (b * boundaryRatio h y true false)
            (c * boundaryRatio h y true true) ∧
      boundaryRatio h x true false =
        ∏ y ∈ directSuccessors hG x₀ x,
          (θ⁻¹ + a * boundaryRatio h y false true + b * boundaryRatio h y true false +
            θ * c * boundaryRatio h y true true) /
          tiDenom θ (a * boundaryRatio h y false true) (b * boundaryRatio h y true false)
            (c * boundaryRatio h y true true) ∧
      boundaryRatio h x true true =
        ∏ y ∈ directSuccessors hG x₀ x,
          (1 + θ⁻¹ * a * boundaryRatio h y false true + θ * b * boundaryRatio h y true false +
            c * boundaryRatio h y true true) /
          tiDenom θ (a * boundaryRatio h y false true) (b * boundaryRatio h y true false)
            (c * boundaryRatio h y true true)) :=
  Iff.rfl

private noncomputable def edgeStepWeight (β J : ℝ) (p : Bool → Bool → ℝ)
    (h : V → Bool → Bool → ℝ) (ε δ : Bool) (y : V) (j u : Bool) : ℝ :=
  Real.exp (J * β * (isingSpin ε * isingSpin j - isingSpin δ * isingSpin u) +
    β * p j u + h y j u)

private lemma edgeStepWeight_pos (β J : ℝ) (p : Bool → Bool → ℝ)
    (h : V → Bool → Bool → ℝ) (ε δ : Bool) (y : V) (j u : Bool) :
    0 < edgeStepWeight β J p h ε δ y j u :=
  Real.exp_pos _

private noncomputable def edgeStepSum (β J : ℝ) (p : Bool → Bool → ℝ)
    (h : V → Bool → Bool → ℝ) (ε δ : Bool) (y : V) : ℝ :=
  ∑ ju : Bool × Bool, edgeStepWeight β J p h ε δ y ju.1 ju.2

private lemma edgeStepSum_pos (β J : ℝ) (p : Bool → Bool → ℝ)
    (h : V → Bool → Bool → ℝ) (ε δ : Bool) (y : V) :
    0 < edgeStepSum β J p h ε δ y :=
  Finset.sum_pos (fun ju _ ↦ edgeStepWeight_pos β J p h ε δ y ju.1 ju.2) Finset.univ_nonempty

private lemma edgeStepSum_div_false_false (β J : ℝ) (p : Bool → Bool → ℝ)
    (h : V → Bool → Bool → ℝ) (y : V) (ε δ : Bool) :
    let θ : ℝ := Real.exp (2 * J * β)
    let a : ℝ := channelParamA β p
    let b : ℝ := channelParamB β p
    let c : ℝ := channelParamC β p
    let D : ℝ := tiDenom θ (a * boundaryRatio h y false true)
      (b * boundaryRatio h y true false) (c * boundaryRatio h y true true)
    edgeStepSum β J p h ε δ y / edgeStepSum β J p h false false y =
      match ε, δ with
      | false, false => 1
      | false, true =>
          (θ + a * boundaryRatio h y false true + b * boundaryRatio h y true false +
            θ⁻¹ * c * boundaryRatio h y true true) / D
      | true, false =>
          (θ⁻¹ + a * boundaryRatio h y false true + b * boundaryRatio h y true false +
            θ * c * boundaryRatio h y true true) / D
      | true, true =>
          (1 + θ⁻¹ * a * boundaryRatio h y false true + θ * b * boundaryRatio h y true false +
            c * boundaryRatio h y true true) / D := by
  dsimp only
  set θ : ℝ := Real.exp (2 * J * β)
  set a : ℝ := channelParamA β p
  set b : ℝ := channelParamB β p
  set c : ℝ := channelParamC β p
  set z₀₁ : ℝ := boundaryRatio h y false true
  set z₁₀ : ℝ := boundaryRatio h y true false
  set z₁₁ : ℝ := boundaryRatio h y true true
  set w₀ : ℝ := edgeStepWeight β J p h false false y false false
  have hw₀ : 0 < w₀ := edgeStepWeight_pos β J p h false false y false false
  have hθ_inv : θ⁻¹ = Real.exp (-(2 * J * β)) := (Real.exp_neg (2 * J * β)).symm
  have hterm :
      ∀ (ε' δ' j u : Bool),
        edgeStepWeight β J p h ε' δ' y j u =
          w₀ * Real.exp (J * β * (isingSpin ε' * isingSpin j - isingSpin δ' * isingSpin u)) *
          Real.exp (β * (p j u - p false false)) *
          Real.exp (h y j u - h y false false) := by
    intro ε' δ' j u
    simp only [edgeStepWeight, w₀, isingSpin_false, ← Real.exp_add]
    congr 1
    ring
  have hff : edgeStepSum β J p h false false y = w₀ * tiDenom θ (a * z₀₁) (b * z₁₀) (c * z₁₁) := by
    simp only [edgeStepSum, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hterm false false false false, hterm false false false true,
      hterm false false true false, hterm false false true true]
    simp only [isingSpin_false, isingSpin_true]
    have h00 : Real.exp (J * β * (-1 * -1 - -1 * -1)) = 1 := by
      have he : J * β * (-1 * -1 - -1 * -1) = 0 := by ring
      rw [he, Real.exp_zero]
    have h01 : Real.exp (J * β * (-1 * -1 - -1 * 1)) = θ := by
      dsimp [θ]
      congr 1
      ring
    have h10 : Real.exp (J * β * (-1 * 1 - -1 * -1)) = θ⁻¹ := by
      rw [hθ_inv]
      congr 1
      ring
    have h11 : Real.exp (J * β * (-1 * 1 - -1 * 1)) = 1 := by
      have he : J * β * (-1 * 1 - -1 * 1) = 0 := by ring
      rw [he, Real.exp_zero]
    rw [h00, h01, h10, h11]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    dsimp only [a, b, c, z₀₁, z₁₀, z₁₁, channelParamA, channelParamB, channelParamC,
      boundaryRatio]
    rw [tiDenom_def]
    ring
  cases ε <;> cases δ
  · exact div_self (edgeStepSum_pos β J p h false false y).ne'
  · have hft :
        edgeStepSum β J p h false true y =
          w₀ * (θ + a * z₀₁ + b * z₁₀ + θ⁻¹ * c * z₁₁) := by
      simp only [edgeStepSum, Fintype.sum_prod_type, Fintype.sum_bool]
      rw [hterm false true false false, hterm false true false true,
        hterm false true true false, hterm false true true true]
      simp only [isingSpin_false, isingSpin_true]
      have h00 : Real.exp (J * β * (-1 * -1 - 1 * -1)) = θ := by
        dsimp [θ]
        congr 1
        ring
      have h01 : Real.exp (J * β * (-1 * -1 - 1 * 1)) = 1 := by
        have he : J * β * (-1 * -1 - 1 * 1) = 0 := by ring
        rw [he, Real.exp_zero]
      have h10 : Real.exp (J * β * (-1 * 1 - 1 * -1)) = 1 := by
        have he : J * β * (-1 * 1 - 1 * -1) = 0 := by ring
        rw [he, Real.exp_zero]
      have h11 : Real.exp (J * β * (-1 * 1 - 1 * 1)) = θ⁻¹ := by
        rw [hθ_inv]
        congr 1
        ring
      rw [h00, h01, h10, h11]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      dsimp only [a, b, c, z₀₁, z₁₀, z₁₁, channelParamA, channelParamB, channelParamC,
        boundaryRatio]
      ring
    rw [hft, hff, mul_div_mul_left _ _ hw₀.ne']
  · have htf :
        edgeStepSum β J p h true false y =
          w₀ * (θ⁻¹ + a * z₀₁ + b * z₁₀ + θ * c * z₁₁) := by
      simp only [edgeStepSum, Fintype.sum_prod_type, Fintype.sum_bool]
      rw [hterm true false false false, hterm true false false true,
        hterm true false true false, hterm true false true true]
      simp only [isingSpin_false, isingSpin_true]
      have h00 : Real.exp (J * β * (1 * -1 - -1 * -1)) = θ⁻¹ := by
        rw [hθ_inv]
        congr 1
        ring
      have h01 : Real.exp (J * β * (1 * -1 - -1 * 1)) = 1 := by
        have he : J * β * (1 * -1 - -1 * 1) = 0 := by ring
        rw [he, Real.exp_zero]
      have h10 : Real.exp (J * β * (1 * 1 - -1 * -1)) = 1 := by
        have he : J * β * (1 * 1 - -1 * -1) = 0 := by ring
        rw [he, Real.exp_zero]
      have h11 : Real.exp (J * β * (1 * 1 - -1 * 1)) = θ := by
        dsimp [θ]
        congr 1
        ring
      rw [h00, h01, h10, h11]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      dsimp only [a, b, c, z₀₁, z₁₀, z₁₁, channelParamA, channelParamB, channelParamC,
        boundaryRatio]
      ring
    rw [htf, hff, mul_div_mul_left _ _ hw₀.ne']
  · have htt :
        edgeStepSum β J p h true true y =
          w₀ * (1 + θ⁻¹ * a * z₀₁ + θ * b * z₁₀ + c * z₁₁) := by
      simp only [edgeStepSum, Fintype.sum_prod_type, Fintype.sum_bool]
      rw [hterm true true false false, hterm true true false true,
        hterm true true true false, hterm true true true true]
      simp only [isingSpin_false, isingSpin_true]
      have h00 : Real.exp (J * β * (1 * -1 - 1 * -1)) = 1 := by
        have he : J * β * (1 * -1 - 1 * -1) = 0 := by ring
        rw [he, Real.exp_zero]
      have h01 : Real.exp (J * β * (1 * -1 - 1 * 1)) = θ⁻¹ := by
        rw [hθ_inv]
        congr 1
        ring
      have h10 : Real.exp (J * β * (1 * 1 - 1 * -1)) = θ := by
        dsimp [θ]
        congr 1
        ring
      have h11 : Real.exp (J * β * (1 * 1 - 1 * 1)) = 1 := by
        have he : J * β * (1 * 1 - 1 * 1) = 0 := by ring
        rw [he, Real.exp_zero]
      rw [h00, h01, h10, h11]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      dsimp only [a, b, c, z₀₁, z₁₀, z₁₁, channelParamA, channelParamB, channelParamC,
        boundaryRatio]
      ring
    rw [htt, hff, mul_div_mul_left _ _ hw₀.ne']

private lemma sum_extendBallSucc_weight (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) :
    (∑ ext : (boundarySphere hG x₀ (n + 1) → Bool) × (boundarySphere hG x₀ (n + 1) → Bool),
      finiteVolumeWeight hG x₀ β J p h (n + 1)
        (extendBallSucc hG x₀ n s ext.1) (extendBallSucc hG x₀ n σ ext.2)) =
      Real.exp (-β * bilayerHamiltonian hG x₀ J p n s σ) *
        ∏ x : boundarySphere hG x₀ n,
          ∏ y ∈ directSuccessors hG x₀ x.1,
            edgeStepSum β J p h
              (s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)
              (σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩) y := by
  classical
  have hweight_fac :
      ∀ ext : (boundarySphere hG x₀ (n + 1) → Bool) × (boundarySphere hG x₀ (n + 1) → Bool),
        finiteVolumeWeight hG x₀ β J p h (n + 1)
          (extendBallSucc hG x₀ n s ext.1) (extendBallSucc hG x₀ n σ ext.2) =
        Real.exp (-β * bilayerHamiltonian hG x₀ J p n s σ) *
          ∏ x : boundarySphere hG x₀ n,
            ∏ y ∈ (directSuccessors hG x₀ x.1).attach,
              edgeStepWeight β J p h
                (s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)
                (σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩) y.1
                (ext.1 ⟨y.1, by
                  rw [boundarySphere_succ_eq_biUnion]
                  exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩)
                (ext.2 ⟨y.1, by
                  rw [boundarySphere_succ_eq_biUnion]
                  exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩) := by
    intro ext
    rw [finiteVolumeWeight_def]
    rw [bilayerHamiltonian_succ, restrictBallSucc_extendBallSucc, restrictBallSucc_extendBallSucc]
    have hsum_w :
        ((∑ y ∈ boundarySphere hG x₀ (n + 1),
          if hy : y ∈ volumeBall hG x₀ (n + 1) then
            h y (extendBallSucc hG x₀ n s ext.1 ⟨y, hy⟩) (extendBallSucc hG x₀ n σ ext.2 ⟨y, hy⟩)
          else 0) +
        β * ∑ y ∈ boundarySphere hG x₀ (n + 1),
          if hy : y ∈ volumeBall hG x₀ (n + 1) then
            p (extendBallSucc hG x₀ n s ext.1 ⟨y, hy⟩) (extendBallSucc hG x₀ n σ ext.2 ⟨y, hy⟩)
          else 0) =
        ∑ x : boundarySphere hG x₀ n,
          ∑ y ∈ (directSuccessors hG x₀ x.1).attach,
            (β * p
                (ext.1 ⟨y.1, by
                  rw [boundarySphere_succ_eq_biUnion]
                  exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩)
                (ext.2 ⟨y.1, by
                  rw [boundarySphere_succ_eq_biUnion]
                  exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩) +
              h y.1
                (ext.1 ⟨y.1, by
                  rw [boundarySphere_succ_eq_biUnion]
                  exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩)
                (ext.2 ⟨y.1, by
                  rw [boundarySphere_succ_eq_biUnion]
                  exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.sum_congr (boundarySphere_succ_eq_biUnion hG x₀ n) (fun _ _ ↦ rfl),
        Finset.sum_biUnion (pairwiseDisjoint_directSuccessors hG x₀ n),
        ← Finset.sum_coe_sort (boundarySphere hG x₀ n)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_attach (s := directSuccessors hG x₀ x.1)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hyW : y.1 ∈ boundarySphere hG x₀ (n + 1) := by
        rw [boundarySphere_succ_eq_biUnion]
        exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩
      have hyV : y.1 ∈ volumeBall hG x₀ (n + 1) :=
        boundarySphere_subset_volumeBall hG x₀ (n + 1) hyW
      rw [dite_eq_left hyV, dite_eq_left hyV]
      have he1 :
          extendBallSucc hG x₀ n s ext.1 ⟨y.1, hyV⟩ = ext.1 ⟨y.1, hyW⟩ :=
        extendBallSucc_boundary hG x₀ n s ext.1 ⟨y.1, hyW⟩
      have he2 :
          extendBallSucc hG x₀ n σ ext.2 ⟨y.1, hyV⟩ = ext.2 ⟨y.1, hyW⟩ :=
        extendBallSucc_boundary hG x₀ n σ ext.2 ⟨y.1, hyW⟩
      rw [he1, he2]
      ring
    have hsum_e :
        (β * (∑ x ∈ boundarySphere hG x₀ n,
          if hx : x ∈ volumeBall hG x₀ (n + 1) then
            ∑ y ∈ directSuccessors hG x₀ x,
              if hy : y ∈ volumeBall hG x₀ (n + 1) then
                J * (isingSpin (extendBallSucc hG x₀ n s ext.1 ⟨x, hx⟩) *
                      isingSpin (extendBallSucc hG x₀ n s ext.1 ⟨y, hy⟩) -
                    isingSpin (extendBallSucc hG x₀ n σ ext.2 ⟨x, hx⟩) *
                      isingSpin (extendBallSucc hG x₀ n σ ext.2 ⟨y, hy⟩))
              else 0
          else 0)) =
        ∑ x : boundarySphere hG x₀ n,
          ∑ y ∈ (directSuccessors hG x₀ x.1).attach,
            J * β *
              (isingSpin (s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩) *
                isingSpin (ext.1 ⟨y.1, by
                  rw [boundarySphere_succ_eq_biUnion]
                  exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩) -
              isingSpin (σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩) *
                isingSpin (ext.2 ⟨y.1, by
                  rw [boundarySphere_succ_eq_biUnion]
                  exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩)) := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (boundarySphere hG x₀ n)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hxV : x.1 ∈ volumeBall hG x₀ (n + 1) := by
        rw [mem_volumeBall_iff]
        have hx := (mem_boundarySphere_iff hG).mp x.2
        omega
      rw [dite_eq_left hxV, Finset.mul_sum, ← Finset.sum_attach (s := directSuccessors hG x₀ x.1)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hyW : y.1 ∈ boundarySphere hG x₀ (n + 1) := by
        rw [boundarySphere_succ_eq_biUnion]
        exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩
      have hyV : y.1 ∈ volumeBall hG x₀ (n + 1) :=
        boundarySphere_subset_volumeBall hG x₀ (n + 1) hyW
      rw [dite_eq_left hyV]
      have hxs :
          extendBallSucc hG x₀ n s ext.1 ⟨x.1, hxV⟩ =
            s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩ := by
        rw [extendBallSucc_apply, dite_eq_left (boundarySphere_subset_volumeBall hG x₀ n x.2)]
      have hxσ :
          extendBallSucc hG x₀ n σ ext.2 ⟨x.1, hxV⟩ =
            σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩ := by
        rw [extendBallSucc_apply, dite_eq_left (boundarySphere_subset_volumeBall hG x₀ n x.2)]
      have he1 :
          extendBallSucc hG x₀ n s ext.1 ⟨y.1, hyV⟩ = ext.1 ⟨y.1, hyW⟩ :=
        extendBallSucc_boundary hG x₀ n s ext.1 ⟨y.1, hyW⟩
      have he2 :
          extendBallSucc hG x₀ n σ ext.2 ⟨y.1, hyV⟩ = ext.2 ⟨y.1, hyW⟩ :=
        extendBallSucc_boundary hG x₀ n σ ext.2 ⟨y.1, hyW⟩
      rw [hxs, hxσ, he1, he2]
      ring
    have hexp_eq :
        (-β *
          (bilayerHamiltonian hG x₀ J p n s σ -
            (∑ x ∈ boundarySphere hG x₀ n,
              if hx : x ∈ volumeBall hG x₀ (n + 1) then
                ∑ y ∈ directSuccessors hG x₀ x,
                  if hy : y ∈ volumeBall hG x₀ (n + 1) then
                    J * (isingSpin (extendBallSucc hG x₀ n s ext.1 ⟨x, hx⟩) *
                          isingSpin (extendBallSucc hG x₀ n s ext.1 ⟨y, hy⟩) -
                        isingSpin (extendBallSucc hG x₀ n σ ext.2 ⟨x, hx⟩) *
                          isingSpin (extendBallSucc hG x₀ n σ ext.2 ⟨y, hy⟩))
                  else 0
              else 0) -
            ∑ y ∈ boundarySphere hG x₀ (n + 1),
              if hy : y ∈ volumeBall hG x₀ (n + 1) then
                p (extendBallSucc hG x₀ n s ext.1 ⟨y, hy⟩)
                  (extendBallSucc hG x₀ n σ ext.2 ⟨y, hy⟩)
              else 0) +
        ∑ y ∈ boundarySphere hG x₀ (n + 1),
          if hy : y ∈ volumeBall hG x₀ (n + 1) then
            h y (extendBallSucc hG x₀ n s ext.1 ⟨y, hy⟩)
              (extendBallSucc hG x₀ n σ ext.2 ⟨y, hy⟩)
          else 0) =
        -β * bilayerHamiltonian hG x₀ J p n s σ +
          ∑ x : boundarySphere hG x₀ n,
            ∑ y ∈ (directSuccessors hG x₀ x.1).attach,
              (J * β *
                (isingSpin (s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩) *
                  isingSpin (ext.1 ⟨y.1, by
                    rw [boundarySphere_succ_eq_biUnion]
                    exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩) -
                isingSpin (σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩) *
                  isingSpin (ext.2 ⟨y.1, by
                    rw [boundarySphere_succ_eq_biUnion]
                    exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩)) +
              β * p
                (ext.1 ⟨y.1, by
                  rw [boundarySphere_succ_eq_biUnion]
                  exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩)
                (ext.2 ⟨y.1, by
                  rw [boundarySphere_succ_eq_biUnion]
                  exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩) +
              h y.1
                (ext.1 ⟨y.1, by
                  rw [boundarySphere_succ_eq_biUnion]
                  exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩)
                (ext.2 ⟨y.1, by
                  rw [boundarySphere_succ_eq_biUnion]
                  exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩)) := by
      have hlin :
          (-β * (bilayerHamiltonian hG x₀ J p n s σ -
              (∑ x ∈ boundarySphere hG x₀ n,
                if hx : x ∈ volumeBall hG x₀ (n + 1) then
                  ∑ y ∈ directSuccessors hG x₀ x,
                    if hy : y ∈ volumeBall hG x₀ (n + 1) then
                      J * (isingSpin (extendBallSucc hG x₀ n s ext.1 ⟨x, hx⟩) *
                            isingSpin (extendBallSucc hG x₀ n s ext.1 ⟨y, hy⟩) -
                          isingSpin (extendBallSucc hG x₀ n σ ext.2 ⟨x, hx⟩) *
                            isingSpin (extendBallSucc hG x₀ n σ ext.2 ⟨y, hy⟩))
                    else 0
                else 0) -
              ∑ y ∈ boundarySphere hG x₀ (n + 1),
                if hy : y ∈ volumeBall hG x₀ (n + 1) then
                  p (extendBallSucc hG x₀ n s ext.1 ⟨y, hy⟩)
                    (extendBallSucc hG x₀ n σ ext.2 ⟨y, hy⟩)
                else 0) +
          ∑ y ∈ boundarySphere hG x₀ (n + 1),
            if hy : y ∈ volumeBall hG x₀ (n + 1) then
              h y (extendBallSucc hG x₀ n s ext.1 ⟨y, hy⟩)
                (extendBallSucc hG x₀ n σ ext.2 ⟨y, hy⟩)
            else 0) =
          -β * bilayerHamiltonian hG x₀ J p n s σ +
            (β * ∑ x ∈ boundarySphere hG x₀ n,
              if hx : x ∈ volumeBall hG x₀ (n + 1) then
                ∑ y ∈ directSuccessors hG x₀ x,
                  if hy : y ∈ volumeBall hG x₀ (n + 1) then
                    J * (isingSpin (extendBallSucc hG x₀ n s ext.1 ⟨x, hx⟩) *
                          isingSpin (extendBallSucc hG x₀ n s ext.1 ⟨y, hy⟩) -
                        isingSpin (extendBallSucc hG x₀ n σ ext.2 ⟨x, hx⟩) *
                          isingSpin (extendBallSucc hG x₀ n σ ext.2 ⟨y, hy⟩))
                  else 0
              else 0) +
            ((∑ y ∈ boundarySphere hG x₀ (n + 1),
              if hy : y ∈ volumeBall hG x₀ (n + 1) then
                h y (extendBallSucc hG x₀ n s ext.1 ⟨y, hy⟩)
                  (extendBallSucc hG x₀ n σ ext.2 ⟨y, hy⟩)
              else 0) +
             β * ∑ y ∈ boundarySphere hG x₀ (n + 1),
              if hy : y ∈ volumeBall hG x₀ (n + 1) then
                p (extendBallSucc hG x₀ n s ext.1 ⟨y, hy⟩)
                  (extendBallSucc hG x₀ n σ ext.2 ⟨y, hy⟩)
              else 0) := by ring
      rw [hlin, hsum_e, hsum_w]
      simp only [add_assoc, ← Finset.sum_add_distrib]
    rw [hexp_eq, Real.exp_add]
    congr 1
    simp only [Real.exp_sum]
    rfl
  simp_rw [hweight_fac]
  rw [← Finset.mul_sum]
  congr 1
  let eIdx :
      (Σ x : boundarySphere hG x₀ n, directSuccessors hG x₀ x.1) ≃
        boundarySphere hG x₀ (n + 1) :=
    { toFun := fun q ↦ ⟨q.2.1, by
        rw [boundarySphere_succ_eq_biUnion]
        exact Finset.mem_biUnion.mpr ⟨q.1.1, q.1.2, q.2.2⟩⟩
      invFun := fun y ↦
        have hy : y.1 ∈ (boundarySphere hG x₀ n).biUnion (fun x ↦ directSuccessors hG x₀ x) := by
          rw [← boundarySphere_succ_eq_biUnion]
          exact y.2
        ⟨⟨Classical.choose (Finset.mem_biUnion.mp hy),
            (Classical.choose_spec (Finset.mem_biUnion.mp hy)).1⟩,
          ⟨y.1, (Classical.choose_spec (Finset.mem_biUnion.mp hy)).2⟩⟩
      left_inv := fun q ↦ by
        ext
        · have hx : ∃ a ∈ boundarySphere hG x₀ n, q.2.1 ∈ directSuccessors hG x₀ a :=
            ⟨q.1.1, q.1.2, q.2.2⟩
          have hspec := Classical.choose_spec hx
          exact Set.PairwiseDisjoint.elim (pairwiseDisjoint_directSuccessors hG x₀ n)
            hspec.1 q.1.2 (Finset.not_disjoint_iff.mpr ⟨q.2.1, hspec.2, q.2.2⟩)
        · rfl
      right_inv := fun y ↦ Subtype.ext rfl }
  let eCfg :
      ((boundarySphere hG x₀ (n + 1) → Bool) × (boundarySphere hG x₀ (n + 1) → Bool)) ≃
        ((Σ x : boundarySphere hG x₀ n, directSuccessors hG x₀ x.1) → Bool × Bool) :=
    (Equiv.arrowProdEquivProdArrow (boundarySphere hG x₀ (n + 1))
      (fun _ ↦ Bool) (fun _ ↦ Bool)).symm.trans
      (Equiv.piCongrLeft (fun _ ↦ Bool × Bool) eIdx).symm
  rw [Fintype.sum_equiv eCfg _
    (fun g : (Σ x : boundarySphere hG x₀ n, directSuccessors hG x₀ x.1) → Bool × Bool ↦
      ∏ q : Σ x : boundarySphere hG x₀ n, directSuccessors hG x₀ x.1,
        edgeStepWeight β J p h
          (s ⟨q.1.1, boundarySphere_subset_volumeBall hG x₀ n q.1.2⟩)
          (σ ⟨q.1.1, boundarySphere_subset_volumeBall hG x₀ n q.1.2⟩) q.2.1
          (g q).1 (g q).2)
    (fun ext ↦ by
      change (∏ x : boundarySphere hG x₀ n, ∏ y : directSuccessors hG x₀ x.1,
        edgeStepWeight β J p h
          (s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)
          (σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩) y.1
          (ext.1 ⟨y.1, by
            rw [boundarySphere_succ_eq_biUnion]
            exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩)
          (ext.2 ⟨y.1, by
            rw [boundarySphere_succ_eq_biUnion]
            exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩)) = _
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun y _ ↦ ?_
      have heq : eIdx ⟨x, y⟩ =
          ⟨y.1, by
            rw [boundarySphere_succ_eq_biUnion]
            exact Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩⟩ := Subtype.ext rfl
      simp [eCfg, heq])]
  symm
  calc
    ∏ x : boundarySphere hG x₀ n,
        ∏ y ∈ directSuccessors hG x₀ x.1,
          edgeStepSum β J p h
            (s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)
            (σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩) y
      = ∏ x : boundarySphere hG x₀ n, ∏ y : directSuccessors hG x₀ x.1,
          ∑ a : Bool × Bool, edgeStepWeight β J p h
            (s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)
            (σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩) y.1 a.1 a.2 := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        rw [← Finset.prod_coe_sort (directSuccessors hG x₀ x.1)]
        refine Finset.prod_congr rfl fun y _ ↦ ?_
        rw [edgeStepSum, Fintype.sum_prod_type]
    _ = ∏ q : Σ x : boundarySphere hG x₀ n, directSuccessors hG x₀ x.1,
          ∑ a : Bool × Bool, edgeStepWeight β J p h
            (s ⟨q.1.1, boundarySphere_subset_volumeBall hG x₀ n q.1.2⟩)
            (σ ⟨q.1.1, boundarySphere_subset_volumeBall hG x₀ n q.1.2⟩) q.2.1 a.1 a.2 := by
        rw [← Finset.univ_sigma_univ, Finset.prod_sigma]
    _ = ∑ g : (Σ x : boundarySphere hG x₀ n, directSuccessors hG x₀ x.1) → Bool × Bool,
          ∏ q : Σ x : boundarySphere hG x₀ n, directSuccessors hG x₀ x.1,
            edgeStepWeight β J p h
              (s ⟨q.1.1, boundarySphere_subset_volumeBall hG x₀ n q.1.2⟩)
              (σ ⟨q.1.1, boundarySphere_subset_volumeBall hG x₀ n q.1.2⟩) q.2.1
              (g q).1 (g q).2 :=
        Fintype.prod_sum _

/-- **Theorem 1 (`\label{ep}`, level-$n$ form)**: compatibility of $\mu_{n+1}$ with $\mu_n$ holds
if and only if the tree recursion equations (\ref{p***})–(\ref{zu}) hold at every $x \in W_n$. -/
theorem areMeasuresCompatibleAt_iff (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ) :
    AreMeasuresCompatibleAt hG x₀ β J p h n ↔
      ∀ x ∈ boundarySphere hG x₀ n, SatisfiesCompatibilityEqAt hG x₀ β J p h x := by
  classical
  let s₀ : volumeBall hG x₀ n → Bool := fun _ ↦ false
  let setSingle (x : boundarySphere hG x₀ n) (ε : Bool) : volumeBall hG x₀ n → Bool :=
    Function.update s₀ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩ ε
  have hZ_pos : ∀ m, 0 < finiteVolumePartition hG x₀ β J p h m :=
    finiteVolumePartition_pos hG x₀ β J p h
  have hratio_formula :
      ∀ (s σ : volumeBall hG x₀ n → Bool),
        (∑ ext : (boundarySphere hG x₀ (n + 1) → Bool) × (boundarySphere hG x₀ (n + 1) → Bool),
          finiteVolumeProb hG x₀ β J p h (n + 1)
            (extendBallSucc hG x₀ n s ext.1) (extendBallSucc hG x₀ n σ ext.2)) /
          finiteVolumeProb hG x₀ β J p h n s σ =
        (finiteVolumePartition hG x₀ β J p h n / finiteVolumePartition hG x₀ β J p h (n + 1)) *
          ∏ x : boundarySphere hG x₀ n,
            (∏ y ∈ directSuccessors hG x₀ x.1,
              edgeStepSum β J p h
                (s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)
                (σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩) y) /
            Real.exp (h x.1
              (s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)
              (σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)) := by
    intro s σ
    simp_rw [finiteVolumeProb_def]
    rw [← Finset.sum_div, sum_extendBallSucc_weight, finiteVolumeWeight_def]
    have hsum_b :
        (∑ x ∈ boundarySphere hG x₀ n,
          if hx : x ∈ volumeBall hG x₀ n then h x (s ⟨x, hx⟩) (σ ⟨x, hx⟩) else 0) =
        ∑ x : boundarySphere hG x₀ n,
          h x.1 (s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)
            (σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩) := by
      rw [← Finset.sum_coe_sort (boundarySphere hG x₀ n)]
      exact Finset.sum_congr rfl fun x _ ↦
        dite_eq_left (boundarySphere_subset_volumeBall hG x₀ n x.2)
    rw [hsum_b, Real.exp_add, Real.exp_sum]
    have he1 : 0 < Real.exp (-β * bilayerHamiltonian hG x₀ J p n s σ) := Real.exp_pos _
    have he2 :
        0 < ∏ x : boundarySphere hG x₀ n,
          Real.exp (h x.1 (s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)
            (σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)) :=
      Finset.prod_pos fun x _ ↦ Real.exp_pos _
    field_simp [(hZ_pos n).ne', (hZ_pos (n + 1)).ne', he1.ne', he2.ne']
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  constructor
  · intro hcompat x hxB
    let xB : boundarySphere hG x₀ n := ⟨x, hxB⟩
    have hstep :
        ∀ (ε δ : Bool),
          (∏ y ∈ directSuccessors hG x₀ x,
            edgeStepSum β J p h ε δ y / edgeStepSum β J p h false false y) =
            boundaryRatio h x ε δ := by
      intro ε δ
      have h1 := hratio_formula (setSingle xB ε) (setSingle xB δ)
      have h0 := hratio_formula s₀ s₀
      have hlhs1 :
          (∑ ext : (boundarySphere hG x₀ (n + 1) → Bool) × (boundarySphere hG x₀ (n + 1) → Bool),
            finiteVolumeProb hG x₀ β J p h (n + 1)
              (extendBallSucc hG x₀ n (setSingle xB ε) ext.1)
              (extendBallSucc hG x₀ n (setSingle xB δ) ext.2)) /
            finiteVolumeProb hG x₀ β J p h n (setSingle xB ε) (setSingle xB δ) = 1 := by
        rw [hcompat]
        exact div_self (finiteVolumeProb_pos hG x₀ β J p h n _ _).ne'
      have hlhs0 :
          (∑ ext : (boundarySphere hG x₀ (n + 1) → Bool) × (boundarySphere hG x₀ (n + 1) → Bool),
            finiteVolumeProb hG x₀ β J p h (n + 1)
              (extendBallSucc hG x₀ n s₀ ext.1)
              (extendBallSucc hG x₀ n s₀ ext.2)) /
            finiteVolumeProb hG x₀ β J p h n s₀ s₀ = 1 := by
        rw [hcompat]
        exact div_self (finiteVolumeProb_pos hG x₀ β J p h n _ _).ne'
      rw [hlhs1] at h1
      rw [hlhs0] at h0
      have hquot :
          (∏ z : boundarySphere hG x₀ n,
            (∏ y ∈ directSuccessors hG x₀ z.1,
              edgeStepSum β J p h
                (setSingle xB ε ⟨z.1, boundarySphere_subset_volumeBall hG x₀ n z.2⟩)
                (setSingle xB δ ⟨z.1, boundarySphere_subset_volumeBall hG x₀ n z.2⟩) y) /
            Real.exp (h z.1
              (setSingle xB ε ⟨z.1, boundarySphere_subset_volumeBall hG x₀ n z.2⟩)
              (setSingle xB δ ⟨z.1, boundarySphere_subset_volumeBall hG x₀ n z.2⟩))) /
          (∏ z : boundarySphere hG x₀ n,
            (∏ y ∈ directSuccessors hG x₀ z.1,
              edgeStepSum β J p h
                (s₀ ⟨z.1, boundarySphere_subset_volumeBall hG x₀ n z.2⟩)
                (s₀ ⟨z.1, boundarySphere_subset_volumeBall hG x₀ n z.2⟩) y) /
            Real.exp (h z.1
              (s₀ ⟨z.1, boundarySphere_subset_volumeBall hG x₀ n z.2⟩)
              (s₀ ⟨z.1, boundarySphere_subset_volumeBall hG x₀ n z.2⟩))) = 1 := by
        have hzfac :
            finiteVolumePartition hG x₀ β J p h n /
              finiteVolumePartition hG x₀ β J p h (n + 1) ≠ 0 :=
          div_ne_zero (hZ_pos n).ne' (hZ_pos (n + 1)).ne'
        have hpeq := mul_left_cancel₀ hzfac (h1.symm.trans h0)
        rw [hpeq, div_self]
        exact Finset.prod_ne_zero_iff.mpr fun z _ ↦ div_ne_zero
          (Finset.prod_pos fun y _ ↦ edgeStepSum_pos β J p h _ _ y).ne'
          (Real.exp_pos _).ne'
      rw [← Finset.prod_div_distrib,
        Finset.prod_eq_single xB
          (fun z _ hzne ↦ by
            have hval :
                (⟨z.1, boundarySphere_subset_volumeBall hG x₀ n z.2⟩ : volumeBall hG x₀ n) ≠
                  ⟨xB.1, boundarySphere_subset_volumeBall hG x₀ n xB.2⟩ := by
              intro heq
              exact hzne (Subtype.ext (congrArg (Subtype.val : volumeBall hG x₀ n → V) heq))
            simp only [setSingle, Function.update_of_ne hval]
            exact div_self (div_ne_zero
              (Finset.prod_pos fun y _ ↦ edgeStepSum_pos β J p h _ _ y).ne'
              (Real.exp_pos _).ne'))
          (fun hnot ↦ (hnot (Finset.mem_univ xB)).elim)] at hquot
      simp only [setSingle, Function.update_self, s₀] at hquot
      rw [div_div_div_eq, div_eq_one_iff_eq] at hquot
      · rw [Finset.prod_div_distrib,
          div_eq_iff (Finset.prod_pos fun y _ ↦ edgeStepSum_pos β J p h false false y).ne']
        calc
          ∏ y ∈ directSuccessors hG x₀ x, edgeStepSum β J p h ε δ y
            = (∏ y ∈ directSuccessors hG x₀ x, edgeStepSum β J p h ε δ y) * 1 := (mul_one _).symm
          _ = (∏ y ∈ directSuccessors hG x₀ x, edgeStepSum β J p h ε δ y) *
                Real.exp (h x false false) * (Real.exp (h x false false))⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
          _ = Real.exp (h x ε δ) *
                (∏ y ∈ directSuccessors hG x₀ x, edgeStepSum β J p h false false y) *
                (Real.exp (h x false false))⁻¹ := by rw [hquot]
          _ = Real.exp (h x ε δ) / Real.exp (h x false false) *
                ∏ y ∈ directSuccessors hG x₀ x, edgeStepSum β J p h false false y := by
              rw [div_eq_mul_inv]
              ring
          _ = boundaryRatio h x ε δ *
                ∏ y ∈ directSuccessors hG x₀ x, edgeStepSum β J p h false false y := by
              rw [boundaryRatio, Real.exp_sub]
      · exact mul_ne_zero (Real.exp_pos _).ne'
          (Finset.prod_pos fun y _ ↦ edgeStepSum_pos β J p h false false y).ne'
    refine ⟨?_, ?_, ?_⟩
    · have hft := hstep false true
      simp_rw [edgeStepSum_div_false_false] at hft
      exact hft.symm
    · have htf := hstep true false
      simp_rw [edgeStepSum_div_false_false] at htf
      exact htf.symm
    · have htt := hstep true true
      simp_rw [edgeStepSum_div_false_false] at htt
      exact htt.symm
  · intro heq
    let aNode (x : boundarySphere hG x₀ n) : ℝ :=
      (∏ y ∈ directSuccessors hG x₀ x.1, edgeStepSum β J p h false false y) /
        Real.exp (h x.1 false false)
    have hnode_eq :
        ∀ (x : boundarySphere hG x₀ n) (ε δ : Bool),
          (∏ y ∈ directSuccessors hG x₀ x.1, edgeStepSum β J p h ε δ y) =
            aNode x * Real.exp (h x.1 ε δ) := by
      intro x ε δ
      have hprod_div :
          (∏ y ∈ directSuccessors hG x₀ x.1,
            edgeStepSum β J p h ε δ y / edgeStepSum β J p h false false y) =
            boundaryRatio h x.1 ε δ := by
        simp_rw [edgeStepSum_div_false_false]
        rcases heq x.1 x.2 with ⟨hft, htf, htt⟩
        cases ε <;> cases δ
        · simp
        · exact hft.symm
        · exact htf.symm
        · exact htt.symm
      rw [Finset.prod_div_distrib,
        div_eq_iff (Finset.prod_pos fun y _ ↦ edgeStepSum_pos β J p h false false y).ne']
        at hprod_div
      dsimp [aNode]
      rw [hprod_div, boundaryRatio, Real.exp_sub]
      field_simp [(Real.exp_pos (h x.1 false false)).ne']
    let A : ℝ := ∏ x : boundarySphere hG x₀ n, aNode x
    have hsum_step :
        ∀ (s σ : volumeBall hG x₀ n → Bool),
          (∑ ext : (boundarySphere hG x₀ (n + 1) → Bool) × (boundarySphere hG x₀ (n + 1) → Bool),
            finiteVolumeWeight hG x₀ β J p h (n + 1)
              (extendBallSucc hG x₀ n s ext.1) (extendBallSucc hG x₀ n σ ext.2)) =
            A * finiteVolumeWeight hG x₀ β J p h n s σ := by
      intro s σ
      rw [sum_extendBallSucc_weight]
      simp_rw [hnode_eq]
      rw [Finset.prod_mul_distrib, finiteVolumeWeight_def]
      have hsum_b :
          (∑ x ∈ boundarySphere hG x₀ n,
            if hx : x ∈ volumeBall hG x₀ n then h x (s ⟨x, hx⟩) (σ ⟨x, hx⟩) else 0) =
          ∑ x : boundarySphere hG x₀ n,
            h x.1 (s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)
              (σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩) := by
        rw [← Finset.sum_coe_sort (boundarySphere hG x₀ n)]
        exact Finset.sum_congr rfl fun x _ ↦
          dite_eq_left (boundarySphere_subset_volumeBall hG x₀ n x.2)
      rw [hsum_b, Real.exp_add, Real.exp_sum]
      change Real.exp (-β * bilayerHamiltonian hG x₀ J p n s σ) *
          (A * ∏ x : boundarySphere hG x₀ n,
            Real.exp (h x.1 (s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)
              (σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩))) =
        A * (Real.exp (-β * bilayerHamiltonian hG x₀ J p n s σ) *
          ∏ x : boundarySphere hG x₀ n,
            Real.exp (h x.1 (s ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)
              (σ ⟨x.1, boundarySphere_subset_volumeBall hG x₀ n x.2⟩)))
      ring
    have hZ_rel :
        finiteVolumePartition hG x₀ β J p h (n + 1) =
          A * finiteVolumePartition hG x₀ β J p h n := by
      have h1 := sum_finiteVolumeProb hG x₀ β J p h (n + 1)
      have h0 := sum_finiteVolumeProb hG x₀ β J p h n
      simp_rw [finiteVolumeProb_def] at h1 h0
      rw [← Finset.sum_div, div_eq_one_iff_eq (hZ_pos (n + 1)).ne'] at h1
      rw [← Finset.sum_div, div_eq_one_iff_eq (hZ_pos n).ne'] at h0
      let e :
          ((volumeBall hG x₀ (n + 1) → Bool) × (volumeBall hG x₀ (n + 1) → Bool)) ≃
            ((volumeBall hG x₀ n → Bool) × (volumeBall hG x₀ n → Bool)) ×
              ((boundarySphere hG x₀ (n + 1) → Bool) × (boundarySphere hG x₀ (n + 1) → Bool)) :=
        { toFun := fun cfg ↦
            ((restrictBallSucc hG x₀ n cfg.1, restrictBallSucc hG x₀ n cfg.2),
              (fun y ↦ cfg.1 ⟨y.1, boundarySphere_subset_volumeBall hG x₀ (n + 1) y.2⟩,
               fun y ↦ cfg.2 ⟨y.1, boundarySphere_subset_volumeBall hG x₀ (n + 1) y.2⟩))
          invFun := fun pair ↦
            (extendBallSucc hG x₀ n pair.1.1 pair.2.1, extendBallSucc hG x₀ n pair.1.2 pair.2.2)
          left_inv := fun ⟨s, σ⟩ ↦ by
            ext x <;>
            · dsimp only
              rw [extendBallSucc_apply]
              split_ifs with hx
              · rw [restrictBallSucc_apply]
              · rfl
          right_inv := fun ⟨⟨s, σ⟩, ext₁, ext₂⟩ ↦ by
            ext z
            · dsimp only
              rw [restrictBallSucc_apply, extendBallSucc_apply, dite_eq_left z.2]
            · dsimp only
              rw [restrictBallSucc_apply, extendBallSucc_apply, dite_eq_left z.2]
            · simp [extendBallSucc_boundary]
            · simp [extendBallSucc_boundary] }
      rw [← h1, Fintype.sum_equiv e _
        (fun pair ↦ finiteVolumeWeight hG x₀ β J p h (n + 1)
          (extendBallSucc hG x₀ n pair.1.1 pair.2.1) (extendBallSucc hG x₀ n pair.1.2 pair.2.2))
        (fun cfg ↦ by
          have hfst : e.symm (e cfg) = cfg := e.symm_apply_apply cfg
          exact congrArg₂ (finiteVolumeWeight hG x₀ β J p h (n + 1))
            (congrArg Prod.fst hfst).symm (congrArg Prod.snd hfst).symm),
        Fintype.sum_prod_type]
      simp_rw [hsum_step]
      rw [← Finset.mul_sum, h0]
    intro s σ
    simp_rw [finiteVolumeProb_def]
    rw [← Finset.sum_div, hsum_step, hZ_rel, mul_div_mul_left]
    have hA_pos : 0 < A := Finset.prod_pos fun x _ ↦
      div_pos (Finset.prod_pos fun y _ ↦ edgeStepSum_pos β J p h false false y) (Real.exp_pos _)
    exact hA_pos.ne'

/-- **Theorem 1 (`\label{ep}`, full compatibility)**: compatibility of $\mu_{n+1}$ with $\mu_n$
for all $n \ge 0$ holds if and only if the tree recursion equations (\ref{p***})–(\ref{zu}) hold at
every vertex $x \in V$ (including the root $x_0$). -/
theorem areMeasuresCompatible_iff (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) :
    AreMeasuresCompatible hG x₀ β J p h ↔
      ∀ x : V, SatisfiesCompatibilityEqAt hG x₀ β J p h x := by
  rw [areMeasuresCompatible_def]
  simp_rw [areMeasuresCompatibleAt_iff]
  refine ⟨fun hall x ↦ hall (G.dist x₀ x) x ((mem_boundarySphere_iff hG).mpr rfl),
    fun hall n x _ ↦ hall x⟩

/-- **Theorem 1 (`\label{ep}`, $n \ge 1$ form)**: compatibility of $\mu_{n+1}$ with $\mu_n$ for all
$n \ge 1$ (i.e. from $\mu_2 \to \mu_1$ onward) holds if and only if (\ref{p***})–(\ref{zu}) hold
at every non-root vertex $x \in V \setminus \{x_0\}$. -/
theorem areMeasuresCompatible_from_one_iff (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) :
    (∀ n : ℕ, 1 ≤ n → AreMeasuresCompatibleAt hG x₀ β J p h n) ↔
      ∀ x : V, x ≠ x₀ → SatisfiesCompatibilityEqAt hG x₀ β J p h x := by
  simp_rw [areMeasuresCompatibleAt_iff]
  constructor
  · intro hall x hx
    have hdist : 1 ≤ G.dist x₀ x := by
      by_contra hlt
      have h0 : G.dist x₀ x = 0 := by omega
      rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with rfl | hnr
      · exact hx rfl
      · exact hnr (hG.connected x₀ x)
    exact hall (G.dist x₀ x) hdist x ((mem_boundarySphere_iff hG).mpr rfl)
  · intro hall n hn x hxB
    have hne : x ≠ x₀ := by
      rintro rfl
      have h0 := (mem_boundarySphere_iff hG).mp hxB
      simp at h0
      omega
    exact hall x hne

end CompatibilityRecursionEquations

section TranslationInvariantSGM

/-- Canonical boundary field on `cayleyTreeGraph k` associated to a positive translation-invariant
fixed point $(u, v, w) \in \mathbb{R}_+^3$: non-root vertices $x \ne 1$ carry constant ratios
$(u/a, v/b, w/c)$, while the root $1$ (which has $k + 1$ direct successors) carries the $(k + 1)$-th
power ratios so compatibility holds across all $n \ge 0$. -/
noncomputable def tiBoundaryField (k : ℕ) (β J : ℝ) (p : Bool → Bool → ℝ)
    (u v w : ℝ) (x : Group.InvolutionFreeProduct (Fin (k + 1))) (ε δ : Bool) : ℝ :=
  let θ : ℝ := Real.exp (2 * J * β)
  let a : ℝ := channelParamA β p
  let b : ℝ := channelParamB β p
  let c : ℝ := channelParamC β p
  let D : ℝ := tiDenom θ u v w
  if x = 1 then
    match ε, δ with
    | false, false => 0
    | false, true => Real.log (((θ + u + v + θ⁻¹ * w) / D) ^ (k + 1))
    | true, false => Real.log (((θ⁻¹ + u + v + θ * w) / D) ^ (k + 1))
    | true, true => Real.log (((1 + θ⁻¹ * u + θ * v + w) / D) ^ (k + 1))
  else
    match ε, δ with
    | false, false => 0
    | false, true => Real.log (u / a)
    | true, false => Real.log (v / b)
    | true, true => Real.log (w / c)

/-- Every positive solution $(u, v, w)$ of `IsTIFixedPoint` induces a compatible boundary field on
`cayleyTreeGraph k` for all $n \ge 0$. -/
theorem tiBoundaryField_compatible (k : ℕ) (β J : ℝ) (p : Bool → Bool → ℝ)
    {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hfix : IsTIFixedPoint k (Real.exp (2 * J * β))
      (channelParamA β p) (channelParamB β p) (channelParamC β p) u v w) :
    AreMeasuresCompatible (cayleyTree_isTree k) 1 β J p (tiBoundaryField k β J p u v w) := by
  rw [areMeasuresCompatible_iff]
  set θ : ℝ := Real.exp (2 * J * β)
  set a : ℝ := channelParamA β p
  set b : ℝ := channelParamB β p
  set c : ℝ := channelParamC β p
  have hθ : 0 < θ := Real.exp_pos _
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hc : 0 < c := Real.exp_pos _
  have hD : 0 < tiDenom θ u v w := tiDenom_pos hθ hu hv hw
  have hy_ratios :
      ∀ y : Group.InvolutionFreeProduct (Fin (k + 1)), y ≠ 1 →
        a * boundaryRatio (tiBoundaryField k β J p u v w) y false true = u ∧
        b * boundaryRatio (tiBoundaryField k β J p u v w) y true false = v ∧
        c * boundaryRatio (tiBoundaryField k β J p u v w) y true true = w := by
    intro y hy
    simp only [boundaryRatio, tiBoundaryField, ite_eq_right hy, sub_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.exp_log (div_pos hu ha), mul_div_cancel₀ _ ha.ne']
    · rw [Real.exp_log (div_pos hv hb), mul_div_cancel₀ _ hb.ne']
    · rw [Real.exp_log (div_pos hw hc), mul_div_cancel₀ _ hc.ne']
  intro x
  have hchild_ne :
      ∀ y ∈ directSuccessors (cayleyTree_isTree k) 1 x, y ≠ 1 := by
    intro y hy rfl
    have hdist := ((mem_directSuccessors_iff (cayleyTree_isTree k)).mp hy).2
    simp at hdist
  by_cases hx1 : x = 1
  · subst hx1
    have hcard : (directSuccessors (cayleyTree_isTree k) 1 1).card = k + 1 :=
      card_directSuccessors_cayleyTree_root k
    dsimp [SatisfiesCompatibilityEqAt]
    have hlhs1 :
        boundaryRatio (tiBoundaryField k β J p u v w) 1 false true =
          ((θ + u + v + θ⁻¹ * w) / tiDenom θ u v w) ^ (k + 1) := by
      simp only [boundaryRatio, tiBoundaryField, ↓reduceIte, sub_zero]
      exact Real.exp_log (by positivity)
    have hlhs2 :
        boundaryRatio (tiBoundaryField k β J p u v w) 1 true false =
          ((θ⁻¹ + u + v + θ * w) / tiDenom θ u v w) ^ (k + 1) := by
      simp only [boundaryRatio, tiBoundaryField, ↓reduceIte, sub_zero]
      exact Real.exp_log (by positivity)
    have hlhs3 :
        boundaryRatio (tiBoundaryField k β J p u v w) 1 true true =
          ((1 + θ⁻¹ * u + θ * v + w) / tiDenom θ u v w) ^ (k + 1) := by
      simp only [boundaryRatio, tiBoundaryField, ↓reduceIte, sub_zero]
      exact Real.exp_log (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · have hconst :
          (∏ y ∈ directSuccessors (cayleyTree_isTree k) 1 1,
            (θ + a * boundaryRatio (tiBoundaryField k β J p u v w) y false true +
              b * boundaryRatio (tiBoundaryField k β J p u v w) y true false +
              θ⁻¹ * c * boundaryRatio (tiBoundaryField k β J p u v w) y true true) /
            tiDenom θ (a * boundaryRatio (tiBoundaryField k β J p u v w) y false true)
              (b * boundaryRatio (tiBoundaryField k β J p u v w) y true false)
              (c * boundaryRatio (tiBoundaryField k β J p u v w) y true true)) =
            ∏ _y ∈ directSuccessors (cayleyTree_isTree k) 1 1,
              (θ + u + v + θ⁻¹ * w) / tiDenom θ u v w := by
        refine Finset.prod_congr rfl fun y hy ↦ ?_
        obtain ⟨hyu, hyv, hyw⟩ := hy_ratios y (hchild_ne y hy)
        rw [mul_assoc θ⁻¹ c, hyu, hyv, hyw]
      rw [hlhs1, hconst, Finset.prod_const, hcard]
    · have hconst :
          (∏ y ∈ directSuccessors (cayleyTree_isTree k) 1 1,
            (θ⁻¹ + a * boundaryRatio (tiBoundaryField k β J p u v w) y false true +
              b * boundaryRatio (tiBoundaryField k β J p u v w) y true false +
              θ * c * boundaryRatio (tiBoundaryField k β J p u v w) y true true) /
            tiDenom θ (a * boundaryRatio (tiBoundaryField k β J p u v w) y false true)
              (b * boundaryRatio (tiBoundaryField k β J p u v w) y true false)
              (c * boundaryRatio (tiBoundaryField k β J p u v w) y true true)) =
            ∏ _y ∈ directSuccessors (cayleyTree_isTree k) 1 1,
              (θ⁻¹ + u + v + θ * w) / tiDenom θ u v w := by
        refine Finset.prod_congr rfl fun y hy ↦ ?_
        obtain ⟨hyu, hyv, hyw⟩ := hy_ratios y (hchild_ne y hy)
        rw [mul_assoc θ c, hyu, hyv, hyw]
      rw [hlhs2, hconst, Finset.prod_const, hcard]
    · have hconst :
          (∏ y ∈ directSuccessors (cayleyTree_isTree k) 1 1,
            (1 + θ⁻¹ * a * boundaryRatio (tiBoundaryField k β J p u v w) y false true +
              θ * b * boundaryRatio (tiBoundaryField k β J p u v w) y true false +
              c * boundaryRatio (tiBoundaryField k β J p u v w) y true true) /
            tiDenom θ (a * boundaryRatio (tiBoundaryField k β J p u v w) y false true)
              (b * boundaryRatio (tiBoundaryField k β J p u v w) y true false)
              (c * boundaryRatio (tiBoundaryField k β J p u v w) y true true)) =
            ∏ _y ∈ directSuccessors (cayleyTree_isTree k) 1 1,
              (1 + θ⁻¹ * u + θ * v + w) / tiDenom θ u v w := by
        refine Finset.prod_congr rfl fun y hy ↦ ?_
        obtain ⟨hyu, hyv, hyw⟩ := hy_ratios y (hchild_ne y hy)
        rw [mul_assoc θ⁻¹ a, mul_assoc θ b, hyu, hyv, hyw]
      rw [hlhs3, hconst, Finset.prod_const, hcard]
  · have hcard : (directSuccessors (cayleyTree_isTree k) 1 x).card = k :=
      card_directSuccessors_cayleyTree_ne_root k hx1
    obtain ⟨hfix1, hfix2, hfix3⟩ := hfix
    dsimp [SatisfiesCompatibilityEqAt]
    have hlhs1 :
        boundaryRatio (tiBoundaryField k β J p u v w) x false true = u / a := by
      simp only [boundaryRatio, tiBoundaryField, ite_eq_right hx1, sub_zero]
      exact Real.exp_log (div_pos hu ha)
    have hlhs2 :
        boundaryRatio (tiBoundaryField k β J p u v w) x true false = v / b := by
      simp only [boundaryRatio, tiBoundaryField, ite_eq_right hx1, sub_zero]
      exact Real.exp_log (div_pos hv hb)
    have hlhs3 :
        boundaryRatio (tiBoundaryField k β J p u v w) x true true = w / c := by
      simp only [boundaryRatio, tiBoundaryField, ite_eq_right hx1, sub_zero]
      exact Real.exp_log (div_pos hw hc)
    refine ⟨?_, ?_, ?_⟩
    · have hconst :
          (∏ y ∈ directSuccessors (cayleyTree_isTree k) 1 x,
            (θ + a * boundaryRatio (tiBoundaryField k β J p u v w) y false true +
              b * boundaryRatio (tiBoundaryField k β J p u v w) y true false +
              θ⁻¹ * c * boundaryRatio (tiBoundaryField k β J p u v w) y true true) /
            tiDenom θ (a * boundaryRatio (tiBoundaryField k β J p u v w) y false true)
              (b * boundaryRatio (tiBoundaryField k β J p u v w) y true false)
              (c * boundaryRatio (tiBoundaryField k β J p u v w) y true true)) =
            ∏ _y ∈ directSuccessors (cayleyTree_isTree k) 1 x,
              (θ + u + v + θ⁻¹ * w) / tiDenom θ u v w := by
        refine Finset.prod_congr rfl fun y hy ↦ ?_
        obtain ⟨hyu, hyv, hyw⟩ := hy_ratios y (hchild_ne y hy)
        rw [mul_assoc θ⁻¹ c, hyu, hyv, hyw]
      rw [hlhs1, hconst, Finset.prod_const, hcard, div_eq_iff ha.ne', mul_comm _ a]
      exact hfix1
    · have hconst :
          (∏ y ∈ directSuccessors (cayleyTree_isTree k) 1 x,
            (θ⁻¹ + a * boundaryRatio (tiBoundaryField k β J p u v w) y false true +
              b * boundaryRatio (tiBoundaryField k β J p u v w) y true false +
              θ * c * boundaryRatio (tiBoundaryField k β J p u v w) y true true) /
            tiDenom θ (a * boundaryRatio (tiBoundaryField k β J p u v w) y false true)
              (b * boundaryRatio (tiBoundaryField k β J p u v w) y true false)
              (c * boundaryRatio (tiBoundaryField k β J p u v w) y true true)) =
            ∏ _y ∈ directSuccessors (cayleyTree_isTree k) 1 x,
              (θ⁻¹ + u + v + θ * w) / tiDenom θ u v w := by
        refine Finset.prod_congr rfl fun y hy ↦ ?_
        obtain ⟨hyu, hyv, hyw⟩ := hy_ratios y (hchild_ne y hy)
        rw [mul_assoc θ c, hyu, hyv, hyw]
      rw [hlhs2, hconst, Finset.prod_const, hcard, div_eq_iff hb.ne', mul_comm _ b]
      exact hfix2
    · have hconst :
          (∏ y ∈ directSuccessors (cayleyTree_isTree k) 1 x,
            (1 + θ⁻¹ * a * boundaryRatio (tiBoundaryField k β J p u v w) y false true +
              θ * b * boundaryRatio (tiBoundaryField k β J p u v w) y true false +
              c * boundaryRatio (tiBoundaryField k β J p u v w) y true true) /
            tiDenom θ (a * boundaryRatio (tiBoundaryField k β J p u v w) y false true)
              (b * boundaryRatio (tiBoundaryField k β J p u v w) y true false)
              (c * boundaryRatio (tiBoundaryField k β J p u v w) y true true)) =
            ∏ _y ∈ directSuccessors (cayleyTree_isTree k) 1 x,
              (1 + θ⁻¹ * u + θ * v + w) / tiDenom θ u v w := by
        refine Finset.prod_congr rfl fun y hy ↦ ?_
        obtain ⟨hyu, hyv, hyw⟩ := hy_ratios y (hchild_ne y hy)
        rw [mul_assoc θ⁻¹ a, mul_assoc θ b, hyu, hyv, hyw]
      rw [hlhs3, hconst, Finset.prod_const, hcard, div_eq_iff hc.ne', mul_comm _ c]
      exact hfix3

/-- Splitting Gibbs measure on `cayleyTreeGraph k` induced by a positive solution $(u, v, w)$ of
`IsTIFixedPoint`. -/
noncomputable def tiSplittingGibbsMeasure (k : ℕ) (β J : ℝ) (p : Bool → Bool → ℝ)
    {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hfix : IsTIFixedPoint k (Real.exp (2 * J * β))
      (channelParamA β p) (channelParamB β p) (channelParamC β p) u v w) :
    Measure (Group.InvolutionFreeProduct (Fin (k + 1)) → Bool × Bool) :=
  splittingGibbsMeasure (cayleyTree_isTree k) 1 β J p (tiBoundaryField k β J p u v w)
    (tiBoundaryField_compatible k β J p hu hv hw hfix)

/-- Distinct positive solutions $(u_1, v_1, w_1) \ne (u_2, v_2, w_2)$ of `IsTIFixedPoint` induce
distinct splitting Gibbs measures on `cayleyTreeGraph k`. -/
theorem tiSplittingGibbsMeasure_ne_of_ne (k : ℕ) (β J : ℝ) (p : Bool → Bool → ℝ)
    {u₁ v₁ w₁ u₂ v₂ w₂ : ℝ} (hu₁ : 0 < u₁) (hv₁ : 0 < v₁) (hw₁ : 0 < w₁)
    (hu₂ : 0 < u₂) (hv₂ : 0 < v₂) (hw₂ : 0 < w₂)
    (hfix₁ : IsTIFixedPoint k (Real.exp (2 * J * β))
      (channelParamA β p) (channelParamB β p) (channelParamC β p) u₁ v₁ w₁)
    (hfix₂ : IsTIFixedPoint k (Real.exp (2 * J * β))
      (channelParamA β p) (channelParamB β p) (channelParamC β p) u₂ v₂ w₂)
    (hne : (u₁, v₁, w₁) ≠ (u₂, v₂, w₂)) :
    tiSplittingGibbsMeasure k β J p hu₁ hv₁ hw₁ hfix₁ ≠
      tiSplittingGibbsMeasure k β J p hu₂ hv₂ hw₂ hfix₂ := by
  classical
  intro heq
  have hS_pos : 0 < (directSuccessors (cayleyTree_isTree k) 1 1).card := by
    rw [card_directSuccessors_cayleyTree_root]
    omega
  obtain ⟨y₁, hy₁S⟩ := Finset.card_pos.mp hS_pos
  have hy₁_dist : (cayleyTreeGraph k).dist 1 y₁ = 1 := by
    have hd := ((mem_directSuccessors_iff (cayleyTree_isTree k)).mp hy₁S).2
    rwa [SimpleGraph.dist_self, zero_add] at hd
  have hy₁_ne : y₁ ≠ 1 := by
    rintro rfl
    simp at hy₁_dist
  have hy₁V : y₁ ∈ volumeBall (cayleyTree_isTree k) 1 1 := by
    rw [mem_volumeBall_iff]
    omega
  let cfg₀ : volumeBall (cayleyTree_isTree k) 1 1 → Bool × Bool := fun _ ↦ (false, false)
  let cfgAt (ε δ : Bool) : volumeBall (cayleyTree_isTree k) 1 1 → Bool × Bool :=
    Function.update cfg₀ ⟨y₁, hy₁V⟩ (ε, δ)
  have hratio_eq :
      ∀ (ε δ : Bool),
        tiBoundaryField k β J p u₁ v₁ w₁ y₁ ε δ = tiBoundaryField k β J p u₂ v₂ w₂ y₁ ε δ := by
    intro ε δ
    have hc1 := splittingGibbsMeasure_cylinder_volumeBall (cayleyTree_isTree k) 1 β J p
      (tiBoundaryField k β J p u₁ v₁ w₁) (tiBoundaryField_compatible k β J p hu₁ hv₁ hw₁ hfix₁)
      1 (cfgAt ε δ)
    have hc2 := splittingGibbsMeasure_cylinder_volumeBall (cayleyTree_isTree k) 1 β J p
      (tiBoundaryField k β J p u₂ v₂ w₂) (tiBoundaryField_compatible k β J p hu₂ hv₂ hw₂ hfix₂)
      1 (cfgAt ε δ)
    have hc01 := splittingGibbsMeasure_cylinder_volumeBall (cayleyTree_isTree k) 1 β J p
      (tiBoundaryField k β J p u₁ v₁ w₁) (tiBoundaryField_compatible k β J p hu₁ hv₁ hw₁ hfix₁)
      1 cfg₀
    have hc02 := splittingGibbsMeasure_cylinder_volumeBall (cayleyTree_isTree k) 1 β J p
      (tiBoundaryField k β J p u₂ v₂ w₂) (tiBoundaryField_compatible k β J p hu₂ hv₂ hw₂ hfix₂)
      1 cfg₀
    change tiSplittingGibbsMeasure k β J p hu₁ hv₁ hw₁ hfix₁ _ = _ at hc1 hc01
    change tiSplittingGibbsMeasure k β J p hu₂ hv₂ hw₂ hfix₂ _ = _ at hc2 hc02
    rw [heq] at hc1 hc01
    have hp1 :
        finiteVolumeProb (cayleyTree_isTree k) 1 β J p (tiBoundaryField k β J p u₁ v₁ w₁) 1
          (fun x ↦ (cfgAt ε δ x).1) (fun x ↦ (cfgAt ε δ x).2) =
        finiteVolumeProb (cayleyTree_isTree k) 1 β J p (tiBoundaryField k β J p u₂ v₂ w₂) 1
          (fun x ↦ (cfgAt ε δ x).1) (fun x ↦ (cfgAt ε δ x).2) :=
      (ENNReal.ofReal_eq_ofReal_iff
        (finiteVolumeProb_pos (cayleyTree_isTree k) 1 β J p _ 1 _ _).le
        (finiteVolumeProb_pos (cayleyTree_isTree k) 1 β J p _ 1 _ _).le).mp (hc1.symm.trans hc2)
    have hp0 :
        finiteVolumeProb (cayleyTree_isTree k) 1 β J p (tiBoundaryField k β J p u₁ v₁ w₁) 1
          (fun x ↦ (cfg₀ x).1) (fun x ↦ (cfg₀ x).2) =
        finiteVolumeProb (cayleyTree_isTree k) 1 β J p (tiBoundaryField k β J p u₂ v₂ w₂) 1
          (fun x ↦ (cfg₀ x).1) (fun x ↦ (cfg₀ x).2) :=
      (ENNReal.ofReal_eq_ofReal_iff
        (finiteVolumeProb_pos (cayleyTree_isTree k) 1 β J p _ 1 _ _).le
        (finiteVolumeProb_pos (cayleyTree_isTree k) 1 β J p _ 1 _ _).le).mp (hc01.symm.trans hc02)
    have hdiv :
        finiteVolumeWeight (cayleyTree_isTree k) 1 β J p (tiBoundaryField k β J p u₁ v₁ w₁) 1
            (fun x ↦ (cfgAt ε δ x).1) (fun x ↦ (cfgAt ε δ x).2) /
          finiteVolumeWeight (cayleyTree_isTree k) 1 β J p (tiBoundaryField k β J p u₁ v₁ w₁) 1
            (fun x ↦ (cfg₀ x).1) (fun x ↦ (cfg₀ x).2) =
        finiteVolumeWeight (cayleyTree_isTree k) 1 β J p (tiBoundaryField k β J p u₂ v₂ w₂) 1
            (fun x ↦ (cfgAt ε δ x).1) (fun x ↦ (cfgAt ε δ x).2) /
          finiteVolumeWeight (cayleyTree_isTree k) 1 β J p (tiBoundaryField k β J p u₂ v₂ w₂) 1
            (fun x ↦ (cfg₀ x).1) (fun x ↦ (cfg₀ x).2) := by
      have hq := congrArg₂ (· / ·) hp1 hp0
      rw [finiteVolumeProb_def, finiteVolumeProb_def, finiteVolumeProb_def,
        finiteVolumeProb_def] at hq
      rwa [div_div_div_cancel_right₀
          (finiteVolumePartition_pos (cayleyTree_isTree k) 1 β J p _ 1).ne',
        div_div_div_cancel_right₀
          (finiteVolumePartition_pos (cayleyTree_isTree k) 1 β J p _ 1).ne'] at hq
    have hlog := congrArg Real.log hdiv
    rw [finiteVolumeWeight_def, finiteVolumeWeight_def, finiteVolumeWeight_def,
      finiteVolumeWeight_def] at hlog
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, Real.log_exp, Real.log_exp] at hlog
    have hy₁W : y₁ ∈ boundarySphere (cayleyTree_isTree k) 1 1 :=
      (mem_boundarySphere_iff (cayleyTree_isTree k)).mpr hy₁_dist
    have hdiff_sum :
        ∀ u v w : ℝ,
          (∑ x ∈ boundarySphere (cayleyTree_isTree k) 1 1,
            if hx : x ∈ volumeBall (cayleyTree_isTree k) 1 1 then
              tiBoundaryField k β J p u v w x
                ((cfgAt ε δ ⟨x, hx⟩).1) ((cfgAt ε δ ⟨x, hx⟩).2)
            else 0) -
          (∑ x ∈ boundarySphere (cayleyTree_isTree k) 1 1,
            if hx : x ∈ volumeBall (cayleyTree_isTree k) 1 1 then
              tiBoundaryField k β J p u v w x
                ((cfg₀ ⟨x, hx⟩).1) ((cfg₀ ⟨x, hx⟩).2)
            else 0) =
          tiBoundaryField k β J p u v w y₁ ε δ := by
      intro u v w
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single y₁
        (fun z hzW hzne ↦ by
          have hzV : z ∈ volumeBall (cayleyTree_isTree k) 1 1 :=
            boundarySphere_subset_volumeBall (cayleyTree_isTree k) 1 1 hzW
          have hsub_ne : (⟨z, hzV⟩ : volumeBall (cayleyTree_isTree k) 1 1) ≠ ⟨y₁, hy₁V⟩ := by
            intro hsub
            exact hzne (congrArg Subtype.val hsub)
          rw [dite_eq_left hzV, dite_eq_left hzV]
          simp only [cfgAt, Function.update_of_ne hsub_ne, sub_self])
        (fun hnot ↦ (hnot hy₁W).elim)]
      rw [dite_eq_left hy₁V]
      simp [cfgAt, cfg₀, tiBoundaryField, ite_eq_right hy₁_ne]
    have h1_eq :
        (∑ x ∈ boundarySphere (cayleyTree_isTree k) 1 1,
          if hx : x ∈ volumeBall (cayleyTree_isTree k) 1 1 then
            tiBoundaryField k β J p u₁ v₁ w₁ x
              ((cfgAt ε δ ⟨x, hx⟩).1) ((cfgAt ε δ ⟨x, hx⟩).2)
          else 0) -
        (∑ x ∈ boundarySphere (cayleyTree_isTree k) 1 1,
          if hx : x ∈ volumeBall (cayleyTree_isTree k) 1 1 then
            tiBoundaryField k β J p u₁ v₁ w₁ x
              ((cfg₀ ⟨x, hx⟩).1) ((cfg₀ ⟨x, hx⟩).2)
          else 0) =
        (∑ x ∈ boundarySphere (cayleyTree_isTree k) 1 1,
          if hx : x ∈ volumeBall (cayleyTree_isTree k) 1 1 then
            tiBoundaryField k β J p u₂ v₂ w₂ x
              ((cfgAt ε δ ⟨x, hx⟩).1) ((cfgAt ε δ ⟨x, hx⟩).2)
          else 0) -
        (∑ x ∈ boundarySphere (cayleyTree_isTree k) 1 1,
          if hx : x ∈ volumeBall (cayleyTree_isTree k) 1 1 then
            tiBoundaryField k β J p u₂ v₂ w₂ x
              ((cfg₀ ⟨x, hx⟩).1) ((cfg₀ ⟨x, hx⟩).2)
          else 0) := by
      linarith
    rw [hdiff_sum u₁ v₁ w₁, hdiff_sum u₂ v₂ w₂] at h1_eq
    exact h1_eq
  have ha : 0 < channelParamA β p := Real.exp_pos _
  have hb : 0 < channelParamB β p := Real.exp_pos _
  have hc : 0 < channelParamC β p := Real.exp_pos _
  have hu_eq : u₁ = u₂ := by
    have hft := hratio_eq false true
    simp only [tiBoundaryField, ite_eq_right hy₁_ne] at hft
    have hdiv := Real.log_injOn_pos (div_pos hu₁ ha) (div_pos hu₂ ha) hft
    exact (div_left_inj₀ ha.ne').mp hdiv
  have hv_eq : v₁ = v₂ := by
    have htf := hratio_eq true false
    simp only [tiBoundaryField, ite_eq_right hy₁_ne] at htf
    have hdiv := Real.log_injOn_pos (div_pos hv₁ hb) (div_pos hv₂ hb) htf
    exact (div_left_inj₀ hb.ne').mp hdiv
  have hw_eq : w₁ = w₂ := by
    have htt := hratio_eq true true
    simp only [tiBoundaryField, ite_eq_right hy₁_ne] at htt
    have hdiv := Real.log_injOn_pos (div_pos hw₁ hc) (div_pos hw₂ hc) htt
    exact (div_left_inj₀ hc.ne').mp hdiv
  exact hne (Prod.ext hu_eq (Prod.ext hv_eq hw_eq))

end TranslationInvariantSGM

end Papers.arxiv_2504_13927
