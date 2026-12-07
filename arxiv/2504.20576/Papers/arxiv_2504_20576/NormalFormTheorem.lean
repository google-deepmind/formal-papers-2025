module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Marangon, Antonio Ponno, Lorenzo
   Zanelli, "From Klein-Gordon-Wave to Schrödinger-Wave: a Normal Form Approach",
   arXiv:2504.20576 (v2), https://arxiv.org/abs/2504.20576, DOI:
   https://doi.org/10.1088/1751-8121/ae31c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20576.LocalPolyAlgebra
public import Papers.arxiv_2504_20576.SecondOrderDynamics
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Second-Order Birkhoff Normal Form Theorem for Klein--Gordon--Wave

This module assembles the main second-order Hamiltonian normal-form theorem for the rescaled
Klein--Gordon--Wave (KGW) system on `BirkhoffPhaseSpace E` together with a concrete
three-dimensional Hermite ground-state witness on `Space3` under standard Lean axioms
(`arXiv:2504.20576v2`, Marangon, Ponno, and Zanelli):

1. **All-order Lie-derivative linearity and variational differentiability**: using the local
   polynomial Poisson algebra `IsLocalPolyFunctional`, iterated Lie derivatives `(lieDeriv K)^[n]`
   and truncated Lie series `lieSeries n s K` are complex-linear and preserve `HasVarGrad` to all
   orders `n : ℕ` across the KGW Hamiltonian hierarchy.
2. **Composed Lie-series transformation and explicit perturbative expansion**: defines
   `kgwLieTransformedHam m₁ m₂ ε = lieSeries m₂ (ε²) kgwG2 (lieSeries m₁ ε kgwG1 (kgwHam ε))`,
   the canonical normal-form Hamiltonian `kgwTransformedHam := kgwLieTransformedHam 2 1`, and
   the remainder `kgwLieRemainder m₁ m₂`, deriving the explicit order-by-order expansion and
   closed cubic-quartic-quintic remainder formula for `(m₁, m₂) = (2, 1)`.
3. **Main normal-form theorem and orbital conservation**: proves `kgw_normalForm_order_two`
   establishing `IsInNormalFormToOrder kgwH kgwK 2 (kgwLieTransformedHam m₁ m₂) kgwZSeq
   (kgwLieRemainder m₁ m₂)` unconditionally for all truncation orders `m₁ ≥ 2` and `m₂ ≥ 1`,
   exact orbital conservation `kgwTruncHam2_conserves_kgwH` of `kgwH = ∫ |ψ|²`, and the unified
   existence package `exists_kgw_normalForm_order_two`.
4. **Joint intended-domain non-vacuity on `Space3`**: constructs `kgwSpace3Witness` from the
   unit-normalized 3D Hermite Gaussian ground state `hermiteSchwartz3 0`, proving unit `L²` mass,
   unbounded free-particle `flowK` dispersion, and simultaneous nonvanishing of `kgwH0`, `kgwZ1`,
   `kgwG1`, `kgwZ2`, and `kgwG2` (`kgw_space3_intended_domain_witness`).

## Main declarations

- `Papers.«arxiv-2504.20576».IsLocalPolyFunctional.iterate_lieDeriv_add`,
  `Papers.«arxiv-2504.20576».IsLocalPolyFunctional.iterate_lieDeriv_smul`,
  `Papers.«arxiv-2504.20576».IsLocalPolyFunctional.lieSeries_add`,
  `Papers.«arxiv-2504.20576».IsLocalPolyFunctional.lieSeries_smul`,
  `Papers.«arxiv-2504.20576».IsLocalPolyFunctional.isBigO_flow_sub_lieSeries`
- `Papers.«arxiv-2504.20576».kgwLieTransformedHam`, `Papers.«arxiv-2504.20576».kgwTransformedHam`,
  `Papers.«arxiv-2504.20576».kgwLieRemainder`,
  `Papers.«arxiv-2504.20576».lieSeries_two_kgwG1_kgwHam_eq`,
  `Papers.«arxiv-2504.20576».kgwLieRemainder_two_one_eq`,
  `Papers.«arxiv-2504.20576».kgwLieTransformedHam_two_one_eq`
- `Papers.«arxiv-2504.20576».isBigO_kgwLieRemainder`,
  `Papers.«arxiv-2504.20576».kgw_normalForm_order_two`,
  `Papers.«arxiv-2504.20576».kgwTransformedHam_isInNormalFormToOrder`,
  `Papers.«arxiv-2504.20576».kgwTruncHam2_conserves_kgwH`,
  `Papers.«arxiv-2504.20576».exists_kgw_normalForm_order_two`
- `Papers.«arxiv-2504.20576».kgwSpace3Witness`,
  `Papers.«arxiv-2504.20576».kgw_space3_intended_domain_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.20576v2`):
- Section 3 (`\label{sec:mainResult}`, `\label{def:normalForm}`, `\label{thm:normalForm}`,
  `\eqref{eq:hamNormForm_mainRes}`, `\eqref{eq:Zdef_mainRes}`, `\eqref{eq:G1def_mainRes}`,
  `\eqref{eq:G2def_mainRes}`, lines 412--478): normal form to order `2` with respect to `h`,
  orbital conservation of `h = \int |\psi|^2`, and main KGW normal-form theorem.
- Section 4 (`\label{sec:normalFormComputation}`, `\eqref{eq:KGW_canonicalTransf}`,
  `\eqref{eq:KGW_transformedHam}`, `\eqref{eq:KGW_firstOrdHomol}`,
  `\eqref{eq:KGW_secondOrdHomol}`, lines 653--683): composed Lie-series expansion of the
  transformed Hamiltonian and hierarchical decoupling of the first- and second-order homological
  equations.

-/

public section

noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory Filter Asymptotics
open scoped SchwartzMap LineDeriv Laplacian Topology

private lemma integral_complex_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ) : (∫ x, ((f x : ℝ) : ℂ) ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

/-! ### 1. All-Order Iterated Lie-Derivative Linearity and Variational Closure -/

section IteratedLieLinearity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pointwise additivity of iterated Lie derivatives `(lieDeriv K)^[n]` on local polynomial
functionals. -/
theorem IsLocalPolyFunctional.iterate_lieDeriv_add {K F₁ F₂ : BirkhoffPhaseSpace E → ℂ}
    (hK : IsLocalPolyFunctional K) (h₁ : IsLocalPolyFunctional F₁)
    (h₂ : IsLocalPolyFunctional F₂) (n : ℕ) (w : BirkhoffPhaseSpace E) :
    ((arxiv_2504_20576.lieDeriv K)^[n] (F₁ + F₂)) w =
      ((arxiv_2504_20576.lieDeriv K)^[n] F₁) w +
        ((arxiv_2504_20576.lieDeriv K)^[n] F₂) w := by
  induction n generalizing w with
  | zero => rfl
  | succ k ih =>
    have hfun : ((arxiv_2504_20576.lieDeriv K)^[k] (F₁ + F₂)) =
        ((arxiv_2504_20576.lieDeriv K)^[k] F₁) + ((arxiv_2504_20576.lieDeriv K)^[k] F₂) :=
      funext ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      hfun, lieDeriv_add_right K (hK.hasVarGrad_iterate_lieDeriv h₁ k)
        (hK.hasVarGrad_iterate_lieDeriv h₂ k) w]

/-- Pointwise complex-scalar homogeneity of `(lieDeriv K)^[n]` on local polynomial functionals. -/
theorem IsLocalPolyFunctional.iterate_lieDeriv_smul {K F : BirkhoffPhaseSpace E → ℂ}
    (hK : IsLocalPolyFunctional K) (c : ℂ) (hF : IsLocalPolyFunctional F)
    (n : ℕ) (w : BirkhoffPhaseSpace E) :
    ((arxiv_2504_20576.lieDeriv K)^[n] (c • F)) w =
      c * ((arxiv_2504_20576.lieDeriv K)^[n] F) w := by
  induction n generalizing w with
  | zero => rfl
  | succ k ih =>
    have hfun : ((arxiv_2504_20576.lieDeriv K)^[k] (c • F)) =
        c • ((arxiv_2504_20576.lieDeriv K)^[k] F) := funext ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfun,
      lieDeriv_smul_right K c (hK.hasVarGrad_iterate_lieDeriv hF k) w]

/-- Pointwise subtraction linearity of `(lieDeriv K)^[n]` on local polynomial functionals. -/
theorem IsLocalPolyFunctional.iterate_lieDeriv_sub {K F₁ F₂ : BirkhoffPhaseSpace E → ℂ}
    (hK : IsLocalPolyFunctional K) (h₁ : IsLocalPolyFunctional F₁)
    (h₂ : IsLocalPolyFunctional F₂) (n : ℕ) (w : BirkhoffPhaseSpace E) :
    ((arxiv_2504_20576.lieDeriv K)^[n] (F₁ - F₂)) w =
      ((arxiv_2504_20576.lieDeriv K)^[n] F₁) w -
        ((arxiv_2504_20576.lieDeriv K)^[n] F₂) w := by
  have hneg : F₁ - F₂ = F₁ + (-1 : ℂ) • F₂ := by ext u; simp [sub_eq_add_neg]
  rw [hneg, hK.iterate_lieDeriv_add h₁ (h₂.smul (-1)) n w,
    hK.iterate_lieDeriv_smul (-1) h₂ n w]
  ring

/-- Finite-sum linearity of `(lieDeriv K)^[n]` on local polynomial functionals. -/
theorem IsLocalPolyFunctional.iterate_lieDeriv_sum {ι : Type*} (s : Finset ι)
    {K : BirkhoffPhaseSpace E → ℂ} {F : ι → BirkhoffPhaseSpace E → ℂ}
    (hK : IsLocalPolyFunctional K) (hF : ∀ i ∈ s, IsLocalPolyFunctional (F i))
    (n : ℕ) (w : BirkhoffPhaseSpace E) :
    ((arxiv_2504_20576.lieDeriv K)^[n] (∑ i ∈ s, F i)) w =
      ∑ i ∈ s, ((arxiv_2504_20576.lieDeriv K)^[n] (F i)) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    cases n with
    | zero => rfl
    | succ k =>
      have h0 : ((arxiv_2504_20576.lieDeriv K)^[k + 1] (0 : BirkhoffPhaseSpace E → ℂ)) = 0 := by
        clear w
        induction k with
        | zero =>
          ext u; exact lieDeriv_const_right K 0 u
        | succ j ihj =>
          rw [Function.iterate_succ_apply', ihj]
          ext u; exact lieDeriv_const_right K 0 u
      simp [h0]
  | insert a s ha ih =>
    have hsum_poly : IsLocalPolyFunctional (∑ i ∈ s, F i) :=
      (IsLocalPolyFunctional.sum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)).congr
        fun u ↦ (Finset.sum_apply u s F).symm
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hK.iterate_lieDeriv_add (hF a (Finset.mem_insert_self a s)) hsum_poly n w,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- Additivity of `lieSeries n s K` on local polynomial functionals. -/
theorem IsLocalPolyFunctional.lieSeries_add (n : ℕ) (s : ℝ) {K F₁ F₂ : BirkhoffPhaseSpace E → ℂ}
    (hK : IsLocalPolyFunctional K) (h₁ : IsLocalPolyFunctional F₁)
    (h₂ : IsLocalPolyFunctional F₂) (w : BirkhoffPhaseSpace E) :
    arxiv_2504_20576.lieSeries n s K (F₁ + F₂) w =
      arxiv_2504_20576.lieSeries n s K F₁ w + arxiv_2504_20576.lieSeries n s K F₂ w := by
  simp only [lieSeries_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hK.iterate_lieDeriv_add h₁ h₂ m w, mul_add]

/-- Complex-scalar homogeneity of `lieSeries n s K` on local polynomial functionals. -/
theorem IsLocalPolyFunctional.lieSeries_smul (n : ℕ) (s : ℝ) {K F : BirkhoffPhaseSpace E → ℂ}
    (hK : IsLocalPolyFunctional K) (c : ℂ) (hF : IsLocalPolyFunctional F)
    (w : BirkhoffPhaseSpace E) :
    arxiv_2504_20576.lieSeries n s K (c • F) w =
      c * arxiv_2504_20576.lieSeries n s K F w := by
  simp only [lieSeries_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hK.iterate_lieDeriv_smul c hF m w]
  ring

/-- Subtraction linearity of `lieSeries n s K` on local polynomial functionals. -/
theorem IsLocalPolyFunctional.lieSeries_sub (n : ℕ) (s : ℝ) {K F₁ F₂ : BirkhoffPhaseSpace E → ℂ}
    (hK : IsLocalPolyFunctional K) (h₁ : IsLocalPolyFunctional F₁)
    (h₂ : IsLocalPolyFunctional F₂) (w : BirkhoffPhaseSpace E) :
    arxiv_2504_20576.lieSeries n s K (F₁ - F₂) w =
      arxiv_2504_20576.lieSeries n s K F₁ w - arxiv_2504_20576.lieSeries n s K F₂ w := by
  have hneg : F₁ - F₂ = F₁ + (-1 : ℂ) • F₂ := by ext u; simp [sub_eq_add_neg]
  rw [hneg, hK.lieSeries_add n s h₁ (h₂.smul (-1)) w, hK.lieSeries_smul n s (-1) h₂ w]
  ring

/-- All-order variational differentiability of `(lieDeriv kgwG1)^[n] F` for any local polynomial
functional `F`. -/
theorem hasVarGrad_iterate_lieDeriv_kgwG1 {F : BirkhoffPhaseSpace E → ℂ}
    (hF : IsLocalPolyFunctional F) (n : ℕ) :
    HasVarGrad ((lieDeriv (kgwG1 (E := E)))^[n] F) :=
  isLocalPolyFunctional_kgwG1.hasVarGrad_iterate_lieDeriv hF n

/-- All-order variational differentiability of `(lieDeriv kgwG2)^[n] F` for any local polynomial
functional `F`. -/
theorem hasVarGrad_iterate_lieDeriv_kgwG2 {F : BirkhoffPhaseSpace E → ℂ}
    (hF : IsLocalPolyFunctional F) (n : ℕ) :
    HasVarGrad ((lieDeriv (kgwG2 (E := E)))^[n] F) :=
  isLocalPolyFunctional_kgwG2.hasVarGrad_iterate_lieDeriv hF n

/-- Unconditional Taylor-Lie asymptotic approximation
`F(Φ^s w) - lieSeries n s K F w = O(s^{n+1})` to every order `n : ℕ` for any Hamiltonian flow `Φ`
of a local polynomial generator `K` acting on a local polynomial observable `F`. -/
theorem IsLocalPolyFunctional.isBigO_flow_sub_lieSeries {K F : BirkhoffPhaseSpace E → ℂ}
    {Φ : ℝ → BirkhoffPhaseSpace E → BirkhoffPhaseSpace E}
    (hK : IsLocalPolyFunctional K) (hF : IsLocalPolyFunctional F)
    (hΦ : IsHamiltonianFlow K Φ) (n : ℕ) (w : BirkhoffPhaseSpace E) :
    (fun s : ℝ ↦ F (Φ s w) - arxiv_2504_20576.lieSeries n s K F w) =O[𝓝 0]
      (fun s : ℝ ↦ s ^ (n + 1)) :=
  hΦ.isBigO_sub_lieSeries n (fun m _ ↦ hK.hasVarGrad_iterate_lieDeriv hF m) w

end IteratedLieLinearity

/-! ### 2. Composed Lie-Series Transformed Hamiltonian and Explicit Expansion -/

section ComposedLieTransformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Composed Lie-series transformed Klein--Gordon--Wave Hamiltonian
`lieSeries m₂ (ε²) kgwG2 (lieSeries m₁ ε kgwG1 (kgwHam ε))` truncated at Lie-series orders
`(m₁, m₂)`. -/
def kgwLieTransformedHam (m₁ m₂ : ℕ) (ε : ℝ) : BirkhoffPhaseSpace E → ℂ :=
  lieSeries m₂ (ε ^ 2) kgwG2 (lieSeries m₁ ε kgwG1 (kgwHam ε))

theorem kgwLieTransformedHam_def (m₁ m₂ : ℕ) (ε : ℝ) :
    kgwLieTransformedHam (E := E) m₁ m₂ ε =
      lieSeries m₂ (ε ^ 2) kgwG2 (lieSeries m₁ ε kgwG1 (kgwHam ε)) := by rfl

@[simp, grind =]
theorem kgwLieTransformedHam_apply (m₁ m₂ : ℕ) (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    kgwLieTransformedHam m₁ m₂ ε w =
      lieSeries m₂ (ε ^ 2) kgwG2 (lieSeries m₁ ε kgwG1 (kgwHam ε)) w := by rfl

/-- At `ε = 0`, `kgwLieTransformedHam m₁ m₂ 0` reduces to the unperturbed Hamiltonian `kgwH0`. -/
theorem kgwLieTransformedHam_zero (m₁ m₂ : ℕ) (w : BirkhoffPhaseSpace E) :
    kgwLieTransformedHam m₁ m₂ 0 w = kgwH0 w := by
  simp [kgwHam_def]

/-- Canonical second-order Lie-series transformed Klein--Gordon--Wave Hamiltonian
`(1 + ε² L_{G_2})(1 + ε L_{G_1} + (ε² / 2) L_{G_1}²) H_ε`. -/
abbrev kgwTransformedHam : ℝ → BirkhoffPhaseSpace E → ℂ :=
  kgwLieTransformedHam (E := E) 2 1

/-- Membership of `kgwLieTransformedHam m₁ m₂ ε` in `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_kgwLieTransformedHam (m₁ m₂ : ℕ) (ε : ℝ) :
    IsLocalPolyFunctional (kgwLieTransformedHam (E := E) m₁ m₂ ε) :=
  isLocalPolyFunctional_kgwG2.lieSeries m₂ (ε ^ 2)
    (isLocalPolyFunctional_kgwG1.lieSeries m₁ ε (isLocalPolyFunctional_kgwHam ε))

/-- Global Schwartz variational differentiability of `kgwLieTransformedHam m₁ m₂ ε`. -/
theorem hasVarGrad_kgwLieTransformedHam (m₁ m₂ : ℕ) (ε : ℝ) :
    HasVarGrad (kgwLieTransformedHam (E := E) m₁ m₂ ε) :=
  (isLocalPolyFunctional_kgwLieTransformedHam m₁ m₂ ε).hasVarGrad

/-- Normal-form remainder functional
`kgwLieTransformedHam m₁ m₂ ε w - truncNormalForm kgwH kgwK 2 kgwZSeq ε w` of the `(m₁, m₂)`-order
composed Lie-series transformation. -/
def kgwLieRemainder (m₁ m₂ : ℕ) (ε : ℝ) (w : BirkhoffPhaseSpace E) : ℂ :=
  kgwLieTransformedHam m₁ m₂ ε w - truncNormalForm kgwH kgwK 2 kgwZSeq ε w

theorem kgwLieRemainder_def (m₁ m₂ : ℕ) (ε : ℝ) :
    kgwLieRemainder (E := E) m₁ m₂ ε = fun w ↦
      kgwLieTransformedHam m₁ m₂ ε w - truncNormalForm kgwH kgwK 2 kgwZSeq ε w := by rfl

@[simp, grind =]
theorem kgwLieRemainder_apply (m₁ m₂ : ℕ) (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    kgwLieRemainder m₁ m₂ ε w =
      kgwLieTransformedHam m₁ m₂ ε w - truncNormalForm kgwH kgwK 2 kgwZSeq ε w := by rfl

/-- Remainder expressed directly against `kgwTruncHam2 ε`. -/
theorem kgwLieRemainder_eq_sub_kgwTruncHam2 (m₁ m₂ : ℕ) (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    kgwLieRemainder m₁ m₂ ε w = kgwLieTransformedHam m₁ m₂ ε w - kgwTruncHam2 ε w := by
  rw [kgwLieRemainder_apply, kgwTruncHam2_def]

/-- Vanishing of `kgwLieRemainder m₁ m₂` at `ε = 0`. -/
theorem kgwLieRemainder_zero (m₁ m₂ : ℕ) (w : BirkhoffPhaseSpace E) :
    kgwLieRemainder m₁ m₂ 0 w = 0 := by
  rw [kgwLieRemainder_eq_sub_kgwTruncHam2, kgwLieTransformedHam_zero, kgwTruncHam2_zero, sub_self]

/-- Membership of `kgwLieRemainder m₁ m₂ ε` in `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_kgwLieRemainder (m₁ m₂ : ℕ) (ε : ℝ) :
    IsLocalPolyFunctional (kgwLieRemainder (E := E) m₁ m₂ ε) := by
  have htrunc : IsLocalPolyFunctional (kgwTruncHam2 (E := E) ε) :=
    ((isLocalPolyFunctional_kgwH0.add (isLocalPolyFunctional_kgwZ1.const_mul (ε : ℂ))).add
      (isLocalPolyFunctional_kgwZ2.const_mul ((ε ^ 2 : ℝ) : ℂ))).congr
      fun w ↦ (kgwTruncHam2_apply ε w).symm
  exact ((isLocalPolyFunctional_kgwLieTransformedHam m₁ m₂ ε).sub htrunc).congr
    fun w ↦ (kgwLieRemainder_eq_sub_kgwTruncHam2 m₁ m₂ ε w).symm

/-- Global Schwartz variational differentiability of `kgwLieRemainder m₁ m₂ ε`. -/
theorem hasVarGrad_kgwLieRemainder (m₁ m₂ : ℕ) (ε : ℝ) :
    HasVarGrad (kgwLieRemainder (E := E) m₁ m₂ ε) :=
  (isLocalPolyFunctional_kgwLieRemainder m₁ m₂ ε).hasVarGrad

/-- Linearity expansion `(lieDeriv kgwG1)^[k] (kgwHam ε) = (lieDeriv kgwG1)^[k] kgwH0 +
ε (lieDeriv kgwG1)^[k] kgwH1` for every order `k : ℕ`. -/
theorem iterate_lieDeriv_kgwG1_kgwHam (k : ℕ) (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    ((lieDeriv kgwG1)^[k] (kgwHam ε)) w =
      ((lieDeriv kgwG1)^[k] kgwH0) w + (ε : ℂ) * ((lieDeriv kgwG1)^[k] kgwH1) w := by
  have hham : kgwHam (E := E) ε = kgwH0 + (ε : ℂ) • kgwH1 := funext (kgwHam_def ε)
  rw [hham, isLocalPolyFunctional_kgwG1.iterate_lieDeriv_add isLocalPolyFunctional_kgwH0
    (isLocalPolyFunctional_kgwH1.smul (ε : ℂ)) k w,
    isLocalPolyFunctional_kgwG1.iterate_lieDeriv_smul (ε : ℂ) isLocalPolyFunctional_kgwH1 k w]

/-- Explicit expansion of the inner second-order Lie series `(1 + ε L_{G_1} + (ε² / 2) L_{G_1}²)
H_ε` into `H_0 + ε Z_1 + ε² F_2 + (ε³ / 2) L_{G_1}² H_1`. -/
theorem lieSeries_two_kgwG1_kgwHam_eq (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    lieSeries 2 ε kgwG1 (kgwHam ε) w =
      kgwH0 w + (ε : ℂ) * kgwZ1 w + ((ε ^ 2 : ℝ) : ℂ) * kgwF2 w +
        (((ε ^ 3 / 2 : ℝ)) : ℂ) * ((lieDeriv kgwG1)^[2] kgwH1) w := by
  rw [lieSeries_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [iterate_lieDeriv_kgwG1_kgwHam 0 ε w, iterate_lieDeriv_kgwG1_kgwHam 1 ε w,
    iterate_lieDeriv_kgwG1_kgwHam 2 ε w]
  simp only [Function.iterate_zero_apply, Function.iterate_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
    div_one]
  have hZ1 : lieDeriv kgwG1 kgwH0 w = kgwZ1 w - kgwH1 w :=
    congrFun (lieDeriv_kgwG1_kgwH0 (E := E)) w
  have hF2 : kgwF2 w = lieDeriv kgwG1 kgwH1 w + (1 / 2 : ℂ) * ((lieDeriv kgwG1)^[2] kgwH0) w :=
    kgwF2_apply w
  rw [hZ1, hF2]
  push_cast
  ring

/-- Explicit cubic-quartic-quintic polynomial formula for the canonical normal-form remainder
`kgwLieRemainder 2 1 ε w`. -/
theorem kgwLieRemainder_two_one_eq (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    kgwLieRemainder 2 1 ε w =
      ((ε ^ 3 : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * ((lieDeriv kgwG1)^[2] kgwH1) w + lieDeriv kgwG2 kgwZ1 w) +
        ((ε ^ 4 : ℝ) : ℂ) * lieDeriv kgwG2 kgwF2 w +
        (((ε ^ 5 / 2 : ℝ)) : ℂ) * lieDeriv kgwG2 ((lieDeriv kgwG1)^[2] kgwH1) w := by
  have hS1_fn : lieSeries 2 ε (kgwG1 (E := E)) (kgwHam ε) =
      ((kgwH0 + (ε : ℂ) • kgwZ1) + ((ε ^ 2 : ℝ) : ℂ) • kgwF2) +
        (((ε ^ 3 / 2 : ℝ)) : ℂ) • ((lieDeriv kgwG1)^[2] kgwH1) := by
    ext u
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc] using
      lieSeries_two_kgwG1_kgwHam_eq ε u
  have hL2H1 : HasVarGrad ((lieDeriv (kgwG1 (E := E)))^[2] kgwH1) :=
    hasVarGrad_iterate_lieDeriv_kgwG1 isLocalPolyFunctional_kgwH1 2
  have h01 : HasVarGrad (kgwH0 (E := E) + (ε : ℂ) • kgwZ1) :=
    hasVarGrad_kgwH0.add (hasVarGrad_kgwZ1.smul _)
  have h012 : HasVarGrad ((kgwH0 (E := E) + (ε : ℂ) • kgwZ1) + ((ε ^ 2 : ℝ) : ℂ) • kgwF2) :=
    h01.add (hasVarGrad_kgwF2.smul _)
  rw [kgwLieRemainder_eq_sub_kgwTruncHam2, kgwLieTransformedHam_apply, lieSeries_def,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Function.iterate_zero_apply, Function.iterate_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one, Complex.ofReal_one, one_mul]
  rw [hS1_fn]
  rw [lieDeriv_add_right kgwG2 h012 (hL2H1.smul _) w,
    lieDeriv_add_right kgwG2 h01 (hasVarGrad_kgwF2.smul _) w,
    lieDeriv_add_right kgwG2 hasVarGrad_kgwH0 (hasVarGrad_kgwZ1.smul _) w,
    lieDeriv_smul_right kgwG2 (ε : ℂ) hasVarGrad_kgwZ1 w,
    lieDeriv_smul_right kgwG2 ((ε ^ 2 : ℝ) : ℂ) hasVarGrad_kgwF2 w,
    lieDeriv_smul_right kgwG2 (((ε ^ 3 / 2 : ℝ)) : ℂ) hL2H1 w]
  have hZ2 : lieDeriv kgwG2 kgwH0 w = kgwZ2 w - kgwF2 w :=
    congrFun (lieDeriv_kgwG2_kgwH0 (E := E)) w
  rw [kgwTruncHam2_apply, hZ2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Explicit order-by-order Lie-derivative expansion of the transformed KGW Hamiltonian
`kgwLieTransformedHam 2 1 ε w` displaying the first-order term `L_{G_1} H_0 + H_1` and the
second-order term `L_{G_2} H_0 + L_{G_1} H_1 + (1 / 2) L_{G_1}² H_0` prior to homological
substitution. -/
theorem kgwLieTransformedHam_two_one_eq (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    kgwLieTransformedHam 2 1 ε w =
      kgwH0 w + (ε : ℂ) * (lieDeriv kgwG1 kgwH0 w + kgwH1 w) +
        ((ε ^ 2 : ℝ) : ℂ) * (lieDeriv kgwG2 kgwH0 w + lieDeriv kgwG1 kgwH1 w +
          (1 / 2 : ℂ) * ((lieDeriv kgwG1)^[2] kgwH0) w) +
        kgwLieRemainder 2 1 ε w := by
  have h1 : lieDeriv kgwG1 kgwH0 w + kgwH1 w = kgwZ1 w := by
    rw [congrFun (lieDeriv_kgwG1_kgwH0 (E := E)) w, Pi.sub_apply, sub_add_cancel]
  have h2 : lieDeriv kgwG2 kgwH0 w + lieDeriv kgwG1 kgwH1 w +
      (1 / 2 : ℂ) * ((lieDeriv kgwG1)^[2] kgwH0) w = kgwZ2 w := by
    rw [congrFun (lieDeriv_kgwG2_kgwH0 (E := E)) w, Pi.sub_apply, add_assoc, ← kgwF2_apply w,
      sub_add_cancel]
  rw [h1, h2, ← kgwTruncHam2_apply, kgwLieRemainder_eq_sub_kgwTruncHam2, add_sub_cancel]

/-- Direct normal-form decomposition `kgwTransformedHam ε w = H_0(w) + ε Z_1(w) + ε² Z_2(w) +
kgwLieRemainder 2 1 ε w`. -/
theorem kgwTransformedHam_eq_kgwTruncHam2_add (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    kgwTransformedHam ε w =
      kgwH0 w + (ε : ℂ) * kgwZ1 w + ((ε ^ 2 : ℝ) : ℂ) * kgwZ2 w + kgwLieRemainder 2 1 ε w := by
  rw [← kgwTruncHam2_apply, kgwLieRemainder_eq_sub_kgwTruncHam2, add_sub_cancel]

end ComposedLieTransformation

/-! ### 3. General Truncation Remainder Bound, Headline Normal Form Theorem, and Conservation -/

section NormalFormMainTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma isBigO_pow_mul_const {d : ℕ} (hd : 3 ≤ d) (c : ℂ) :
    (fun ε : ℝ ↦ ((ε ^ d : ℝ) : ℂ) * c) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖c‖, ?_⟩
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with ε hε
  have habs : |ε| ≤ 1 := abs_le.mpr hε
  have hpow : |ε| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg ε) habs
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, pow_add, Real.norm_eq_abs, abs_pow]
  calc
    |ε| ^ 3 * |ε| ^ k * ‖c‖ ≤ |ε| ^ 3 * 1 * ‖c‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (pow_nonneg (abs_nonneg ε) 3)) (norm_nonneg c)
    _ = ‖c‖ * |ε| ^ 3 := by ring

private def lieDoubleTerm (j k : ℕ) (ε : ℝ) (w : BirkhoffPhaseSpace E) : ℂ :=
  ((((ε ^ 2) ^ j : ℝ) / (j.factorial : ℝ) : ℝ) : ℂ) *
    ((((ε ^ k : ℝ) / (k.factorial : ℝ) : ℝ) : ℂ) *
      (((lieDeriv kgwG2)^[j] ((lieDeriv kgwG1)^[k] kgwH0)) w +
        (ε : ℂ) * ((lieDeriv kgwG2)^[j] ((lieDeriv kgwG1)^[k] kgwH1)) w))

private lemma isBigO_lieDoubleTerm {j k : ℕ} (hjk : 3 ≤ 2 * j + k) (w : BirkhoffPhaseSpace E) :
    (fun ε : ℝ ↦ lieDoubleTerm j k ε w) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
  let denom : ℂ := (((j.factorial : ℝ) * (k.factorial : ℝ) : ℝ) : ℂ)
  let c₀ : ℂ := denom⁻¹ * ((lieDeriv kgwG2)^[j] ((lieDeriv kgwG1)^[k] kgwH0)) w
  let c₁ : ℂ := denom⁻¹ * ((lieDeriv kgwG2)^[j] ((lieDeriv kgwG1)^[k] kgwH1)) w
  have hpt : (fun ε : ℝ ↦ lieDoubleTerm j k ε w) =
      fun ε : ℝ ↦ ((ε ^ (2 * j + k) : ℝ) : ℂ) * c₀ +
        ((ε ^ (2 * j + k + 1) : ℝ) : ℂ) * c₁ := by
    ext ε
    dsimp only [lieDoubleTerm, c₀, c₁, denom]
    rw [← pow_mul, pow_add, pow_add, pow_one]
    push_cast
    ring
  rw [hpt]
  exact (isBigO_pow_mul_const hjk c₀).add (isBigO_pow_mul_const (by omega) c₁)

private lemma kgwLieTransformedHam_eq_doubleSum (m₁ m₂ : ℕ) (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    kgwLieTransformedHam m₁ m₂ ε w =
      ∑ j ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.range (m₁ + 1), lieDoubleTerm j k ε w := by
  rw [kgwLieTransformedHam_apply, lieSeries_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner_eq : lieSeries m₁ ε (kgwG1 (E := E)) (kgwHam ε) =
      ∑ k ∈ Finset.range (m₁ + 1),
        (((ε ^ k : ℝ) / (k.factorial : ℝ) : ℝ) : ℂ) •
          ((lieDeriv kgwG1)^[k] (kgwHam ε)) := by
    ext u; simp [lieSeries_def, Finset.sum_apply]
  have hpoly_term : ∀ k ∈ Finset.range (m₁ + 1),
      IsLocalPolyFunctional
        ((((ε ^ k : ℝ) / (k.factorial : ℝ) : ℝ) : ℂ) •
          ((lieDeriv (kgwG1 (E := E)))^[k] (kgwHam ε))) :=
    fun k _ ↦ (isLocalPolyFunctional_kgwG1.iterate_lieDeriv
      (isLocalPolyFunctional_kgwHam ε) k).smul _
  rw [hinner_eq,
    isLocalPolyFunctional_kgwG2.iterate_lieDeriv_sum (Finset.range (m₁ + 1)) hpoly_term j w,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hham_k : ((lieDeriv (kgwG1 (E := E)))^[k] (kgwHam ε)) =
      ((lieDeriv kgwG1)^[k] kgwH0) + (ε : ℂ) • ((lieDeriv kgwG1)^[k] kgwH1) :=
    funext (iterate_lieDeriv_kgwG1_kgwHam k ε)
  have hk0 :=
    isLocalPolyFunctional_kgwG1.iterate_lieDeriv (isLocalPolyFunctional_kgwH0 (E := E)) k
  have hk1 :=
    isLocalPolyFunctional_kgwG1.iterate_lieDeriv (isLocalPolyFunctional_kgwH1 (E := E)) k
  rw [isLocalPolyFunctional_kgwG2.iterate_lieDeriv_smul _
      (isLocalPolyFunctional_kgwG1.iterate_lieDeriv (isLocalPolyFunctional_kgwHam ε) k) j w,
    hham_k, isLocalPolyFunctional_kgwG2.iterate_lieDeriv_add hk0 (hk1.smul (ε : ℂ)) j w,
    isLocalPolyFunctional_kgwG2.iterate_lieDeriv_smul (ε : ℂ) hk1 j w]
  rfl

/-- Asymptotic cubic remainder bound `kgwLieRemainder m₁ m₂ ε w = O(ε³)` as `ε → 0` for all
truncation orders `m₁ ≥ 2` and `m₂ ≥ 1` and every phase-space point `w : BirkhoffPhaseSpace E`. -/
theorem isBigO_kgwLieRemainder {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (w : BirkhoffPhaseSpace E) :
    (fun ε : ℝ ↦ kgwLieRemainder m₁ m₂ ε w) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
  have hR21 : (fun ε : ℝ ↦ kgwLieRemainder 2 1 ε w) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
    have hpt : (fun ε : ℝ ↦ kgwLieRemainder 2 1 ε w) =
        fun ε : ℝ ↦
          (((ε ^ 3 : ℝ) : ℂ) *
              ((1 / 2 : ℂ) * ((lieDeriv kgwG1)^[2] kgwH1) w + lieDeriv kgwG2 kgwZ1 w) +
            ((ε ^ 4 : ℝ) : ℂ) * lieDeriv kgwG2 kgwF2 w) +
          ((ε ^ 5 : ℝ) : ℂ) *
            ((1 / 2 : ℂ) * lieDeriv kgwG2 ((lieDeriv kgwG1)^[2] kgwH1) w) := by
      ext ε
      rw [kgwLieRemainder_two_one_eq]
      push_cast
      ring
    rw [hpt]
    exact ((isBigO_pow_mul_const le_rfl _).add (isBigO_pow_mul_const (by decide) _)).add
      (isBigO_pow_mul_const (by decide) _)
  have hsplit : ∀ ε : ℝ, kgwLieRemainder m₁ m₂ ε w =
      kgwLieRemainder 2 1 ε w +
        ((∑ j ∈ Finset.range 2, ∑ k ∈ Finset.Ico 3 (m₁ + 1), lieDoubleTerm j k ε w) +
          ∑ j ∈ Finset.Ico 2 (m₂ + 1), ∑ k ∈ Finset.range (m₁ + 1), lieDoubleTerm j k ε w) := by
    intro ε
    have hdiff : kgwLieTransformedHam m₁ m₂ ε w - kgwLieTransformedHam 2 1 ε w =
        (∑ j ∈ Finset.range 2, ∑ k ∈ Finset.Ico 3 (m₁ + 1), lieDoubleTerm j k ε w) +
          ∑ j ∈ Finset.Ico 2 (m₂ + 1), ∑ k ∈ Finset.range (m₁ + 1), lieDoubleTerm j k ε w := by
      rw [kgwLieTransformedHam_eq_doubleSum m₁ m₂ ε w, kgwLieTransformedHam_eq_doubleSum 2 1 ε w]
      rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ m₂ + 1 by omega)]
      have hhead : (∑ j ∈ Finset.range 2, ∑ k ∈ Finset.range (m₁ + 1), lieDoubleTerm j k ε w) =
          (∑ j ∈ Finset.range 2, ∑ k ∈ Finset.range 3, lieDoubleTerm j k ε w) +
            ∑ j ∈ Finset.range 2, ∑ k ∈ Finset.Ico 3 (m₁ + 1), lieDoubleTerm j k ε w := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦
          (Finset.sum_range_add_sum_Ico _ (show 3 ≤ m₁ + 1 by omega)).symm
      rw [hhead]
      ring
    rw [kgwLieRemainder_apply, kgwLieRemainder_apply, ← hdiff]
    ring
  simp_rw [hsplit]
  have hfin_sum : ∀ (s : Finset ℕ) {f : ℕ → ℝ → ℂ},
      (∀ i ∈ s, (f i) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3)) →
      (fun ε : ℝ ↦ ∑ i ∈ s, f i ε) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using Asymptotics.isBigO_zero (fun ε : ℝ ↦ ε ^ 3) (𝓝 0)
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hsum1 : (fun ε : ℝ ↦
      ∑ j ∈ Finset.range 2, ∑ k ∈ Finset.Ico 3 (m₁ + 1), lieDoubleTerm j k ε w) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 3) :=
    hfin_sum (Finset.range 2) fun j _ ↦
      hfin_sum (Finset.Ico 3 (m₁ + 1)) (f := fun k ε ↦ lieDoubleTerm j k ε w) fun k hk ↦ by
        have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
        exact isBigO_lieDoubleTerm (by omega) w
  have hsum2 : (fun ε : ℝ ↦
      ∑ j ∈ Finset.Ico 2 (m₂ + 1), ∑ k ∈ Finset.range (m₁ + 1), lieDoubleTerm j k ε w) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 3) :=
    hfin_sum (Finset.Ico 2 (m₂ + 1)) fun j hj ↦
      hfin_sum (Finset.range (m₁ + 1)) (f := fun k ε ↦ lieDoubleTerm j k ε w) fun k _ ↦ by
        have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
        exact isBigO_lieDoubleTerm (by omega) w
  exact hR21.add (hsum1.add hsum2)

/-- **Second-Order Birkhoff Normal Form Theorem for Klein--Gordon--Wave**: for every pair of
truncation orders `m₁ ≥ 2` and `m₂ ≥ 1`, the composed Lie-series Hamiltonian
`kgwLieTransformedHam m₁ m₂` is in normal form to order `2` with respect to `kgwH` on
`BirkhoffPhaseSpace E`, with normal-form corrections `kgwZSeq` (`Z_1 = kgwZ1`, `Z_2 = kgwZ2`) and
`O(ε³)` remainder `kgwLieRemainder m₁ m₂`. -/
theorem kgw_normalForm_order_two {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    IsInNormalFormToOrder (E := E) kgwH kgwK 2 (kgwLieTransformedHam m₁ m₂)
      kgwZSeq (kgwLieRemainder m₁ m₂) := by
  rw [isInNormalFormToOrder_def]
  refine ⟨hasVarGrad_kgwH, hasVarGrad_kgwK, funext fieldPoissonBracket_kgwH_kgwK,
    fun ε w ↦ by rw [kgwLieRemainder_apply, add_sub_cancel], fun j hj ↦ ?_,
    isBigO_kgwLieRemainder hm₁ hm₂⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
  interval_cases j
  · rw [kgwZSeq_one]; exact ⟨hasVarGrad_kgwZ1, funext fieldPoissonBracket_kgwZ1_kgwH⟩
  · rw [kgwZSeq_two]; exact ⟨hasVarGrad_kgwZ2, funext fieldPoissonBracket_kgwZ2_kgwH⟩

/-- Specialization of `kgw_normalForm_order_two` to the canonical `(2, 1)`-truncated Lie-series
Hamiltonian `kgwTransformedHam`. -/
theorem kgwTransformedHam_isInNormalFormToOrder :
    IsInNormalFormToOrder (E := E) kgwH kgwK 2 kgwTransformedHam
      kgwZSeq (kgwLieRemainder 2 1) :=
  kgw_normalForm_order_two le_rfl le_rfl

/-- Exact orbital conservation of the massive harmonic-oscillator action `kgwH` (`∫ ‖ψ(x)‖² dx`)
along any trajectory `γ : ℝ → BirkhoffPhaseSpace E` governed by the second-order truncated normal
form Hamiltonian `kgwTruncHam2 ε`. -/
theorem kgwTruncHam2_conserves_kgwH {ε : ℝ} {γ : ℝ → BirkhoffPhaseSpace E}
    (hγ : ∀ τ, HasDerivAt (fun s ↦ kgwH (γ s)) (lieDeriv (kgwTruncHam2 ε) kgwH (γ τ)) τ)
    (τ : ℝ) :
    kgwH (γ τ) = kgwH (γ 0) ∧ ∫ x, ‖(γ τ).1 x‖ ^ 2 = ∫ x, ‖(γ 0).1 x‖ ^ 2 := by
  have hH : kgwH (γ τ) = kgwH (γ 0) :=
    kgwTransformedHam_isInNormalFormToOrder.conserves_along_orbit
      (by simpa only [← kgwTruncHam2_def] using hγ) τ
  refine ⟨hH, ?_⟩
  have hnorm : ∀ t : ℝ, kgwH (γ t) = ((∫ x, ‖(γ t).1 x‖ ^ 2 : ℝ) : ℂ) := fun t ↦ by
    rw [kgwH_eq_integral_norm_sq, integral_complex_ofReal]
  exact Complex.ofReal_injective (by rw [← hnorm τ, ← hnorm 0, hH])

/-- Orbital conservation of `kgwH` and `∫ ‖ψ(x)‖² dx` along any one-parameter Hamiltonian flow `Φ`
generated by `kgwTruncHam2 ε`. -/
theorem IsHamiltonianFlow.kgwTruncHam2_conserves_kgwH {ε : ℝ}
    {Φ : ℝ → BirkhoffPhaseSpace E → BirkhoffPhaseSpace E}
    (hΦ : IsHamiltonianFlow (kgwTruncHam2 ε) Φ) (τ : ℝ) (w₀ : BirkhoffPhaseSpace E) :
    kgwH (Φ τ w₀) = kgwH w₀ ∧ ∫ x, ‖(Φ τ w₀).1 x‖ ^ 2 = ∫ x, ‖w₀.1 x‖ ^ 2 := by
  have hcons := arxiv_2504_20576.kgwTruncHam2_conserves_kgwH
    (γ := fun s ↦ Φ s w₀) (fun s ↦ hΦ.hasDerivAt hasVarGrad_kgwH s w₀) τ
  simpa only [hΦ.map_zero w₀] using hcons

/-- Complete existence and characterization package for the second-order Birkhoff normal form of
the Klein--Gordon--Wave Hamiltonian on `BirkhoffPhaseSpace E`, bundling:
1. the normal-form decomposition `IsInNormalFormToOrder kgwH kgwK 2 kgwTransformedHam kgwZSeq R₃`,
2. the averaging and forcing relations `Z₁ = ⟨H_1⟩`, `Z₂ = ⟨F_2⟩`, and
   `F₂ = L_{G_1} H_1 + (1 / 2) L_{G_1}² H_0`,
3. convergence (`HasSum`) of the full infinite operator Neumann series `(1 + L_h⁻¹ L_k)⁻¹` to
   `G₁` and `G₂`, zero `flowH`-averages, and the first- and second-order homological equations,
4. the explicit Schwartz integral representations for `Z₁`, `Z₂`, `G₁`, and `G₂`, and
5. exact orbital conservation of `kgwH = ∫ |ψ|²` along trajectories of `kgwTruncHam2 ε`. -/
theorem exists_kgw_normalForm_order_two :
    ∃ (G₁ G₂ Z₁ Z₂ F₂ : BirkhoffPhaseSpace E → ℂ) (R₃ : ℝ → BirkhoffPhaseSpace E → ℂ),
      (∀ ε, kgwTransformedHam ε = lieSeries 1 (ε ^ 2) G₂ (lieSeries 2 ε G₁ (kgwHam ε))) ∧
      kgwZSeq 1 = Z₁ ∧ kgwZSeq 2 = Z₂ ∧
      IsInNormalFormToOrder kgwH kgwK 2 kgwTransformedHam kgwZSeq R₃ ∧
      Z₁ = flowAvg kgwH1 ∧ Z₂ = flowAvg F₂ ∧
      F₂ = lieDeriv G₁ kgwH1 + (1 / 2 : ℂ) • ((lieDeriv G₁)^[2] kgwH0) ∧
      (∀ w, HasSum
        (fun m : ℕ ↦ ((-1 : ℂ) ^ m) *
          ((lieDerivHInv ∘ lieDeriv kgwK)^[m] (lieDerivHInv (flowDev kgwH1))) w)
        (G₁ w)) ∧
      (∀ w, HasSum
        (fun m : ℕ ↦ ((-1 : ℂ) ^ m) *
          ((lieDerivHInv ∘ lieDeriv kgwK)^[m] (lieDerivHInv (flowDev F₂))) w)
        (G₂ w)) ∧
      flowAvg G₁ = 0 ∧ flowAvg G₂ = 0 ∧
      -lieDeriv kgwH0 G₁ + kgwH1 = Z₁ ∧ -lieDeriv kgwH0 G₂ + F₂ = Z₂ ∧
      (∀ w, Z₁ w =
        (1 / 2 : ℂ) * (∫ x, gradDot (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1) x) +
          (1 / 2 : ℂ) * (∫ x, gradDot w.1 (conjSchwartz w.1) x) +
          ∫ x, (w.2.1 x : ℂ) * (w.1 x * star (w.1 x))) ∧
      (∀ w, Z₂ w =
        (-(1 / 8 : ℂ) * ∫ x, Δ w.1 x * star (Δ w.1 x)) +
          ((1 / 4 : ℂ) *
            ∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * Δ w.1 x + w.1 x * Δ (conjSchwartz w.1) x)) +
          ((Complex.I / 16) *
            ∫ x, (w.2.2 x : ℂ) * (star (w.1 x) * Δ w.1 x - w.1 x * Δ (conjSchwartz w.1) x)) -
          ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x * star (w.1 x))) +
          ((1 / 16 : ℂ) * ∫ x, (w.1 x * star (w.1 x)) ^ 2)) ∧
      (∀ w, G₁ w =
        (Complex.I / 8) *
            (∫ x, gradDot w.1 w.1 x - gradDot (conjSchwartz w.1) (conjSchwartz w.1) x) +
          (Complex.I / 4) * (∫ x, (w.2.1 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
          (1 / 8 : ℂ) * ∫ x, (w.2.2 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) ∧
      (∀ w, G₂ w =
        (-(Complex.I / 16) * ∫ x, (Δ w.1 x ^ 2 - Δ (conjSchwartz w.1) x ^ 2)) +
          ((Complex.I / 16) * ∫ x, (w.1 x * star (w.1 x)) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
          ((Complex.I / 128) * ∫ x, (w.1 x ^ 4 - star (w.1 x) ^ 4)) -
          ((Complex.I / 16) * ∫ x, (Δ w.2.1 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
          ((Complex.I / 4) *
            ∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x)) -
          ((Complex.I / 4) * ∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
          ((3 / 16 : ℂ) *
            ∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x + star (w.1 x) * Δ (conjSchwartz w.1) x)) -
          ((3 / 8 : ℂ) * ∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) +
          ((3 * Complex.I / 16) * ∫ x, (w.2.2 x : ℂ) ^ 2 * (w.1 x ^ 2 - star (w.1 x) ^ 2)) -
          ((1 / 32 : ℂ) * ∫ x, (Δ w.2.2 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2))) ∧
      (∀ (ε : ℝ) (γ : ℝ → BirkhoffPhaseSpace E),
        (∀ τ, HasDerivAt (fun s ↦ kgwH (γ s)) (lieDeriv (kgwTruncHam2 ε) kgwH (γ τ)) τ) →
        ∀ τ, kgwH (γ τ) = kgwH (γ 0) ∧ ∫ x, ‖(γ τ).1 x‖ ^ 2 = ∫ x, ‖(γ 0).1 x‖ ^ 2) :=
  ⟨kgwG1, kgwG2, kgwZ1, kgwZ2, kgwF2, kgwLieRemainder 2 1,
    fun ε ↦ kgwLieTransformedHam_def 2 1 ε, kgwZSeq_one, kgwZSeq_two,
    kgwTransformedHam_isInNormalFormToOrder, kgwZ1_def, kgwZ2_def, kgwF2_def,
    hasSum_neumann_kgwG1, hasSum_neumann_kgwG2, flowAvg_kgwG1, flowAvg_kgwG2,
    firstOrder_homological_eq, secondOrder_homological_eq, kgwZ1_eq_explicit, kgwZ2_eq_explicit,
    kgwG1_eq_explicit, kgwG2_eq_explicit, fun _ _ hγ τ ↦ kgwTruncHam2_conserves_kgwH hγ τ⟩

end NormalFormMainTheorem

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness on `Space3` -/

section Space3IntendedDomainWitness

private lemma hermiteSchwartz3_zero_pos (x : Space3) : 0 < hermiteSchwartz3 0 x := by
  rw [hermiteSchwartz3_apply]
  refine Finset.prod_pos fun _ _ ↦ ?_
  simp only [Pi.zero_apply, TauCeti.hermiteFunction_zero]
  positivity

private lemma integral_pos_of_schwartz_pos (g : 𝓢(Space3, ℝ)) (hnonneg : ∀ x, 0 ≤ g x)
    (hpos0 : 0 < g 0) : 0 < ∫ x : Space3, g x := by
  refine lt_of_le_of_ne (integral_nonneg hnonneg) fun h0 ↦ hpos0.ne' ?_
  have hae := (integral_eq_zero_iff_of_nonneg hnonneg g.integrable).mp h0.symm
  exact congrFun ((Continuous.ae_eq_iff_eq (μ := volume) g.continuous continuous_zero).mp hae) 0

private lemma integral_hermiteSchwartz3_zero_sq :
    ∫ x : Space3, (hermiteSchwartz3 0 x) ^ 2 = 1 := by
  simpa [sq] using
    (isOrthonormalSchwartzFamily_iff_ite hermiteSchwartz3).mp
      isOrthonormalSchwartzFamily_hermiteSchwartz3 0 0

private lemma integral_hermiteSchwartz3_zero_cube_pos :
    0 < ∫ x : Space3, (hermiteSchwartz3 0 x) ^ 3 := by
  let φ₀ : 𝓢(Space3, ℝ) := hermiteSchwartz3 0
  let g₃ : 𝓢(Space3, ℝ) := schwartzMul φ₀ (schwartzMul φ₀ φ₀)
  have hpt : (fun x : Space3 ↦ (φ₀ x) ^ 3) = fun x ↦ g₃ x := by
    ext x; simp only [g₃, schwartzMul_apply]; ring
  rw [show (fun x : Space3 ↦ (hermiteSchwartz3 0 x) ^ 3) = fun x ↦ g₃ x from hpt]
  refine integral_pos_of_schwartz_pos g₃ (fun x ↦ ?_) ?_
  · simp only [g₃, φ₀, schwartzMul_apply]
    exact mul_nonneg (hermiteSchwartz3_zero_pos x).le
      (mul_nonneg (hermiteSchwartz3_zero_pos x).le (hermiteSchwartz3_zero_pos x).le)
  · simp only [g₃, φ₀, schwartzMul_apply]
    exact mul_pos (hermiteSchwartz3_zero_pos 0)
      (mul_pos (hermiteSchwartz3_zero_pos 0) (hermiteSchwartz3_zero_pos 0))

private lemma integral_hermiteSchwartz3_zero_quartic_pos :
    0 < ∫ x : Space3, (hermiteSchwartz3 0 x) ^ 4 := by
  let φ₀ : 𝓢(Space3, ℝ) := hermiteSchwartz3 0
  let g₄ : 𝓢(Space3, ℝ) := schwartzMul (schwartzMul φ₀ φ₀) (schwartzMul φ₀ φ₀)
  have hpt : (fun x : Space3 ↦ (φ₀ x) ^ 4) = fun x ↦ g₄ x := by
    ext x; simp only [g₄, schwartzMul_apply]; ring
  rw [show (fun x : Space3 ↦ (hermiteSchwartz3 0 x) ^ 4) = fun x ↦ g₄ x from hpt]
  refine integral_pos_of_schwartz_pos g₄ (fun x ↦ ?_) ?_
  · simp only [g₄, φ₀, schwartzMul_apply]
    exact mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  · simp only [g₄, φ₀, schwartzMul_apply]
    have h0 := hermiteSchwartz3_zero_pos 0
    positivity

private lemma integral_gradDot_hermiteSchwartz3_zero_nonneg :
    0 ≤ ∫ x : Space3, gradDot (hermiteSchwartz3 0) (hermiteSchwartz3 0) x :=
  integral_nonneg fun x ↦ by
    rw [gradDot_apply]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma integral_sq_mul_laplacian_hermiteSchwartz3_zero_nonpos :
    ∫ x : Space3, (hermiteSchwartz3 0 x) ^ 2 * Δ (hermiteSchwartz3 0) x ≤ 0 := by
  let φ₀ : 𝓢(Space3, ℝ) := hermiteSchwartz3 0
  have hpt : (fun x : Space3 ↦ (φ₀ x) ^ 2 * Δ φ₀ x) =
      fun x ↦ schwartzMul φ₀ φ₀ x * Δ φ₀ x := by
    ext x; simp [schwartzMul_apply, sq]
  rw [show (fun x : Space3 ↦ (hermiteSchwartz3 0 x) ^ 2 * Δ (hermiteSchwartz3 0) x) =
      fun x ↦ schwartzMul φ₀ φ₀ x * Δ φ₀ x from hpt,
    integral_mul_laplacian_eq_neg_integral_gradDot, Left.neg_nonpos_iff]
  refine integral_nonneg fun x ↦ ?_
  rw [gradDot_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [lineDerivOp_schwartzMul, add_apply, schwartzMul_apply, schwartzMul_apply]
  have hpos : 0 ≤ φ₀ x := (hermiteSchwartz3_zero_pos x).le
  have hsq : 0 ≤ (∂_{stdOrthonormalBasis ℝ Space3 i} φ₀ x) ^ 2 := sq_nonneg _
  nlinarith

/-- Concrete non-degenerate 3D Schwartz state
`(ofRealSchwartz (hermiteSchwartz3 0), hermiteSchwartz3 0, hermiteSchwartz3 0)` on
`BirkhoffPhaseSpace Space3` built from the unit-normalized 3D Hermite Gaussian ground state. -/
def kgwSpace3Witness : BirkhoffPhaseSpace Space3 :=
  (ofRealSchwartz (hermiteSchwartz3 0), hermiteSchwartz3 0, hermiteSchwartz3 0)

theorem kgwSpace3Witness_def :
    kgwSpace3Witness =
      (ofRealSchwartz (hermiteSchwartz3 0), hermiteSchwartz3 0, hermiteSchwartz3 0) := by rfl

@[simp] theorem kgwSpace3Witness_fst :
    kgwSpace3Witness.1 = ofRealSchwartz (hermiteSchwartz3 0) := by rfl
@[simp] theorem kgwSpace3Witness_snd_fst :
    kgwSpace3Witness.2.1 = hermiteSchwartz3 0 := by rfl
@[simp] theorem kgwSpace3Witness_snd_snd :
    kgwSpace3Witness.2.2 = hermiteSchwartz3 0 := by rfl

/-- Unit `L²(ℝ³)` mass normalization `∫ ‖kgwSpace3Witness.1(x)‖² d³x = 1` of
`kgwSpace3Witness`. -/
theorem l2NormSq_kgwSpace3Witness : ∫ x : Space3, ‖kgwSpace3Witness.1 x‖ ^ 2 = 1 := by
  have hpt : (fun x : Space3 ↦ ‖kgwSpace3Witness.1 x‖ ^ 2) =
      fun x ↦ (hermiteSchwartz3 0 x) ^ 2 := by
    ext x
    rw [kgwSpace3Witness_fst, ofRealSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hpt, integral_hermiteSchwartz3_zero_sq]

/-- Unit harmonic-oscillator Hamiltonian value `kgwH kgwSpace3Witness = 1`. -/
theorem kgwH_kgwSpace3Witness : kgwH kgwSpace3Witness = 1 := by
  rw [kgwH_eq_integral_norm_sq, integral_complex_ofReal, l2NormSq_kgwSpace3Witness,
    Complex.ofReal_one]

/-- Nonvanishing wave-momentum field `kgwSpace3Witness.2.2 ≠ 0` in `𝓢(Space3, ℝ)`. -/
theorem kgwSpace3Witness_pPhi_ne_zero : kgwSpace3Witness.2.2 ≠ 0 := fun h0 ↦
  (hermiteSchwartz3_zero_pos 0).ne' (by simpa [kgwSpace3Witness_snd_snd] using congrArg (· 0) h0)

/-- Unbounded `L²(ℝ³)` growth `∫ ‖(flowK s kgwSpace3Witness).2.1(x)‖² d³x → +∞` as `s → +∞`
along the unperturbed free-particle flow `flowK`. -/
theorem tendsto_l2NormSq_flowK_kgwSpace3Witness :
    Tendsto (fun s : ℝ ↦ ∫ x : Space3, ‖(flowK s kgwSpace3Witness).2.1 x‖ ^ 2) atTop atTop :=
  tendsto_l2NormSq_flowK_atTop kgwSpace3Witness_pPhi_ne_zero

/-- Exact unperturbed energy `kgwH0 kgwSpace3Witness = 3 / 2`. -/
theorem kgwH0_kgwSpace3Witness : kgwH0 kgwSpace3Witness = (3 / 2 : ℂ) := by
  have hK : kgwK kgwSpace3Witness = (1 / 2 : ℂ) := by
    have hpt : (fun x : Space3 ↦ (kgwSpace3Witness.2.2 x : ℂ) * (kgwSpace3Witness.2.2 x : ℂ)) =
        fun x ↦ (((hermiteSchwartz3 0 x) ^ 2 : ℝ) : ℂ) := by
      ext x; simp [sq]
    rw [kgwK_def, hpt, integral_complex_ofReal, integral_hermiteSchwartz3_zero_sq]
    norm_num
  rw [kgwH0_def, kgwH_kgwSpace3Witness, hK]
  norm_num

/-- Nonvanishing of the unperturbed Hamiltonian `kgwH0 kgwSpace3Witness ≠ 0`. -/
theorem kgwH0_kgwSpace3Witness_ne_zero : kgwH0 kgwSpace3Witness ≠ 0 := by
  rw [kgwH0_kgwSpace3Witness]; norm_num

/-- Strict positivity of `(kgwZ1 kgwSpace3Witness).re` and nonvanishing of `kgwZ1` at
`kgwSpace3Witness`. -/
theorem kgwZ1_kgwSpace3Witness_ne_zero : kgwZ1 kgwSpace3Witness ≠ 0 := by
  let φ₀ : 𝓢(Space3, ℝ) := hermiteSchwartz3 0
  have hgrad : (∫ x : Space3, gradDot (ofRealSchwartz φ₀) (ofRealSchwartz φ₀) x) =
      ((∫ x : Space3, gradDot φ₀ φ₀ x : ℝ) : ℂ) := by
    simp_rw [← ofRealSchwartz_gradDot, ofRealSchwartz_apply]
    exact integral_complex_ofReal _
  have hcub : (∫ x : Space3, (φ₀ x : ℂ) * ((φ₀ x : ℂ) * star (φ₀ x : ℂ))) =
      ((∫ x : Space3, (φ₀ x) ^ 3 : ℝ) : ℂ) := by
    have hpt : (fun x : Space3 ↦ (φ₀ x : ℂ) * ((φ₀ x : ℂ) * star (φ₀ x : ℂ))) =
        fun x ↦ (((φ₀ x) ^ 3 : ℝ) : ℂ) := by
      ext x; simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [hpt, integral_complex_ofReal]
  have heval : kgwZ1 kgwSpace3Witness =
      (((∫ x : Space3, gradDot φ₀ φ₀ x) + ∫ x : Space3, (φ₀ x) ^ 3 : ℝ) : ℂ) := by
    rw [kgwZ1_eq_explicit]
    simp only [kgwSpace3Witness_fst, kgwSpace3Witness_snd_fst, conjSchwartz_ofRealSchwartz,
      ofRealSchwartz_apply]
    change (1 / 2 : ℂ) * (∫ x : Space3, gradDot (ofRealSchwartz φ₀) (ofRealSchwartz φ₀) x) +
        (1 / 2 : ℂ) * (∫ x : Space3, gradDot (ofRealSchwartz φ₀) (ofRealSchwartz φ₀) x) +
        (∫ x : Space3, (φ₀ x : ℂ) * ((φ₀ x : ℂ) * star (φ₀ x : ℂ))) = _
    rw [hgrad, hcub]
    push_cast
    ring
  have hpos : 0 < (∫ x : Space3, gradDot φ₀ φ₀ x) + ∫ x : Space3, (φ₀ x) ^ 3 :=
    add_pos_of_nonneg_of_pos integral_gradDot_hermiteSchwartz3_zero_nonneg
      integral_hermiteSchwartz3_zero_cube_pos
  rw [heval]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Strict positivity of `(kgwG1 kgwSpace3Witness).re` and nonvanishing of `kgwG1` at
`kgwSpace3Witness`. -/
theorem kgwG1_kgwSpace3Witness_ne_zero : kgwG1 kgwSpace3Witness ≠ 0 := by
  let φ₀ : 𝓢(Space3, ℝ) := hermiteSchwartz3 0
  have heval : kgwG1 kgwSpace3Witness =
      (((1 / 4 : ℝ) * ∫ x : Space3, (φ₀ x) ^ 3 : ℝ) : ℂ) := by
    have hpt3 : (fun x : Space3 ↦ (φ₀ x : ℂ) * ((φ₀ x : ℂ) ^ 2 + star (φ₀ x : ℂ) ^ 2)) =
        fun x ↦ ((2 * (φ₀ x) ^ 3 : ℝ) : ℂ) := by
      ext x; simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    have hpt2 : (fun x : Space3 ↦ (φ₀ x : ℂ) * ((φ₀ x : ℂ) ^ 2 - star (φ₀ x : ℂ) ^ 2)) =
        fun _ ↦ 0 := by
      ext x; simp
    rw [kgwG1_eq_explicit]
    simp only [kgwSpace3Witness_fst, kgwSpace3Witness_snd_fst, kgwSpace3Witness_snd_snd,
      conjSchwartz_ofRealSchwartz, sub_self, integral_zero, mul_zero, zero_add,
      ofRealSchwartz_apply]
    change (Complex.I / 4) *
          (∫ x : Space3, (φ₀ x : ℂ) * ((φ₀ x : ℂ) ^ 2 - star (φ₀ x : ℂ) ^ 2)) +
        (1 / 8 : ℂ) * (∫ x : Space3, (φ₀ x : ℂ) * ((φ₀ x : ℂ) ^ 2 + star (φ₀ x : ℂ) ^ 2)) = _
    rw [hpt2, integral_zero, mul_zero, zero_add, hpt3, integral_complex_ofReal,
      integral_const_mul]
    push_cast
    ring
  rw [heval]
  exact Complex.ofReal_ne_zero.mpr
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) integral_hermiteSchwartz3_zero_cube_pos).ne'

private lemma ofRealSchwartz_laplacian_apply (f : 𝓢(Space3, ℝ)) (x : Space3) :
    Δ (ofRealSchwartz f) x = (Δ f x : ℂ) := by
  rw [← ofRealSchwartz_laplacian, ofRealSchwartz_apply]

private lemma integral_ofReal_sq_mul_laplacian_sum (f : 𝓢(Space3, ℝ)) :
    (∫ x : Space3, (f x : ℂ) * (ofRealSchwartz f x * Δ (ofRealSchwartz f) x +
      star (ofRealSchwartz f x) * Δ (ofRealSchwartz f) x)) =
      ((2 * ∫ x : Space3, (f x) ^ 2 * Δ f x : ℝ) : ℂ) := by
  have hpt : (fun x : Space3 ↦ (f x : ℂ) * (ofRealSchwartz f x * Δ (ofRealSchwartz f) x +
        star (ofRealSchwartz f x) * Δ (ofRealSchwartz f) x)) =
      fun x ↦ ((2 * ((f x) ^ 2 * Δ f x) : ℝ) : ℂ) := by
    ext x
    rw [ofRealSchwartz_apply, ofRealSchwartz_laplacian_apply, Complex.star_def,
      Complex.conj_ofReal]
    push_cast; ring
  rw [hpt, integral_complex_ofReal, integral_const_mul]

/-- Strict negativity of `(kgwZ2 kgwSpace3Witness).re` and nonvanishing of `kgwZ2` at
`kgwSpace3Witness`. -/
theorem kgwZ2_kgwSpace3Witness_ne_zero : kgwZ2 kgwSpace3Witness ≠ 0 := by
  let φ₀ : 𝓢(Space3, ℝ) := hermiteSchwartz3 0
  have ht1 : (∫ x : Space3, Δ (ofRealSchwartz φ₀) x * star (Δ (ofRealSchwartz φ₀) x)) =
      ((∫ x : Space3, (Δ φ₀ x) ^ 2 : ℝ) : ℂ) := by
    have hpt : (fun x : Space3 ↦ Δ (ofRealSchwartz φ₀) x * star (Δ (ofRealSchwartz φ₀) x)) =
        fun x ↦ (((Δ φ₀ x) ^ 2 : ℝ) : ℂ) := by
      ext x
      rw [ofRealSchwartz_laplacian_apply, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [hpt, integral_complex_ofReal]
  have ht2 : (∫ x : Space3, (φ₀ x : ℂ) * (star (ofRealSchwartz φ₀ x) * Δ (ofRealSchwartz φ₀) x +
        ofRealSchwartz φ₀ x * Δ (ofRealSchwartz φ₀) x)) =
      ((2 * ∫ x : Space3, (φ₀ x) ^ 2 * Δ φ₀ x : ℝ) : ℂ) := by
    simpa only [add_comm (star (ofRealSchwartz φ₀ _) * _)] using
      integral_ofReal_sq_mul_laplacian_sum φ₀
  have ht3 : ∀ x : Space3,
      star (ofRealSchwartz φ₀ x) * Δ (ofRealSchwartz φ₀) x -
        ofRealSchwartz φ₀ x * Δ (ofRealSchwartz φ₀) x = 0 := fun x ↦ by
    rw [ofRealSchwartz_apply, ofRealSchwartz_laplacian_apply, Complex.star_def,
      Complex.conj_ofReal, sub_self]
  have ht4 : (∫ x : Space3, (φ₀ x : ℂ) ^ 2 * (ofRealSchwartz φ₀ x * star (ofRealSchwartz φ₀ x))) =
      ((∫ x : Space3, (φ₀ x) ^ 4 : ℝ) : ℂ) := by
    have hpt : (fun x : Space3 ↦
          (φ₀ x : ℂ) ^ 2 * (ofRealSchwartz φ₀ x * star (ofRealSchwartz φ₀ x))) =
        fun x ↦ (((φ₀ x) ^ 4 : ℝ) : ℂ) := by
      ext x; rw [ofRealSchwartz_apply, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [hpt, integral_complex_ofReal]
  have ht5 : (∫ x : Space3, (ofRealSchwartz φ₀ x * star (ofRealSchwartz φ₀ x)) ^ 2) =
      ((∫ x : Space3, (φ₀ x) ^ 4 : ℝ) : ℂ) := by
    have hpt : (fun x : Space3 ↦ (ofRealSchwartz φ₀ x * star (ofRealSchwartz φ₀ x)) ^ 2) =
        fun x ↦ (((φ₀ x) ^ 4 : ℝ) : ℂ) := by
      ext x; rw [ofRealSchwartz_apply, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [hpt, integral_complex_ofReal]
  have heval : kgwZ2 kgwSpace3Witness =
      ((-(1 / 8 : ℝ) * (∫ x : Space3, (Δ φ₀ x) ^ 2) +
          (1 / 2 : ℝ) * (∫ x : Space3, (φ₀ x) ^ 2 * Δ φ₀ x) -
          (7 / 16 : ℝ) * (∫ x : Space3, (φ₀ x) ^ 4) : ℝ) : ℂ) := by
    have hw : kgwSpace3Witness = (ofRealSchwartz φ₀, φ₀, φ₀) := rfl
    rw [hw, kgwZ2_eq_explicit]
    dsimp only
    simp_rw [conjSchwartz_ofRealSchwartz, ht3]
    simp only [mul_zero, integral_zero, add_zero]
    rw [ht1, ht2, ht4, ht5]
    push_cast
    ring
  have hlap_sq_nonneg : 0 ≤ ∫ x : Space3, (Δ φ₀ x) ^ 2 :=
    integral_nonneg fun x ↦ sq_nonneg (Δ φ₀ x)
  have hneg : -(1 / 8 : ℝ) * (∫ x : Space3, (Δ φ₀ x) ^ 2) +
      (1 / 2 : ℝ) * (∫ x : Space3, (φ₀ x) ^ 2 * Δ φ₀ x) -
      (7 / 16 : ℝ) * (∫ x : Space3, (φ₀ x) ^ 4) < 0 := by
    linarith [hlap_sq_nonneg,
      integral_sq_mul_laplacian_hermiteSchwartz3_zero_nonpos,
      integral_hermiteSchwartz3_zero_quartic_pos]
  rw [heval]
  exact Complex.ofReal_ne_zero.mpr hneg.ne

/-- Strict negativity of `(kgwG2 kgwSpace3Witness).re` and nonvanishing of `kgwG2` at
`kgwSpace3Witness`. -/
theorem kgwG2_kgwSpace3Witness_ne_zero : kgwG2 kgwSpace3Witness ≠ 0 := by
  let φ₀ : 𝓢(Space3, ℝ) := hermiteSchwartz3 0
  have hsq_diff : ∀ x : Space3,
      ofRealSchwartz φ₀ x ^ 2 - star (ofRealSchwartz φ₀ x) ^ 2 = 0 := fun x ↦ by
    rw [ofRealSchwartz_apply, Complex.star_def, Complex.conj_ofReal, sub_self]
  have hpow4_diff : ∀ x : Space3,
      ofRealSchwartz φ₀ x ^ 4 - star (ofRealSchwartz φ₀ x) ^ 4 = 0 := fun x ↦ by
    rw [ofRealSchwartz_apply, Complex.star_def, Complex.conj_ofReal, sub_self]
  have hlap_diff : ∀ x : Space3,
      ofRealSchwartz φ₀ x * Δ (ofRealSchwartz φ₀) x -
        star (ofRealSchwartz φ₀ x) * Δ (ofRealSchwartz φ₀) x = 0 := fun x ↦ by
    rw [ofRealSchwartz_apply, ofRealSchwartz_laplacian_apply, Complex.star_def,
      Complex.conj_ofReal, sub_self]
  have ht8 : (∫ x : Space3, (φ₀ x : ℂ) * (φ₀ x : ℂ) *
        (ofRealSchwartz φ₀ x ^ 2 + star (ofRealSchwartz φ₀ x) ^ 2)) =
      ((2 * ∫ x : Space3, (φ₀ x) ^ 4 : ℝ) : ℂ) := by
    have hpt : (fun x : Space3 ↦ (φ₀ x : ℂ) * (φ₀ x : ℂ) *
          (ofRealSchwartz φ₀ x ^ 2 + star (ofRealSchwartz φ₀ x) ^ 2)) =
        fun x ↦ ((2 * (φ₀ x) ^ 4 : ℝ) : ℂ) := by
      ext x; rw [ofRealSchwartz_apply, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [hpt, integral_complex_ofReal, integral_const_mul]
  have ht10 : (∫ x : Space3, (Δ φ₀ x : ℂ) *
        (ofRealSchwartz φ₀ x ^ 2 + star (ofRealSchwartz φ₀ x) ^ 2)) =
      ((2 * ∫ x : Space3, (φ₀ x) ^ 2 * Δ φ₀ x : ℝ) : ℂ) := by
    have hpt : (fun x : Space3 ↦ (Δ φ₀ x : ℂ) *
          (ofRealSchwartz φ₀ x ^ 2 + star (ofRealSchwartz φ₀ x) ^ 2)) =
        fun x ↦ ((2 * ((φ₀ x) ^ 2 * Δ φ₀ x) : ℝ) : ℂ) := by
      ext x; rw [ofRealSchwartz_apply, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [hpt, integral_complex_ofReal, integral_const_mul]
  have heval : kgwG2 kgwSpace3Witness =
      (((5 / 16 : ℝ) * (∫ x : Space3, (φ₀ x) ^ 2 * Δ φ₀ x) -
          (3 / 4 : ℝ) * (∫ x : Space3, (φ₀ x) ^ 4) : ℝ) : ℂ) := by
    have hw : kgwSpace3Witness = (ofRealSchwartz φ₀, φ₀, φ₀) := rfl
    rw [hw, kgwG2_eq_explicit]
    dsimp only
    simp_rw [conjSchwartz_ofRealSchwartz, sub_self, hsq_diff]
    simp only [hpow4_diff, hlap_diff, mul_zero, integral_zero, zero_add, add_zero, sub_zero]
    rw [integral_ofReal_sq_mul_laplacian_sum φ₀, ht8, ht10]
    push_cast
    ring
  have hneg : (5 / 16 : ℝ) * (∫ x : Space3, (φ₀ x) ^ 2 * Δ φ₀ x) -
      (3 / 4 : ℝ) * (∫ x : Space3, (φ₀ x) ^ 4) < 0 := by
    linarith [integral_sq_mul_laplacian_hermiteSchwartz3_zero_nonpos,
      integral_hermiteSchwartz3_zero_quartic_pos]
  rw [heval]
  exact Complex.ofReal_ne_zero.mpr hneg.ne

/-- **Joint intended-domain non-vacuity witness on `Space3`**: there exists a concrete
three-dimensional Schwartz phase-space state `w₀ : BirkhoffPhaseSpace Space3` simultaneously
satisfying unit `L²(ℝ³)` mass normalization (`kgwH w₀ = 1`), nonzero wave momentum `w₀.2.2 ≠ 0`
with unbounded free-particle `flowK` wave dispersion `∫ ‖(flowK s w₀).2.1‖² → +∞`, and strict
nonvanishing of `kgwH0 w₀`, `kgwZ1 w₀`, `kgwG1 w₀`, `kgwZ2 w₀`, and `kgwG2 w₀`. -/
theorem kgw_space3_intended_domain_witness :
    ∃ w₀ : BirkhoffPhaseSpace Space3,
      (∫ x : Space3, ‖w₀.1 x‖ ^ 2) = 1 ∧
      kgwH w₀ = 1 ∧
      w₀.2.2 ≠ 0 ∧
      Tendsto (fun s : ℝ ↦ ∫ x : Space3, ‖(flowK s w₀).2.1 x‖ ^ 2) atTop atTop ∧
      kgwH0 w₀ ≠ 0 ∧
      kgwZ1 w₀ ≠ 0 ∧
      kgwG1 w₀ ≠ 0 ∧
      kgwZ2 w₀ ≠ 0 ∧
      kgwG2 w₀ ≠ 0 :=
  ⟨kgwSpace3Witness, l2NormSq_kgwSpace3Witness, kgwH_kgwSpace3Witness,
    kgwSpace3Witness_pPhi_ne_zero, tendsto_l2NormSq_flowK_kgwSpace3Witness,
    kgwH0_kgwSpace3Witness_ne_zero, kgwZ1_kgwSpace3Witness_ne_zero,
    kgwG1_kgwSpace3Witness_ne_zero, kgwZ2_kgwSpace3Witness_ne_zero,
    kgwG2_kgwSpace3Witness_ne_zero⟩

end Space3IntendedDomainWitness

end Papers.arxiv_2504_20576
