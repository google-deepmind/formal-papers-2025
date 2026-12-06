module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Sangalli, Rick Reubsaet, Erik Quaeghebeur, and Thomas Krak, "Computing Lower and Upper
Hitting Probabilities for Imprecise Markov Chains", arXiv:2512.16696 (v2, 2026-03-17),
https://arxiv.org/abs/2512.16696. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Lower and Upper Transition Operators for Imprecise Markov Chains

This module formalizes lower and upper conditional expectations and probabilities for imprecise
stochastic processes, abstract lower and upper transition operators on finite state spaces together
with their conjugacy and iteration calculus, lower and upper transition operators induced as
envelopes of sets of row-stochastic transition matrices, separately specified rows (SSR) and credal
Markov sets, and extreme-point attainment (including row-wise tiebreaking) for linear functionals
on credal sets of transition matrices.

## Main declarations

- `Papers.«arxiv-2512.16696».lowerCondExpect`, `Papers.«arxiv-2512.16696».upperCondExpect`,
  `Papers.«arxiv-2512.16696».lowerCondProb`, `Papers.«arxiv-2512.16696».upperCondProb`: lower and
  upper conditional expectations and probabilities over a family of measures.
- `Papers.«arxiv-2512.16696».IsLowerTransitionOp`, `Papers.«arxiv-2512.16696».IsUpperTransitionOp`,
  `Papers.«arxiv-2512.16696».conjugateOp`: abstract lower and upper transition operators on `X → ℝ`
  and their conjugacy involution `f ↦ -L (-f)`.
- `Papers.«arxiv-2512.16696».IsLowerTransitionOp.iterate`,
  `Papers.«arxiv-2512.16696».IsLowerTransitionOp.iterate_mono`,
  `Papers.«arxiv-2512.16696».IsLowerTransitionOp.iterate_superadditive`,
  `Papers.«arxiv-2512.16696».IsLowerTransitionOp.norm_iterate_sub_le`: stability under iteration,
  monotonicity, superadditivity, and sup-norm nonexpansiveness of iterated transition operators.
- `Papers.«arxiv-2512.16696».lowerTransOp`, `Papers.«arxiv-2512.16696».upperTransOp`: lower and
  upper envelope transition operators associated with a set of transition matrices.
- `Papers.«arxiv-2512.16696».rowCredal`, `Papers.«arxiv-2512.16696».HasSeparatelySpecifiedRows`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet`: row credal sets, separately specified rows, and
  nonempty compact convex credal sets of row-stochastic matrices with SSR.
- `Papers.«arxiv-2512.16696».IsCredalMarkovSet.exists_mem_extremePoints_mulVec_eq_lowerTransOp`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.exists_mem_extremePoints_mulVec_eq_upperTransOp`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.exists_tiebreak_mulVec_eq_upperTransOp`:
  extreme-point attainment and row-wise tiebreaking for lower and upper transition operators on
  credal Markov sets.

## Source correspondence

- `main.tex`, Section 2.5 (lines 554–628):
  - Lower and upper conditional expectations and probabilities (lines 555–564):
    `lowerCondExpect`, `upperCondExpect`, `lowerCondProb`, `upperCondProb`,
    `lowerCondProb_eq_sInf_cond_toReal`, `upperCondProb_eq_sSup_cond_toReal`.
  - `\label{def:lowup_operator}`: `IsLowerTransitionOp`, `IsUpperTransitionOp`.
  - `\label{eq: conjugancy}`: `conjugateOp`, `isUpperTransitionOp_conjugateOp_iff`,
    `isLowerTransitionOp_conjugateOp_iff`, `isLowerTransitionOp_mulVec`,
    `isUpperTransitionOp_mulVec`, `conjugateOp_mulVec`.
  - `\label{lemma:proptransop}`: `IsLowerTransitionOp.iterate`, `conjugateOp_iterate`,
    `IsLowerTransitionOp.iterate_mono`, `IsUpperTransitionOp.iterate_mono`,
    `IsLowerTransitionOp.iterate_superadditive`, `IsUpperTransitionOp.iterate_subadditive`,
    `IsLowerTransitionOp.norm_iterate_sub_le`, `IsUpperTransitionOp.norm_iterate_sub_le`.
  - `\label{defn:lowoper42}`: `lowerTransOp`, `upperTransOp`,
    `isLowerTransitionOp_lowerTransOp`, `isUpperTransitionOp_upperTransOp`.
  - `\label{prop:225}`: `hasSeparatelySpecifiedRows_iff_eq_pi`,
    `extremePoints_eq_pi_rowCredal`,
    `IsCredalMarkovSet.exists_mem_extremePoints_mulVec_eq_lowerTransOp`,
    `IsCredalMarkovSet.exists_mem_extremePoints_mulVec_eq_upperTransOp`.

-/

@[expose] public section

namespace Papers.arxiv_2512_16696

open MeasureTheory ProbabilityTheory Set
open scoped Matrix Pointwise

/-! ### Lower and Upper Conditional Expectations and Probabilities -/

section CondExpect

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The lower conditional expectation of `f : Ω → ℝ` given event `B` over a set of measures `P`,
defined as the infimum of `∫ ω, f ω ∂(ℙ[|B])` over `ℙ ∈ P`. -/
noncomputable def lowerCondExpect (P : Set (Measure Ω)) (f : Ω → ℝ) (B : Set Ω) : ℝ :=
  sInf ((fun ℙ : Measure Ω ↦ ∫ ω, f ω ∂(ℙ[|B])) '' P)

/-- The upper conditional expectation of `f : Ω → ℝ` given event `B` over a set of measures `P`,
defined as the supremum of `∫ ω, f ω ∂(ℙ[|B])` over `ℙ ∈ P`. -/
noncomputable def upperCondExpect (P : Set (Measure Ω)) (f : Ω → ℝ) (B : Set Ω) : ℝ :=
  sSup ((fun ℙ : Measure Ω ↦ ∫ ω, f ω ∂(ℙ[|B])) '' P)

/-- The lower conditional probability of event `E` given event `B` over `P`, defined as the lower
conditional expectation of the indicator `E.indicator 1`. -/
noncomputable def lowerCondProb (P : Set (Measure Ω)) (E B : Set Ω) : ℝ :=
  lowerCondExpect P (E.indicator 1) B

/-- The upper conditional probability of event `E` given event `B` over `P`, defined as the upper
conditional expectation of the indicator `E.indicator 1`. -/
noncomputable def upperCondProb (P : Set (Measure Ω)) (E B : Set Ω) : ℝ :=
  upperCondExpect P (E.indicator 1) B

theorem lowerCondExpect_def (P : Set (Measure Ω)) (f : Ω → ℝ) (B : Set Ω) :
    lowerCondExpect P f B = sInf ((fun ℙ : Measure Ω ↦ ∫ ω, f ω ∂(ℙ[|B])) '' P) := rfl

theorem upperCondExpect_def (P : Set (Measure Ω)) (f : Ω → ℝ) (B : Set Ω) :
    upperCondExpect P f B = sSup ((fun ℙ : Measure Ω ↦ ∫ ω, f ω ∂(ℙ[|B])) '' P) := rfl

theorem lowerCondProb_def (P : Set (Measure Ω)) (E B : Set Ω) :
    lowerCondProb P E B = lowerCondExpect P (E.indicator 1) B := rfl

theorem upperCondProb_def (P : Set (Measure Ω)) (E B : Set Ω) :
    upperCondProb P E B = upperCondExpect P (E.indicator 1) B := rfl

/-- When `P` is nonempty and the family of conditional integrals is bounded below and above, the
lower conditional expectation does not exceed the upper conditional expectation. -/
theorem lowerCondExpect_le_upperCondExpect {P : Set (Measure Ω)} (hne : P.Nonempty)
    {f : Ω → ℝ} {B : Set Ω}
    (hBelow : BddBelow ((fun ℙ : Measure Ω ↦ ∫ ω, f ω ∂(ℙ[|B])) '' P))
    (hAbove : BddAbove ((fun ℙ : Measure Ω ↦ ∫ ω, f ω ∂(ℙ[|B])) '' P)) :
    lowerCondExpect P f B ≤ upperCondExpect P f B :=
  csInf_le_csSup (hne.image _) hBelow hAbove

/-- For a measurable event `E`, the lower conditional probability equals the infimum of the real
conditional probabilities `(ℙ[E | B]).toReal` over `ℙ ∈ P`. -/
theorem lowerCondProb_eq_sInf_cond_toReal (P : Set (Measure Ω)) {E : Set Ω}
    (hE : MeasurableSet E) (B : Set Ω) :
    lowerCondProb P E B = sInf ((fun ℙ : Measure Ω ↦ (ℙ[E | B]).toReal) '' P) := by
  simp only [lowerCondProb_def, lowerCondExpect_def, integral_indicator_one hE, Measure.real_def]

/-- For a measurable event `E`, the upper conditional probability equals the supremum of the real
conditional probabilities `(ℙ[E | B]).toReal` over `ℙ ∈ P`. -/
theorem upperCondProb_eq_sSup_cond_toReal (P : Set (Measure Ω)) {E : Set Ω}
    (hE : MeasurableSet E) (B : Set Ω) :
    upperCondProb P E B = sSup ((fun ℙ : Measure Ω ↦ (ℙ[E | B]).toReal) '' P) := by
  simp only [upperCondProb_def, upperCondExpect_def, integral_indicator_one hE, Measure.real_def]

/-- For a nonempty set of measures `P` and measurable event `E`, the lower conditional probability
does not exceed the upper conditional probability. -/
theorem lowerCondProb_le_upperCondProb {P : Set (Measure Ω)} (hne : P.Nonempty)
    {E : Set Ω} (hE : MeasurableSet E) (B : Set Ω) :
    lowerCondProb P E B ≤ upperCondProb P E B := by
  rw [lowerCondProb_eq_sInf_cond_toReal P hE B, upperCondProb_eq_sSup_cond_toReal P hE B]
  refine csInf_le_csSup (hne.image _) ⟨0, ?_⟩ ⟨1, ?_⟩
  · rintro _ ⟨ℙ, -, rfl⟩
    exact ENNReal.toReal_nonneg
  · rintro _ ⟨ℙ, -, rfl⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using prob_le_one (μ := ℙ[|B]) (s := E))

end CondExpect

/-! ### Abstract Lower and Upper Transition Operators and Conjugacy -/

section ConjugateBasic

variable {X : Type*}

/-- The conjugate operator `U f = -L (-f)` associated with an operator `L : (X → ℝ) → (X → ℝ)`. -/
def conjugateOp (L : (X → ℝ) → (X → ℝ)) (f : X → ℝ) : X → ℝ := -L (-f)

theorem conjugateOp_def (L : (X → ℝ) → (X → ℝ)) : conjugateOp L = fun f ↦ -L (-f) := rfl

@[simp, grind =]
theorem conjugateOp_apply (L : (X → ℝ) → (X → ℝ)) (f : X → ℝ) : conjugateOp L f = -L (-f) := rfl

@[simp]
theorem conjugateOp_conjugateOp (L : (X → ℝ) → (X → ℝ)) :
    conjugateOp (conjugateOp L) = L := by ext f x; simp

/-- Iterating the conjugate of `L` coincides with taking the conjugate of the iterate `L^[n]`. -/
theorem conjugateOp_iterate (L : (X → ℝ) → (X → ℝ)) (n : ℕ) :
    (conjugateOp L)^[n] = conjugateOp (L^[n]) := by
  induction n with
  | zero => ext f x; simp
  | succ n ih => ext f x; simp [Function.iterate_succ, ih]

end ConjugateBasic

section AbstractTransitionOp

variable {X : Type*} [Fintype X] [Nonempty X]

/-- An operator `L : (X → ℝ) → (X → ℝ)` on a nonempty finite state space `X` is a lower transition
operator if it bounds every function below by its minimum, is superadditive, and is positively
homogeneous for strictly positive scalars. -/
def IsLowerTransitionOp (L : (X → ℝ) → (X → ℝ)) : Prop :=
  (∀ (f : X → ℝ) (x : X), Finset.univ.inf' Finset.univ_nonempty f ≤ L f x) ∧
    (∀ f g : X → ℝ, L f + L g ≤ L (f + g)) ∧
    (∀ (r : ℝ), 0 < r → ∀ f : X → ℝ, L (r • f) = r • L f)

/-- An operator `U : (X → ℝ) → (X → ℝ)` on a nonempty finite state space `X` is an upper transition
operator if it bounds every function above by its maximum, is subadditive, and is positively
homogeneous for strictly positive scalars. -/
def IsUpperTransitionOp (U : (X → ℝ) → (X → ℝ)) : Prop :=
  (∀ (f : X → ℝ) (x : X), U f x ≤ Finset.univ.sup' Finset.univ_nonempty f) ∧
    (∀ f g : X → ℝ, U (f + g) ≤ U f + U g) ∧
    (∀ (r : ℝ), 0 < r → ∀ f : X → ℝ, U (r • f) = r • U f)

theorem isLowerTransitionOp_def (L : (X → ℝ) → (X → ℝ)) :
    IsLowerTransitionOp L ↔
      (∀ (f : X → ℝ) (x : X), Finset.univ.inf' Finset.univ_nonempty f ≤ L f x) ∧
        (∀ f g : X → ℝ, L f + L g ≤ L (f + g)) ∧
        (∀ (r : ℝ), 0 < r → ∀ f : X → ℝ, L (r • f) = r • L f) := Iff.rfl

@[simp, grind =]
theorem isLowerTransitionOp_iff {L : (X → ℝ) → (X → ℝ)} :
    IsLowerTransitionOp L ↔
      (∀ (f : X → ℝ) (x : X), Finset.univ.inf' Finset.univ_nonempty f ≤ L f x) ∧
        (∀ f g : X → ℝ, L f + L g ≤ L (f + g)) ∧
        (∀ (r : ℝ), 0 < r → ∀ f : X → ℝ, L (r • f) = r • L f) := Iff.rfl

theorem isUpperTransitionOp_def (U : (X → ℝ) → (X → ℝ)) :
    IsUpperTransitionOp U ↔
      (∀ (f : X → ℝ) (x : X), U f x ≤ Finset.univ.sup' Finset.univ_nonempty f) ∧
        (∀ f g : X → ℝ, U (f + g) ≤ U f + U g) ∧
        (∀ (r : ℝ), 0 < r → ∀ f : X → ℝ, U (r • f) = r • U f) := Iff.rfl

@[simp, grind =]
theorem isUpperTransitionOp_iff {U : (X → ℝ) → (X → ℝ)} :
    IsUpperTransitionOp U ↔
      (∀ (f : X → ℝ) (x : X), U f x ≤ Finset.univ.sup' Finset.univ_nonempty f) ∧
        (∀ f g : X → ℝ, U (f + g) ≤ U f + U g) ∧
        (∀ (r : ℝ), 0 < r → ∀ f : X → ℝ, U (r • f) = r • U f) := Iff.rfl

theorem IsLowerTransitionOp.inf'_le {L : (X → ℝ) → (X → ℝ)} (hL : IsLowerTransitionOp L)
    (f : X → ℝ) (x : X) : Finset.univ.inf' Finset.univ_nonempty f ≤ L f x := hL.1 f x

theorem IsLowerTransitionOp.superadditive {L : (X → ℝ) → (X → ℝ)} (hL : IsLowerTransitionOp L)
    (f g : X → ℝ) : L f + L g ≤ L (f + g) := hL.2.1 f g

theorem IsLowerTransitionOp.map_pos_smul {L : (X → ℝ) → (X → ℝ)} (hL : IsLowerTransitionOp L)
    {r : ℝ} (hr : 0 < r) (f : X → ℝ) : L (r • f) = r • L f := hL.2.2 r hr f

theorem IsUpperTransitionOp.le_sup' {U : (X → ℝ) → (X → ℝ)} (hU : IsUpperTransitionOp U)
    (f : X → ℝ) (x : X) : U f x ≤ Finset.univ.sup' Finset.univ_nonempty f := hU.1 f x

theorem IsUpperTransitionOp.subadditive {U : (X → ℝ) → (X → ℝ)} (hU : IsUpperTransitionOp U)
    (f g : X → ℝ) : U (f + g) ≤ U f + U g := hU.2.1 f g

theorem IsUpperTransitionOp.map_pos_smul {U : (X → ℝ) → (X → ℝ)} (hU : IsUpperTransitionOp U)
    {r : ℝ} (hr : 0 < r) (f : X → ℝ) : U (r • f) = r • U f := hU.2.2 r hr f

private lemma sup'_neg_eq_neg_inf' (f : X → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (-f) = -Finset.univ.inf' Finset.univ_nonempty f := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun y hy ↦ ?_
    simp only [Pi.neg_apply, neg_le_neg_iff]
    exact Finset.inf'_le f hy
  · obtain ⟨y, hy, hfy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    rw [hfy]
    exact Finset.le_sup' (f := -f) hy

private lemma inf'_neg_eq_neg_sup' (f : X → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (-f) = -Finset.univ.sup' Finset.univ_nonempty f := by
  have h := sup'_neg_eq_neg_inf' (-f)
  simp only [neg_neg] at h
  linarith

/-- The conjugate `conjugateOp L` is an upper transition operator if and only if `L` is a lower
transition operator. -/
theorem isUpperTransitionOp_conjugateOp_iff {L : (X → ℝ) → (X → ℝ)} :
    IsUpperTransitionOp (conjugateOp L) ↔ IsLowerTransitionOp L := by
  simp only [isUpperTransitionOp_iff, isLowerTransitionOp_iff, conjugateOp_apply]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro f x
    have h := h₁ (-f) x; rw [sup'_neg_eq_neg_inf'] at h
    simp only [Pi.neg_apply, neg_neg] at h; linarith
  · intro f g x
    have h := h₂ (-f) (-g) x
    have hfg : -(-f + -g) = f + g := by ext y; simp [add_comm]
    rw [hfg] at h; simp only [Pi.add_apply, Pi.neg_apply, neg_neg] at h ⊢; linarith
  · intro r hr f
    simpa [smul_neg, neg_smul] using congr_arg Neg.neg (h₃ r hr (-f))
  · intro f x
    have h := h₁ (-f) x; rw [inf'_neg_eq_neg_sup'] at h
    simp only [Pi.neg_apply] at h ⊢; linarith
  · intro f g x
    have h := h₂ (-f) (-g) x
    have hneg : -(f + g) = -f + -g := by ext y; simp [add_comm]
    rw [hneg]; simp only [Pi.add_apply, Pi.neg_apply] at h ⊢; linarith
  · intro r hr f
    ext x; have hx := congr_fun (h₃ r hr (-f)) x
    simp only [smul_neg, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢; linarith

/-- The conjugate `conjugateOp U` is a lower transition operator if and only if `U` is an upper
transition operator. -/
theorem isLowerTransitionOp_conjugateOp_iff {U : (X → ℝ) → (X → ℝ)} :
    IsLowerTransitionOp (conjugateOp U) ↔ IsUpperTransitionOp U := by
  rw [← isUpperTransitionOp_conjugateOp_iff, conjugateOp_conjugateOp]

/-! ### Algebraic and Norm Properties of Lower and Upper Transition Operators -/

/-- Any lower transition operator maps the zero function to zero. -/
theorem IsLowerTransitionOp.map_zero {L : (X → ℝ) → (X → ℝ)} (hL : IsLowerTransitionOp L) :
    L 0 = 0 := by
  have h := hL.map_pos_smul (zero_lt_two' ℝ) 0
  simp only [smul_zero] at h
  ext x
  have hx := congr_fun h x
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
  linarith

/-- Any upper transition operator maps the zero function to zero. -/
theorem IsUpperTransitionOp.map_zero {U : (X → ℝ) → (X → ℝ)} (hU : IsUpperTransitionOp U) :
    U 0 = 0 := by
  have h := (isLowerTransitionOp_conjugateOp_iff.mpr hU).map_zero
  simpa using congr_arg Neg.neg h

/-- A lower transition operator is pointwise dominated by its conjugate upper transition
operator. -/
theorem IsLowerTransitionOp.le_conjugateOp {L : (X → ℝ) → (X → ℝ)} (hL : IsLowerTransitionOp L)
    (f : X → ℝ) : L f ≤ conjugateOp L f := by
  intro x
  have h := hL.superadditive f (-f) x
  rw [add_neg_cancel, hL.map_zero] at h
  simp only [Pi.add_apply, Pi.zero_apply, conjugateOp_apply, Pi.neg_apply] at h ⊢
  linarith

/-- Any lower transition operator fixes every constant function `fun _ ↦ c`. -/
theorem IsLowerTransitionOp.map_const {L : (X → ℝ) → (X → ℝ)} (hL : IsLowerTransitionOp L)
    (c : ℝ) : L (fun _ ↦ c) = fun _ ↦ c := by
  have hU : IsUpperTransitionOp (conjugateOp L) := isUpperTransitionOp_conjugateOp_iff.mpr hL
  ext x
  refine le_antisymm ?_ ?_
  · refine (hL.le_conjugateOp (fun _ ↦ c) x).trans ?_
    simpa using hU.le_sup' (fun _ ↦ c) x
  · simpa using hL.inf'_le (fun _ ↦ c) x

/-- Any upper transition operator fixes every constant function `fun _ ↦ c`. -/
theorem IsUpperTransitionOp.map_const {U : (X → ℝ) → (X → ℝ)} (hU : IsUpperTransitionOp U)
    (c : ℝ) : U (fun _ ↦ c) = fun _ ↦ c := by
  have h := (isLowerTransitionOp_conjugateOp_iff.mpr hU).map_const (-c)
  ext x
  have hx := congr_fun h x
  simp only [conjugateOp_apply, Pi.neg_apply] at hx
  have hfun : -(fun _ : X ↦ -c) = fun _ : X ↦ c := by ext; simp
  rw [hfun] at hx
  linarith

/-- Any lower transition operator preserves nonnegativity. -/
theorem IsLowerTransitionOp.nonneg_of_nonneg {L : (X → ℝ) → (X → ℝ)} (hL : IsLowerTransitionOp L)
    {f : X → ℝ} (hf : 0 ≤ f) : 0 ≤ L f := by
  intro x
  refine le_trans ?_ (hL.inf'_le f x)
  exact Finset.le_inf' _ _ fun y _ ↦ hf y

/-- Any upper transition operator preserves nonnegativity. -/
theorem IsUpperTransitionOp.nonneg_of_nonneg {U : (X → ℝ) → (X → ℝ)} (hU : IsUpperTransitionOp U)
    {f : X → ℝ} (hf : 0 ≤ f) : 0 ≤ U f := by
  have hL : IsLowerTransitionOp (conjugateOp U) := isLowerTransitionOp_conjugateOp_iff.mpr hU
  exact (hL.nonneg_of_nonneg hf).trans (by simpa using hL.le_conjugateOp f)

/-- Any lower transition operator is monotone with respect to the pointwise order. -/
theorem IsLowerTransitionOp.mono {L : (X → ℝ) → (X → ℝ)} (hL : IsLowerTransitionOp L)
    {f g : X → ℝ} (hfg : f ≤ g) : L f ≤ L g := by
  intro x
  have hsub : 0 ≤ L (g - f) x := hL.nonneg_of_nonneg (sub_nonneg.mpr hfg) x
  have hsup := hL.superadditive f (g - f) x
  rw [add_sub_cancel] at hsup
  simp only [Pi.add_apply] at hsup
  linarith

/-- Any upper transition operator is monotone with respect to the pointwise order. -/
theorem IsUpperTransitionOp.mono {U : (X → ℝ) → (X → ℝ)} (hU : IsUpperTransitionOp U)
    {f g : X → ℝ} (hfg : f ≤ g) : U f ≤ U g := by
  have hL : IsLowerTransitionOp (conjugateOp U) := isLowerTransitionOp_conjugateOp_iff.mpr hU
  intro x
  have hx := hL.mono (neg_le_neg hfg) x
  simp only [conjugateOp_apply, Pi.neg_apply, neg_neg] at hx
  linarith

/-- Any lower transition operator is cash-additive (commutes with adding constants). -/
theorem IsLowerTransitionOp.map_add_const {L : (X → ℝ) → (X → ℝ)} (hL : IsLowerTransitionOp L)
    (f : X → ℝ) (c : ℝ) : L (f + fun _ ↦ c) = L f + fun _ ↦ c := by
  refine le_antisymm ?_ ?_
  · intro x
    have h := hL.superadditive (f + fun _ ↦ c) (fun _ ↦ -c) x
    have hcancel : (f + fun _ : X ↦ c) + (fun _ : X ↦ -c) = f := by ext y; simp
    rw [hcancel, hL.map_const (-c)] at h
    simp only [Pi.add_apply] at h ⊢
    linarith
  · intro x
    have h := hL.superadditive f (fun _ ↦ c) x
    rw [hL.map_const c] at h
    exact h

/-- Any upper transition operator is cash-additive (commutes with adding constants). -/
theorem IsUpperTransitionOp.map_add_const {U : (X → ℝ) → (X → ℝ)} (hU : IsUpperTransitionOp U)
    (f : X → ℝ) (c : ℝ) : U (f + fun _ ↦ c) = U f + fun _ ↦ c := by
  have hL : IsLowerTransitionOp (conjugateOp U) := isLowerTransitionOp_conjugateOp_iff.mpr hU
  have h := hL.map_add_const (-f) (-c)
  ext x
  have hx := congr_fun h x
  have hneg : -(-f + fun _ : X ↦ -c) = f + fun _ : X ↦ c := by ext y; simp [add_comm]
  simp only [conjugateOp_apply, hneg, neg_neg, Pi.neg_apply, Pi.add_apply] at hx ⊢
  linarith

/-- Any lower transition operator is `1`-Lipschitz (nonexpansive) in the sup norm on `X → ℝ`. -/
theorem IsLowerTransitionOp.norm_sub_le {L : (X → ℝ) → (X → ℝ)} (hL : IsLowerTransitionOp L)
    (f g : X → ℝ) : ‖L f - L g‖ ≤ ‖f - g‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (f - g))]
  intro x
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hfg : f ≤ g + fun _ ↦ ‖f - g‖ := fun y ↦ by
    have hy : |f y - g y| ≤ ‖f - g‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (f - g) y
    simp only [Pi.add_apply]
    linarith [(abs_le.mp hy).2]
  have hgf : g ≤ f + fun _ ↦ ‖f - g‖ := fun y ↦ by
    have hy : |f y - g y| ≤ ‖f - g‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (f - g) y
    simp only [Pi.add_apply]
    linarith [(abs_le.mp hy).1]
  have h₁ := hL.mono hfg x
  have h₂ := hL.mono hgf x
  rw [hL.map_add_const] at h₁ h₂
  simp only [Pi.add_apply] at h₁ h₂
  exact ⟨by linarith, by linarith⟩

/-- Any upper transition operator is `1`-Lipschitz (nonexpansive) in the sup norm on `X → ℝ`. -/
theorem IsUpperTransitionOp.norm_sub_le {U : (X → ℝ) → (X → ℝ)} (hU : IsUpperTransitionOp U)
    (f g : X → ℝ) : ‖U f - U g‖ ≤ ‖f - g‖ := by
  have hL : IsLowerTransitionOp (conjugateOp U) := isLowerTransitionOp_conjugateOp_iff.mpr hU
  have h := hL.norm_sub_le (-f) (-g)
  have h₁ : conjugateOp U (-f) - conjugateOp U (-g) = -(U f - U g) := by
    ext x
    simp [sub_eq_add_neg, add_comm]
  have h₂ : -f - -g = -(f - g) := by
    ext x
    simp [sub_eq_add_neg, add_comm]
  rwa [h₁, h₂, norm_neg, norm_neg] at h

/-- The identity operator on `X → ℝ` is a lower transition operator. -/
theorem IsLowerTransitionOp.id : IsLowerTransitionOp (id : (X → ℝ) → (X → ℝ)) :=
  ⟨fun f x ↦ Finset.inf'_le f (Finset.mem_univ x), fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩

/-- The identity operator on `X → ℝ` is an upper transition operator. -/
theorem IsUpperTransitionOp.id : IsUpperTransitionOp (id : (X → ℝ) → (X → ℝ)) :=
  ⟨fun f x ↦ Finset.le_sup' f (Finset.mem_univ x), fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩

/-- Lower transition operators are closed under composition. -/
theorem IsLowerTransitionOp.comp {L₁ L₂ : (X → ℝ) → (X → ℝ)}
    (h₁ : IsLowerTransitionOp L₁) (h₂ : IsLowerTransitionOp L₂) :
    IsLowerTransitionOp (L₁ ∘ L₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f x
    let m := Finset.univ.inf' Finset.univ_nonempty f
    have hm : (fun _ : X ↦ m) ≤ f := fun y ↦ Finset.inf'_le f (Finset.mem_univ y)
    have hL₂ : (fun _ : X ↦ m) ≤ L₂ f := by
      simpa [h₂.map_const m] using h₂.mono hm
    have hL₁ : (fun _ : X ↦ m) ≤ L₁ (L₂ f) := by
      simpa [h₁.map_const m] using h₁.mono hL₂
    exact hL₁ x
  · intro f g
    exact (h₁.superadditive (L₂ f) (L₂ g)).trans (h₁.mono (h₂.superadditive f g))
  · intro r hr f
    simp [Function.comp_apply, h₂.map_pos_smul hr, h₁.map_pos_smul hr]

/-- Upper transition operators are closed under composition. -/
theorem IsUpperTransitionOp.comp {U₁ U₂ : (X → ℝ) → (X → ℝ)}
    (h₁ : IsUpperTransitionOp U₁) (h₂ : IsUpperTransitionOp U₂) :
    IsUpperTransitionOp (U₁ ∘ U₂) := by
  rw [← isLowerTransitionOp_conjugateOp_iff] at h₁ h₂ ⊢
  have hcomp : conjugateOp (U₁ ∘ U₂) = conjugateOp U₁ ∘ conjugateOp U₂ := by ext f x; simp
  rw [hcomp]; exact h₁.comp h₂

/-- Every iterate `L^[n]` of a lower transition operator is a lower transition operator. -/
theorem IsLowerTransitionOp.iterate {L : (X → ℝ) → (X → ℝ)} (hL : IsLowerTransitionOp L)
    (n : ℕ) : IsLowerTransitionOp (L^[n]) := by
  induction n with
  | zero => exact IsLowerTransitionOp.id
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp hL

/-- Every iterate `U^[n]` of an upper transition operator is an upper transition operator. -/
theorem IsUpperTransitionOp.iterate {U : (X → ℝ) → (X → ℝ)} (hU : IsUpperTransitionOp U)
    (n : ℕ) : IsUpperTransitionOp (U^[n]) := by
  induction n with
  | zero => exact IsUpperTransitionOp.id
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp hU

/-- Monotonicity of all iterates `L^[n]` of a lower transition operator. -/
theorem IsLowerTransitionOp.iterate_mono {L : (X → ℝ) → (X → ℝ)} (hL : IsLowerTransitionOp L)
    (n : ℕ) {f g : X → ℝ} (hfg : f ≤ g) : L^[n] f ≤ L^[n] g := (hL.iterate n).mono hfg

/-- Monotonicity of all iterates `U^[n]` of an upper transition operator. -/
theorem IsUpperTransitionOp.iterate_mono {U : (X → ℝ) → (X → ℝ)} (hU : IsUpperTransitionOp U)
    (n : ℕ) {f g : X → ℝ} (hfg : f ≤ g) : U^[n] f ≤ U^[n] g := (hU.iterate n).mono hfg

/-- Superadditivity of all iterates `L^[n]` of a lower transition operator. -/
theorem IsLowerTransitionOp.iterate_superadditive {L : (X → ℝ) → (X → ℝ)}
    (hL : IsLowerTransitionOp L) (n : ℕ) (f g : X → ℝ) :
    L^[n] f + L^[n] g ≤ L^[n] (f + g) := (hL.iterate n).superadditive f g

/-- Subadditivity of all iterates `U^[n]` of an upper transition operator. -/
theorem IsUpperTransitionOp.iterate_subadditive {U : (X → ℝ) → (X → ℝ)}
    (hU : IsUpperTransitionOp U) (n : ℕ) (f g : X → ℝ) :
    U^[n] (f + g) ≤ U^[n] f + U^[n] g := (hU.iterate n).subadditive f g

/-- Sup-norm nonexpansiveness of all iterates `L^[n]` of a lower transition operator. -/
theorem IsLowerTransitionOp.norm_iterate_sub_le {L : (X → ℝ) → (X → ℝ)}
    (hL : IsLowerTransitionOp L) (n : ℕ) (f g : X → ℝ) :
    ‖L^[n] f - L^[n] g‖ ≤ ‖f - g‖ := (hL.iterate n).norm_sub_le f g

/-- Sup-norm nonexpansiveness of all iterates `U^[n]` of an upper transition operator. -/
theorem IsUpperTransitionOp.norm_iterate_sub_le {U : (X → ℝ) → (X → ℝ)}
    (hU : IsUpperTransitionOp U) (n : ℕ) (f g : X → ℝ) :
    ‖U^[n] f - U^[n] g‖ ≤ ‖f - g‖ := (hU.iterate n).norm_sub_le f g

end AbstractTransitionOp

/-! ### Row-Stochastic Matrices as Self-Conjugate Transition Operators -/

section MatrixMulVecBasic

variable {X : Type*} [Fintype X]

/-- Any linear matrix-vector operator `(T *ᵥ ·)` is self-conjugate under `conjugateOp`. -/
@[simp]
theorem conjugateOp_mulVec (T : Matrix X X ℝ) :
    conjugateOp (T *ᵥ ·) = (T *ᵥ ·) := by ext f x; simp [Matrix.mulVec_neg]

end MatrixMulVecBasic

section MatrixRowStochastic

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Iterating matrix-vector multiplication `(T *ᵥ ·)` `n` times equals multiplying by `T ^ n`. -/
@[scoped simp]
theorem mulVec_iterate (T : Matrix X X ℝ) (n : ℕ) (f : X → ℝ) :
    (T *ᵥ ·)^[n] f = (T ^ n) *ᵥ f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, Matrix.mulVec_mulVec, ← pow_succ']

end MatrixRowStochastic

section MatrixRowStochasticNonempty

variable {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]

/-- Every row-stochastic matrix `T` induces a lower transition operator `(T *ᵥ ·)`. -/
theorem isLowerTransitionOp_mulVec {T : Matrix X X ℝ} (hT : T ∈ Matrix.rowStochastic ℝ X) :
    IsLowerTransitionOp (T *ᵥ ·) := by
  refine ⟨?_, fun f g ↦ (Matrix.mulVec_add T f g).ge, fun r _ f ↦ Matrix.mulVec_smul T r f⟩
  intro f x
  calc
    Finset.univ.inf' Finset.univ_nonempty f
      = (∑ y : X, T x y) * Finset.univ.inf' Finset.univ_nonempty f := by
          rw [Matrix.sum_row_of_mem_rowStochastic hT x, one_mul]
    _ = ∑ y : X, T x y * Finset.univ.inf' Finset.univ_nonempty f := Finset.sum_mul ..
    _ ≤ ∑ y : X, T x y * f y := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          exact mul_le_mul_of_nonneg_left (Finset.inf'_le f hy)
            (Matrix.nonneg_of_mem_rowStochastic hT)
    _ = (T *ᵥ f) x := rfl

/-- Every row-stochastic matrix `T` induces an upper transition operator `(T *ᵥ ·)`. -/
theorem isUpperTransitionOp_mulVec {T : Matrix X X ℝ} (hT : T ∈ Matrix.rowStochastic ℝ X) :
    IsUpperTransitionOp (T *ᵥ ·) := by
  rw [← conjugateOp_mulVec T, isUpperTransitionOp_conjugateOp_iff]
  exact isLowerTransitionOp_mulVec hT

end MatrixRowStochasticNonempty

/-! ### Lower and Upper Envelope Transition Operators -/

section EnvelopeDefs

variable {X : Type*} [Fintype X]

/-- The lower transition operator induced as the pointwise lower envelope
`x ↦ inf_{T ∈ 𝒯} (T *ᵥ f) x` of a set of transition matrices `𝒯`. -/
noncomputable def lowerTransOp (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) : ℝ :=
  sInf ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝒯)

/-- The upper transition operator induced as the pointwise upper envelope
`x ↦ sup_{T ∈ 𝒯} (T *ᵥ f) x` of a set of transition matrices `𝒯`. -/
noncomputable def upperTransOp (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) : ℝ :=
  sSup ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝒯)

theorem lowerTransOp_def (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) :
    lowerTransOp 𝒯 f = fun x ↦ sInf ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝒯) := rfl

@[simp, grind =]
theorem lowerTransOp_apply (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) :
    lowerTransOp 𝒯 f x = sInf ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝒯) := rfl

theorem upperTransOp_def (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) :
    upperTransOp 𝒯 f = fun x ↦ sSup ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝒯) := rfl

@[simp, grind =]
theorem upperTransOp_apply (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) :
    upperTransOp 𝒯 f x = sSup ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝒯) := rfl

/-- The upper envelope operator `upperTransOp 𝒯` is the conjugate of `lowerTransOp 𝒯`. -/
theorem upperTransOp_eq_conjugateOp_lowerTransOp (𝒯 : Set (Matrix X X ℝ)) :
    upperTransOp 𝒯 = conjugateOp (lowerTransOp 𝒯) := by
  ext f x
  simp only [upperTransOp_apply, conjugateOp_apply, Pi.neg_apply, lowerTransOp_apply]
  have himg : (fun T : Matrix X X ℝ ↦ (T *ᵥ -f) x) '' 𝒯 =
      -((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝒯) := by
    ext r
    simp only [mem_image, Matrix.mulVec_neg, Pi.neg_apply, mem_neg]
    exact ⟨fun ⟨T, hT, h⟩ ↦ ⟨T, hT, neg_eq_iff_eq_neg.mp h⟩,
      fun ⟨T, hT, h⟩ ↦ ⟨T, hT, neg_eq_iff_eq_neg.mpr h⟩⟩
  rw [himg, Real.sInf_neg, neg_neg]

/-- The lower envelope operator `lowerTransOp 𝒯` is the conjugate of `upperTransOp 𝒯`. -/
theorem lowerTransOp_eq_conjugateOp_upperTransOp (𝒯 : Set (Matrix X X ℝ)) :
    lowerTransOp 𝒯 = conjugateOp (upperTransOp 𝒯) := by
  rw [upperTransOp_eq_conjugateOp_lowerTransOp, conjugateOp_conjugateOp]

@[simp]
theorem lowerTransOp_singleton (T : Matrix X X ℝ) (f : X → ℝ) :
    lowerTransOp {T} f = T *ᵥ f := by ext x; simp

@[simp]
theorem upperTransOp_singleton (T : Matrix X X ℝ) (f : X → ℝ) :
    upperTransOp {T} f = T *ᵥ f := by ext x; simp

end EnvelopeDefs

section EnvelopeRowStochastic

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- For a subset `𝒯` of row-stochastic matrices, `{(T *ᵥ f) x | T ∈ 𝒯}` is bounded below by
`-‖f‖`. -/
theorem bddBelow_image_mulVec_of_subset_rowStochastic {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (f : X → ℝ) (x : X) :
    BddBelow ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝒯) := by
  refine ⟨-‖f‖, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  have hstoch := h𝒯 hT
  have hsum : ∑ y : X, T x y * (-‖f‖) = -‖f‖ := by
    rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hstoch x, one_mul]
  rw [← hsum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (Matrix.nonneg_of_mem_rowStochastic hstoch)
  have hy : |f y| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm f y
  linarith [(abs_le.mp hy).1]

/-- For a subset `𝒯` of row-stochastic matrices, `{(T *ᵥ f) x | T ∈ 𝒯}` is bounded above by
`‖f‖`. -/
theorem bddAbove_image_mulVec_of_subset_rowStochastic {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (f : X → ℝ) (x : X) :
    BddAbove ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝒯) := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  have hstoch := h𝒯 hT
  have hsum : ∑ y : X, T x y * ‖f‖ = ‖f‖ := by
    rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hstoch x, one_mul]
  rw [← hsum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (Matrix.nonneg_of_mem_rowStochastic hstoch)
  have hy : |f y| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm f y
  exact (abs_le.mp hy).2

/-- For `𝒯 ⊆ Matrix.rowStochastic ℝ X` and `T ∈ 𝒯`, `lowerTransOp 𝒯 f ≤ T *ᵥ f`. -/
theorem lowerTransOp_le_mulVec {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X)
    {T : Matrix X X ℝ} (hT : T ∈ 𝒯) (f : X → ℝ) :
    lowerTransOp 𝒯 f ≤ T *ᵥ f :=
  fun x ↦ csInf_le (bddBelow_image_mulVec_of_subset_rowStochastic h𝒯 f x) ⟨T, hT, rfl⟩

/-- For `𝒯 ⊆ Matrix.rowStochastic ℝ X` and `T ∈ 𝒯`, `T *ᵥ f ≤ upperTransOp 𝒯 f`. -/
theorem mulVec_le_upperTransOp {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X)
    {T : Matrix X X ℝ} (hT : T ∈ 𝒯) (f : X → ℝ) :
    T *ᵥ f ≤ upperTransOp 𝒯 f :=
  fun x ↦ le_csSup (bddAbove_image_mulVec_of_subset_rowStochastic h𝒯 f x) ⟨T, hT, rfl⟩

/-- For a nonempty set `𝒯` of row-stochastic matrices, `lowerTransOp 𝒯 f ≤ upperTransOp 𝒯 f`. -/
theorem lowerTransOp_le_upperTransOp {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (hne : 𝒯.Nonempty) (f : X → ℝ) :
    lowerTransOp 𝒯 f ≤ upperTransOp 𝒯 f := by
  obtain ⟨T, hT⟩ := hne
  exact (lowerTransOp_le_mulVec h𝒯 hT f).trans (mulVec_le_upperTransOp h𝒯 hT f)

end EnvelopeRowStochastic

section EnvelopeTransitionOp

variable {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]

/-- On a nonempty finite state space, `Finset.univ.inf' Finset.univ_nonempty f` is a lower bound
for `{(T *ᵥ f) x | T ∈ 𝒯}` whenever `𝒯 ⊆ Matrix.rowStochastic ℝ X`. -/
theorem inf'_mem_lowerBounds_image_mulVec {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (f : X → ℝ) (x : X) :
    Finset.univ.inf' Finset.univ_nonempty f ∈
      lowerBounds ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝒯) := by
  rintro _ ⟨T, hT, rfl⟩
  exact (isLowerTransitionOp_mulVec (h𝒯 hT)).inf'_le f x

/-- On a nonempty finite state space, `Finset.univ.sup' Finset.univ_nonempty f` is an upper bound
for `{(T *ᵥ f) x | T ∈ 𝒯}` whenever `𝒯 ⊆ Matrix.rowStochastic ℝ X`. -/
theorem sup'_mem_upperBounds_image_mulVec {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (f : X → ℝ) (x : X) :
    Finset.univ.sup' Finset.univ_nonempty f ∈
      upperBounds ((fun T : Matrix X X ℝ ↦ (T *ᵥ f) x) '' 𝒯) := by
  rintro _ ⟨T, hT, rfl⟩
  exact (isUpperTransitionOp_mulVec (h𝒯 hT)).le_sup' f x

/-- On a nonempty finite state space, the lower envelope `lowerTransOp 𝒯` of a nonempty set of
row-stochastic matrices `𝒯` is a lower transition operator. -/
theorem isLowerTransitionOp_lowerTransOp {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (hne : 𝒯.Nonempty) :
    IsLowerTransitionOp (lowerTransOp 𝒯) := by
  refine ⟨fun f x ↦ le_csInf (hne.image _) (inf'_mem_lowerBounds_image_mulVec h𝒯 f x), ?_, ?_⟩
  · intro f g x
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨T, hT, rfl⟩; dsimp only
    rw [Matrix.mulVec_add, Pi.add_apply]
    exact add_le_add (lowerTransOp_le_mulVec h𝒯 hT f x) (lowerTransOp_le_mulVec h𝒯 hT g x)
  · intro r hr f
    ext x; simp only [lowerTransOp_apply, Pi.smul_apply, smul_eq_mul]
    refine le_antisymm ?_ ?_
    · rw [← inv_mul_le_iff₀ hr]
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨T, hT, rfl⟩; dsimp only
      have hle : sInf ((fun M : Matrix X X ℝ ↦ (M *ᵥ (r • f)) x) '' 𝒯) ≤ (T *ᵥ (r • f)) x :=
        csInf_le (bddBelow_image_mulVec_of_subset_rowStochastic h𝒯 (r • f) x) ⟨T, hT, rfl⟩
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hle
      exact (inv_mul_le_iff₀ hr).mpr hle
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨T, hT, rfl⟩; dsimp only
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (lowerTransOp_le_mulVec h𝒯 hT f x) hr.le

/-- On a nonempty finite state space, the upper envelope `upperTransOp 𝒯` of a nonempty set of
row-stochastic matrices `𝒯` is an upper transition operator. -/
theorem isUpperTransitionOp_upperTransOp {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (hne : 𝒯.Nonempty) :
    IsUpperTransitionOp (upperTransOp 𝒯) := by
  rw [upperTransOp_eq_conjugateOp_lowerTransOp, isUpperTransitionOp_conjugateOp_iff]
  exact isLowerTransitionOp_lowerTransOp h𝒯 hne

end EnvelopeTransitionOp

/-! ### Separately Specified Rows, Credal Sets, and Extreme-Point Attainment -/

section SSR

variable {X : Type*}

/-- The `x`-th row credal set `{T x | T ∈ 𝒯} ⊆ (X → ℝ)` extracted from a set of matrices `𝒯`. -/
def rowCredal (𝒯 : Set (Matrix X X ℝ)) (x : X) : Set (X → ℝ) :=
  (fun T : Matrix X X ℝ ↦ T x) '' 𝒯

theorem rowCredal_def (𝒯 : Set (Matrix X X ℝ)) (x : X) :
    rowCredal 𝒯 x = (fun T : Matrix X X ℝ ↦ T x) '' 𝒯 := rfl

@[simp, grind =]
theorem mem_rowCredal_iff {𝒯 : Set (Matrix X X ℝ)} {x : X} {v : X → ℝ} :
    v ∈ rowCredal 𝒯 x ↔ ∃ T ∈ 𝒯, T x = v := Iff.rfl

/-- A set of matrices `𝒯` has separately specified rows (SSR) if assembling the `x`-th row from any
independently chosen matrix `F x ∈ 𝒯` for each state `x` produces a matrix in `𝒯`. -/
def HasSeparatelySpecifiedRows (𝒯 : Set (Matrix X X ℝ)) : Prop :=
  ∀ F : X → Matrix X X ℝ, (∀ x, F x ∈ 𝒯) → Matrix.of (fun x y ↦ F x x y) ∈ 𝒯

theorem hasSeparatelySpecifiedRows_def (𝒯 : Set (Matrix X X ℝ)) :
    HasSeparatelySpecifiedRows 𝒯 ↔
      ∀ F : X → Matrix X X ℝ, (∀ x, F x ∈ 𝒯) → Matrix.of (fun x y ↦ F x x y) ∈ 𝒯 := Iff.rfl

/-- A set of matrices `𝒯` has separately specified rows if and only if it equals the Cartesian
product `Set.univ.pi (rowCredal 𝒯)` of its row credal sets. -/
theorem hasSeparatelySpecifiedRows_iff_eq_pi (𝒯 : Set (Matrix X X ℝ)) :
    HasSeparatelySpecifiedRows 𝒯 ↔ 𝒯 = Set.univ.pi (rowCredal 𝒯) := by
  refine ⟨fun hSSR ↦ Subset.antisymm (fun T hT x _ ↦ ⟨T, hT, rfl⟩) ?_, fun hEq F hF ↦ ?_⟩
  · intro M hM
    choose F hF_mem hF_eq using fun x ↦ hM x (mem_univ x)
    have hmem := hSSR F hF_mem
    have hM_eq : Matrix.of (fun x y ↦ F x x y) = M := by ext x y; exact congr_fun (hF_eq x) y
    rwa [hM_eq] at hmem
  · rw [hEq]; exact fun x _ ↦ ⟨F x, hF x, rfl⟩

/-- For any set of matrices `𝒯` with separately specified rows, the extreme points of `𝒯` are
precisely the matrices whose rows each belong to the extreme points of `rowCredal 𝒯 x`. -/
theorem extremePoints_eq_pi_rowCredal {𝒯 : Set (Matrix X X ℝ)}
    (hSSR : HasSeparatelySpecifiedRows 𝒯) :
    𝒯.extremePoints ℝ = Set.univ.pi fun x ↦ (rowCredal 𝒯 x).extremePoints ℝ := by
  conv_lhs => rw [(hasSeparatelySpecifiedRows_iff_eq_pi 𝒯).mp hSSR]
  exact extremePoints_pi (rowCredal 𝒯)

end SSR

section BauerLinearMax

variable {X : Type*} [Fintype X]

private lemma exists_mem_extremePoints_dotProduct_max {K : Set (X → ℝ)}
    (hK : IsCompact K) (hne : K.Nonempty) (f : X → ℝ) :
    ∃ v ∈ K.extremePoints ℝ, ∀ w ∈ K, w ⬝ᵥ f ≤ v ⬝ᵥ f := by
  let l : StrongDual ℝ (X → ℝ) :=
    ∑ y : X, f y • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) y
  have hl : ∀ w : X → ℝ, l w = w ⬝ᵥ f := fun w ↦ by simp [l, dotProduct, mul_comm]
  obtain ⟨v₀, hv₀K, hv₀max⟩ := hK.exists_isMaxOn hne l.continuous.continuousOn
  have hExp : IsExposed ℝ K (l.toExposed K) := ContinuousLinearMap.toExposed.isExposed
  obtain ⟨v, hv⟩ :=
    (hExp.isCompact hK).extremePoints_nonempty ⟨v₀, hv₀K, fun w hw ↦ hv₀max hw⟩
  refine ⟨v, hExp.isExtreme.extremePoints_subset_extremePoints hv, fun w hw ↦ ?_⟩
  have hle : l w ≤ l v := (extremePoints_subset hv).2 w hw
  rwa [hl w, hl v] at hle

end BauerLinearMax

section CredalMarkovSet

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A credal Markov set on `X` is a nonempty, compact, convex set of row-stochastic matrices with
separately specified rows (SSR). -/
def IsCredalMarkovSet (𝒯 : Set (Matrix X X ℝ)) : Prop :=
  𝒯 ⊆ Matrix.rowStochastic ℝ X ∧ 𝒯.Nonempty ∧ IsCompact 𝒯 ∧ Convex ℝ 𝒯 ∧
    HasSeparatelySpecifiedRows 𝒯

theorem isCredalMarkovSet_def (𝒯 : Set (Matrix X X ℝ)) :
    IsCredalMarkovSet 𝒯 ↔
      𝒯 ⊆ Matrix.rowStochastic ℝ X ∧ 𝒯.Nonempty ∧ IsCompact 𝒯 ∧ Convex ℝ 𝒯 ∧
        HasSeparatelySpecifiedRows 𝒯 := Iff.rfl

@[simp, grind =]
theorem isCredalMarkovSet_iff {𝒯 : Set (Matrix X X ℝ)} :
    IsCredalMarkovSet 𝒯 ↔
      𝒯 ⊆ Matrix.rowStochastic ℝ X ∧ 𝒯.Nonempty ∧ IsCompact 𝒯 ∧ Convex ℝ 𝒯 ∧
        HasSeparatelySpecifiedRows 𝒯 := Iff.rfl

theorem IsCredalMarkovSet.subset_rowStochastic {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) : 𝒯 ⊆ Matrix.rowStochastic ℝ X := h𝒯.1

theorem IsCredalMarkovSet.nonempty {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) : 𝒯.Nonempty := h𝒯.2.1

theorem IsCredalMarkovSet.isCompact {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) : IsCompact 𝒯 := h𝒯.2.2.1

theorem IsCredalMarkovSet.convex {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) : Convex ℝ 𝒯 := h𝒯.2.2.2.1

theorem IsCredalMarkovSet.hasSSR {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) : HasSeparatelySpecifiedRows 𝒯 := h𝒯.2.2.2.2

/-- Every row credal set of a credal Markov set is nonempty. -/
theorem IsCredalMarkovSet.nonempty_rowCredal {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) (x : X) : (rowCredal 𝒯 x).Nonempty := h𝒯.nonempty.image _

/-- Every row credal set of a credal Markov set is compact. -/
theorem IsCredalMarkovSet.isCompact_rowCredal {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) (x : X) : IsCompact (rowCredal 𝒯 x) :=
  h𝒯.isCompact.image (continuous_apply x)

/-- Every row credal set of a credal Markov set is convex. -/
theorem IsCredalMarkovSet.convex_rowCredal {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) (x : X) : Convex ℝ (rowCredal 𝒯 x) :=
  h𝒯.convex.linear_image (LinearMap.proj x)

/-- Any singleton row-stochastic matrix `{T}` forms a credal Markov set. -/
theorem isCredalMarkovSet_singleton {T : Matrix X X ℝ} (hT : T ∈ Matrix.rowStochastic ℝ X) :
    IsCredalMarkovSet {T} := by
  refine ⟨singleton_subset_iff.mpr hT, singleton_nonempty T, isCompact_singleton,
    convex_singleton T, fun F hF ↦ ?_⟩
  rw [mem_singleton_iff]
  ext x y
  have hx : F x = T := mem_singleton_iff.mp (hF x)
  simp [hx]

/-- On a credal Markov set `𝒯`, for every `f : X → ℝ` there exists an extreme point
`T' ∈ 𝒯.extremePoints ℝ` attaining the upper transition operator: `T' *ᵥ f = upperTransOp 𝒯 f`. -/
theorem IsCredalMarkovSet.exists_mem_extremePoints_mulVec_eq_upperTransOp
    {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : IsCredalMarkovSet 𝒯) (f : X → ℝ) :
    ∃ T' ∈ 𝒯.extremePoints ℝ, T' *ᵥ f = upperTransOp 𝒯 f := by
  have hex : ∀ x : X, ∃ v ∈ (rowCredal 𝒯 x).extremePoints ℝ,
      ∀ w ∈ rowCredal 𝒯 x, w ⬝ᵥ f ≤ v ⬝ᵥ f :=
    fun x ↦ exists_mem_extremePoints_dotProduct_max
      (h𝒯.isCompact_rowCredal x) (h𝒯.nonempty_rowCredal x) f
  choose v hv_ext hv_max using hex
  let T' : Matrix X X ℝ := Matrix.of fun x y ↦ v x y
  have hT'_ext : T' ∈ 𝒯.extremePoints ℝ := by
    rw [extremePoints_eq_pi_rowCredal h𝒯.hasSSR]
    intro x _
    exact hv_ext x
  refine ⟨T', hT'_ext, ?_⟩
  ext x
  rw [upperTransOp_apply]
  have hT'mem : T' ∈ 𝒯 := extremePoints_subset hT'_ext
  have hGreat : IsGreatest ((fun M : Matrix X X ℝ ↦ (M *ᵥ f) x) '' 𝒯) ((T' *ᵥ f) x) := by
    refine ⟨⟨T', hT'mem, rfl⟩, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    exact hv_max x (M x) ⟨M, hM, rfl⟩
  exact hGreat.csSup_eq.symm

/-- On a credal Markov set `𝒯`, for every `f : X → ℝ` there exists an extreme point
`T ∈ 𝒯.extremePoints ℝ` attaining the lower transition operator: `T *ᵥ f = lowerTransOp 𝒯 f`. -/
theorem IsCredalMarkovSet.exists_mem_extremePoints_mulVec_eq_lowerTransOp
    {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : IsCredalMarkovSet 𝒯) (f : X → ℝ) :
    ∃ T ∈ 𝒯.extremePoints ℝ, T *ᵥ f = lowerTransOp 𝒯 f := by
  obtain ⟨T, hT_ext, hT_eq⟩ := h𝒯.exists_mem_extremePoints_mulVec_eq_upperTransOp (-f)
  refine ⟨T, hT_ext, ?_⟩
  rw [upperTransOp_eq_conjugateOp_lowerTransOp, conjugateOp_apply, neg_neg, Matrix.mulVec_neg,
    neg_inj] at hT_eq
  exact hT_eq

/-- Row-wise tiebreaking for `upperTransOp`: given `T₀ ∈ 𝒯` in a credal Markov set `𝒯` and
`f : X → ℝ`, there exists `T' ∈ 𝒯` attaining `T' *ᵥ f = upperTransOp 𝒯 f` that preserves every row
`T₀ x` already attaining `upperTransOp 𝒯 f x`, chooses an extreme row of `rowCredal 𝒯 x` on all
strictly suboptimal rows, and belongs to `𝒯.extremePoints ℝ` whenever `T₀ ∈ 𝒯.extremePoints ℝ`. -/
theorem IsCredalMarkovSet.exists_tiebreak_mulVec_eq_upperTransOp
    {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : IsCredalMarkovSet 𝒯) {T₀ : Matrix X X ℝ} (hT₀ : T₀ ∈ 𝒯)
    (f : X → ℝ) :
    ∃ T' ∈ 𝒯, T' *ᵥ f = upperTransOp 𝒯 f ∧
      (∀ x, (T₀ *ᵥ f) x = upperTransOp 𝒯 f x → T' x = T₀ x) ∧
      (∀ x, (T₀ *ᵥ f) x ≠ upperTransOp 𝒯 f x → T' x ∈ (rowCredal 𝒯 x).extremePoints ℝ) ∧
      (T₀ ∈ 𝒯.extremePoints ℝ → T' ∈ 𝒯.extremePoints ℝ) := by
  classical
  obtain ⟨T₁, hT₁_ext, hT₁_eq⟩ := h𝒯.exists_mem_extremePoints_mulVec_eq_upperTransOp f
  have hT₁_mem : T₁ ∈ 𝒯 := extremePoints_subset hT₁_ext
  have hT₁_rows : ∀ x, T₁ x ∈ (rowCredal 𝒯 x).extremePoints ℝ := by
    rw [extremePoints_eq_pi_rowCredal h𝒯.hasSSR] at hT₁_ext
    exact fun x ↦ hT₁_ext x (mem_univ x)
  let F : X → Matrix X X ℝ := fun x ↦ if (T₀ *ᵥ f) x = upperTransOp 𝒯 f x then T₀ else T₁
  let T' : Matrix X X ℝ := Matrix.of fun x y ↦ F x x y
  have hT'_mem : T' ∈ 𝒯 := h𝒯.hasSSR F fun x ↦ by
    by_cases hx : (T₀ *ᵥ f) x = upperTransOp 𝒯 f x
    · simp only [F, hx, ↓reduceIte]
      exact hT₀
    · simp only [F, hx, ↓reduceIte]
      exact hT₁_mem
  have hrow_eq : ∀ x, (T₀ *ᵥ f) x = upperTransOp 𝒯 f x → T' x = T₀ x := fun x hx ↦ by
    ext y
    simp only [T', F, Matrix.of_apply, hx, ↓reduceIte]
  have hrow_ne : ∀ x, (T₀ *ᵥ f) x ≠ upperTransOp 𝒯 f x → T' x = T₁ x := fun x hx ↦ by
    ext y
    simp only [T', F, Matrix.of_apply, hx, ↓reduceIte]
  refine ⟨T', hT'_mem, ?_, hrow_eq, ?_, ?_⟩
  · ext x
    by_cases hx : (T₀ *ᵥ f) x = upperTransOp 𝒯 f x
    · calc
        (T' *ᵥ f) x = T' x ⬝ᵥ f := rfl
        _ = T₀ x ⬝ᵥ f := by rw [hrow_eq x hx]
        _ = upperTransOp 𝒯 f x := hx
    · calc
        (T' *ᵥ f) x = T' x ⬝ᵥ f := rfl
        _ = T₁ x ⬝ᵥ f := by rw [hrow_ne x hx]
        _ = upperTransOp 𝒯 f x := congr_fun hT₁_eq x
  · intro x hx
    rw [hrow_ne x hx]
    exact hT₁_rows x
  · intro hT₀_ext
    rw [extremePoints_eq_pi_rowCredal h𝒯.hasSSR] at hT₀_ext ⊢
    intro x _
    by_cases hx : (T₀ *ᵥ f) x = upperTransOp 𝒯 f x
    · rw [hrow_eq x hx]
      exact hT₀_ext x (mem_univ x)
    · rw [hrow_ne x hx]
      exact hT₁_rows x

/-- Row-wise tiebreaking for `lowerTransOp`: given `T₀ ∈ 𝒯` in a credal Markov set `𝒯` and
`f : X → ℝ`, there exists `T' ∈ 𝒯` attaining `T' *ᵥ f = lowerTransOp 𝒯 f` that preserves every row
`T₀ x` already attaining `lowerTransOp 𝒯 f x`, chooses an extreme row of `rowCredal 𝒯 x` on all
strictly suboptimal rows, and belongs to `𝒯.extremePoints ℝ` whenever `T₀ ∈ 𝒯.extremePoints ℝ`. -/
theorem IsCredalMarkovSet.exists_tiebreak_mulVec_eq_lowerTransOp
    {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : IsCredalMarkovSet 𝒯) {T₀ : Matrix X X ℝ} (hT₀ : T₀ ∈ 𝒯)
    (f : X → ℝ) :
    ∃ T' ∈ 𝒯, T' *ᵥ f = lowerTransOp 𝒯 f ∧
      (∀ x, (T₀ *ᵥ f) x = lowerTransOp 𝒯 f x → T' x = T₀ x) ∧
      (∀ x, (T₀ *ᵥ f) x ≠ lowerTransOp 𝒯 f x → T' x ∈ (rowCredal 𝒯 x).extremePoints ℝ) ∧
      (T₀ ∈ 𝒯.extremePoints ℝ → T' ∈ 𝒯.extremePoints ℝ) := by
  obtain ⟨T', hT'_mem, hT'_eq, hkeep, hext_ne, hext_all⟩ :=
    h𝒯.exists_tiebreak_mulVec_eq_upperTransOp hT₀ (-f)
  have hiff : ∀ x, (T₀ *ᵥ -f) x = upperTransOp 𝒯 (-f) x ↔
      (T₀ *ᵥ f) x = lowerTransOp 𝒯 f x := fun x ↦ by
    rw [upperTransOp_eq_conjugateOp_lowerTransOp, conjugateOp_apply, neg_neg, Matrix.mulVec_neg,
      Pi.neg_apply, Pi.neg_apply, neg_inj]
  refine ⟨T', hT'_mem, ?_, fun x hx ↦ hkeep x ((hiff x).mpr hx),
    fun x hx ↦ hext_ne x (mt (hiff x).mp hx), hext_all⟩
  rw [upperTransOp_eq_conjugateOp_lowerTransOp, conjugateOp_apply, neg_neg, Matrix.mulVec_neg,
    neg_inj] at hT'_eq
  exact hT'_eq

end CredalMarkovSet

end Papers.arxiv_2512_16696
