module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Sonoda, Kazumi Kasaura, Yuma Mizuno,
   Kei Tsukamoto, Naoto Onda, "Lean Formalization of Generalization Error Bound by Rademacher
   Complexity and Dudley's Entropy Integral", arXiv:2503.19605 (v5),
   https://arxiv.org/abs/2503.19605. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Symmetrization

/-!
# Core Definitions for Rademacher Complexity and Uniform Deviation

Defines finite Rademacher sign vectors, empirical Rademacher complexity (both with and without
absolute values inside the supremum), expected distribution-dependent Rademacher complexity, and
the uniform deviation (ULLN) functional for indexed function families, together with basic
bounds, sign-orthogonality identities, and exact bridges to `ProbabilityTheory` carriers.

## Main declarations

- `Papers.«arxiv-2503.19605».Signs`: finite type `Fin n → ({-1, 1} : Finset ℤ)` of Rademacher signs,
  with `signsEquivUnits` and sign-flip involution `rademacherFlip`.
- `Papers.«arxiv-2503.19605».empiricalRademacherComplexity`: empirical Rademacher complexity
  $\widehat{\mathfrak{R}}_n(f; S)$ with absolute value inside the supremum.
- `Papers.«arxiv-2503.19605».empiricalRademacherComplexityWithoutAbs`: one-sided empirical
  Rademacher complexity without absolute value inside the supremum.
- `Papers.«arxiv-2503.19605».rademacherComplexity`: expected Rademacher complexity
  $\mathfrak{R}_n(f; \mu, X)$ over the i.i.d. product measure $\mu^{\otimes n}$.
- `Papers.«arxiv-2503.19605».uniformDeviation`: uniform deviation functional
  $\mathrm{UD}_n(f; \mu, X; S)$.
- `Papers.«arxiv-2503.19605».empiricalRademacherComplexity_without_abs_le`: comparison bound
  between one-sided and absolute empirical Rademacher complexity.
- `Papers.«arxiv-2503.19605».empiricalRademacherComplexity_eq_absEmpiricalRademacherComplexity`,
  `Papers.«arxiv-2503.19605».empiricalRademacherComplexity_without_abs_eq`,
  `Papers.«arxiv-2503.19605».rademacherComplexity_eq_absPopulationRademacherComplexity`,
  `Papers.«arxiv-2503.19605».uniformDeviation_eq_empiricalSupDiscrepancy`: bridges to
  `ProbabilityTheory` empirical process definitions.

## Source correspondence

Corresponds to `main-itp2026camera.tex` (Section 3, "Core Definitions and
Notational Conventions", and Section 7):
- `Signs` (Section 3)
- `empiricalRademacherComplexity` (Section 3)
- `rademacherComplexity` (Section 3)
- `uniformDeviation` (Section 3)
- `empiricalRademacherComplexityWithoutAbs` and
  `empiricalRademacherComplexity_without_abs_le` (Sections 3 and 7)
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2503_19605

/-! ### 1. Rademacher Signs and Orthogonality -/

/-- The finite type of length-`n` Rademacher sign vectors taking values in `{-1, 1} ⊆ ℤ`. -/
abbrev Signs (n : ℕ) : Type :=
  Fin n → ({-1, 1} : Finset ℤ)

/-- Definitional expansion of `Signs`. -/
lemma signs_def (n : ℕ) : Signs n = (Fin n → ({-1, 1} : Finset ℤ)) := rfl

/-- Cardinality of `Signs n` equals `2 ^ n`. -/
theorem card_signs (n : ℕ) : Fintype.card (Signs n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]
  have hcard : Fintype.card ({-1, 1} : Finset ℤ) = 2 := by decide
  rw [hcard]

/-- Each entry of a Rademacher sign vector is either `-1` or `1`. -/
theorem sign_val_eq_neg_one_or_one {n : ℕ} (σ : Signs n) (k : Fin n) :
    ((σ k : ℤ) : ℝ) = -1 ∨ ((σ k : ℤ) : ℝ) = 1 := by
  have hk := (σ k).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

/-- Squaring a Rademacher sign entry yields `1`. -/
@[simp] theorem sign_val_sq {n : ℕ} (σ : Signs n) (k : Fin n) :
    ((σ k : ℤ) : ℝ) ^ 2 = 1 := by
  rcases sign_val_eq_neg_one_or_one σ k with h | h <;> simp [h]

/-- Canonical equivalence between `Signs n` and `Fin n → ℤˣ`. -/
@[expose] def signsEquivUnits (n : ℕ) : Signs n ≃ (Fin n → ℤˣ) where
  toFun σ k := if (σ k : ℤ) = 1 then (1 : ℤˣ) else (-1 : ℤˣ)
  invFun ε k := ⟨(ε k : ℤ), by rcases Int.units_eq_one_or (ε k) with h | h <;> simp [h]⟩
  left_inv σ := by
    ext k
    have hk := (σ k).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with h | h <;> simp [h]
  right_inv ε := by
    ext k
    rcases Int.units_eq_one_or (ε k) with h | h <;> simp [h]

/-- Evaluation of `signsEquivUnits` as a real scalar preserves the sign value. -/
@[simp] theorem signsEquivUnits_apply_coe_real {n : ℕ} (σ : Signs n) (k : Fin n) :
    ((signsEquivUnits n σ k : ℤ) : ℝ) = ((σ k : ℤ) : ℝ) := by
  rcases sign_val_eq_neg_one_or_one σ k with h | h
  · have h1 : (σ k : ℤ) = -1 := by exact_mod_cast h
    simp [signsEquivUnits, h1]
  · have h1 : (σ k : ℤ) = 1 := by exact_mod_cast h
    simp [signsEquivUnits, h1]

/-- Evaluation of `(signsEquivUnits n).symm` as a real scalar preserves the unit value. -/
@[simp] theorem signsEquivUnits_symm_apply_coe_real {n : ℕ} (ε : Fin n → ℤˣ) (k : Fin n) :
    (((signsEquivUnits n).symm ε k : ℤ) : ℝ) = ((ε k : ℤ) : ℝ) := rfl

/-- Sign-flip involution flipping coordinate `k₀` of a Rademacher sign vector. -/
@[expose] def rademacherFlip {n : ℕ} (k₀ : Fin n) : Signs n ≃ Signs n where
  toFun σ k := if k = k₀ then ⟨-(σ k : ℤ), by
    have hs := (σ k).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    omega⟩ else σ k
  invFun σ k := if k = k₀ then ⟨-(σ k : ℤ), by
    have hs := (σ k).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    omega⟩ else σ k
  left_inv σ := by
    ext k
    by_cases hk : k = k₀ <;> simp [hk]
  right_inv σ := by
    ext k
    by_cases hk : k = k₀ <;> simp [hk]

/-- Flipping coordinate `k₀` negates entry `k₀`. -/
@[simp] theorem rademacherFlip_apply_self {n : ℕ} (k₀ : Fin n) (σ : Signs n) :
    ((rademacherFlip k₀ σ k₀ : ℤ) : ℝ) = -((σ k₀ : ℤ) : ℝ) := by
  simp [rademacherFlip]

/-- Flipping coordinate `k₀` leaves entries `k ≠ k₀` unchanged. -/
@[simp] theorem rademacherFlip_apply_of_ne {n : ℕ} {k₀ k : Fin n} (hk : k ≠ k₀) (σ : Signs n) :
    ((rademacherFlip k₀ σ k : ℤ) : ℝ) = ((σ k : ℤ) : ℝ) := by
  simp [rademacherFlip, hk]

/-- Orthogonality of distinct coordinates under Rademacher sign summation. -/
theorem sum_signs_mul_eq_zero {n : ℕ} {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    ∑ σ : Signs n, ((σ k₁ : ℤ) : ℝ) * ((σ k₂ : ℤ) : ℝ) = 0 := by
  have hflip :
      ∑ σ : Signs n, ((rademacherFlip k₁ σ k₁ : ℤ) : ℝ) * ((rademacherFlip k₁ σ k₂ : ℤ) : ℝ) =
        ∑ σ : Signs n, ((σ k₁ : ℤ) : ℝ) * ((σ k₂ : ℤ) : ℝ) :=
    Equiv.sum_comp (rademacherFlip k₁)
      (fun σ : Signs n ↦ ((σ k₁ : ℤ) : ℝ) * ((σ k₂ : ℤ) : ℝ))
  simp_rw [rademacherFlip_apply_self, rademacherFlip_apply_of_ne hne.symm, neg_mul,
    Finset.sum_neg_distrib] at hflip
  linarith

/-! ### 2. Empirical Rademacher Complexity, Expected Complexity, and Uniform Deviation -/

/-- Empirical Rademacher complexity $\widehat{\mathfrak{R}}_n(f; S)$ of an indexed family
`f : ι → α → ℝ` on sample `S : Fin n → α`. -/
@[expose] def empiricalRademacherComplexity {ι α : Type*}
    (n : ℕ) (f : ι → α → ℝ) (S : Fin n → α) : ℝ :=
  (Fintype.card (Signs n) : ℝ)⁻¹ *
    ∑ σ : Signs n, ⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (S k)|

/-- Definitional expansion of `empiricalRademacherComplexity`. -/
lemma empiricalRademacherComplexity_def {ι α : Type*} (n : ℕ) (f : ι → α → ℝ) (S : Fin n → α) :
    empiricalRademacherComplexity n f S =
      (Fintype.card (Signs n) : ℝ)⁻¹ *
        ∑ σ : Signs n, ⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (S k)| := rfl

/-- One-sided empirical Rademacher complexity without absolute value inside the supremum. -/
@[expose] def empiricalRademacherComplexityWithoutAbs {ι α : Type*}
    (n : ℕ) (f : ι → α → ℝ) (S : Fin n → α) : ℝ :=
  (Fintype.card (Signs n) : ℝ)⁻¹ *
    ∑ σ : Signs n, ⨆ i, (n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (S k)

/-- Definitional expansion of `empiricalRademacherComplexityWithoutAbs`. -/
lemma empiricalRademacherComplexity_without_abs_def {ι α : Type*}
    (n : ℕ) (f : ι → α → ℝ) (S : Fin n → α) :
    empiricalRademacherComplexityWithoutAbs n f S =
      (Fintype.card (Signs n) : ℝ)⁻¹ *
        ∑ σ : Signs n, ⨆ i, (n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (S k) := rfl

/-- Expected (distribution-dependent) Rademacher complexity $\mathfrak{R}_n(f; \mu, X)$ over the
`n`-fold product measure $\mu^{\otimes n}$. -/
@[expose] def rademacherComplexity {ι α Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (f : ι → α → ℝ) (μ : Measure Ω) (X : Ω → α) : ℝ :=
  ∫ ω : Fin n → Ω, empiricalRademacherComplexity n f (X ∘ ω) ∂(Measure.pi fun _ : Fin n ↦ μ)

/-- Definitional expansion of `rademacherComplexity`. -/
lemma rademacherComplexity_def {ι α Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (f : ι → α → ℝ) (μ : Measure Ω) (X : Ω → α) :
    rademacherComplexity n f μ X =
      ∫ ω : Fin n → Ω, empiricalRademacherComplexity n f (X ∘ ω) ∂(Measure.pi fun _ : Fin n ↦ μ) :=
  rfl

/-- Uniform deviation (ULLN) functional $\mathrm{UD}_n(f; \mu, X; S)$. -/
@[expose] def uniformDeviation {ι α Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (f : ι → α → ℝ) (μ : Measure Ω) (X : Ω → α) (S : Fin n → α) : ℝ :=
  ⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, f i (S k) - ∫ ω', f i (X ω') ∂μ|

/-- Definitional expansion of `uniformDeviation`. -/
lemma uniformDeviation_def {ι α Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (f : ι → α → ℝ) (μ : Measure Ω) (X : Ω → α) (S : Fin n → α) :
    uniformDeviation n f μ X S =
      ⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, f i (S k) - ∫ ω', f i (X ω') ∂μ| := rfl

/-! ### 3. Basic Bounds and Comparison Lemmas -/

/-- Each Rademacher-weighted empirical average is bounded by `b` when `|f i (S k)| ≤ b`. -/
theorem abs_rademacher_avg_le {ι α : Type*} {n : ℕ} {f : ι → α → ℝ} {S : Fin n → α}
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ i k, |f i (S k)| ≤ b) (σ : Signs n) (i : ι) :
    |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (S k)| ≤ b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hb
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (S k)|
      = (n : ℝ)⁻¹ * |∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (S k)| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR.le)]
    _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, |((σ k : ℤ) : ℝ) * f i (S k)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hnR.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, b := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (inv_nonneg.mpr hnR.le)
          rw [abs_mul]
          rcases sign_val_eq_neg_one_or_one σ k with h | h <;> simp [h, hf i k]
    _ = b := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hnR.ne']

/-- Nonnegativity of `empiricalRademacherComplexity` when the family is bounded on `S`. -/
theorem empiricalRademacherComplexity_nonneg {ι α : Type*} {n : ℕ} {f : ι → α → ℝ}
    {S : Fin n → α} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ i k, |f i (S k)| ≤ b) :
    0 ≤ empiricalRademacherComplexity n f S := by
  rw [empiricalRademacherComplexity_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun σ _ ↦ ?_)
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact le_ciSup_of_le ⟨b, forall_mem_range.mpr fun i ↦ abs_rademacher_avg_le hb hf σ i⟩
      (Classical.arbitrary ι) (abs_nonneg _)

/-- Upper bound `empiricalRademacherComplexity n f S ≤ b` when `|f i (S k)| ≤ b`. -/
theorem empiricalRademacherComplexity_le_of_bdd {ι α : Type*} {n : ℕ} {f : ι → α → ℝ}
    {S : Fin n → α} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ i k, |f i (S k)| ≤ b) :
    empiricalRademacherComplexity n f S ≤ b := by
  rw [empiricalRademacherComplexity_def]
  have hsup : ∀ σ : Signs n,
      (⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (S k)|) ≤ b := fun σ ↦
    Real.iSup_le (fun i ↦ abs_rademacher_avg_le hb hf σ i) hb
  calc
    (Fintype.card (Signs n) : ℝ)⁻¹ *
        ∑ σ : Signs n, ⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (S k)|
      ≤ (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ _σ : Signs n, b :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hsup σ)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = b := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀]
          simp

/-- One-sided empirical Rademacher complexity is bounded above by absolute empirical Rademacher
complexity when the family is bounded on `S`. -/
theorem empiricalRademacherComplexity_without_abs_le {ι α : Type*} {n : ℕ}
    {f : ι → α → ℝ} {S : Fin n → α} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ i k, |f i (S k)| ≤ b) :
    empiricalRademacherComplexityWithoutAbs n f S ≤ empiricalRademacherComplexity n f S := by
  rw [empiricalRademacherComplexity_without_abs_def, empiricalRademacherComplexity_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine ciSup_mono ⟨b, forall_mem_range.mpr fun i ↦ abs_rademacher_avg_le hb hf σ i⟩ fun i ↦ ?_
  exact le_abs_self _

/-! ### 4. Bridges to `ProbabilityTheory` Empirical Process Carriers -/

/-- `empiricalRademacherComplexity n f S` agrees with
`ProbabilityTheory.absEmpiricalRademacherComplexity (Set.range f) S`. -/
theorem empiricalRademacherComplexity_eq_absEmpiricalRademacherComplexity
    {ι α : Type*} (n : ℕ) (f : ι → α → ℝ) (S : Fin n → α) :
    empiricalRademacherComplexity n f S =
      ProbabilityTheory.absEmpiricalRademacherComplexity (Set.range f) S := by
  let g : (Fin n → ℤˣ) → ℝ := fun ε ↦
    sSup ((fun h : α → ℝ ↦
      |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * h (S k)|) '' Set.range f)
  have h_eq : ∀ σ : Signs n,
      (⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (S k)|) =
        g (signsEquivUnits n σ) := fun σ ↦ by
    simp only [g, Fintype.card_fin, signsEquivUnits_apply_coe_real]
    rw [← Set.range_comp]
    rfl
  rw [empiricalRademacherComplexity_def, ProbabilityTheory.absEmpiricalRademacherComplexity_def]
  simp_rw [h_eq]
  let _ := Classical.decEq (Fin n)
  have hexp : (𝔼 σ : Signs n, g (signsEquivUnits n σ)) = 𝔼 ε : Fin n → ℤˣ, g ε :=
    Fintype.expect_equiv (signsEquivUnits n) (fun σ ↦ g (signsEquivUnits n σ)) g fun _ ↦ rfl
  rw [← hexp, Fintype.expect_eq_sum_div_card (f := fun σ : Signs n ↦ g (signsEquivUnits n σ)),
    div_eq_inv_mul (∑ σ : Signs n, g (signsEquivUnits n σ)) (Fintype.card (Signs n) : ℝ)]
  convert rfl

/-- `empiricalRademacherComplexityWithoutAbs n f S` agrees with
`ProbabilityTheory.empiricalRademacherComplexity (Set.range f) S`. -/
theorem empiricalRademacherComplexity_without_abs_eq
    {ι α : Type*} (n : ℕ) (f : ι → α → ℝ) (S : Fin n → α) :
    empiricalRademacherComplexityWithoutAbs n f S =
      ProbabilityTheory.empiricalRademacherComplexity (Set.range f) S := by
  let g : (Fin n → ℤˣ) → ℝ := fun ε ↦
    sSup ((fun h : α → ℝ ↦
      (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * h (S k)) '' Set.range f)
  have h_eq : ∀ σ : Signs n,
      (⨆ i, (n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (S k)) =
        g (signsEquivUnits n σ) := fun σ ↦ by
    simp only [g, Fintype.card_fin, signsEquivUnits_apply_coe_real]
    rw [← Set.range_comp]
    rfl
  rw [empiricalRademacherComplexity_without_abs_def,
    ProbabilityTheory.empiricalRademacherComplexity_def]
  simp_rw [h_eq]
  let _ := Classical.decEq (Fin n)
  have hexp : (𝔼 σ : Signs n, g (signsEquivUnits n σ)) = 𝔼 ε : Fin n → ℤˣ, g ε :=
    Fintype.expect_equiv (signsEquivUnits n) (fun σ ↦ g (signsEquivUnits n σ)) g fun _ ↦ rfl
  rw [← hexp, Fintype.expect_eq_sum_div_card (f := fun σ : Signs n ↦ g (signsEquivUnits n σ)),
    div_eq_inv_mul (∑ σ : Signs n, g (signsEquivUnits n σ)) (Fintype.card (Signs n) : ℝ)]
  convert rfl

/-- `rademacherComplexity n f μ X` agrees with
`ProbabilityTheory.absPopulationRademacherComplexity (Fin n) (μ.map X) (Set.range f)`. -/
theorem rademacherComplexity_eq_absPopulationRademacherComplexity
    {ι α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Countable ι]
    (n : ℕ) (f : ι → α → ℝ) (hf : ∀ i, Measurable (f i)) (X : Ω → α) (hX : Measurable X) :
    rademacherComplexity n f μ X =
      ProbabilityTheory.absPopulationRademacherComplexity (Fin n) (μ.map X) (Set.range f) := by
  rw [rademacherComplexity_def, ProbabilityTheory.absPopulationRademacherComplexity_def]
  have hmap : Measure.pi (fun _ : Fin n ↦ μ.map X) =
      (Measure.pi (fun _ : Fin n ↦ μ)).map (fun ω : Fin n → Ω ↦ X ∘ ω) :=
    (Measure.pi_map_pi fun _ : Fin n ↦ hX.aemeasurable).symm
  have hmeas_comp : Measurable (fun ω : Fin n → Ω ↦ X ∘ ω) :=
    measurable_pi_iff.mpr fun k ↦ hX.comp (measurable_pi_apply k)
  rw [hmap]
  symm
  refine (integral_map hmeas_comp.aemeasurable
    (ProbabilityTheory.measurable_absEmpiricalRademacherComplexity (countable_range f)
      (forall_mem_range.mpr hf)).aestronglyMeasurable).trans ?_
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact (empiricalRademacherComplexity_eq_absEmpiricalRademacherComplexity n f (X ∘ ω)).symm

/-- `uniformDeviation n f μ X S` agrees with
`ProbabilityTheory.empiricalSupDiscrepancy (μ.map X) (Set.range f) S`. -/
theorem uniformDeviation_eq_empiricalSupDiscrepancy
    {ι α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (f : ι → α → ℝ) (hf : ∀ i, Measurable (f i))
    (X : Ω → α) (hX : Measurable X) (S : Fin n → α) :
    uniformDeviation n f μ X S =
      ProbabilityTheory.empiricalSupDiscrepancy (μ.map X) (Set.range f) S := by
  rw [uniformDeviation_def, ProbabilityTheory.empiricalSupDiscrepancy_def, ← Set.range_comp]
  congr 1
  ext i
  simp only [Function.comp_apply, ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
  rw [integral_map hX.aemeasurable (hf i).aestronglyMeasurable]

end Papers.arxiv_2503_19605
