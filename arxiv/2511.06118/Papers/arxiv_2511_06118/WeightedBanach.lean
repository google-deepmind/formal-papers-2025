module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Reza Rastegar, "Growing Avoiders from the Right: An Operator-Theoretic Approach",
   arXiv:2511.06118, https://arxiv.org/abs/2511.06118v4. Original paper copyright (c) 2025 Reza
   Rastegar, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Analysis.SequenceSpace.WeightedC0

/-!
# Doubly Weighted `ℓ∞`, `c₀`, and `ℓ¹` Banach Spaces

Thin paper-facing specialization of `SequenceSpace.WeightedLp` and `SequenceSpace.WeightedC0`
(`PaperLib.Analysis.SequenceSpace.WeightedC0`) for the weighted Banach spaces `𝓑_{θ,κ}`
(`def:two-parameter`), `𝓑_{θ,κ}⁰` (`subsec:main`), and `ℓ¹(X, w)` (`\eqref{eq:dual-weighted-l1}`),
together with the canonical duality pairing and isometric equivalence
`WeightedL1 hw ≃ₗᵢ[ℂ] StrongDual ℂ (WeightedC0 hw)` (`\eqref{eq:dua-norm}`) from Sections 3 and
4.4 of `arXiv:2511.06118`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `main6_fixed_continuity_issue.tex`:
  - `def:two-parameter` (lines 536–544): `WeightedLInf`.
  - Section 4.4 `subsec:main` (lines 851–930): `WeightedC0`, `WeightedL1`, `pairing`,
    `toStrongDualEquiv`, `dirac`.
-/

@[expose] public section

namespace Papers.arxiv_2511_06118

open Filter Topology
open scoped ENNReal

section Spaces

/-- Reciprocal weight `x ↦ (w x)⁻¹` matching the multiplicative weight convention of
`SequenceSpace.WeightedLp` and `SequenceSpace.WeightedC0`. -/
noncomputable def invWeight {X : Type*} (w : X → ℝ) (x : X) : ℝ := (w x)⁻¹

/-- Pointwise evaluation of `invWeight w`. -/
@[simp] theorem invWeight_apply {X : Type*} (w : X → ℝ) (x : X) : invWeight w x = (w x)⁻¹ := rfl

/-- Definitional function equality for `invWeight w`. -/
theorem invWeight_def {X : Type*} (w : X → ℝ) : invWeight w = fun x ↦ (w x)⁻¹ := rfl

/-- Strict positivity of `invWeight w` for a strictly positive weight `w`. -/
theorem invWeight_pos {X : Type*} {w : X → ℝ} (hw : ∀ x, 0 < w x) (x : X) :
    0 < invWeight w x := inv_pos.mpr (hw x)

/-- Weighted `ℓ∞` Banach space over `X` with positive weight `w : X → ℝ` (`def:two-parameter`),
equipped with the norm `‖f‖ = ⨆ x, (w x)⁻¹ * ‖f x‖`. -/
abbrev WeightedLInf {X : Type*} {w : X → ℝ} (hw : ∀ x, 0 < w x) :=
  SequenceSpace.WeightedLp ∞ (invWeight w) (invWeight_pos hw) ℂ

/-- Decaying weighted `c₀` Banach space `𝓑_{θ,κ}⁰` over `X` (`subsec:main`), consisting of
functions `f : X → ℂ` with `(w x)⁻¹ * ‖f x‖ → 0` along `Filter.cofinite`. -/
abbrev WeightedC0 {X : Type*} {w : X → ℝ} (hw : ∀ x, 0 < w x) :=
  SequenceSpace.WeightedC0 (invWeight w) (invWeight_pos hw) ℂ

/-- Weighted `ℓ¹` Banach space `ℓ¹(X, w)` (`\eqref{eq:dual-weighted-l1}`), equipped with the
norm `‖μ‖ = ∑' x, w x * ‖μ x‖`. -/
abbrev WeightedL1 {X : Type*} {w : X → ℝ} (hw : ∀ x, 0 < w x) :=
  SequenceSpace.WeightedLp 1 (fun x ↦ (invWeight w x)⁻¹)
    (SequenceSpace.WeightedC0.invPos (invWeight_pos hw)) ℂ

/-- Pointwise weighted norm bound `(w x)⁻¹ * ‖f x‖ ≤ ‖f‖` for `f : WeightedLInf hw`. -/
theorem inv_weight_mul_norm_apply_le {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (f : WeightedLInf hw) (x : X) : (w x)⁻¹ * ‖f x‖ ≤ ‖f‖ :=
  SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f x

/-- Pointwise norm bound `‖f x‖ ≤ ‖f‖ * w x` for `f : WeightedLInf hw`. -/
theorem norm_apply_le_mul_weight {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (f : WeightedLInf hw) (x : X) : ‖f x‖ ≤ ‖f‖ * w x := by
  have h := SequenceSpace.WeightedLp.norm_apply_le_div ENNReal.top_ne_zero f x
  rwa [invWeight_apply, div_inv_eq_mul] at h

/-- Uniform norm upper bound `‖f‖ ≤ C` on `WeightedLInf hw` from pointwise weighted bounds. -/
theorem norm_weightedLInf_le {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (f : WeightedLInf hw) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, (w x)⁻¹ * ‖f x‖ ≤ C) : ‖f‖ ≤ C :=
  SequenceSpace.WeightedLp.norm_le_of_forall_mul_le f hC h

/-- Summability of `x ↦ ‖μ x‖ * w x` for `μ : WeightedL1 hw`. -/
theorem summable_norm_mul_weight {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (μ : WeightedL1 hw) : Summable (fun x ↦ ‖μ x‖ * w x) :=
  (SequenceSpace.WeightedLp.summable_mul_norm_one μ).congr fun x ↦ by
    rw [invWeight_apply, inv_inv, mul_comm]

/-- Series formula `‖μ‖ = ∑' x, ‖μ x‖ * w x` for `μ : WeightedL1 hw`. -/
theorem norm_weightedL1_eq_tsum {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (μ : WeightedL1 hw) : ‖μ‖ = ∑' x : X, ‖μ x‖ * w x := by
  rw [SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one μ]
  exact tsum_congr fun x ↦ by rw [invWeight_apply, inv_inv, mul_comm]

end Spaces

section DualityAndAtoms

/-- Canonical isometric identification `(𝓑_{θ,κ}⁰)* ≃ₗᵢ[ℂ] ℓ¹(X, w)`
(`\eqref{eq:dual-weighted-l1}`, `\eqref{eq:dua-norm}`). -/
noncomputable def toStrongDualEquiv {X : Type*} {w : X → ℝ} (hw : ∀ x, 0 < w x) :
    WeightedL1 hw ≃ₗᵢ[ℂ] StrongDual ℂ (WeightedC0 hw) :=
  SequenceSpace.WeightedC0.dualEquiv (𝕜 := ℂ) (invWeight_pos hw)

/-- Canonical duality pairing `⟨μ, f⟩ = ∑' x, μ x * f x` (`\eqref{eq:dua-norm}`). -/
noncomputable def pairing {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (μ : WeightedL1 hw) (f : WeightedLInf hw) : ℂ :=
  ∑' x : X, μ x * f x

/-- Definitional formula for the duality pairing `pairing μ f`. -/
theorem pairing_def {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (μ : WeightedL1 hw) (f : WeightedLInf hw) : pairing μ f = ∑' x : X, μ x * f x :=
  rfl

private lemma norm_pairing_term_le {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (μ : WeightedL1 hw) (f : WeightedLInf hw) (x : X) :
    ‖μ x * f x‖ ≤ ((invWeight w x)⁻¹ * ‖μ x‖) * ‖f‖ := by
  rw [norm_mul]
  calc
    ‖μ x‖ * ‖f x‖ = ((invWeight w x)⁻¹ * ‖μ x‖) * (invWeight w x * ‖f x‖) := by
          rw [mul_assoc, mul_left_comm ‖μ x‖ (invWeight w x) ‖f x‖, ← mul_assoc (invWeight w x)⁻¹,
            inv_mul_cancel₀ (invWeight_pos hw x).ne', one_mul]
    _ ≤ ((invWeight w x)⁻¹ * ‖μ x‖) * ‖f‖ :=
        mul_le_mul_of_nonneg_left
          (SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f x)
          (mul_nonneg (inv_nonneg.mpr (invWeight_pos hw x).le) (norm_nonneg _))

/-- Summability of `x ↦ μ x * f x` for `μ : WeightedL1 hw` and `f : WeightedLInf hw`. -/
theorem summable_pairing {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (μ : WeightedL1 hw) (f : WeightedLInf hw) : Summable (fun x : X ↦ μ x * f x) :=
  ((SequenceSpace.WeightedLp.summable_mul_norm_one μ).mul_right ‖f‖).of_norm_bounded
    (norm_pairing_term_le μ f)

/-- Hölder pairing bound `‖pairing μ f‖ ≤ ‖μ‖ * ‖f‖`. -/
theorem norm_pairing_le {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (μ : WeightedL1 hw) (f : WeightedLInf hw) : ‖pairing μ f‖ ≤ ‖μ‖ * ‖f‖ := by
  have hnorm : Summable (fun x : X ↦ ‖μ x * f x‖) := (summable_pairing μ f).norm
  calc
    ‖pairing μ f‖ ≤ ∑' x : X, ‖μ x * f x‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' x : X, ((invWeight w x)⁻¹ * ‖μ x‖) * ‖f‖ :=
        hnorm.tsum_le_tsum (norm_pairing_term_le μ f)
          ((SequenceSpace.WeightedLp.summable_mul_norm_one μ).mul_right ‖f‖)
    _ = (∑' x : X, (invWeight w x)⁻¹ * ‖μ x‖) * ‖f‖ := tsum_mul_right
    _ = ‖μ‖ * ‖f‖ := by rw [SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one μ]

/-- Evaluation of `toStrongDualEquiv hw μ` on `f : WeightedC0 hw` agrees with `pairing`. -/
@[simp] theorem toStrongDualEquiv_apply {X : Type*} {w : X → ℝ} (hw : ∀ x, 0 < w x)
    (μ : WeightedL1 hw) (f : WeightedC0 hw) :
    toStrongDualEquiv hw μ f = pairing μ f.toWeightedLp :=
  SequenceSpace.WeightedC0.dualEquiv_apply (𝕜 := ℂ) (invWeight_pos hw) μ f

/-- Left additivity of the duality pairing. -/
theorem pairing_add_left {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (μ ν : WeightedL1 hw) (f : WeightedLInf hw) :
    pairing (μ + ν) f = pairing μ f + pairing ν f := by
  simp only [pairing_def, SequenceSpace.WeightedLp.add_apply, add_mul]
  exact (summable_pairing μ f).tsum_add (summable_pairing ν f)

/-- Left `ℂ`-homogeneity of the duality pairing. -/
theorem pairing_smul_left {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (c : ℂ) (μ : WeightedL1 hw) (f : WeightedLInf hw) :
    pairing (c • μ) f = c * pairing μ f := by
  simp only [pairing_def, SequenceSpace.WeightedLp.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

/-- Right additivity of the duality pairing. -/
theorem pairing_add_right {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (μ : WeightedL1 hw) (f g : WeightedLInf hw) :
    pairing μ (f + g) = pairing μ f + pairing μ g := by
  simp only [pairing_def, SequenceSpace.WeightedLp.add_apply, mul_add]
  exact (summable_pairing μ f).tsum_add (summable_pairing μ g)

/-- Right `ℂ`-homogeneity of the duality pairing. -/
theorem pairing_smul_right {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (μ : WeightedL1 hw) (c : ℂ) (f : WeightedLInf hw) :
    pairing μ (c • f) = c * pairing μ f := by
  simp only [pairing_def, SequenceSpace.WeightedLp.smul_apply, smul_eq_mul, mul_left_comm]
  exact tsum_mul_left

/-- Left negation of the duality pairing. -/
theorem pairing_neg_left {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (μ : WeightedL1 hw) (f : WeightedLInf hw) :
    pairing (-μ) f = -pairing μ f := by
  rw [← neg_one_smul ℂ μ, pairing_smul_left, neg_one_mul]

/-- Left subtraction of the duality pairing. -/
theorem pairing_sub_left {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (μ ν : WeightedL1 hw) (f : WeightedLInf hw) :
    pairing (μ - ν) f = pairing μ f - pairing ν f := by
  rw [sub_eq_add_neg, pairing_add_left, pairing_neg_left, ← sub_eq_add_neg]

/-- Right negation of the duality pairing. -/
theorem pairing_neg_right {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (μ : WeightedL1 hw) (f : WeightedLInf hw) :
    pairing μ (-f) = -pairing μ f := by
  rw [← neg_one_smul ℂ f, pairing_smul_right, neg_one_mul]

/-- Right subtraction of the duality pairing. -/
theorem pairing_sub_right {X : Type*} {w : X → ℝ} {hw : ∀ x, 0 < w x}
    (μ : WeightedL1 hw) (f g : WeightedLInf hw) :
    pairing μ (f - g) = pairing μ f - pairing μ g := by
  rw [sub_eq_add_neg, pairing_add_right, pairing_neg_right, ← sub_eq_add_neg]

/-- Cofinite weighted decay from decay along finite-sublevel length exhaustions `s : X → ℕ`. -/
theorem tendsto_cofinite_of_forall_length_le {X : Type*} {w : X → ℝ} (hw : ∀ x, 0 < w x)
    {s : X → ℕ} (hs : ∀ C : ℕ, {x : X | s x ≤ C}.Finite) (g : X → ℂ)
    (hg : ∀ ε > 0, ∃ S : ℕ, ∀ x : X, S ≤ s x → (w x)⁻¹ * ‖g x‖ ≤ ε) :
    Filter.Tendsto (fun x ↦ invWeight w x * ‖g x‖) Filter.cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S, hS⟩ := hg (ε / 2) (half_pos hε)
  refine Filter.mem_of_superset (hs S).compl_mem_cofinite fun x hx ↦ ?_
  change dist (invWeight w x * ‖g x‖) 0 < ε
  have hle : S ≤ s x := Nat.le_of_not_ge hx
  have hnonneg : 0 ≤ invWeight w x * ‖g x‖ :=
    mul_nonneg (invWeight_pos hw x).le (norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact (hS x hle).trans_lt (half_lt_self hε)

/-- Decay along any length function `s : X → ℕ` from cofinite weighted decay. -/
theorem forall_length_le_of_tendsto_cofinite {X : Type*} {w : X → ℝ} (hw : ∀ x, 0 < w x)
    (s : X → ℕ) (g : X → ℂ)
    (hg : Filter.Tendsto (fun x ↦ invWeight w x * ‖g x‖) Filter.cofinite (𝓝 0)) :
    ∀ ε > 0, ∃ S : ℕ, ∀ x : X, S ≤ s x → (w x)⁻¹ * ‖g x‖ ≤ ε := by
  intro ε hε
  have hfin : {x : X | ¬ dist (invWeight w x * ‖g x‖) 0 < ε}.Finite :=
    Filter.mem_cofinite.mp (hg.eventually (Metric.ball_mem_nhds 0 hε))
  refine ⟨hfin.toFinset.sup s + 1, fun x hx ↦ ?_⟩
  have hnotmem : x ∉ hfin.toFinset := by
    intro hmem
    have hle : s x ≤ hfin.toFinset.sup s := Finset.le_sup hmem
    omega
  have hdist : dist (invWeight w x * ‖g x‖) 0 < ε := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hnotmem
    exact hnotmem
  have hnonneg : 0 ≤ invWeight w x * ‖g x‖ :=
    mul_nonneg (invWeight_pos hw x).le (norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, invWeight_apply] at hdist
  exact hdist.le

/-- Equivalence between cofinite weighted decay and decay along a finite-sublevel length
exhaustion `s : X → ℕ`. -/
theorem tendsto_cofinite_iff_forall_length_le {X : Type*} {w : X → ℝ} (hw : ∀ x, 0 < w x)
    {s : X → ℕ} (hs : ∀ C : ℕ, {x : X | s x ≤ C}.Finite) (g : X → ℂ) :
    Filter.Tendsto (fun x ↦ invWeight w x * ‖g x‖) Filter.cofinite (𝓝 0) ↔
      ∀ ε > 0, ∃ S : ℕ, ∀ x : X, S ≤ s x → (w x)⁻¹ * ‖g x‖ ≤ ε :=
  ⟨forall_length_le_of_tendsto_cofinite hw s g, tendsto_cofinite_of_forall_length_le hw hs g⟩

/-- Dirac point mass `δ_{x₀}` at `x₀ : X` in `WeightedL1 hw` (`subsec:main`, line 927). -/
noncomputable def dirac {X : Type*} [DecidableEq X] {w : X → ℝ} (hw : ∀ x, 0 < w x) (x₀ : X) :
    WeightedL1 hw :=
  SequenceSpace.WeightedLp.single 1 x₀ (1 : ℂ)

/-- Coordinate evaluation of the Dirac mass `dirac hw x₀`. -/
@[simp] theorem dirac_apply {X : Type*} [DecidableEq X] {w : X → ℝ} (hw : ∀ x, 0 < w x)
    (x₀ x : X) : dirac hw x₀ x = if x = x₀ then 1 else 0 := by
  rw [dirac, SequenceSpace.WeightedLp.single_apply, Pi.single_apply]

/-- Norm of the Dirac mass: `‖dirac hw x₀‖ = w x₀`. -/
theorem norm_dirac {X : Type*} [DecidableEq X] {w : X → ℝ} (hw : ∀ x, 0 < w x) (x₀ : X) :
    ‖dirac hw x₀‖ = w x₀ := by
  rw [dirac, SequenceSpace.WeightedLp.norm_single zero_lt_one, norm_one, mul_one]
  exact inv_inv (w x₀)

/-- Coordinate indicator `c · 1_{x₀}` in `WeightedC0 hw`. -/
noncomputable def c0Single {X : Type*} [DecidableEq X] {w : X → ℝ} (hw : ∀ x, 0 < w x)
    (x₀ : X) (c : ℂ) : WeightedC0 hw :=
  SequenceSpace.WeightedC0.single x₀ c

/-- Coordinate evaluation of `c0Single hw x₀ c`. -/
@[simp] theorem c0Single_apply {X : Type*} [DecidableEq X] {w : X → ℝ} (hw : ∀ x, 0 < w x)
    (x₀ : X) (c : ℂ) (x : X) : c0Single hw x₀ c x = if x = x₀ then c else 0 := by
  rw [c0Single, SequenceSpace.WeightedC0.single_apply, Pi.single_apply]

/-- Pairing of a Dirac mass `dirac hw x₀` with `f : WeightedLInf hw` evaluates `f x₀`. -/
@[simp] theorem pairing_dirac {X : Type*} [DecidableEq X] {w : X → ℝ} (hw : ∀ x, 0 < w x)
    (x₀ : X) (f : WeightedLInf hw) : pairing (dirac hw x₀) f = f x₀ := by
  rw [pairing_def]
  have hsingle : (fun x : X ↦ dirac hw x₀ x * f x) = fun x : X ↦ if x = x₀ then f x₀ else 0 := by
    ext x
    by_cases hx : x = x₀
    · subst hx; simp
    · simp [hx]
  rw [hsingle, tsum_ite_eq]

/-- Pairing `μ : WeightedL1 hw` with `c0Single hw y c` evaluates `μ y * c`. -/
@[simp] theorem pairing_c0Single {X : Type*} [DecidableEq X] {w : X → ℝ} (hw : ∀ x, 0 < w x)
    (μ : WeightedL1 hw) (y : X) (c : ℂ) :
    pairing μ (c0Single hw y c).toWeightedLp = μ y * c := by
  rw [pairing_def]
  have hsingle : (fun x : X ↦ μ x * (c0Single hw y c).toWeightedLp x) =
      fun x : X ↦ if x = y then μ y * c else 0 := by
    ext x
    by_cases hx : x = y
    · subst hx; simp
    · simp [hx]
  rw [hsingle, tsum_ite_eq]

/-- Concrete non-degenerate duality and Dirac witness on `ℕ` with weight `n ↦ (1 / 2) ^ n`. -/
theorem weightedL1_dirac_witness :
    let w : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
    have hw : ∀ n : ℕ, 0 < w n := fun n ↦ by positivity
    let μ : WeightedL1 hw := dirac hw 1
    let f : WeightedC0 hw := c0Single hw 1 (2 : ℂ)
    μ ≠ 0 ∧ ‖μ‖ = 1 / 2 ∧ pairing μ f.toWeightedLp = 2 ∧ toStrongDualEquiv hw μ f = 2 := by
  intro w hw μ f
  have hne : μ ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 1
    simp [μ] at h1
  have hnorm : ‖μ‖ = 1 / 2 := by
    rw [norm_dirac]
    norm_num [w]
  have hpair : pairing μ f.toWeightedLp = 2 := by
    simp [μ, f]
  refine ⟨hne, hnorm, hpair, ?_⟩
  simpa [toStrongDualEquiv_apply] using hpair

end DualityAndAtoms

end Papers.arxiv_2511_06118
