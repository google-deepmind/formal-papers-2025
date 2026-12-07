module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement

/-!
# Harmonic replacement, energy identity, and maximum principle

This file formalizes Section 2.3 ("Useful estimates") of `arXiv:2508.14736v1`
(`ASTU4-FINAL.tex`, lines 269–287) covering harmonic replacement
(`H¹` boundary problem and classical harmonic representative), the weak and pointwise maximum
principles (`\eqref{harmonic}`), and Lemma 2.2 (`\label{ineq for harmonic replac}`). All
declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2508.14736».IsHarmonicReplacement`,
  `Papers.«arxiv-2508.14736».isHarmonicReplacement_def`,
  `Papers.«arxiv-2508.14736».isHarmonicReplacement_iff`: harmonic replacement of a `W^{1,2}(Ω)`
  function on an open set `Ω ⊆ ℝ^{n+1}`.
* `Papers.«arxiv-2508.14736».IsHarmonicReplacement.sub_mem_w1p0Submodule`,
  `Papers.«arxiv-2508.14736».IsHarmonicReplacement.energyFormH1_eq_zero`,
  `Papers.«arxiv-2508.14736».IsHarmonicReplacement.neg`,
  `Papers.«arxiv-2508.14736».IsHarmonicReplacement.smul`,
  `Papers.«arxiv-2508.14736».IsHarmonicReplacement.add`,
  `Papers.«arxiv-2508.14736».IsHarmonicReplacement.sub`: linearity and structural properties of
  harmonic replacements.
* `Papers.«arxiv-2508.14736».exists_isHarmonicReplacement_of_subset_ball`,
  `Papers.«arxiv-2508.14736».IsHarmonicReplacement.eq_of_subset_ball`,
  `Papers.«arxiv-2508.14736».existsUnique_isHarmonicReplacement_of_subset_ball`,
  `Papers.«arxiv-2508.14736».IsHarmonicReplacement.exists_harmonicOnNhd_ae_eq`: existence,
  uniqueness, and classical harmonic representative of harmonic replacements on bounded open sets.
* `Papers.«arxiv-2508.14736».IsHarmonicReplacement.setIntegral_norm_gradient_sub_sq_eq`,
  `Papers.«arxiv-2508.14736».harmonicReplacement_energy_le`: Pythagorean energy identity and
  Dirichlet energy comparison (Lemma 2.2).
* `Papers.«arxiv-2508.14736».IsHarmonicReplacement.ae_value_le_const_of_subset_ball`,
  `Papers.«arxiv-2508.14736».IsHarmonicReplacement.ae_abs_value_le_const_of_subset_ball`,
  `Papers.«arxiv-2508.14736».IsHarmonicReplacement.ae_nonneg_of_subset_ball`,
  `Papers.«arxiv-2508.14736».IsHarmonicReplacement.abs_le_const_of_harmonicOnNhd`: weak and
  pointwise maximum principles for harmonic replacements.
* `Papers.«arxiv-2508.14736».isHarmonicReplacement_zero_zero`,
  `Papers.«arxiv-2508.14736».isHarmonicReplacement_const_self`,
  `Papers.«arxiv-2508.14736».exists_testFunction_not_isHarmonicReplacement_zero`: non-vacuity
  witnesses.

## Source correspondence

Coverage of `arXiv:2508.14736v1` (`ASTU4-FINAL.tex`), Section 2.3
(`lines 269–287`):
* Definition of harmonic replacement (`lines 273–276`):
  `Papers.«arxiv-2508.14736».IsHarmonicReplacement`,
  `Papers.«arxiv-2508.14736».existsUnique_isHarmonicReplacement_of_subset_ball`,
  `Papers.«arxiv-2508.14736».IsHarmonicReplacement.exists_harmonicOnNhd_ae_eq`.
* Maximum principle (`\eqref{harmonic}`, `lines 277–280`):
  `Papers.«arxiv-2508.14736».IsHarmonicReplacement.ae_abs_value_le_const_of_subset_ball`,
  `Papers.«arxiv-2508.14736».IsHarmonicReplacement.abs_le_const_of_harmonicOnNhd`.
* Lemma 2.2 (`\label{ineq for harmonic replac}`, `lines 282–287`):
  `Papers.«arxiv-2508.14736».harmonicReplacement_energy_le`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

/-! ### Harmonic replacement predicate and well-posedness -/

section HarmonicReplacement

/-- `h ∈ W^{1,2}(Ω)` is a **harmonic replacement** of `ψ ∈ W^{1,2}(Ω)` on `Ω` if
`ψ - h ∈ W^{1,2}_0(Ω)` and `∫_Ω ⟨∇h, ∇v⟩ = 0` for every `v ∈ W^{1,2}_0(Ω)`. -/
def IsHarmonicReplacement {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (ψ h : W1p volume Omega 2) : Prop :=
  ψ - h ∈ w1p0Submodule volume Omega 2 ∧
    ∀ v : W1p0 volume Omega 2, energyFormH1 (fun _ ↦ 1) 0 0 h (v : W1p volume Omega 2) = 0

/-- Definitional unfolding of `IsHarmonicReplacement`. -/
theorem isHarmonicReplacement_def {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (ψ h : W1p volume Omega 2) :
    IsHarmonicReplacement ψ h ↔
      ψ - h ∈ w1p0Submodule volume Omega 2 ∧
        ∀ v : W1p0 volume Omega 2, energyFormH1 (fun _ ↦ 1) 0 0 h (v : W1p volume Omega 2) = 0 :=
  Iff.rfl

/-- Characterization of `IsHarmonicReplacement` using the `L²` inner product of weak
gradients. -/
@[simp, grind =]
theorem isHarmonicReplacement_iff {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (ψ h : W1p volume Omega 2) :
    IsHarmonicReplacement ψ h ↔
      ψ - h ∈ w1p0Submodule volume Omega 2 ∧
        ∀ v : W1p0 volume Omega 2,
          ⟪W1p.gradient h, W1p.gradient (v : W1p volume Omega 2)⟫_ℝ = 0 := by
  simp only [isHarmonicReplacement_def, energyFormH1_one_zero_zero_eq_inner]

/-- A harmonic replacement agrees with the boundary datum modulo `W^{1,2}_0(Ω)`. -/
theorem IsHarmonicReplacement.sub_mem_w1p0Submodule {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {ψ h : W1p volume Omega 2}
    (hh : IsHarmonicReplacement ψ h) :
    ψ - h ∈ w1p0Submodule volume Omega 2 :=
  hh.1

/-- The weak Laplacian of a harmonic replacement vanishes against every
`v ∈ W^{1,2}_0(Ω)`. -/
theorem IsHarmonicReplacement.energyFormH1_eq_zero {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {ψ h : W1p volume Omega 2}
    (hh : IsHarmonicReplacement ψ h) (v : W1p0 volume Omega 2) :
    energyFormH1 (fun _ ↦ 1) 0 0 h (v : W1p volume Omega 2) = 0 :=
  hh.2 v

/-- Negation preserves harmonic replacements. -/
theorem IsHarmonicReplacement.neg {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {ψ h : W1p volume Omega 2}
    (hh : IsHarmonicReplacement ψ h) :
    IsHarmonicReplacement (-ψ) (-h) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · have hmem := (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume Omega 2).neg_mem
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hh.1))
    have hdiff : -(ψ - h) = -ψ - -h := by abel
    rwa [hdiff] at hmem
  · rw [energyFormH1_neg_left, hh.2 v, neg_zero]

/-- Scalar multiplication preserves harmonic replacements. -/
theorem IsHarmonicReplacement.smul {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {ψ h : W1p volume Omega 2}
    (hh : IsHarmonicReplacement ψ h) (c : ℝ) :
    IsHarmonicReplacement (c • ψ) (c • h) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · have hsmul : c • ψ - c • h = c • (ψ - h) := (smul_sub c ψ h).symm
    rw [hsmul]
    exact (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume Omega 2).smul_mem c
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hh.1))
  · rw [energyFormH1_smul_left, hh.2 v, mul_zero]

/-- Addition preserves harmonic replacements. -/
theorem IsHarmonicReplacement.add {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {ψ₁ ψ₂ h₁ h₂ : W1p volume Omega 2}
    (hh₁ : IsHarmonicReplacement ψ₁ h₁) (hh₂ : IsHarmonicReplacement ψ₂ h₂) :
    IsHarmonicReplacement (ψ₁ + ψ₂) (h₁ + h₂) := by
  rw [isHarmonicReplacement_iff] at hh₁ hh₂ ⊢
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [add_sub_add_comm]
    exact (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume Omega 2).add_mem
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hh₁.1)
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hh₂.1))
  · rw [W1p.gradient_add, inner_add_left, hh₁.2 v, hh₂.2 v, add_zero]

/-- Subtraction preserves harmonic replacements. -/
theorem IsHarmonicReplacement.sub {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {ψ₁ ψ₂ h₁ h₂ : W1p volume Omega 2}
    (hh₁ : IsHarmonicReplacement ψ₁ h₁) (hh₂ : IsHarmonicReplacement ψ₂ h₂) :
    IsHarmonicReplacement (ψ₁ - ψ₂) (h₁ - h₂) := by
  simpa only [sub_eq_add_neg] using hh₁.add hh₂.neg

/-- Existence of a harmonic replacement on any open set contained in a ball. -/
theorem exists_isHarmonicReplacement_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (ψ : W1p volume Omega 2) :
    ∃ h : W1p volume Omega 2, IsHarmonicReplacement ψ h := by
  obtain ⟨h, hsub, hh, -, -⟩ :=
    exists_sub_mem_w1p0Submodule_harmonicOnNhd_ae_eq_of_subset_ball hball ψ
  exact ⟨h, hsub, hh⟩

/-- Uniqueness of harmonic replacement on any open set contained in a ball. -/
theorem IsHarmonicReplacement.eq_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {ψ h₁ h₂ : W1p volume Omega 2}
    (hh₁ : IsHarmonicReplacement ψ h₁)
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hh₂ : IsHarmonicReplacement ψ h₂) :
    h₁ = h₂ := by
  have hmem : h₁ - h₂ ∈ w1p0Submodule volume Omega 2 := by
    have hdiff : h₁ - h₂ = (ψ - h₂) - (ψ - h₁) := by abel
    rw [hdiff]
    exact (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume Omega 2).sub_mem
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hh₂.1)
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hh₁.1))
  let v : W1p0 volume Omega 2 := ⟨h₁ - h₂, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hmem⟩
  have hv1 := ((isHarmonicReplacement_iff ψ h₁).mp hh₁).2 v
  have hv2 := ((isHarmonicReplacement_iff ψ h₂).mp hh₂).2 v
  have hinner : ‖W1p.gradient (h₁ - h₂)‖ ^ 2 = 0 := by
    calc ‖W1p.gradient (h₁ - h₂)‖ ^ 2
        = ⟪W1p.gradient (h₁ - h₂), W1p.gradient (v : W1p volume Omega 2)⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
      _ = ⟪W1p.gradient h₁ - W1p.gradient h₂, W1p.gradient (v : W1p volume Omega 2)⟫_ℝ := by
          rw [W1p.gradient_sub]
      _ = ⟪W1p.gradient h₁, W1p.gradient (v : W1p volume Omega 2)⟫_ℝ -
            ⟪W1p.gradient h₂, W1p.gradient (v : W1p volume Omega 2)⟫_ℝ :=
          inner_sub_left _ _ _
      _ = 0 := by rw [hv1, hv2, sub_zero]
  have hgrad0 : W1p.gradient (h₁ - h₂) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hinner)
  have hval0 : W1p.value (h₁ - h₂) = 0 := by
    have hle := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball hmem
    rw [hgrad0, norm_zero, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hsub0 : h₁ - h₂ = 0 := by
    apply W1p.ext
    · rw [hval0, ← W1p.valueL_apply, map_zero]
    · rw [hgrad0, ← W1p.gradientL_apply, map_zero]
  exact sub_eq_zero.mp hsub0

/-- Existence and uniqueness of a harmonic replacement on any open set contained in a ball. -/
theorem existsUnique_isHarmonicReplacement_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (ψ : W1p volume Omega 2) :
    ∃! h : W1p volume Omega 2, IsHarmonicReplacement ψ h := by
  obtain ⟨h, hh⟩ := exists_isHarmonicReplacement_of_subset_ball hball ψ
  exact ⟨h, hh, fun h' hh' ↦ hh'.eq_of_subset_ball hball hh⟩

/-- Every harmonic replacement agrees almost everywhere on `Ω` with a classical harmonic
function on `Ω`. -/
theorem IsHarmonicReplacement.exists_harmonicOnNhd_ae_eq {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {ψ h : W1p volume Omega 2}
    (hh : IsHarmonicReplacement ψ h) :
    ∃ hRep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      HarmonicOnNhd hRep Omega ∧
        (W1p.value h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict Omega] hRep :=
  exists_harmonicOnNhd_ae_eq_of_forall_energyFormH1_eq_zero fun φ ↦
    hh.2 ⟨_, (ClosedSubmodule.mem_toSubmodule_iff _ _).2
      (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)⟩

end HarmonicReplacement

/-! ### Pythagorean energy identity and Lemma 2.2 -/

section Energy

/-- **Pythagorean energy identity** for a harmonic replacement:
`∫_Ω ‖∇ψ - ∇h‖² = ∫_Ω ‖∇ψ‖² - ∫_Ω ‖∇h‖²`. -/
theorem IsHarmonicReplacement.setIntegral_norm_gradient_sub_sq_eq {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {ψ h : W1p volume Omega 2}
    (hh : IsHarmonicReplacement ψ h) :
    ∫ x in Omega, ‖W1p.gradient ψ x - W1p.gradient h x‖ ^ 2 =
      (∫ x in Omega, ‖W1p.gradient ψ x‖ ^ 2) - ∫ x in Omega, ‖W1p.gradient h x‖ ^ 2 := by
  have hcross : ∫ x in Omega, ⟪W1p.gradient h x, W1p.gradient (ψ - h) x⟫_ℝ = 0 := by
    have h0 := ((isHarmonicReplacement_iff ψ h).mp hh).2
      ⟨ψ - h, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hh.1⟩
    rwa [L2.inner_def] at h0
  have hint1 : Integrable (fun x ↦ ‖W1p.gradient h x‖ ^ 2) (volume.restrict Omega) :=
    (Lp.memLp (W1p.gradient h)).norm.integrable_sq
  have hint2 : Integrable (fun x ↦ 2 * ⟪W1p.gradient h x, W1p.gradient (ψ - h) x⟫_ℝ)
      (volume.restrict Omega) :=
    (L2.integrable_inner (W1p.gradient h) (W1p.gradient (ψ - h))).const_mul 2
  have hint3 : Integrable (fun x ↦ ‖W1p.gradient (ψ - h) x‖ ^ 2) (volume.restrict Omega) :=
    (Lp.memLp (W1p.gradient (ψ - h))).norm.integrable_sq
  have hsub_ae : ∫ x in Omega, ‖W1p.gradient ψ x - W1p.gradient h x‖ ^ 2 =
      ∫ x in Omega, ‖W1p.gradient (ψ - h) x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (W1p.gradient ψ) (W1p.gradient h)] with x hx
    rw [W1p.gradient_sub, hx, Pi.sub_apply]
  have hsplit_int : ∫ x in Omega, ‖W1p.gradient ψ x‖ ^ 2 =
      (∫ x in Omega, ‖W1p.gradient h x‖ ^ 2) +
        ∫ x in Omega, ‖W1p.gradient (ψ - h) x‖ ^ 2 := by
    have hpt : (fun x ↦ ‖W1p.gradient ψ x‖ ^ 2) =ᵐ[volume.restrict Omega]
        fun x ↦ (‖W1p.gradient h x‖ ^ 2 +
            2 * ⟪W1p.gradient h x, W1p.gradient (ψ - h) x⟫_ℝ) +
          ‖W1p.gradient (ψ - h) x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (W1p.gradient ψ) (W1p.gradient h)] with x hx
      have hdiff : W1p.gradient (ψ - h) x = W1p.gradient ψ x - W1p.gradient h x := by
        rw [W1p.gradient_sub, hx, Pi.sub_apply]
      rw [hdiff]
      have hsq := norm_add_sq_real (W1p.gradient h x) (W1p.gradient ψ x - W1p.gradient h x)
      rwa [add_sub_cancel] at hsq
    have hint12 : Integrable (fun x ↦ ‖W1p.gradient h x‖ ^ 2 +
        2 * ⟪W1p.gradient h x, W1p.gradient (ψ - h) x⟫_ℝ) (volume.restrict Omega) :=
      hint1.add hint2
    have hadd12 : ∫ x in Omega, ‖W1p.gradient h x‖ ^ 2 +
        2 * ⟪W1p.gradient h x, W1p.gradient (ψ - h) x⟫_ℝ =
        ∫ x in Omega, ‖W1p.gradient h x‖ ^ 2 := by
      rw [integral_add hint1 hint2, integral_const_mul, hcross, mul_zero, add_zero]
    calc ∫ x in Omega, ‖W1p.gradient ψ x‖ ^ 2
        = ∫ x in Omega, (‖W1p.gradient h x‖ ^ 2 +
            2 * ⟪W1p.gradient h x, W1p.gradient (ψ - h) x⟫_ℝ) +
            ‖W1p.gradient (ψ - h) x‖ ^ 2 := integral_congr_ae hpt
      _ = (∫ x in Omega, ‖W1p.gradient h x‖ ^ 2 +
            2 * ⟪W1p.gradient h x, W1p.gradient (ψ - h) x⟫_ℝ) +
            ∫ x in Omega, ‖W1p.gradient (ψ - h) x‖ ^ 2 := integral_add hint12 hint3
      _ = (∫ x in Omega, ‖W1p.gradient h x‖ ^ 2) +
            ∫ x in Omega, ‖W1p.gradient (ψ - h) x‖ ^ 2 := by rw [hadd12]
  rw [hsub_ae]
  linarith

/-- Energy comparison for harmonic replacements on balls (with sharp constant `c = 1`). -/
theorem harmonicReplacement_energy_le {n : ℕ} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
        {ψ h : W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2},
        IsHarmonicReplacement ψ h →
        c * ∫ x in Metric.ball x₀ R, ‖W1p.gradient ψ x - W1p.gradient h x‖ ^ 2 ≤
          ∫ x in Metric.ball x₀ R, (‖W1p.gradient ψ x‖ ^ 2 - ‖W1p.gradient h x‖ ^ 2) := by
  refine ⟨1, one_pos, fun {x₀ R ψ h} hh ↦ ?_⟩
  rw [one_mul]
  have heq := hh.setIntegral_norm_gradient_sub_sq_eq
  rw [← integral_sub (Lp.memLp (W1p.gradient ψ)).norm.integrable_sq
    (Lp.memLp (W1p.gradient h)).norm.integrable_sq] at heq
  exact heq.le

end Energy

/-! ### Maximum principle for harmonic replacement -/

section MaximumPrinciple

private lemma posPartAbove_mem_w1p0Submodule_of_sub_mem {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {M : ℝ} (hM : 0 ≤ M)
    {ψ h : W1p volume Omega 2} (hsub : h - ψ ∈ w1p0Submodule volume Omega 2)
    (hψ : ∀ᵐ x ∂volume.restrict Omega, W1p.value ψ x ≤ M) :
    W1p.posPartAbove (ENNReal.ofNat_ne_top (n := 2)) hM h ∈ w1p0Submodule volume Omega 2 := by
  have hp : (2 : ENNReal) ≠ ∞ := ENNReal.ofNat_ne_top
  have hcl : h - ψ ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Omega 2)) := by
    rwa [← coe_w1p0Submodule]
  obtain ⟨a, ha_mem, ha_lim⟩ := mem_closure_iff_seq_limit.mp hcl
  have ha_plus : Filter.Tendsto (fun k ↦ a k + ψ) Filter.atTop (nhds h) := by
    simpa only [sub_add_cancel] using ha_lim.add_const ψ
  have ha_trunc : Filter.Tendsto (fun k ↦ W1p.posPartAbove hp hM (a k + ψ)) Filter.atTop
      (nhds (W1p.posPartAbove hp hM h)) :=
    ((W1p.continuous_posPartAbove (mu := volume) (Omega := Omega) hp hM).tendsto h).comp ha_plus
  have ha_w1p0 : ∀ k, W1p.posPartAbove hp hM (a k + ψ) ∈ w1p0Submodule volume Omega 2 := by
    intro k
    obtain ⟨φ, hφ⟩ := ha_mem k
    rw [← hφ]
    apply W1p.mem_w1p0Submodule_of_isCompact hp φ.hasCompactSupport φ.tsupport_subset
    filter_upwards [W1p.value_posPartAbove_ae hp hM (W1p.ofTestFunctionₗ volume Omega 2 φ + ψ),
      W1p.value_add_ae (W1p.ofTestFunctionₗ volume Omega 2 φ) ψ,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ, hψ] with x hx1 hx2 hx3 hx4 hxK
    rw [hx1, hx2, Pi.add_apply, hx3, image_eq_zero_of_notMem_tsupport hxK, zero_add]
    exact max_eq_right (sub_nonpos.mpr hx4)
  exact (w1p0Submodule volume Omega 2).isClosed.mem_of_tendsto ha_trunc
    (Filter.Eventually.of_forall ha_w1p0)

/-- **Upper maximum principle for harmonic replacement.** If `Ω ⊆ B(z, R)` and `ψ ≤ M` a.e. on
`Ω` with `0 ≤ M`, then its harmonic replacement `h` satisfies `h ≤ M` a.e. on `Ω`. -/
theorem IsHarmonicReplacement.ae_value_le_const_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {z : EuclideanSpace ℝ (Fin (n + 1))}
    {R M : ℝ} {ψ h : W1p volume Omega 2}
    (hh : IsHarmonicReplacement ψ h)
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hM : 0 ≤ M) (hψ : ∀ᵐ x ∂volume.restrict Omega, W1p.value ψ x ≤ M) :
    ∀ᵐ x ∂volume.restrict Omega, W1p.value h x ≤ M := by
  have hsub : h - ψ ∈ w1p0Submodule volume Omega 2 := by
    have hneg := (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume Omega 2).neg_mem
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hh.1))
    rwa [neg_sub] at hneg
  have hboundary : W1p.posPartAbove (ENNReal.ofNat_ne_top (n := 2)) hM h ∈
      w1p0Submodule volume Omega 2 :=
    posPartAbove_mem_w1p0Submodule_of_sub_mem hM hsub hψ
  have hellip := uniformlyEllipticOn_const_one_one (n := Fin (n + 1))
    (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  exact hellip.value_le_const_of_small_drift_of_subset_ball
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    hball (by simp) hM hboundary fun v _ ↦ (hh.2 v).le

/-- **`L^∞` maximum principle for harmonic replacement.** If `Ω ⊆ B(z, R)` and `|ψ| ≤ M` a.e. on
`Ω` with `0 ≤ M`, then its harmonic replacement `h` satisfies `|h| ≤ M` a.e. on `Ω`. -/
theorem IsHarmonicReplacement.ae_abs_value_le_const_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {z : EuclideanSpace ℝ (Fin (n + 1))}
    {R M : ℝ} {ψ h : W1p volume Omega 2}
    (hh : IsHarmonicReplacement ψ h)
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hM : 0 ≤ M) (hψ : ∀ᵐ x ∂volume.restrict Omega, |W1p.value ψ x| ≤ M) :
    ∀ᵐ x ∂volume.restrict Omega, |W1p.value h x| ≤ M := by
  have hupper : ∀ᵐ x ∂volume.restrict Omega, W1p.value h x ≤ M :=
    hh.ae_value_le_const_of_subset_ball hball hM (hψ.mono fun _ hx ↦ (abs_le.mp hx).2)
  have hnegψ : ∀ᵐ x ∂volume.restrict Omega, W1p.value (-ψ) x ≤ M := by
    filter_upwards [W1p.value_neg_ae ψ, hψ] with x hx1 hx2
    rw [hx1, Pi.neg_apply]
    linarith [(abs_le.mp hx2).1]
  have hlower : ∀ᵐ x ∂volume.restrict Omega, -M ≤ W1p.value h x := by
    filter_upwards [W1p.value_neg_ae h,
      hh.neg.ae_value_le_const_of_subset_ball hball hM hnegψ] with x hx1 hx2
    rw [hx1, Pi.neg_apply] at hx2
    linarith
  filter_upwards [hlower, hupper] with x hl hu
  exact abs_le.mpr ⟨hl, hu⟩

/-- **Nonnegativity maximum principle for harmonic replacement.** If `Ω ⊆ B(z, R)` and `0 ≤ ψ`
a.e. on `Ω`, then its harmonic replacement `h` satisfies `0 ≤ h` a.e. on `Ω`. -/
theorem IsHarmonicReplacement.ae_nonneg_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {z : EuclideanSpace ℝ (Fin (n + 1))}
    {R : ℝ} {ψ h : W1p volume Omega 2}
    (hh : IsHarmonicReplacement ψ h)
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hψ : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ W1p.value ψ x) :
    ∀ᵐ x ∂volume.restrict Omega, 0 ≤ W1p.value h x := by
  have hnegψ : ∀ᵐ x ∂volume.restrict Omega, W1p.value (-ψ) x ≤ 0 := by
    filter_upwards [W1p.value_neg_ae ψ, hψ] with x hx1 hx2
    rw [hx1, Pi.neg_apply]
    linarith
  filter_upwards [W1p.value_neg_ae h,
    hh.neg.ae_value_le_const_of_subset_ball hball le_rfl hnegψ] with x hx1 hx2
  rw [hx1, Pi.neg_apply] at hx2
  linarith

/-- **Pointwise `L^∞` maximum principle** for a classical harmonic representative `hRep` of a
harmonic replacement `h` of `ψ` on `Ω ⊆ B(z, R)`. -/
theorem IsHarmonicReplacement.abs_le_const_of_harmonicOnNhd {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {z : EuclideanSpace ℝ (Fin (n + 1))}
    {R M : ℝ} {ψ h : W1p volume Omega 2} {hRep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hh : IsHarmonicReplacement ψ h)
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hM : 0 ≤ M) (hψ : ∀ᵐ x ∂volume.restrict Omega, |W1p.value ψ x| ≤ M)
    (hhRep : HarmonicOnNhd hRep Omega)
    (hae : (W1p.value h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict Omega] hRep) :
    ∀ x ∈ Omega, |hRep x| ≤ M := by
  have hRep_ae : ∀ᵐ x ∂volume.restrict Omega, |hRep x| ≤ M := by
    filter_upwards [hae, hh.ae_abs_value_le_const_of_subset_ball hball hM hψ] with x hx1 hx2
    rwa [← hx1]
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ (fun y ↦ |hRep y|) ⁻¹' Set.Ioi M
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcont : ContinuousAt (fun y ↦ |hRep y|) x :=
      (hhRep.continuousOn.abs).continuousAt (Omega.isOpen.mem_nhds hx.1)
    exact Filter.inter_mem (Omega.isOpen.mem_nhds hx.1)
      (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx.2))
  have hU_null : volume U = 0 := by
    have hsub : U ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Set.inter_subset_left
    have hres : volume.restrict Omega U = volume U := by
      rw [Measure.restrict_apply hU_open.measurableSet, Set.inter_eq_self_of_subset_left hsub]
    rw [← hres]
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hRep_ae)
    exact not_le.mpr hx.2
  have hU_empty : U = ∅ := (hU_open.measure_eq_zero_iff volume).mp hU_null
  intro x hx
  by_contra hlt
  have hxU : x ∈ U := ⟨hx, not_le.mp hlt⟩
  rw [hU_empty] at hxU
  exact hxU

end MaximumPrinciple

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Positive witness: `0` is a harmonic replacement of `0` on `ball 0 1`. -/
theorem isHarmonicReplacement_zero_zero (n : ℕ) :
    IsHarmonicReplacement
      (0 : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Metric.isOpen_ball⟩ 2)
      0 :=
  ⟨by rw [sub_zero]
      exact (ClosedSubmodule.mem_toSubmodule_iff _ _).1 (w1p0Submodule volume _ 2).zero_mem,
    fun v ↦ by rw [energyFormH1_zero_left]⟩

/-- Positive witness: every constant Sobolev function is its own harmonic replacement on
`ball 0 1`. -/
theorem isHarmonicReplacement_const_self {n : ℕ} (c : ℝ) :
    have _ : IsFiniteMeasure
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    IsHarmonicReplacement
      (W1p.const c :
        W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Metric.isOpen_ball⟩ 2)
      (W1p.const c) := by
  have _ : IsFiniteMeasure
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [sub_self]
    exact (ClosedSubmodule.mem_toSubmodule_iff _ _).1 (w1p0Submodule volume _ 2).zero_mem
  · rw [energyFormH1_one_zero_zero_eq_inner, W1p.gradient_const, inner_zero_left]

/-- Negative witness: there exists a test function on `ball 0 1` that is not a harmonic
replacement of `0`. -/
theorem exists_testFunction_not_isHarmonicReplacement_zero (n : ℕ) :
    ∃ φ : 𝓓(⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Metric.isOpen_ball⟩, ℝ),
      ¬ IsHarmonicReplacement 0 (W1p.ofTestFunctionₗ volume _ 2 φ) := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  obtain ⟨g, hgs, hgc, hg, _, hg0⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (B₁.isOpen.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)))
  let φ : 𝓓(B₁, ℝ) := ⟨g, hg, hgc, hgs⟩
  refine ⟨φ, fun hφ ↦ ?_⟩
  have heq : (0 : W1p volume B₁ 2) = W1p.ofTestFunctionₗ volume B₁ 2 φ :=
    (isHarmonicReplacement_zero_zero n).eq_of_subset_ball subset_rfl hφ
  rw [← map_zero (W1p.ofTestFunctionₗ volume B₁ 2)] at heq
  have hφ0 : (0 : 𝓓(B₁, ℝ)) = φ := W1p.ofTestFunctionₗ_injective heq
  have hg_zero : g 0 = 0 := by
    have hval := congrArg (fun q : 𝓓(B₁, ℝ) ↦ q 0) hφ0
    simpa [φ] using hval.symm
  linarith

end Witnesses

end Papers.arxiv_2508_14736
