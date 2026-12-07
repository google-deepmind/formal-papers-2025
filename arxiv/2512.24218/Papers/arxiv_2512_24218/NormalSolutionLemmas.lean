module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
https://arxiv.org/abs/2512.24218 (DOI: 10.23952/cot.2027.11). Original paper copyright (c)
2025-2026 Yuhki Hosoya, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_24218.Defs
public import Papers.arxiv_2512_24218.EuclideanDefs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2512_24218.SubmanifoldDefs
import TauCeti.Analysis.Calculus.Gradient

/-!
# Classical TDE Equivalence and Directional Monotonicity of Normal Solutions

Equivalence between `C^1` normal solutions and classical multiplier pairs `(u, λ)` for the total
differential equation `∇ u(x) = λ(x) g(x)`, higher-regularity multiplier extraction, directional
monotonicity along transverse line segments and vector fields, and the regular-solution dichotomy
on connected domains for the formalization of Yuhki Hosoya's "An Equivalence Result on the Order
of Differentiability in Frobenius' Theorem" (`arXiv:2512.24218v3`).

## Main declarations

- **Classical and normal solution equivalence**:
  `TotalDiffEq.isNormalSolution_of_isClassicalTDESolution`,
  `TotalDiffEq.exists_contDiffOn_multiplier_of_isNormalSolution`,
  `TotalDiffEq.exists_classicalTDESolution_of_isNormalSolution`,
  `TotalDiffEq.isNormalSolution_and_contDiffOn_iff_exists_classicalTDESolution`.
- **Directional monotonicity of normal solutions**:
  `TotalDiffEq.isMonotoneIntervalOn_line_of_convex`,
  `TotalDiffEq.isMonotoneIntervalOn_line_of_isNormalSolution`,
  `TotalDiffEq.exists_nhds_strictMonoOn_line_of_isNormalSolution`,
  `TotalDiffEq.exists_nhds_strictAntiOn_line_of_isNormalSolution`,
  `TotalDiffEq.strictMonoOn_Ioo_iff_same_sign`,
  `TotalDiffEq.strictMonoOn_around_zero_iff_same_sign`,
  `TotalDiffEq.strictMonoOn_around_zero_mem_iff_same_sign`,
  `TotalDiffEq.strictAntiOn_around_zero_of_opposite_sign`,
  `TotalDiffEq.strictAntiOn_around_zero_iff_same_sign`,
  `TotalDiffEq.strictAntiOn_around_zero_mem_iff_same_sign`,
  `TotalDiffEq.strictMonoOn_around_zero_of_opposite_sign`,
  `TotalDiffEq.exists_strictMonoOn_line_iff_forall_of_isConnected`,
  `TotalDiffEq.exists_strictAntiOn_line_iff_forall_of_isConnected`,
  `TotalDiffEq.forall_strictMonoOn_along_field_of_exists`,
  `TotalDiffEq.isRegularSolution_of_exists_strictMonoOn_along_field`.
- **Regular-solution dichotomy and local directional helpers**:
  `TotalDiffEq.isRegularSolution_or_neg`,
  `TotalDiffEq.IsRegularSolution.eventually_lt_sub_smul_field`,
  `TotalDiffEq.IsRegularSolution.eventually_lt_add_smul_field`,
  `TotalDiffEq.IsRegularSolution.strictMonoOn_around_zero_of_inner_pos`,
  `TotalDiffEq.IsRegularSolution.strictAntiOn_around_zero_of_inner_neg`.

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 3.1, Proposition 1 (`\label{prop1}`, lines 177-190), plus higher-regularity multiplier
  extraction used in Appendix A.1 (line 677).
- Section 3.2, Lemma 1 (`\label{LEMM}`, lines 194-223), parts (1)-(5).
- Section 3.2, regular-solution dichotomy on connected domains (line 225).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Module Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

/-! ### 1. Classical TDE Solutions, Normal Solutions, and Smooth Multipliers -/

section ClassicalEquivalence

private theorem contDiffOn_gradient_of_isOpen {n : ℕ} {r : ℕ∞ω}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ (r + 1) u V) :
    ContDiffOn ℝ r (gradient u) V :=
  fun _ hx ↦ ((hu.contDiffAt (hV.mem_nhds hx)).gradient_right le_rfl).contDiffWithinAt

/-- Every classical `(u, λ)` solution to the total differential equation `∇ u(x) = λ(x) g(x)` on
`V ⊆ U` yields a normal solution `u` on `V`. -/
theorem isNormalSolution_of_isClassicalTDESolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u lam : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsClassicalTDESolution U g V u lam) :
    IsNormalSolution U g V u := by
  rcases isClassicalTDESolution_iff.1 h with ⟨hV, hVU, hu_cd, -, hgrad, hlam0, heq⟩
  rw [isNormalSolution_iff]
  refine ⟨hV, hVU, ?_, fun c ↦ ?_, fun c ↦ ?_, fun x hx ↦ ?_, fun x hx _ ↦ hgrad x hx⟩
  · intro x hx
    obtain ⟨K, t, ht, hLip⟩ := (hu_cd.contDiffAt (hV.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds ht, hLip⟩
  · by_cases hne : V.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have : NeZero n := neZero_of_vec_ne_zero (hgrad x₀ hx₀)
      exact isEuclideanSubmanifold_levelSet_of_gradient_ne_zero le_rfl hV hu_cd
        fun x hx _ ↦ hgrad x hx
    · have hV0 : V = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
      have hset : {y ∈ V | u y = c} = ∅ := by simp [hV0]
      rw [hset]
      exact isEuclideanSubmanifold_empty 1 (Nat.sub_le n 1)
  · rw [isNormalVectorField_iff]
    intro x hx v hv
    rw [euclideanTangentSpace_levelSet_of_gradient_ne_zero le_rfl hV hu_cd hx.1 hx.2
      (hgrad x hx.1)] at hv
    have hperp : ⟪gradient u x, v⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv
    rw [heq x hx.1, real_inner_smul_left] at hperp
    exact (mul_eq_zero.1 hperp).resolve_left (hlam0 x hx.1)
  · constructor
    · intro hmax
      have hf0 : fderiv ℝ u x = 0 := (hmax.isLocalMax (hV.mem_nhds hx)).fderiv_eq_zero
      exact hgrad x hx (TauCeti.gradient_eq_zero_iff.2 hf0)
    · intro hmin
      have hf0 : fderiv ℝ u x = 0 := (hmin.isLocalMin (hV.mem_nhds hx)).fderiv_eq_zero
      exact hgrad x hx (TauCeti.gradient_eq_zero_iff.2 hf0)

/-- If `g` is `C^r` and nowhere vanishing on `U`, and `u` is a `C^{r+1}` normal solution on `V`,
then there exists a nowhere-vanishing `C^r` multiplier `lam` on `V` such that
`gradient u x = lam x • g x` for all `x ∈ V`. -/
theorem exists_contDiffOn_multiplier_of_isNormalSolution {n : ℕ} {r : ℕ∞ω}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cd : ContDiffOn ℝ r g U) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hu : IsNormalSolution U g V u) (hu_cd : ContDiffOn ℝ (r + 1) u V) :
    ∃ lam : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ r lam V ∧ (∀ x ∈ V, lam x ≠ 0) ∧
        ∀ x ∈ V, gradient u x = lam x • g x := by
  rcases isNormalSolution_iff.1 hu with ⟨hV, hVU, -, hman, hnorm, -, hgrad_nz⟩
  let lam : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪gradient u x, g x⟫ / ⟪g x, g x⟫
  have hgV : ContDiffOn ℝ r g V := hg_cd.mono hVU
  have hgrad_cd : ContDiffOn ℝ r (gradient u) V := contDiffOn_gradient_of_isOpen hV hu_cd
  have hlam_cd : ContDiffOn ℝ r lam V :=
    (hgrad_cd.inner ℝ hgV).div (hgV.inner ℝ hgV) fun x hx ↦
      inner_self_eq_zero.not.2 (hg0 x (hVU hx))
  have hu_c1 : ContDiffOn ℝ 1 u V := hu_cd.of_le le_add_self
  have hprop : ∀ x ∈ V, lam x ≠ 0 ∧ gradient u x = lam x • g x := by
    intro x hx
    have hdiff : DifferentiableAt ℝ u x :=
      (hu_c1.contDiffAt (hV.mem_nhds hx)).differentiableAt one_ne_zero
    have hgu0 : gradient u x ≠ 0 := hgrad_nz x hx hdiff
    have hgx0 : g x ≠ 0 := hg0 x (hVU hx)
    have hgrad_orth : ∀ v ∈ euclideanTangentSpace {y ∈ V | u y = u x} x,
        ⟪gradient u x, v⟫ = 0 := by
      intro v hv
      rw [euclideanTangentSpace_levelSet_of_gradient_ne_zero le_rfl hV hu_c1 hx rfl hgu0] at hv
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv
    have hg_orth : ∀ v ∈ euclideanTangentSpace {y ∈ V | u y = u x} x, ⟪g x, v⟫ = 0 :=
      isNormalVectorField_iff.1 (hnorm (u x)) x ⟨hx, rfl⟩
    obtain ⟨a, ha⟩ := exists_smul_of_orthogonal_codim_one (hman (u x)) ⟨hx, rfl⟩ hgx0
      hg_orth hgrad_orth
    have hgg_ne : ⟪g x, g x⟫ ≠ 0 := inner_self_eq_zero.not.2 hgx0
    have hlam_eq : lam x = a := by
      simp only [lam, ha, real_inner_smul_left, mul_div_cancel_right₀ _ hgg_ne]
    have ha_ne : a ≠ 0 := fun h0 ↦ hgu0 (by simp [ha, h0])
    exact ⟨hlam_eq ▸ ha_ne, hlam_eq.symm ▸ ha⟩
  exact ⟨lam, hlam_cd, fun x hx ↦ (hprop x hx).1, fun x hx ↦ (hprop x hx).2⟩

/-- Conversely, if `g` is locally Lipschitz and nowhere vanishing on `U`, and `u` is a `C^1`
normal solution on `V`, then there exists a continuous nowhere-vanishing multiplier `lam` such that
`(u, lam)` is a classical solution to `∇ u(x) = λ(x) g(x)` on `V`. -/
theorem exists_classicalTDESolution_of_isNormalSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hu : IsNormalSolution U g V u) (hu_cd : ContDiffOn ℝ 1 u V) :
    ∃ lam : EuclideanSpace ℝ (Fin n) → ℝ, IsClassicalTDESolution U g V u lam := by
  have hg_c0 : ContDiffOn ℝ 0 g U := contDiffOn_zero.2 hg_lip.continuousOn
  have hu_cd' : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) u V := by simpa using hu_cd
  obtain ⟨lam, hlam_c0, hlam0, heq⟩ :=
    exists_contDiffOn_multiplier_of_isNormalSolution hg_c0 hg0 hu hu_cd'
  rcases isNormalSolution_iff.1 hu with ⟨hV, hVU, -, -, -, -, hgrad_nz⟩
  refine ⟨lam, isClassicalTDESolution_iff.2 ⟨hV, hVU, hu_cd, contDiffOn_zero.1 hlam_c0,
    fun x hx ↦ hgrad_nz x hx ((hu_cd.contDiffAt (hV.mem_nhds hx)).differentiableAt one_ne_zero),
    hlam0, heq⟩⟩

/-- For a locally Lipschitz nowhere-vanishing vector field `g` on `U`, a function `u` on `V` is a
`C^1` normal solution if and only if there exists `lam` forming a classical TDE solution `(u, lam)`
on `V`. -/
theorem isNormalSolution_and_contDiffOn_iff_exists_classicalTDESolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0) :
    IsNormalSolution U g V u ∧ ContDiffOn ℝ 1 u V ↔
      ∃ lam : EuclideanSpace ℝ (Fin n) → ℝ, IsClassicalTDESolution U g V u lam := by
  constructor
  · rintro ⟨hu, hu_cd⟩
    exact exists_classicalTDESolution_of_isNormalSolution hg_lip hg0 hu hu_cd
  · rintro ⟨lam, hlam⟩
    exact ⟨isNormalSolution_of_isClassicalTDESolution hlam,
      (isClassicalTDESolution_iff.1 hlam).2.2.1⟩

end ClassicalEquivalence

/-! ### 2. Directional Monotonicity of Normal Solutions -/

section DirectionalMonotonicity

private theorem isMonotoneIntervalOn_of_convex_of_injOn {I : Set ℝ} (hI : Convex ℝ I)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f I) (hf_inj : InjOn f I) :
    IsMonotoneIntervalOn f I := by
  rw [isMonotoneIntervalOn_iff]
  by_contra! hnot
  rcases hnot with ⟨hnot_mono, hnot_anti⟩
  simp only [StrictMonoOn, StrictAntiOn, not_forall, not_lt] at hnot_mono hnot_anti
  obtain ⟨s₁, hs₁, t₁, ht₁, hlt₁, hle₁⟩ := hnot_mono
  obtain ⟨s₂, hs₂, t₂, ht₂, hlt₂, hle₂⟩ := hnot_anti
  have haI : min s₁ s₂ ∈ I := by
    rcases min_choice s₁ s₂ with h | h
    · exact h.symm ▸ hs₁
    · exact h.symm ▸ hs₂
  have hbI : max t₁ t₂ ∈ I := by
    rcases max_choice t₁ t₂ with h | h
    · exact h.symm ▸ ht₁
    · exact h.symm ▸ ht₂
  have hab : min s₁ s₂ ≤ max t₁ t₂ :=
    (min_le_left s₁ s₂).trans (hlt₁.le.trans (le_max_left t₁ t₂))
  have hsub : Icc (min s₁ s₂) (max t₁ t₂) ⊆ I := hI.ordConnected.out haI hbI
  rcases (hf_cont.mono hsub).strictMonoOn_of_injOn_Icc' hab (hf_inj.mono hsub) with hm | ha'
  · have hlt := hm ⟨min_le_left _ _, hlt₁.le.trans (le_max_left _ _)⟩
      ⟨(min_le_left _ _).trans hlt₁.le, le_max_left _ _⟩ hlt₁
    exact not_lt_of_ge hle₁ hlt
  · have hlt := ha' ⟨min_le_right _ _, hlt₂.le.trans (le_max_right _ _)⟩
      ⟨(min_le_right _ _).trans hlt₂.le, le_max_right _ _⟩ hlt₂
    exact not_lt_of_ge hle₂ hlt

private theorem exists_localExtr_of_eq_on_Icc {t₁ t₂ : ℝ} (hlt : t₁ < t₂)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₁ t₂)) (heq : f t₁ = f t₂) :
    ∃ tStar ∈ Ioo t₁ t₂, IsLocalMax f tStar ∨ IsLocalMin f tStar := by
  obtain ⟨tmax, htmax, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hlt.le) hf
  obtain ⟨tmin, htmin, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlt.le) hf
  by_cases hmax_int : tmax ∈ Ioo t₁ t₂
  · exact ⟨tmax, hmax_int, Or.inl (hmax.isLocalMax (Icc_mem_nhds hmax_int.1 hmax_int.2))⟩
  · by_cases hmin_int : tmin ∈ Ioo t₁ t₂
    · exact ⟨tmin, hmin_int, Or.inr (hmin.isLocalMin (Icc_mem_nhds hmin_int.1 hmin_int.2))⟩
    · have htmax_val : f tmax = f t₁ := by
        rcases eq_or_lt_of_le htmax.1 with rfl | h1
        · rfl
        · rcases eq_or_lt_of_le htmax.2 with rfl | h2
          · exact heq.symm
          · exact (hmax_int ⟨h1, h2⟩).elim
      have htmin_val : f tmin = f t₁ := by
        rcases eq_or_lt_of_le htmin.1 with rfl | h1
        · rfl
        · rcases eq_or_lt_of_le htmin.2 with rfl | h2
          · exact heq.symm
          · exact (hmin_int ⟨h1, h2⟩).elim
      have htStar : (t₁ + t₂) / 2 ∈ Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
      have hconst : ∀ t ∈ Icc t₁ t₂, f t ≤ f ((t₁ + t₂) / 2) := fun t ht ↦ by
        have h1 : f t ≤ f t₁ := htmax_val ▸ hmax ht
        have h2 : f t₁ ≤ f ((t₁ + t₂) / 2) := htmin_val ▸ hmin (Ioo_subset_Icc_self htStar)
        exact h1.trans h2
      exact ⟨(t₁ + t₂) / 2, htStar,
        Or.inl (eventually_of_mem (Icc_mem_nhds htStar.1 htStar.2) hconst)⟩

private theorem not_isLocalMax_line_of_isNormalSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsNormalSolution U g V u)
    {x v : EuclideanSpace ℝ (Fin n)} {tStar : ℝ}
    (hxStar : x + tStar • v ∈ V) (hvStar : ⟪g (x + tStar • v), v⟫ ≠ 0) :
    ¬ IsLocalMax (fun t ↦ u (x + t • v)) tStar := by
  intro hmax_line
  let xStar := x + tStar • v
  have : NeZero n := hu.neZero_of_mem hxStar
  rcases isNormalSolution_iff.1 hu with ⟨hV, -, hLip, hman, hnorm, hext, -⟩
  let X := {y ∈ V | u y = u xStar}
  have hxX : xStar ∈ X := ⟨hxStar, rfl⟩
  obtain ⟨Z, W, e, hZ, hxZ, hW, -, h0W, hex, hes, het, hslice, he_cd, hes_cd⟩ :=
    (hman (u xStar)).exists_slice_chart hxX
  have hZV_pre : IsOpen (W ∩ e.symm ⁻¹' (Z ∩ V)) :=
    hes_cd.continuousOn.isOpen_inter_preimage hW (hZ.inter hV)
  have h0_mem : (0 : (Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ)) ∈ W ∩ e.symm ⁻¹' (Z ∩ V) := by
    refine ⟨h0W, ?_⟩
    have hsymm0 : e.symm 0 = xStar := by
      rw [← hex]
      exact e.left_inv (hes ▸ hxZ)
    rw [mem_preimage, hsymm0]
    exact ⟨hxZ, hxStar⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hZV_pre 0 h0_mem
  let W' : Set ((Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ)) := Metric.ball 0 r
  let Z' : Set (EuclideanSpace ℝ (Fin n)) := (e.source ∩ e ⁻¹' W') ∩ V
  have hZ'_open : IsOpen Z' := (e.isOpen_inter_preimage isOpen_ball).inter hV
  have hxZ' : xStar ∈ Z' := ⟨⟨hes ▸ hxZ, by rw [mem_preimage, hex]; exact mem_ball_self hr⟩, hxStar⟩
  let i₀ : Fin (n - (n - 1)) := ⟨0, by have := NeZero.pos n; omega⟩
  have hfin1 : ∀ p : Fin (n - (n - 1)) → ℝ, p = 0 ↔ p i₀ = 0 := fun p ↦ by
    constructor
    · intro hp; rw [hp]; rfl
    · intro hp; funext j
      have hj : j = i₀ := Fin.ext (by have := j.2; have := NeZero.pos n; omega)
      subst hj; exact hp
  let L_last : ((Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i₀).comp
      (ContinuousLinearMap.snd ℝ (Fin (n - 1) → ℝ) (Fin (n - (n - 1)) → ℝ))
  let χn : EuclideanSpace ℝ (Fin n) → ℝ := L_last ∘ e
  have he_diff : DifferentiableAt ℝ e xStar :=
    (he_cd.contDiffAt (hZ.mem_nhds hxZ)).differentiableAt one_ne_zero
  have hχ_diff : DifferentiableAt ℝ χn xStar := L_last.differentiableAt.comp xStar he_diff
  have hes_diff : DifferentiableAt ℝ e.symm 0 :=
    (hes_cd.contDiffAt (hW.mem_nhds h0W)).differentiableAt one_ne_zero
  have hgrad_χ : gradient χn xStar ≠ 0 := by
    let w₀ : (Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ) := (0, fun _ ↦ 1)
    have hline : HasDerivAt (fun s : ℝ ↦ s • w₀) w₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w₀
    have hsymm0 : e.symm ((0 : ℝ) • w₀) = xStar := by
      rw [zero_smul, ← hex]
      exact e.left_inv (hes ▸ hxZ)
    have hcomp1 : HasDerivAt (fun s : ℝ ↦ e.symm (s • w₀)) (fderiv ℝ e.symm 0 w₀) 0 := by
      have hes' : HasFDerivAt e.symm (fderiv ℝ e.symm 0) ((0 : ℝ) • w₀) := by
        rw [zero_smul]; exact hes_diff.hasFDerivAt
      exact hes'.comp_hasDerivAt 0 hline
    have hcomp2 : HasDerivAt (fun s : ℝ ↦ χn (e.symm (s • w₀)))
        (fderiv ℝ χn xStar (fderiv ℝ e.symm 0 w₀)) 0 := by
      have hχ' : HasFDerivAt χn (fderiv ℝ χn xStar) (e.symm ((0 : ℝ) • w₀)) := by
        rw [hsymm0]; exact hχ_diff.hasFDerivAt
      exact hχ'.comp_hasDerivAt 0 hcomp1
    have hev_id : (fun s : ℝ ↦ χn (e.symm (s • w₀))) =ᶠ[𝓝 0] id := by
      have hmem : ∀ᶠ s : ℝ in 𝓝 0, s • w₀ ∈ W :=
        hline.continuousAt.tendsto.eventually (hW.mem_nhds (by simpa using h0W))
      refine hmem.mono fun s hs ↦ ?_
      change L_last (e (e.symm (s • w₀))) = s
      rw [e.right_inv (het ▸ hs)]
      simp [L_last, w₀]
    have hval1 : fderiv ℝ χn xStar (fderiv ℝ e.symm 0 w₀) = 1 :=
      hcomp2.unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hev_id)
    rw [Ne, TauCeti.gradient_eq_zero_iff]
    intro hf0
    rw [hf0, zero_apply] at hval1
    exact zero_ne_one hval1
  have hχ_orth : ∀ z ∈ euclideanTangentSpace X xStar, ⟪gradient χn xStar, z⟫ = 0 := by
    intro z hz
    obtain ⟨ε, c, hε, hc_cd, hc_maps, hc0, hderiv⟩ :=
      exists_c1_curve_of_mem_euclideanTangentSpace (hman (u xStar)) hxX hz
    have hc_diff : DifferentiableAt ℝ c 0 :=
      (hc_cd.contDiffAt (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)).differentiableAt one_ne_zero
    have hev0 : (χn ∘ c) =ᶠ[𝓝 0] (fun _ ↦ 0) := by
      have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Ioo (-ε) ε := Ioo_mem_nhds (neg_lt_zero.2 hε) hε
      have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), c s ∈ Z :=
        hc_diff.continuousAt.tendsto.eventually (hZ.mem_nhds (hc0 ▸ hxZ))
      filter_upwards [h1, h2] with s hsI hsZ
      have hcsX : c s ∈ X := hc_maps hsI
      have he2 : (e (c s)).2 = 0 := (hslice (c s) hsZ).1 hcsX
      simp [χn, L_last, he2]
    have hd1 : HasDerivAt (χn ∘ c) (fderiv ℝ χn xStar z) 0 := by
      have hχ' : HasFDerivAt χn (fderiv ℝ χn xStar) (c 0) := hc0 ▸ hχ_diff.hasFDerivAt
      simpa only [hderiv] using hχ'.comp_hasDerivAt 0 hc_diff.hasDerivAt
    have hd0 : HasDerivAt (χn ∘ c) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0
    rw [inner_gradient_left]
    exact hd1.unique hd0
  have hgx0 : g xStar ≠ 0 := fun h0 ↦ hvStar (by rw [h0, inner_zero_left])
  obtain ⟨a, ha_eq⟩ := exists_smul_of_orthogonal_codim_one (hman (u xStar)) hxX hgx0
    (isNormalVectorField_iff.1 (hnorm (u xStar)) xStar hxX) hχ_orth
  have ha0 : a ≠ 0 := fun h0 ↦ hgrad_χ (by simp [ha_eq, h0])
  let ψ : ℝ → ℝ := fun t ↦ χn (x + t • v)
  have hψ0 : ψ tStar = 0 := by simp [ψ, χn, L_last, xStar, hex]
  have hψ_deriv : HasDerivAt ψ (a * ⟪g xStar, v⟫) tStar := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v tStar := by
      simpa using ((hasDerivAt_id tStar).smul_const v).const_add x
    have hcomp := hχ_diff.hasFDerivAt.comp_hasDerivAt tStar hline
    have hd_eq : fderiv ℝ χn xStar v = a * ⟪g xStar, v⟫ := by
      rw [← inner_gradient_left, ha_eq, real_inner_smul_left]
    rwa [hd_eq] at hcomp
  have hd_ne : a * ⟪g xStar, v⟫ ≠ 0 := mul_ne_zero ha0 hvStar
  have hev_Z' : ∀ᶠ t in 𝓝 tStar, x + t • v ∈ Z' ∧ u (x + t • v) ≤ u xStar := by
    have hcont_line : Continuous (fun t : ℝ ↦ x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hcont_line.continuousAt.tendsto.eventually (hZ'_open.mem_nhds hxZ')).and hmax_line
  have hpts : (∃ y ∈ Z', u y ≤ u xStar ∧ χn y < 0) ∧ (∃ y ∈ Z', u y ≤ u xStar ∧ 0 < χn y) := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hψ_deriv
    simp only [hψ0, sub_zero] at hslope
    have hev_shift : ∀ᶠ h in 𝓝 (0 : ℝ),
        x + (tStar + h) • v ∈ Z' ∧ u (x + (tStar + h) • v) ≤ u xStar := by
      have hcont_add : ContinuousAt (fun h : ℝ ↦ tStar + h) 0 :=
        continuousAt_const.add continuousAt_id
      exact (hcont_add.tendsto.mono_right (by simp)).eventually hev_Z'
    rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · have hsl_neg : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h⁻¹ * ψ (tStar + h) < 0 :=
        hslope.eventually (isOpen_Iio.mem_nhds hd_neg)
      have h_pos_filter : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          x + (tStar + h) • v ∈ Z' ∧ u (x + (tStar + h) • v) ≤ u xStar ∧ ψ (tStar + h) < 0 := by
        filter_upwards [hev_shift.filter_mono nhdsWithin_le_nhds,
          hsl_neg.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht),
          self_mem_nhdsWithin] with h hh hsl hh_pos
        refine ⟨hh.1, hh.2, ?_⟩
        have hm := mul_lt_mul_of_pos_left hsl hh_pos
        simpa [hh_pos.ne'] using hm
      have h_neg_filter : ∀ᶠ h in 𝓝[<] (0 : ℝ),
          x + (tStar + h) • v ∈ Z' ∧ u (x + (tStar + h) • v) ≤ u xStar ∧ 0 < ψ (tStar + h) := by
        filter_upwards [hev_shift.filter_mono nhdsWithin_le_nhds,
          hsl_neg.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht),
          self_mem_nhdsWithin] with h hh hsl hh_neg
        refine ⟨hh.1, hh.2, ?_⟩
        have hm := mul_lt_mul_of_neg_left hsl hh_neg
        simpa [hh_neg.ne] using hm
      obtain ⟨h₁, hh₁⟩ := h_pos_filter.exists
      obtain ⟨h₂, hh₂⟩ := h_neg_filter.exists
      exact ⟨⟨_, hh₁.1, hh₁.2.1, hh₁.2.2⟩, ⟨_, hh₂.1, hh₂.2.1, hh₂.2.2⟩⟩
    · have hsl_pos : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 < h⁻¹ * ψ (tStar + h) :=
        hslope.eventually (isOpen_Ioi.mem_nhds hd_pos)
      have h_neg_filter : ∀ᶠ h in 𝓝[<] (0 : ℝ),
          x + (tStar + h) • v ∈ Z' ∧ u (x + (tStar + h) • v) ≤ u xStar ∧ ψ (tStar + h) < 0 := by
        filter_upwards [hev_shift.filter_mono nhdsWithin_le_nhds,
          hsl_pos.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht),
          self_mem_nhdsWithin] with h hh hsl hh_neg
        refine ⟨hh.1, hh.2, ?_⟩
        have hm := mul_lt_mul_of_neg_left hsl hh_neg
        simpa [hh_neg.ne] using hm
      have h_pos_filter : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          x + (tStar + h) • v ∈ Z' ∧ u (x + (tStar + h) • v) ≤ u xStar ∧ 0 < ψ (tStar + h) := by
        filter_upwards [hev_shift.filter_mono nhdsWithin_le_nhds,
          hsl_pos.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht),
          self_mem_nhdsWithin] with h hh hsl hh_pos
        refine ⟨hh.1, hh.2, ?_⟩
        have hm := mul_lt_mul_of_pos_left hsl hh_pos
        simpa [hh_pos.ne'] using hm
      obtain ⟨h₁, hh₁⟩ := h_neg_filter.exists
      obtain ⟨h₂, hh₂⟩ := h_pos_filter.exists
      exact ⟨⟨_, hh₁.1, hh₁.2.1, hh₁.2.2⟩, ⟨_, hh₂.1, hh₂.2.1, hh₂.2.2⟩⟩
  obtain ⟨⟨y_neg, hy_negZ', huy_neg, hχ_neg⟩, ⟨y_pos, hy_posZ', huy_pos, hχ_pos⟩⟩ := hpts
  have hseg_contra : ∀ (z y : EuclideanSpace ℝ (Fin n)),
      z ∈ Z' → y ∈ Z' → u xStar < u z → u y ≤ u xStar →
      (∀ s ∈ Icc (0 : ℝ) 1, ((1 - s) * χn z + s * χn y) ≠ 0) → False := by
    intro z y hzZ' hyZ' huz huy hne0
    let w : ℝ → (Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ) :=
      fun s ↦ (1 - s) • e z + s • e y
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ e.symm (w s)
    have hwW' : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ W' := fun s hs ↦
      (convex_ball 0 r) hzZ'.1.2 hyZ'.1.2 (sub_nonneg.2 hs.2) hs.1 (by ring)
    have hγV : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Z ∩ V := fun s hs ↦
      (hball (hwW' s hs)).2
    have hγ_ne : ∀ s ∈ Icc (0 : ℝ) 1, u (γ s) ≠ u xStar := by
      intro s hs heq_u
      have hγX : γ s ∈ X := ⟨(hγV s hs).2, heq_u⟩
      have he2 : (e (γ s)).2 = 0 := (hslice (γ s) (hγV s hs).1).1 hγX
      have hwW : w s ∈ e.target := het ▸ (hball (hwW' s hs)).1
      rw [e.right_inv hwW, hfin1] at he2
      exact hne0 s hs (by simpa [w, χn, L_last] using he2)
    have hγ0 : γ 0 = z := by
      simp only [γ, w, sub_zero, one_smul, zero_smul, add_zero]
      exact e.left_inv hzZ'.1.1
    have hγ1 : γ 1 = y := by
      simp only [γ, w, sub_self, zero_smul, one_smul, zero_add]
      exact e.left_inv hyZ'.1.1
    have huy_lt : u y < u xStar := lt_of_le_of_ne huy (hγ1 ▸ hγ_ne 1 ⟨zero_le_one, le_rfl⟩)
    have hw_cont : ContinuousOn w (Icc 0 1) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const) |>.continuousOn
    have hγ_cont : ContinuousOn γ (Icc 0 1) :=
      hes_cd.continuousOn.comp hw_cont fun s hs ↦ (hball (hwW' s hs)).1
    have huγ_cont : ContinuousOn (u ∘ γ) (Icc 0 1) :=
      hLip.continuousOn.comp hγ_cont fun s hs ↦ (hγV s hs).2
    have hmem_ivt : u xStar ∈ (u ∘ γ) '' Icc 0 1 :=
      intermediate_value_Icc' zero_le_one huγ_cont
        ⟨by simpa [hγ1] using huy_lt.le, by simpa [hγ0] using huz.le⟩
    obtain ⟨s, hs, hs_eq⟩ := hmem_ivt
    exact hγ_ne s hs hs_eq
  have hmaxZ' : ∀ z ∈ Z', u z ≤ u xStar := by
    intro z hzZ'
    by_contra! huz
    have hχz_ne : χn z ≠ 0 := by
      intro h0
      have he2 : (e z).2 = 0 := (hfin1 _).2 h0
      have hzX : z ∈ X := (hslice z (hes ▸ hzZ'.1.1)).2 he2
      exact huz.ne' hzX.2
    rcases lt_or_gt_of_ne hχz_ne with hχz_neg | hχz_pos
    · refine hseg_contra z y_neg hzZ' hy_negZ' huz huy_neg fun s hs ↦ ne_of_lt ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa using hχz_neg
      · exact add_neg_of_nonpos_of_neg
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) hχz_neg.le)
          (mul_neg_of_pos_of_neg hs_pos hχ_neg)
    · refine hseg_contra z y_pos hzZ' hy_posZ' huz huy_pos fun s hs ↦ ne_of_gt ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa using hχz_pos
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.2 hs.2) hχz_pos.le)
          (mul_pos hs_pos hχ_pos)
  have hlocMax : IsLocalMaxOn u V xStar :=
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_of_mem (hZ'_open.mem_nhds hxZ') hmaxZ')
  exact (hext xStar hxStar).1 hlocMax

private theorem not_isLocalMin_line_of_isNormalSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsNormalSolution U g V u)
    {x v : EuclideanSpace ℝ (Fin n)} {tStar : ℝ}
    (hxStar : x + tStar • v ∈ V) (hvStar : ⟪g (x + tStar • v), v⟫ ≠ 0) :
    ¬ IsLocalMin (fun t ↦ u (x + t • v)) tStar := by
  intro hmin_line
  exact not_isLocalMax_line_of_isNormalSolution hu.neg hxStar hvStar hmin_line.neg

/-- Along any convex real parameter set `I` on which the line `t ↦ x + t • v` stays in `V` and
remains transverse to the level-set normal field `g` (`⟪g (x + t • v), v⟫ ≠ 0`), a normal solution
`u` is strictly monotone (either strictly increasing or strictly decreasing). -/
theorem isMonotoneIntervalOn_line_of_convex {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsNormalSolution U g V u)
    {I : Set ℝ} (hI : Convex ℝ I)
    {x v : EuclideanSpace ℝ (Fin n)}
    (hv_mem : ∀ t ∈ I, x + t • v ∈ V)
    (hv_inner : ∀ t ∈ I, ⟪g (x + t • v), v⟫ ≠ 0) :
    IsMonotoneIntervalOn (fun t : ℝ ↦ u (x + t • v)) I := by
  let f : ℝ → ℝ := fun t ↦ u (x + t • v)
  have hline_cont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hf_cont : ContinuousOn f I :=
    hu.continuousOn.comp hline_cont.continuousOn hv_mem
  have hno_eq_lt : ∀ {t₁ t₂ : ℝ}, t₁ ∈ I → t₂ ∈ I → t₁ < t₂ → f t₁ ≠ f t₂ := by
    intro t₁ t₂ ht₁ ht₂ hlt heq
    have hsub : Icc t₁ t₂ ⊆ I := hI.ordConnected.out ht₁ ht₂
    obtain ⟨tStar, htStar, hextr⟩ := exists_localExtr_of_eq_on_Icc hlt (hf_cont.mono hsub) heq
    have htStarI : tStar ∈ I := hsub (Ioo_subset_Icc_self htStar)
    rcases hextr with hmax | hmin
    · exact not_isLocalMax_line_of_isNormalSolution hu (hv_mem tStar htStarI)
        (hv_inner tStar htStarI) hmax
    · exact not_isLocalMin_line_of_isNormalSolution hu (hv_mem tStar htStarI)
        (hv_inner tStar htStarI) hmin
  refine isMonotoneIntervalOn_of_convex_of_injOn hI hf_cont fun t₁ ht₁ t₂ ht₂ heq ↦ ?_
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact (hno_eq_lt ht₁ ht₂ hlt heq).elim
  · rfl
  · exact (hno_eq_lt ht₂ ht₁ hgt heq.symm).elim

/-- Along any closed interval `Icc a b` on which `x + t • v ∈ V` and `⟪g (x + t • v), v⟫ ≠ 0`, a
normal solution `u` is strictly monotone (either strictly increasing or strictly decreasing). -/
theorem isMonotoneIntervalOn_line_of_isNormalSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsNormalSolution U g V u)
    {x v : EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hv_mem : ∀ t ∈ Icc a b, x + t • v ∈ V)
    (hv_inner : ∀ t ∈ Icc a b, ⟪g (x + t • v), v⟫ ≠ 0) :
    IsMonotoneIntervalOn (fun t : ℝ ↦ u (x + t • v)) (Icc a b) :=
  isMonotoneIntervalOn_line_of_convex hu (convex_Icc a b) hv_mem hv_inner

private theorem isOpen_transverseDomain {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsOpen {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      p.1 ∈ V ∧ ⟪g p.1, p.2⟫ ≠ 0} := by
  have hg_cont : ContinuousOn g V := hg_lip.continuousOn.mono hVU
  have hg_fst : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ g p.1) (V ×ˢ univ) :=
    hg_cont.comp continuous_fst.continuousOn (fun _ hp ↦ (mem_prod.1 hp).1)
  have hinner_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ⟪g p.1, p.2⟫)
      (V ×ˢ univ) :=
    hg_fst.inner continuous_snd.continuousOn
  have heq : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      p.1 ∈ V ∧ ⟪g p.1, p.2⟫ ≠ 0} =
      (V ×ˢ univ) ∩
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ⟪g p.1, p.2⟫) ⁻¹' {0}ᶜ := by
    ext p
    simp
  rw [heq]
  exact hinner_cont.isOpen_inter_preimage (hV.prod isOpen_univ) isOpen_compl_singleton

/-- If `u` is a normal solution and `t ↦ u (x + t • v)` is strictly increasing on a closed
interval `Icc a b` (`a < b`, `0 ∈ Icc a b`) where `x + t • v ∈ V` and `⟪g (x + t • v), v⟫ ≠ 0`,
then there exists an open neighborhood `W ⊆ V` of `x` such that `y + t • v ∈ V` and
`t ↦ u (y + t • v)` is strictly increasing on `Icc a b` for every `y ∈ W`. -/
theorem exists_nhds_strictMonoOn_line_of_isNormalSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolution U g V u)
    {x v : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a < b) (h0 : 0 ∈ Icc a b)
    (hv_mem : ∀ t ∈ Icc a b, x + t • v ∈ V)
    (hv_inner : ∀ t ∈ Icc a b, ⟪g (x + t • v), v⟫ ≠ 0)
    (hmono : StrictMonoOn (fun t : ℝ ↦ u (x + t • v)) (Icc a b)) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
        ∀ y ∈ W, (∀ t ∈ Icc a b, y + t • v ∈ V) ∧
          StrictMonoOn (fun t : ℝ ↦ u (y + t • v)) (Icc a b) := by
  have hxV : x ∈ V := by simpa using hv_mem 0 h0
  let Ω := {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
    p.1 ∈ V ∧ ⟪g p.1, p.2⟫ ≠ 0}
  have hΩ : IsOpen Ω := isOpen_transverseDomain hg_lip hu.isOpen hu.subset
  let Φ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun q ↦ (q.1 + q.2 • v, v)
  have hΦ_cont : Continuous Φ :=
    (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_const
  have hsub : ({x} : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Icc a b ⊆ Φ ⁻¹' Ω := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    rw [mem_singleton_iff] at hy
    subst hy
    exact ⟨hv_mem t ht, hv_inner t ht⟩
  obtain ⟨W₀, T₀, hW₀_open, _, hxW₀, hIcc_sub, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hΩ.preimage hΦ_cont) hsub
  let W₁ := W₀ ∩ V
  have hW₁_open : IsOpen W₁ := hW₀_open.inter hu.isOpen
  have hxW₁ : x ∈ W₁ := ⟨hxW₀ (mem_singleton x), hxV⟩
  have ha_mem : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hW₁_mem : ∀ y ∈ W₁, ∀ t ∈ Icc a b, y + t • v ∈ V ∧ ⟪g (y + t • v), v⟫ ≠ 0 :=
    fun y hy t ht ↦ hprod (mk_mem_prod hy.1 (hIcc_sub ht))
  let diffAB : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u (y + b • v) - u (y + a • v)
  have hdiff_cont : ContinuousOn diffAB W₁ := by
    have hcb : ContinuousOn (fun y ↦ u (y + b • v)) W₁ :=
      hu.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        fun y hy ↦ (hW₁_mem y hy b hb_mem).1
    have hca : ContinuousOn (fun y ↦ u (y + a • v)) W₁ :=
      hu.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        fun y hy ↦ (hW₁_mem y hy a ha_mem).1
    exact hcb.sub hca
  let W := W₁ ∩ diffAB ⁻¹' Ioi 0
  have hW_open : IsOpen W := hdiff_cont.isOpen_inter_preimage hW₁_open isOpen_Ioi
  have hxW : x ∈ W := ⟨hxW₁, sub_pos.2 (hmono ha_mem hb_mem hab)⟩
  refine ⟨W, hW_open, hxW, fun y hy ↦ hy.1.2, fun y hy ↦ ?_⟩
  refine ⟨fun t ht ↦ (hW₁_mem y hy.1 t ht).1, ?_⟩
  have hmon_or := isMonotoneIntervalOn_line_of_isNormalSolution hu
    (fun t ht ↦ (hW₁_mem y hy.1 t ht).1) (fun t ht ↦ (hW₁_mem y hy.1 t ht).2)
  rcases isMonotoneIntervalOn_iff.1 hmon_or with hm | ha_anti
  · exact hm
  · exfalso
    have hlt : u (y + b • v) < u (y + a • v) := ha_anti ha_mem hb_mem hab
    have hpos : 0 < u (y + b • v) - u (y + a • v) := hy.2
    linarith

/-- Symmetric counterpart for strictly decreasing line restrictions: if `u` is a normal solution and
`t ↦ u (x + t • v)` is strictly decreasing on `Icc a b` (`a < b`, `0 ∈ Icc a b`) where
`x + t • v ∈ V` and `⟪g (x + t • v), v⟫ ≠ 0`, then there exists an open neighborhood `W ⊆ V` of
`x` on which `t ↦ u (y + t • v)` stays in `V` and remains strictly decreasing on `Icc a b`. -/
theorem exists_nhds_strictAntiOn_line_of_isNormalSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolution U g V u)
    {x v : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a < b) (h0 : 0 ∈ Icc a b)
    (hv_mem : ∀ t ∈ Icc a b, x + t • v ∈ V)
    (hv_inner : ∀ t ∈ Icc a b, ⟪g (x + t • v), v⟫ ≠ 0)
    (hanti : StrictAntiOn (fun t : ℝ ↦ u (x + t • v)) (Icc a b)) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
        ∀ y ∈ W, (∀ t ∈ Icc a b, y + t • v ∈ V) ∧
          StrictAntiOn (fun t : ℝ ↦ u (y + t • v)) (Icc a b) := by
  have hmono_neg : StrictMonoOn (fun t : ℝ ↦ (-u) (x + t • v)) (Icc a b) :=
    fun s hs t ht hst ↦ neg_lt_neg (hanti hs ht hst)
  obtain ⟨W, hW_open, hxW, hWV, hW_prop⟩ :=
    exists_nhds_strictMonoOn_line_of_isNormalSolution hg_lip hu.neg hab h0 hv_mem hv_inner hmono_neg
  refine ⟨W, hW_open, hxW, hWV, fun y hy ↦ ⟨(hW_prop y hy).1, ?_⟩⟩
  intro s hs t ht hst
  exact neg_lt_neg_iff.1 ((hW_prop y hy).2 hs ht hst)

private theorem exists_Ioo_strictMonoOn_of_same_sign {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolution U g V u)
    {x v w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hmono : StrictMonoOn (fun t : ℝ ↦ u (x + t • v)) (Ioo (-δ₀) δ₀))
    (hsign : 0 < ⟪g x, v⟫ * ⟪g x, w⟫) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t ∈ Ioo (-δ) δ, x + t • w ∈ V) ∧
      StrictMonoOn (fun t : ℝ ↦ u (x + t • w)) (Ioo (-δ) δ) := by
  let vs : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ (1 - s) • v + s • w
  have hvs_inner : ∀ s ∈ Icc (0 : ℝ) 1, ⟪g x, vs s⟫ ≠ 0 := by
    intro s hs
    have hexp : ⟪g x, vs s⟫ = (1 - s) * ⟪g x, v⟫ + s * ⟪g x, w⟫ := by
      simp [vs, inner_add_right, inner_smul_right]
    rw [hexp]
    rcases mul_pos_iff.1 hsign with ⟨hv_pos, hw_pos⟩ | ⟨hv_neg, hw_neg⟩
    · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa using hv_pos.ne'
      · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) hv_pos.le)
          (mul_pos hs_pos hw_pos)).ne'
    · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa using hv_neg.ne
      · exact (add_neg_of_nonpos_of_neg
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) hv_neg.le)
          (mul_neg_of_pos_of_neg hs_pos hw_neg)).ne
  let Ω := {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
    p.1 ∈ V ∧ ⟪g p.1, p.2⟫ ≠ 0}
  have hΩ : IsOpen Ω := isOpen_transverseDomain hg_lip hu.isOpen hu.subset
  let Ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun q ↦ (x + q.2 • vs q.1, vs q.1)
  have hvs_cont : Continuous vs :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hΨ_cont : Continuous Ψ :=
    (continuous_const.add (continuous_snd.smul (hvs_cont.comp continuous_fst))).prodMk
      (hvs_cont.comp continuous_fst)
  have hsub : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ Ψ ⁻¹' Ω := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rw [mem_singleton_iff] at ht
    subst ht
    simpa [Ψ, Ω] using ⟨hx, hvs_inner s hs⟩
  obtain ⟨S₀, T, _, hT_open, hIcc01_sub, h0T, hprod⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (hΩ.preimage hΨ_cont) hsub
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 hT_open 0 (h0T (mem_singleton 0))
  let δ : ℝ := min (r / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos hδ₀)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  have hmem_grid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-δ) δ,
      x + t • vs s ∈ V ∧ ⟪g (x + t • vs s), vs s⟫ ≠ 0 := by
    intro s hs t ht
    have htT : t ∈ T := hrT <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hprod (mk_mem_prod (hIcc01_sub hs) htT)
  let diffS : ℝ → ℝ := fun s ↦ u (x + δ • vs s) - u (x + (-δ) • vs s)
  have hdiffS_cont : ContinuousOn diffS (Icc 0 1) := by
    have hc_pos : Continuous (fun s : ℝ ↦ x + δ • vs s) :=
      continuous_const.add (hvs_cont.const_smul δ)
    have hc_neg : Continuous (fun s : ℝ ↦ x + (-δ) • vs s) :=
      continuous_const.add (hvs_cont.const_smul (-δ))
    have hc1 : ContinuousOn (fun s ↦ u (x + δ • vs s)) (Icc 0 1) :=
      hu.continuousOn.comp hc_pos.continuousOn
        fun s hs ↦ (hmem_grid s hs δ ⟨by linarith, le_rfl⟩).1
    have hc2 : ContinuousOn (fun s ↦ u (x + (-δ) • vs s)) (Icc 0 1) :=
      hu.continuousOn.comp hc_neg.continuousOn
        fun s hs ↦ (hmem_grid s hs (-δ) ⟨le_rfl, by linarith⟩).1
    exact hc1.sub hc2
  have hdiffS_ne : ∀ s ∈ Icc (0 : ℝ) 1, diffS s ≠ 0 := by
    intro s hs
    have hmon_s := isMonotoneIntervalOn_line_of_isNormalSolution hu
      (fun t ht ↦ (hmem_grid s hs t ht).1) (fun t ht ↦ (hmem_grid s hs t ht).2)
    have hneg_lt : -δ < δ := by linarith
    rcases isMonotoneIntervalOn_iff.1 hmon_s with hm | ha
    · exact (sub_pos.2 (hm ⟨le_rfl, hneg_lt.le⟩ ⟨hneg_lt.le, le_rfl⟩ hneg_lt)).ne'
    · exact (sub_neg.2 (ha ⟨le_rfl, hneg_lt.le⟩ ⟨hneg_lt.le, le_rfl⟩ hneg_lt)).ne
  have hdiffS0_pos : 0 < diffS 0 := by
    have hvs0 : vs 0 = v := by simp [vs]
    simp only [diffS, hvs0]
    exact sub_pos.2 (hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
  have hdiffS1_pos : 0 < diffS 1 := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.1 hle) with heq0 | hlt0
    · exact hdiffS_ne 1 ⟨zero_le_one, le_rfl⟩ heq0
    · obtain ⟨s, hs, hs0⟩ :=
        intermediate_value_Icc' zero_le_one hdiffS_cont ⟨hlt0.le, hdiffS0_pos.le⟩
      exact hdiffS_ne s hs hs0
  have hvs1 : vs 1 = w := by simp [vs]
  have hmon1 := isMonotoneIntervalOn_line_of_isNormalSolution hu
    (fun t ht ↦ hvs1 ▸ (hmem_grid 1 ⟨zero_le_one, le_rfl⟩ t ht).1)
    (fun t ht ↦ hvs1 ▸ (hmem_grid 1 ⟨zero_le_one, le_rfl⟩ t ht).2)
  refine ⟨δ, hδ_pos, fun t ht ↦ hvs1 ▸ (hmem_grid 1 ⟨zero_le_one, le_rfl⟩ t
    (Ioo_subset_Icc_self ht)).1, ?_⟩
  rcases isMonotoneIntervalOn_iff.1 hmon1 with hm | ha
  · exact hm.mono Ioo_subset_Icc_self
  · exfalso
    have hlt : u (x + δ • w) < u (x + (-δ) • w) :=
      ha ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    simp only [diffS, hvs1] at hdiffS1_pos
    linarith

/-- For a normal solution `u` that is strictly increasing along `v` on `Ioo (-δ₀) δ₀` at `x ∈ V`
with `⟪g x, v⟫ ≠ 0` and `⟪g x, w⟫ ≠ 0`, `⟪g x, v⟫` and `⟪g x, w⟫` have the same sign if and only
if `t ↦ u (x + t • w)` is strictly increasing around `0`. -/
theorem strictMonoOn_Ioo_iff_same_sign {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolution U g V u)
    {x v w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V)
    (hv : ⟪g x, v⟫ ≠ 0) (hw : ⟪g x, w⟫ ≠ 0)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hmono : StrictMonoOn (fun t : ℝ ↦ u (x + t • v)) (Ioo (-δ₀) δ₀)) :
    0 < ⟪g x, v⟫ * ⟪g x, w⟫ ↔
      ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun t : ℝ ↦ u (x + t • w)) (Ioo (-δ) δ) := by
  constructor
  · intro hsign
    obtain ⟨δ, hδ, -, hm⟩ := exists_Ioo_strictMonoOn_of_same_sign hg_lip hu hx hδ₀ hmono hsign
    exact ⟨δ, hδ, hm⟩
  · rintro ⟨δ₂, hδ₂, hmono_w⟩
    by_contra hle
    have hprod_ne : ⟪g x, v⟫ * ⟪g x, w⟫ ≠ 0 := mul_ne_zero hv hw
    have hneg : ⟪g x, v⟫ * ⟪g x, w⟫ < 0 := lt_of_le_of_ne (not_lt.1 hle) hprod_ne
    have hsign_negw : 0 < ⟪g x, v⟫ * ⟪g x, -w⟫ := by
      rw [inner_neg_right, mul_neg]
      exact neg_pos.2 hneg
    obtain ⟨δ₁, hδ₁, -, hm_negw⟩ :=
      exists_Ioo_strictMonoOn_of_same_sign hg_lip hu hx hδ₀ hmono hsign_negw
    let t : ℝ := min δ₁ δ₂ / 2
    have ht_pos : 0 < t := half_pos (lt_min hδ₁ hδ₂)
    have ht1 : t ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith, (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)⟩
    have ht1_neg : -t ∈ Ioo (-δ₁) δ₁ := ⟨by linarith [ht1.2], by linarith [ht1.1]⟩
    have ht2 : t ∈ Ioo (-δ₂) δ₂ :=
      ⟨by linarith, (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)⟩
    have h0_1 : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨neg_lt_zero.2 hδ₁, hδ₁⟩
    have h0_2 : (0 : ℝ) ∈ Ioo (-δ₂) δ₂ := ⟨neg_lt_zero.2 hδ₂, hδ₂⟩
    have hlt1 : u (x + t • w) < u x := by
      have h := hm_negw ht1_neg h0_1 (neg_lt_zero.2 ht_pos)
      simpa [neg_smul] using h
    have hlt2 : u x < u (x + t • w) := by
      have h := hmono_w h0_2 ht2 ht_pos
      simpa using h
    exact lt_asymm hlt1 hlt2

/-- When `0` is an interior point of `Icc a b` (`a < 0 < b`), `x + t • v ∈ V` and
`⟪g (x + t • v), v⟫ ≠ 0` on `Icc a b`, `t ↦ u (x + t • v)` is strictly increasing on `Icc a b`,
and `⟪g x, w⟫ ≠ 0`, the inner products `⟪g x, v⟫` and `⟪g x, w⟫` have the same sign if and only if
`t ↦ u (x + t • w)` is strictly increasing on `Ioo (-δ) δ` for some `δ > 0`. -/
theorem strictMonoOn_around_zero_iff_same_sign {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolution U g V u)
    {x v w : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hv_mem : ∀ t ∈ Icc a b, x + t • v ∈ V)
    (hv_inner : ∀ t ∈ Icc a b, ⟪g (x + t • v), v⟫ ≠ 0)
    (hmono : StrictMonoOn (fun t : ℝ ↦ u (x + t • v)) (Icc a b))
    (hw : ⟪g x, w⟫ ≠ 0) :
    0 < ⟪g x, v⟫ * ⟪g x, w⟫ ↔
      ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun t : ℝ ↦ u (x + t • w)) (Ioo (-δ) δ) := by
  have hx : x ∈ V := by simpa using hv_mem 0 ⟨ha.le, hb.le⟩
  have hv : ⟪g x, v⟫ ≠ 0 := by simpa using hv_inner 0 ⟨ha.le, hb.le⟩
  let δ₀ : ℝ := min (-a) b
  have hδ₀ : 0 < δ₀ := lt_min (neg_pos.2 ha) hb
  have hsub : Ioo (-δ₀) δ₀ ⊆ Icc a b := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (-a) b], by linarith [ht.2, min_le_right (-a) b]⟩
  exact strictMonoOn_Ioo_iff_same_sign hg_lip hu hx hv hw hδ₀ (hmono.mono hsub)

/-- Variant of `strictMonoOn_around_zero_iff_same_sign` bundling domain membership
`∀ t ∈ Ioo (-δ) δ, x + t • w ∈ V` alongside strict monotonicity on `Ioo (-δ) δ`. -/
theorem strictMonoOn_around_zero_mem_iff_same_sign {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolution U g V u)
    {x v w : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hv_mem : ∀ t ∈ Icc a b, x + t • v ∈ V)
    (hv_inner : ∀ t ∈ Icc a b, ⟪g (x + t • v), v⟫ ≠ 0)
    (hmono : StrictMonoOn (fun t : ℝ ↦ u (x + t • v)) (Icc a b))
    (hw : ⟪g x, w⟫ ≠ 0) :
    0 < ⟪g x, v⟫ * ⟪g x, w⟫ ↔
      ∃ δ : ℝ, 0 < δ ∧ (∀ t ∈ Ioo (-δ) δ, x + t • w ∈ V) ∧
        StrictMonoOn (fun t : ℝ ↦ u (x + t • w)) (Ioo (-δ) δ) := by
  rw [strictMonoOn_around_zero_iff_same_sign hg_lip hu ha hb hv_mem hv_inner hmono hw]
  have hx : x ∈ V := by simpa using hv_mem 0 ⟨ha.le, hb.le⟩
  constructor
  · rintro ⟨δ₁, hδ₁, hm⟩
    have hcont : Continuous (fun t : ℝ ↦ x + t • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : (fun t : ℝ ↦ x + t • w) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.tendsto.eventually (hu.isOpen.mem_nhds (by simpa using hx))
    obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    let δ : ℝ := min δ₁ δ₂
    refine ⟨δ, lt_min hδ₁ hδ₂, fun t ht ↦ ?_, hm.mono ?_⟩
    · have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₂ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [ht.1, min_le_right δ₁ δ₂], by linarith [ht.2, min_le_right δ₁ δ₂]⟩
      exact hball ht_ball
    · exact fun t ht ↦
        ⟨by linarith [ht.1, min_le_left δ₁ δ₂], by linarith [ht.2, min_le_left δ₁ δ₂]⟩
  · rintro ⟨δ, hδ, -, hm⟩
    exact ⟨δ, hδ, hm⟩

/-- If `t ↦ u (x + t • v)` is strictly increasing on `Icc a b` (`a < 0 < b`) and `⟪g x, w⟫` has
sign opposite to `⟪g x, v⟫`, then `t ↦ u (x + t • w)` stays in `V` and is strictly decreasing on
some `Ioo (-δ) δ`. -/
theorem strictAntiOn_around_zero_of_opposite_sign {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolution U g V u)
    {x v w : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hv_mem : ∀ t ∈ Icc a b, x + t • v ∈ V)
    (hv_inner : ∀ t ∈ Icc a b, ⟪g (x + t • v), v⟫ ≠ 0)
    (hmono : StrictMonoOn (fun t : ℝ ↦ u (x + t • v)) (Icc a b))
    (hopp : ⟪g x, v⟫ * ⟪g x, w⟫ < 0) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t ∈ Ioo (-δ) δ, x + t • w ∈ V) ∧
      StrictAntiOn (fun t : ℝ ↦ u (x + t • w)) (Ioo (-δ) δ) := by
  have hw_neg : ⟪g x, -w⟫ ≠ 0 := by
    rw [inner_neg_right, neg_ne_zero]
    exact fun h0 ↦ hopp.ne (by simp [h0])
  have hsame : 0 < ⟪g x, v⟫ * ⟪g x, -w⟫ := by
    rw [inner_neg_right, mul_neg]
    exact neg_pos.2 hopp
  obtain ⟨δ, hδ, hmem, hm⟩ := (strictMonoOn_around_zero_mem_iff_same_sign hg_lip hu ha hb
    hv_mem hv_inner hmono hw_neg).1 hsame
  refine ⟨δ, hδ, fun t ht ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · have hnt : -t ∈ Ioo (-δ) δ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [neg_smul] using hmem (-t) hnt
  · have hnt : -t ∈ Ioo (-δ) δ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hns : -s ∈ Ioo (-δ) δ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa [neg_smul] using hm hnt hns (neg_lt_neg hst)

/-- Symmetric counterpart of `strictMonoOn_around_zero_iff_same_sign` when `t ↦ u (x + t • v)` is
strictly decreasing on `Icc a b` (`a < 0 < b`): `⟪g x, v⟫` and `⟪g x, w⟫` have the same sign if
and only if `t ↦ u (x + t • w)` is strictly decreasing around `0`. -/
theorem strictAntiOn_around_zero_iff_same_sign {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolution U g V u)
    {x v w : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hv_mem : ∀ t ∈ Icc a b, x + t • v ∈ V)
    (hv_inner : ∀ t ∈ Icc a b, ⟪g (x + t • v), v⟫ ≠ 0)
    (hanti : StrictAntiOn (fun t : ℝ ↦ u (x + t • v)) (Icc a b))
    (hw : ⟪g x, w⟫ ≠ 0) :
    0 < ⟪g x, v⟫ * ⟪g x, w⟫ ↔
      ∃ δ : ℝ, 0 < δ ∧ StrictAntiOn (fun t : ℝ ↦ u (x + t • w)) (Ioo (-δ) δ) := by
  have hmono_neg : StrictMonoOn (fun t : ℝ ↦ (-u) (x + t • v)) (Icc a b) :=
    fun s hs t ht hst ↦ neg_lt_neg (hanti hs ht hst)
  rw [strictMonoOn_around_zero_iff_same_sign hg_lip hu.neg ha hb hv_mem hv_inner hmono_neg hw]
  exact exists_congr fun δ ↦ and_congr_right fun _ ↦
    ⟨fun hm s hs t ht hst ↦ neg_lt_neg_iff.1 (hm hs ht hst),
     fun ha' s hs t ht hst ↦ neg_lt_neg (ha' hs ht hst)⟩

/-- Variant of `strictAntiOn_around_zero_iff_same_sign` bundling domain membership
`∀ t ∈ Ioo (-δ) δ, x + t • w ∈ V` alongside strict antitonicity on `Ioo (-δ) δ`. -/
theorem strictAntiOn_around_zero_mem_iff_same_sign {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolution U g V u)
    {x v w : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hv_mem : ∀ t ∈ Icc a b, x + t • v ∈ V)
    (hv_inner : ∀ t ∈ Icc a b, ⟪g (x + t • v), v⟫ ≠ 0)
    (hanti : StrictAntiOn (fun t : ℝ ↦ u (x + t • v)) (Icc a b))
    (hw : ⟪g x, w⟫ ≠ 0) :
    0 < ⟪g x, v⟫ * ⟪g x, w⟫ ↔
      ∃ δ : ℝ, 0 < δ ∧ (∀ t ∈ Ioo (-δ) δ, x + t • w ∈ V) ∧
        StrictAntiOn (fun t : ℝ ↦ u (x + t • w)) (Ioo (-δ) δ) := by
  have hmono_neg : StrictMonoOn (fun t : ℝ ↦ (-u) (x + t • v)) (Icc a b) :=
    fun s hs t ht hst ↦ neg_lt_neg (hanti hs ht hst)
  rw [strictMonoOn_around_zero_mem_iff_same_sign hg_lip hu.neg ha hb hv_mem hv_inner hmono_neg hw]
  exact exists_congr fun δ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hm s hs t ht hst ↦ neg_lt_neg_iff.1 (hm hs ht hst),
     fun ha' s hs t ht hst ↦ neg_lt_neg (ha' hs ht hst)⟩

/-- If `t ↦ u (x + t • v)` is strictly decreasing on `Icc a b` (`a < 0 < b`) and `⟪g x, w⟫` has
sign opposite to `⟪g x, v⟫`, then `t ↦ u (x + t • w)` stays in `V` and is strictly increasing on
some `Ioo (-δ) δ`. -/
theorem strictMonoOn_around_zero_of_opposite_sign {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolution U g V u)
    {x v w : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hv_mem : ∀ t ∈ Icc a b, x + t • v ∈ V)
    (hv_inner : ∀ t ∈ Icc a b, ⟪g (x + t • v), v⟫ ≠ 0)
    (hanti : StrictAntiOn (fun t : ℝ ↦ u (x + t • v)) (Icc a b))
    (hopp : ⟪g x, v⟫ * ⟪g x, w⟫ < 0) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t ∈ Ioo (-δ) δ, x + t • w ∈ V) ∧
      StrictMonoOn (fun t : ℝ ↦ u (x + t • w)) (Ioo (-δ) δ) := by
  have hmono_neg : StrictMonoOn (fun t : ℝ ↦ (-u) (x + t • v)) (Icc a b) :=
    fun s hs t ht hst ↦ neg_lt_neg (hanti hs ht hst)
  obtain ⟨δ, hδ, hmem, ha'⟩ := strictAntiOn_around_zero_of_opposite_sign hg_lip hu.neg ha hb
    hv_mem hv_inner hmono_neg hopp
  exact ⟨δ, hδ, hmem, fun s hs t ht hst ↦ neg_lt_neg_iff.1 (ha' hs ht hst)⟩

private theorem exists_symm_Icc_transverse {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hV : IsOpen V) (hVU : V ⊆ U)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) (hv : ⟪g x, v⟫ ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ t ∈ Icc (-ε) ε, x + t • v ∈ V) ∧
      ∀ t ∈ Icc (-ε) ε, ⟪g (x + t • v), v⟫ ≠ 0 := by
  let Ω := {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
    p.1 ∈ V ∧ ⟪g p.1, p.2⟫ ≠ 0}
  have hΩ : IsOpen Ω := isOpen_transverseDomain hg_lip hV hVU
  have hcont : Continuous (fun t : ℝ ↦ (x + t • v, v)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  have hnhds : (fun t : ℝ ↦ (x + t • v, v)) ⁻¹' Ω ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.tendsto.eventually (hΩ.mem_nhds (by simpa [Ω] using ⟨hx, hv⟩))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨r / 2, half_pos hr, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_ball : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hball ht_ball).1
  · have ht_ball : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hball ht_ball).2

private theorem isOpen_strictMonoOn_line_around_zero {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolution U g V u)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ x ∈ V, ⟪g x, v⟫ ≠ 0) :
    IsOpen {x ∈ V | ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun t ↦ u (x + t • v)) (Ioo (-δ) δ)} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨hxV, δ, hδ, hmono⟩
  obtain ⟨ε₁, hε₁, hmem₁, hinner₁⟩ :=
    exists_symm_Icc_transverse hg_lip hu.isOpen hu.subset hxV (hv x hxV)
  let ε : ℝ := min ε₁ (δ / 2)
  have hε : 0 < ε := lt_min hε₁ (half_pos hδ)
  have hsub₁ : Icc (-ε) ε ⊆ Icc (-ε₁) ε₁ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hsubδ : Icc (-ε) ε ⊆ Ioo (-δ) δ := fun t ht ↦
    ⟨by linarith [ht.1, min_le_right ε₁ (δ / 2)],
     by linarith [ht.2, min_le_right ε₁ (δ / 2)]⟩
  obtain ⟨W, hW_open, hxW, hWV, hW_prop⟩ :=
    exists_nhds_strictMonoOn_line_of_isNormalSolution hg_lip hu (by linarith)
      ⟨by linarith, by linarith⟩ (fun t ht ↦ hmem₁ t (hsub₁ ht))
      (fun t ht ↦ hinner₁ t (hsub₁ ht)) (hmono.mono hsubδ)
  exact ⟨W, fun y hy ↦ ⟨hWV hy, ε, hε, (hW_prop y hy).2.mono Ioo_subset_Icc_self⟩,
    hW_open, hxW⟩

/-- On a connected domain `V` where `⟪g x, v⟫ ≠ 0` for all `x ∈ V`, a normal solution `u` is
strictly increasing along `v` around `0` at some point of `V` if and only if it is strictly
increasing along `v` around `0` at every point of `V`. -/
theorem exists_strictMonoOn_line_iff_forall_of_isConnected {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolution U g V u)
    (hconn : IsConnected V) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ x ∈ V, ⟪g x, v⟫ ≠ 0) :
    (∃ x ∈ V, ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun t : ℝ ↦ u (x + t • v)) (Ioo (-δ) δ)) ↔
      ∀ x ∈ V, ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun t : ℝ ↦ u (x + t • v)) (Ioo (-δ) δ) := by
  constructor
  · rintro ⟨x₀, hx₀, δ₀, hδ₀, hmono₀⟩
    let U₁ := {x ∈ V | ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun t ↦ u (x + t • v)) (Ioo (-δ) δ)}
    let U₂ := {x ∈ V | ∃ δ : ℝ, 0 < δ ∧ StrictAntiOn (fun t : ℝ ↦ u (x + t • v)) (Ioo (-δ) δ)}
    have hU₁_open : IsOpen U₁ := isOpen_strictMonoOn_line_around_zero hg_lip hu hv
    have hU₂_open : IsOpen U₂ := by
      have hopen_neg := isOpen_strictMonoOn_line_around_zero hg_lip hu.neg hv
      have hset : {x ∈ V | ∃ δ : ℝ, 0 < δ ∧
          StrictMonoOn (fun t ↦ (-u) (x + t • v)) (Ioo (-δ) δ)} = U₂ := by
        ext x
        exact and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
          ⟨fun hm s hs t ht hst ↦ neg_lt_neg_iff.1 (hm hs ht hst),
           fun ha s hs t ht hst ↦ neg_lt_neg (ha hs ht hst)⟩
      rwa [hset] at hopen_neg
    have hcov : V ⊆ U₁ ∪ U₂ := by
      intro x hxV
      obtain ⟨ε, hε, hmem, hinner⟩ :=
        exists_symm_Icc_transverse hg_lip hu.isOpen hu.subset hxV (hv x hxV)
      rcases isMonotoneIntervalOn_iff.1
          (isMonotoneIntervalOn_line_of_isNormalSolution hu hmem hinner) with hm | ha
      · exact Or.inl ⟨hxV, ε, hε, hm.mono Ioo_subset_Icc_self⟩
      · exact Or.inr ⟨hxV, ε, hε, ha.mono Ioo_subset_Icc_self⟩
    have hdisj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      rintro x ⟨-, δ₁, hδ₁, hm⟩ ⟨-, δ₂, hδ₂, ha⟩
      let t : ℝ := min δ₁ δ₂ / 2
      have ht_pos : 0 < t := half_pos (lt_min hδ₁ hδ₂)
      have h1 : u x < u (x + t • v) := by
        simpa using hm ⟨neg_lt_zero.2 hδ₁, hδ₁⟩
          ⟨(neg_lt_zero.2 hδ₁).trans ht_pos,
            (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)⟩ ht_pos
      have h2 : u (x + t • v) < u x := by
        simpa using ha ⟨neg_lt_zero.2 hδ₂, hδ₂⟩
          ⟨(neg_lt_zero.2 hδ₂).trans ht_pos,
            (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)⟩ ht_pos
      exact lt_asymm h1 h2
    have hsubV : V ⊆ U₁ :=
      hconn.isPreconnected.subset_left_of_subset_union hU₁_open hU₂_open hdisj hcov
        ⟨x₀, hx₀, hx₀, δ₀, hδ₀, hmono₀⟩
    exact fun x hxV ↦ (hsubV hxV).2
  · intro h
    obtain ⟨x₀, hx₀⟩ := hconn.nonempty
    exact ⟨x₀, hx₀, h x₀ hx₀⟩

/-- Symmetric counterpart of `exists_strictMonoOn_line_iff_forall_of_isConnected` for strict
antitonicity along `v` around `0` across a connected domain `V`. -/
theorem exists_strictAntiOn_line_iff_forall_of_isConnected {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hu : IsNormalSolution U g V u)
    (hconn : IsConnected V) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ x ∈ V, ⟪g x, v⟫ ≠ 0) :
    (∃ x ∈ V, ∃ δ : ℝ, 0 < δ ∧ StrictAntiOn (fun t : ℝ ↦ u (x + t • v)) (Ioo (-δ) δ)) ↔
      ∀ x ∈ V, ∃ δ : ℝ, 0 < δ ∧ StrictAntiOn (fun t : ℝ ↦ u (x + t • v)) (Ioo (-δ) δ) := by
  have hiff := exists_strictMonoOn_line_iff_forall_of_isConnected hg_lip hu.neg hconn hv
  have hneg_equiv (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
      StrictAntiOn (fun t : ℝ ↦ u (x + t • v)) (Ioo (-δ) δ) ↔
        StrictMonoOn (fun t : ℝ ↦ (-u) (x + t • v)) (Ioo (-δ) δ) :=
    ⟨fun ha s hs t ht hst ↦ neg_lt_neg (ha hs ht hst),
     fun hm s hs t ht hst ↦ neg_lt_neg_iff.1 (hm hs ht hst)⟩
  constructor
  · rintro ⟨x, hx, δ, hδ, ha⟩
    have hall := hiff.1 ⟨x, hx, δ, hδ, (hneg_equiv x δ).1 ha⟩
    exact fun y hy ↦
      let ⟨δ', hδ', hm⟩ := hall y hy
      ⟨δ', hδ', (hneg_equiv y δ').2 hm⟩
  · intro hall
    have hall' : ∀ x ∈ V, ∃ δ : ℝ, 0 < δ ∧
        StrictMonoOn (fun t : ℝ ↦ (-u) (x + t • v)) (Ioo (-δ) δ) := fun x hx ↦
      let ⟨δ, hδ, ha⟩ := hall x hx
      ⟨δ, hδ, (hneg_equiv x δ).1 ha⟩
    obtain ⟨x, hx, δ, hδ, hm⟩ := hiff.2 hall'
    exact ⟨x, hx, δ, hδ, (hneg_equiv x δ).2 hm⟩

private theorem isOpen_strictMonoOn_along_field {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hu : IsNormalSolution U g V u) :
    IsOpen {y ∈ V | ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun t : ℝ ↦ u (y + t • g y)) (Ioo (-δ) δ)} := by
  rw [isOpen_iff_forall_mem_open]
  rintro y₀ ⟨hy₀V, δ₀, hδ₀, hmono₀⟩
  let v₀ := g y₀
  have hv₀_ne : v₀ ≠ 0 := hg0 y₀ (hu.subset hy₀V)
  have hv₀_pos : 0 < ⟪g y₀, v₀⟫ := real_inner_self_pos.2 hv₀_ne
  obtain ⟨ε₁, hε₁, hmem₁, hinner₁⟩ :=
    exists_symm_Icc_transverse hg_lip hu.isOpen hu.subset hy₀V hv₀_pos.ne'
  let ε : ℝ := min ε₁ (δ₀ / 2)
  have hε : 0 < ε := lt_min hε₁ (half_pos hδ₀)
  have hsub₁ : Icc (-ε) ε ⊆ Icc (-ε₁) ε₁ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hsubδ : Icc (-ε) ε ⊆ Ioo (-δ₀) δ₀ := fun t ht ↦
    ⟨by linarith [ht.1, min_le_right ε₁ (δ₀ / 2)],
     by linarith [ht.2, min_le_right ε₁ (δ₀ / 2)]⟩
  obtain ⟨W₁, hW₁_open, hy₀W₁, hW₁V, hW₁_prop⟩ :=
    exists_nhds_strictMonoOn_line_of_isNormalSolution hg_lip hu (by linarith)
      ⟨by linarith, by linarith⟩ (fun t ht ↦ hmem₁ t (hsub₁ ht))
      (fun t ht ↦ hinner₁ t (hsub₁ ht)) (hmono₀.mono hsubδ)
  have hg_cont : ContinuousOn (fun y ↦ ⟪g y, v₀⟫) W₁ :=
    ((hg_lip.continuousOn.mono (hW₁V.trans hu.subset)).inner continuousOn_const)
  let W := W₁ ∩ (fun y ↦ ⟪g y, v₀⟫) ⁻¹' Ioi 0
  have hW_open : IsOpen W := hg_cont.isOpen_inter_preimage hW₁_open isOpen_Ioi
  refine ⟨W, fun y hy ↦ ?_, hW_open, hy₀W₁, hv₀_pos⟩
  have hyV : y ∈ V := hW₁V hy.1
  have hgy_pos : 0 < ⟪g y, g y⟫ := real_inner_self_pos.2 (hg0 y (hu.subset hyV))
  have hprod_pos : 0 < ⟪g y, v₀⟫ * ⟪g y, g y⟫ := mul_pos hy.2 hgy_pos
  have hmono_y : StrictMonoOn (fun t : ℝ ↦ u (y + t • v₀)) (Ioo (-ε) ε) :=
    (hW₁_prop y hy.1).2.mono Ioo_subset_Icc_self
  exact ⟨hyV, (strictMonoOn_Ioo_iff_same_sign hg_lip hu hyV hy.2.ne' hgy_pos.ne' hε hmono_y).1
    hprod_pos⟩

/-- On a connected domain `V`, if a normal solution `u` is strictly increasing along
`t ↦ x + t • g x` around `0` at a single point `x ∈ V`, then it is strictly increasing along
`t ↦ y + t • g y` around `0` at every point `y ∈ V`. -/
theorem forall_strictMonoOn_along_field_of_exists {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hu : IsNormalSolution U g V u) (hconn : IsConnected V)
    (hex : ∃ x ∈ V, ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun t : ℝ ↦ u (x + t • g x)) (Ioo (-δ) δ)) :
    ∀ y ∈ V, ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun t : ℝ ↦ u (y + t • g y)) (Ioo (-δ) δ) := by
  obtain ⟨x₀, hx₀, δ₀, hδ₀, hmono₀⟩ := hex
  let V₁ := {y ∈ V | ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun t : ℝ ↦ u (y + t • g y)) (Ioo (-δ) δ)}
  let V₂ := {y ∈ V | ∃ δ : ℝ, 0 < δ ∧ StrictAntiOn (fun t : ℝ ↦ u (y + t • g y)) (Ioo (-δ) δ)}
  have hV₁_open : IsOpen V₁ := isOpen_strictMonoOn_along_field hg_lip hg0 hu
  have hV₂_open : IsOpen V₂ := by
    have hopen_neg := isOpen_strictMonoOn_along_field hg_lip hg0 hu.neg
    have hset : {y ∈ V | ∃ δ : ℝ, 0 < δ ∧
        StrictMonoOn (fun t : ℝ ↦ (-u) (y + t • g y)) (Ioo (-δ) δ)} = V₂ := by
      ext y
      exact and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
        ⟨fun hm s hs t ht hst ↦ neg_lt_neg_iff.1 (hm hs ht hst),
         fun ha s hs t ht hst ↦ neg_lt_neg (ha hs ht hst)⟩
    rwa [hset] at hopen_neg
  have hcov : V ⊆ V₁ ∪ V₂ := by
    intro y hyV
    have hgy_pos : 0 < ⟪g y, g y⟫ := real_inner_self_pos.2 (hg0 y (hu.subset hyV))
    obtain ⟨ε, hε, hmem, hinner⟩ :=
      exists_symm_Icc_transverse hg_lip hu.isOpen hu.subset hyV hgy_pos.ne'
    rcases isMonotoneIntervalOn_iff.1
        (isMonotoneIntervalOn_line_of_isNormalSolution hu hmem hinner) with hm | ha
    · exact Or.inl ⟨hyV, ε, hε, hm.mono Ioo_subset_Icc_self⟩
    · exact Or.inr ⟨hyV, ε, hε, ha.mono Ioo_subset_Icc_self⟩
  have hdisj : Disjoint V₁ V₂ := by
    rw [Set.disjoint_left]
    rintro y ⟨-, δ₁, hδ₁, hm⟩ ⟨-, δ₂, hδ₂, ha⟩
    let t : ℝ := min δ₁ δ₂ / 2
    have ht_pos : 0 < t := half_pos (lt_min hδ₁ hδ₂)
    have h1 : u y < u (y + t • g y) := by
      simpa using hm ⟨neg_lt_zero.2 hδ₁, hδ₁⟩
        ⟨(neg_lt_zero.2 hδ₁).trans ht_pos,
          (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)⟩ ht_pos
    have h2 : u (y + t • g y) < u y := by
      simpa using ha ⟨neg_lt_zero.2 hδ₂, hδ₂⟩
        ⟨(neg_lt_zero.2 hδ₂).trans ht_pos,
          (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)⟩ ht_pos
    exact lt_asymm h1 h2
  have hsubV : V ⊆ V₁ :=
    hconn.isPreconnected.subset_left_of_subset_union hV₁_open hV₂_open hdisj hcov
      ⟨x₀, hx₀, hx₀, δ₀, hδ₀, hmono₀⟩
  exact fun y hyV ↦ (hsubV hyV).2

/-- A normal solution `u` on a connected domain `V` that is strictly increasing along `g x` around
`0` at a single point `x ∈ V` is a regular solution on `V`. -/
theorem isRegularSolution_of_exists_strictMonoOn_along_field {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hu : IsNormalSolution U g V u) (hconn : IsConnected V)
    (hex : ∃ x ∈ V, ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun t : ℝ ↦ u (x + t • g x)) (Ioo (-δ) δ)) :
    IsRegularSolution U g V u :=
  isRegularSolution_iff.2
    ⟨hu, hconn, forall_strictMonoOn_along_field_of_exists hg_lip hg0 hu hconn hex⟩

end DirectionalMonotonicity

/-! ### 3. Regular-Solution Dichotomy and Local Directional Helpers -/

section RegularSolutions

/-- For any normal solution `u` defined on a connected open subset `V ⊆ U` for a locally Lipschitz
nowhere-vanishing vector field `g` on `U`, either `u` or `-u` is a regular solution on `V`. -/
theorem isRegularSolution_or_neg {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hu : IsNormalSolution U g V u) (hconn : IsConnected V) :
    IsRegularSolution U g V u ∨ IsRegularSolution U g V (-u) := by
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hg_pos : 0 < ⟪g x₀, g x₀⟫ := real_inner_self_pos.2 (hg0 x₀ (hu.subset hx₀))
  obtain ⟨ε, hε, hmem, hinner⟩ :=
    exists_symm_Icc_transverse hg_lip hu.isOpen hu.subset hx₀ hg_pos.ne'
  rcases isMonotoneIntervalOn_iff.1
      (isMonotoneIntervalOn_line_of_isNormalSolution hu hmem hinner) with hm | ha
  · exact Or.inl <| isRegularSolution_of_exists_strictMonoOn_along_field hg_lip hg0 hu hconn
      ⟨x₀, hx₀, ε, hε, hm.mono Ioo_subset_Icc_self⟩
  · refine Or.inr <| isRegularSolution_of_exists_strictMonoOn_along_field hg_lip hg0 hu.neg hconn
      ⟨x₀, hx₀, ε, hε, ?_⟩
    exact fun s hs t ht hst ↦ neg_lt_neg (ha (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hst)

/-- For a regular solution `u` on `V` and `x ∈ V`, moving backward along `-g x` for sufficiently
small `t > 0` stays in `V` and strictly decreases `u`. -/
theorem IsRegularSolution.eventually_lt_sub_smul_field {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsRegularSolution U g V u) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x - t • g x ∈ V ∧ u (x - t • g x) < u x := by
  rcases isRegularSolution_iff.1 h with ⟨hu, -, hreg⟩
  obtain ⟨δ, hδ, hmono⟩ := hreg x hx
  have hcont : Continuous (fun t : ℝ ↦ x - t • g x) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hevV : ∀ᶠ t in 𝓝 (0 : ℝ), x - t • g x ∈ V :=
    hcont.continuousAt.tendsto.eventually (hu.isOpen.mem_nhds (by simpa using hx))
  have hevδ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) δ := Ioo_mem_nhdsGT hδ
  filter_upwards [hevV.filter_mono nhdsWithin_le_nhds, hevδ] with t htV htδ
  refine ⟨htV, ?_⟩
  have hlt := hmono ⟨neg_lt_neg htδ.2, (neg_lt_zero.2 htδ.1).trans hδ⟩ ⟨neg_lt_zero.2 hδ, hδ⟩
    (neg_lt_zero.2 htδ.1)
  simpa [sub_eq_add_neg, neg_smul] using hlt

/-- For a regular solution `u` on `V` and `x ∈ V`, moving forward along `g x` for sufficiently
small `t > 0` stays in `V` and strictly increases `u`. -/
theorem IsRegularSolution.eventually_lt_add_smul_field {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsRegularSolution U g V u) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • g x ∈ V ∧ u x < u (x + t • g x) := by
  rcases isRegularSolution_iff.1 h with ⟨hu, -, hreg⟩
  obtain ⟨δ, hδ, hmono⟩ := hreg x hx
  have hcont : Continuous (fun t : ℝ ↦ x + t • g x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hevV : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • g x ∈ V :=
    hcont.continuousAt.tendsto.eventually (hu.isOpen.mem_nhds (by simpa using hx))
  have hevδ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) δ := Ioo_mem_nhdsGT hδ
  filter_upwards [hevV.filter_mono nhdsWithin_le_nhds, hevδ] with t htV htδ
  refine ⟨htV, ?_⟩
  have hlt := hmono ⟨neg_lt_zero.2 hδ, hδ⟩ ⟨(neg_lt_zero.2 hδ).trans htδ.1, htδ.2⟩ htδ.1
  simpa using hlt

/-- For a regular solution `u` on `V`, `x ∈ V`, and any direction `w` with `0 < ⟪g x, w⟫`, the
restriction `t ↦ u (x + t • w)` stays in `V` and is strictly increasing on `Ioo (-δ) δ` for some
`δ > 0`. -/
theorem IsRegularSolution.strictMonoOn_around_zero_of_inner_pos {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsRegularSolution U g V u) (hg_lip : LocallyLipschitzOn U g)
    (hg0 : ∀ x ∈ U, g x ≠ 0) {x w : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ V) (hw : 0 < ⟪g x, w⟫) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t ∈ Ioo (-δ) δ, x + t • w ∈ V) ∧
      StrictMonoOn (fun t : ℝ ↦ u (x + t • w)) (Ioo (-δ) δ) := by
  rcases isRegularSolution_iff.1 h with ⟨hu, -, hreg⟩
  obtain ⟨δ₀, hδ₀, hmono₀⟩ := hreg x hx
  have hgx_pos : 0 < ⟪g x, g x⟫ := real_inner_self_pos.2 (hg0 x (hu.subset hx))
  exact exists_Ioo_strictMonoOn_of_same_sign hg_lip hu hx hδ₀ hmono₀ (mul_pos hgx_pos hw)

/-- For a regular solution `u` on `V`, `x ∈ V`, and any direction `w` with `⟪g x, w⟫ < 0`, the
restriction `t ↦ u (x + t • w)` stays in `V` and is strictly decreasing on `Ioo (-δ) δ` for some
`δ > 0`. -/
theorem IsRegularSolution.strictAntiOn_around_zero_of_inner_neg {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsRegularSolution U g V u) (hg_lip : LocallyLipschitzOn U g)
    (hg0 : ∀ x ∈ U, g x ≠ 0) {x w : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ V) (hw : ⟪g x, w⟫ < 0) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t ∈ Ioo (-δ) δ, x + t • w ∈ V) ∧
      StrictAntiOn (fun t : ℝ ↦ u (x + t • w)) (Ioo (-δ) δ) := by
  have hw_neg : 0 < ⟪g x, -w⟫ := by
    rw [inner_neg_right]
    exact neg_pos.2 hw
  obtain ⟨δ, hδ, hmem, hm⟩ := h.strictMonoOn_around_zero_of_inner_pos hg_lip hg0 hx hw_neg
  refine ⟨δ, hδ, fun t ht ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · have hnt : -t ∈ Ioo (-δ) δ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [neg_smul] using hmem (-t) hnt
  · have hnt : -t ∈ Ioo (-δ) δ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hns : -s ∈ Ioo (-δ) δ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa [neg_smul] using hm hnt hns (neg_lt_neg hst)

end RegularSolutions

end TotalDiffEq

end Papers.arxiv_2512_24218
