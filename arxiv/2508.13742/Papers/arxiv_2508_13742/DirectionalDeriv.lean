/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Agler, Connor Evans, Zinaida Lykova, N.
   J. Young, "Boundary behavior of functions in the Schur-Agler class of the polydisc",
   arXiv:2508.13742, https://arxiv.org/abs/2508.13742. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13742.DesingularizedModel
public import Papers.arxiv_2508_13742.DirectionalDerivCore
public import Papers.arxiv_2508_13742.TridiscModel

import PaperLib.Analysis.OperatorDilation.SchurAglerRealization

/-!
# Directional Derivatives at Carapoints and Tridisc `Example 10.2 (4)`

Formalizes the main directional-derivative theorem at carapoints on `𝕋^d`
(Theorems 1.14–1.15 and 9.1, `\label{dir-derivative-tau-intro}` / `\label{directionalderivtheorem}`)
and part `(4)` of Example 10.2 from Agler--Evans--Lykova--Young,
*Boundary behavior of functions in the Schur-Agler class of the polydisc* (`arXiv:2508.13742v2`),
all under standard Lean axioms:

* `directionalDeriv_of_isCarapoint`: for `φ ∈ SA_d` and any carapoint `τ ∈ 𝕋^d`, there exist
  unimodular `ω = ntlim φ τ`, a holomorphic slope function `h : posHalfSpace τ → ℂ` with
  `0 ≤ (-h z).re` (`0 < (-h z).re` iff `φ` is non-constant on `polydisc d`),
  `h τ = -juliaLiminf φ τ`, `HasDirDeriv φ τ (-δ) ω (ω * h δ)` for all `δ ∈ posHalfSpace τ`,
  and a desingularized generalized model `(M, gm, uτ)` with positive partition `Y`,
  `gm.I = desingInnerOp Y τ`, and `h = slopeFn Y τ uτ`.
* `isDirectionallyDifferentiableAt_of_isCarapoint`: directional differentiability of `φ` at `τ`
  (Theorem 1.14).
* `hasDirDeriv_phi3_one`, `isCarapoint_phi3_one`, `juliaLiminf_phi3_one`, `hasNTLimit_phi3_one`,
  `isBPointOfModel_phi3AglerDecomp`, `not_isCPointOfModel_phi3AglerDecomp`, and
  `phi3_directionalDeriv_at_one`: complete formalization of Example 10.2 (4) for Knese's `φ₃`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TopologicalSpace ContinuousLinearMap OperatorDilation

namespace Papers.arxiv_2508_13742

universe u

/-! ### Main Directional-Derivative Theorem -/

/-- **Main directional-derivative theorem (Theorems 1.15 and 9.1, sharpened against unimodular
constants):** if `φ ∈ SA_d` and
`τ ∈ 𝕋^d` is a carapoint of `φ`, then `φ` has a unimodular non-tangential limit `ω` at `τ` and a
holomorphic slope function `h` on `posHalfSpace τ` satisfying `0 ≤ (-h z).re` everywhere (with
strict positivity `0 < (-h z).re` on `posHalfSpace τ` if and only if `φ` is non-constant on
`polydisc d`), `h τ = -(juliaLiminf φ τ).toReal`, and directional derivative `ω * h δ` in every
inward direction `-δ` (`δ ∈ posHalfSpace τ`). Moreover, `h = slopeFn Y τ uτ` for some positive
partition `Y` and desingularized model `(M, gm)` of `φ` relative to `τ` with
`gm.I = desingInnerOp Y τ` and `HasNTLimit gm.u τ uτ`. -/
theorem directionalDeriv_of_isCarapoint {d : ℕ} {φ : (Fin d → ℂ) → ℂ} (hφ : IsSchurAgler.{u} φ)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hcara : IsCarapoint φ τ) :
    ∃ (ω : ℂ) (h : (Fin d → ℂ) → ℂ),
      ‖ω‖ = 1 ∧ HasNTLimit φ τ ω ∧
      DifferentiableOn ℂ h (posHalfSpace τ) ∧
      (∀ z ∈ posHalfSpace τ, 0 ≤ (-h z).re) ∧
      ((¬ ∃ c : ℂ, ∀ z ∈ polydisc d, φ z = c) ↔ ∀ z ∈ posHalfSpace τ, 0 < (-h z).re) ∧
      h τ = -((juliaLiminf φ τ).toReal : ℂ) ∧
      (∀ δ ∈ posHalfSpace τ, HasDirDeriv φ τ (-δ) ω (ω * h δ)) ∧
      IsDirectionallyDifferentiableAt φ τ ω ∧
      ∃ (M : Type) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℂ M) (_ : CompleteSpace M)
        (_ : SeparableSpace M) (_ : Nontrivial M)
        (Y : Fin d → (M →L[ℂ] M)) (_ : IsPositivePartition Y)
        (gm : GeneralizedModel φ M) (uτ : M),
        gm.I = desingInnerOp Y τ ∧
        IsDesingularizedModel gm τ ∧
        HasNTLimit gm.u τ uτ ∧
        h = slopeFn Y τ uτ := by
  obtain ⟨M, _, _, _, _, _, Y, hY, gm, _, hI, hdes, _⟩ :=
    exists_desingularized_unitaryRealization hφ hτ hcara
  obtain ⟨_, uτ, huτ⟩ := isCPointOfModel_iff.mp (isDesingularizedModel_iff.mp hdes).1
  obtain ⟨ω, hω1, hω⟩ := exists_ntLimit_of_isBPoint hφ (isCarapoint_iff_isBPoint.mp hcara)
  obtain ⟨hdiff, hnn, hnc_iff, hpos, _, hself, hdir, hdd⟩ :=
    directionalDeriv_of_desingularizedModel hφ hτ hcara gm hY (fun z _ ↦ by rw [hI]) huτ hω1 hω
  refine ⟨ω, slopeFn Y τ uτ, hω1, hω, hdiff, hnn, ?_, hself, hdir, hdd,
    M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Y, hY, gm, uτ, hI, hdes, huτ, rfl⟩
  refine ⟨fun hnc ↦ hpos (hnc_iff.mp hnc), fun hforall ↦ hnc_iff.mpr fun hu0 ↦ ?_⟩
  have hlt : 0 < (-slopeFn Y τ uτ τ).re := hforall τ (self_mem_posHalfSpace hτ)
  rw [hu0, slopeFn_apply, inner_zero_left, neg_zero, neg_zero, zero_re] at hlt
  exact lt_irrefl 0 hlt

/-- **Theorem 1.14:** Every Schur--Agler function `φ` is directionally differentiable at every
carapoint `τ ∈ 𝕋^d`. -/
theorem isDirectionallyDifferentiableAt_of_isCarapoint {d : ℕ} {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsSchurAgler.{u} φ) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hcara : IsCarapoint φ τ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ HasNTLimit φ τ ω ∧ IsDirectionallyDifferentiableAt φ τ ω := by
  obtain ⟨ω, _, hω1, hω, _, _, _, _, _, hdd, _⟩ := directionalDeriv_of_isCarapoint hφ hτ hcara
  exact ⟨ω, hω1, hω, hdd⟩

/-! ### Example 10.2 (4): Knese's `φ₃` at `τ = (1, 1, 1)` -/

private lemma one_mem_torus_three : (1 : Fin 3 → ℂ) ∈ distinguishedTorus 3 :=
  mem_distinguishedTorus.mpr fun _ ↦ norm_one

private lemma one_mem_boundary_three : (1 : Fin 3 → ℂ) ∈ polydiscBoundary 3 :=
  distinguishedTorus_subset_polydiscBoundary (by decide : 0 < 3) one_mem_torus_three

private lemma elemSym1_ne_zero_of_mem_posHalfSpace {δ : Fin 3 → ℂ}
    (hδ : δ ∈ posHalfSpace (1 : Fin 3 → ℂ)) : elemSym1 δ ≠ 0 := by
  have hj : ∀ j : Fin 3, 0 < (δ j).re := fun j ↦ by
    simpa only [Pi.one_apply, star_one, mul_one] using mem_posHalfSpace.mp hδ j
  have hre : 0 < (elemSym1 δ).re := by
    rw [elemSym1_def, add_re, add_re]; linarith [hj 0, hj 1, hj 2]
  intro h0; rw [h0, zero_re] at hre; exact lt_irrefl 0 hre

/-- **Example 10.2 (4) directional derivative (`example.tex:137-146`)**: at `τ = (1, 1, 1)` with
boundary value `-1`, the directional derivative of `phi3` along every inward ray `t ↦ 1 - t δ`
(`δ ∈ posHalfSpace 1`) is `2 * elemSym2 δ / elemSym1 δ`. -/
theorem hasDirDeriv_phi3_one {δ : Fin 3 → ℂ} (hδ : δ ∈ posHalfSpace (1 : Fin 3 → ℂ)) :
    HasDirDeriv phi3 1 (-δ) (-1) (2 * elemSym2 δ / elemSym1 δ) := by
  have hne : elemSym1 δ ≠ 0 := elemSym1_ne_zero_of_mem_posHalfSpace hδ
  rw [hasDirDeriv_iff]
  have hlim : Tendsto (fun t : ℝ ↦
      2 * elemSym2 δ / elemSym1 δ - (t : ℂ) * (3 * elemSym3 δ / elemSym1 δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * elemSym2 δ / elemSym1 δ)) := by
    simpa using tendsto_const_nhds.sub
      (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const
        (3 * elemSym3 δ / elemSym1 δ))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [phi3_eq]; simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, Pi.neg_apply, smul_eq_mul]
  have hden_eq : (3 : ℂ) - (1 + (t : ℂ) * -δ 0) - (1 + (t : ℂ) * -δ 1) - (1 + (t : ℂ) * -δ 2) =
      (t : ℂ) * elemSym1 δ := by
    rw [elemSym1_def]; ring
  rw [hden_eq, elemSym1_def, elemSym2_def, elemSym3_def]
  rw [elemSym1_def] at hne
  field_simp [htc, hne]
  ring

/-- `(1, 1, 1)` is a carapoint for Knese's tridisc function `phi3`. -/
theorem isCarapoint_phi3_one : IsCarapoint phi3 (1 : Fin 3 → ℂ) := by
  let h : (Fin 3 → ℂ) → ℂ := fun δ ↦ -(2 * elemSym2 δ / elemSym1 δ)
  have hdir : ∀ δ ∈ posHalfSpace (1 : Fin 3 → ℂ), HasDirDeriv phi3 1 (-δ) (-1) ((-1) * h δ) :=
    fun δ hδ ↦ by simpa [h] using hasDirDeriv_phi3_one hδ
  exact (juliaLiminf_eq_of_exists_slopeFn phi3AglerDecomp.isSchurAgler.{0} (by decide)
    one_mem_torus_three (by simp) hdir).1

/-- **Example 10.2 (4) Julia limit (`example.tex:137-146`)**: `juliaLiminf phi3 (1, 1, 1) = 2`. -/
theorem juliaLiminf_phi3_one : juliaLiminf phi3 (1 : Fin 3 → ℂ) = (2 : EReal) := by
  let h : (Fin 3 → ℂ) → ℂ := fun δ ↦ -(2 * elemSym2 δ / elemSym1 δ)
  have hdir : ∀ δ ∈ posHalfSpace (1 : Fin 3 → ℂ), HasDirDeriv phi3 1 (-δ) (-1) ((-1) * h δ) :=
    fun δ hδ ↦ by simpa [h] using hasDirDeriv_phi3_one hδ
  have hlim := (juliaLiminf_eq_of_exists_slopeFn phi3AglerDecomp.isSchurAgler.{0} (by decide)
    one_mem_torus_three (by simp) hdir).2.1
  have hval : (-h 1).re = 2 := by
    simp only [h, neg_neg, elemSym2_def, elemSym1_def, Pi.one_apply, mul_one]
    norm_num
  rwa [hval] at hlim

/-- **Example 10.2 (4) non-tangential limit (`example.tex:137-146`)**: `phi3` has non-tangential
limit `-1` at `(1, 1, 1)`. -/
theorem hasNTLimit_phi3_one : HasNTLimit phi3 (1 : Fin 3 → ℂ) (-1 : ℂ) := by
  obtain ⟨ω, _, hω⟩ := exists_ntLimit_of_isBPoint phi3AglerDecomp.isSchurAgler.{0}
    (isCarapoint_iff_isBPoint.mp isCarapoint_phi3_one)
  have hrad : Tendsto (fun r : ℝ ↦ phi3 ((r : ℂ) • (1 : Fin 3 → ℂ))) (𝓝[<] 1) (𝓝 ω) := by
    refine (hasNTLimit_iff.mp hω _ (isNTApproach_radial one_mem_boundary_three)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).smul_const
        (1 : Fin 3 → ℂ)
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact ⟨r, hr, rfl⟩
  have hω_eq : ω = -1 := tendsto_nhds_unique hrad tendsto_phi3_radial_one
  exact hω_eq ▸ hω

/-- `(1, 1, 1)` is a `B`-point of the `9`-dimensional Agler model `phi3AglerDecomp`. -/
theorem isBPointOfModel_phi3AglerDecomp : IsBPointOfModel phi3AglerDecomp (1 : Fin 3 → ℂ) :=
  isBPointOfModel_of_isBPoint phi3AglerDecomp (isCarapoint_iff_isBPoint.mp isCarapoint_phi3_one)

/-- `(1, 1, 1)` is **not** a `C`-point of the `9`-dimensional Agler model `phi3AglerDecomp`, even
though `(1, 1, 1)` is a carapoint of `phi3` (`model.tex:2`, `example.tex`). -/
theorem not_isCPointOfModel_phi3AglerDecomp :
    ¬ IsCPointOfModel (PolydiscAglerDecomp.toGeneralizedModel phi3AglerDecomp) (1 : Fin 3 → ℂ) := by
  intro hC
  obtain ⟨_, uτ, huτ⟩ := isCPointOfModel_iff.mp hC
  obtain ⟨γ₁, γ₂, x₁, x₂, hbd, hγ₁, hγ₂, hv₁, hv₂, hne⟩ :=
    exists_distinct_nontangential_limits_phi3ModelVec
  have hS : ∀ (γ : ℝ → Fin 3 → ℂ) (x : TridiscModelSpace),
      (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), γ t ∈ polydisc 3 ∧ ‖γ t - 1‖ ≤ 2 * (1 - ‖γ t‖)) →
      Tendsto γ (𝓝[>] 0) (𝓝 1) → Tendsto (phi3ModelVec ∘ γ) (𝓝[>] 0) (𝓝 x) → uτ = x := by
    intro γ x hγ_nt hγ_lim hv_lim
    let S : Set (Fin 3 → ℂ) := γ '' Set.Ioo (0 : ℝ) (1 / 2)
    have hS_nt : IsNTApproach S 1 := by
      refine isNTApproach_iff.mpr
        ⟨fun _ ⟨t, ht, h⟩ ↦ h ▸ (hγ_nt t ht).1, mem_closure_of_tendsto hγ_lim ?_,
          2, by norm_num, fun _ ⟨t, ht, h⟩ ↦ h ▸ (hγ_nt t ht).2⟩
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      exact ⟨t, ht, rfl⟩
    have hcomp : Tendsto (phi3ModelVec ∘ γ) (𝓝[>] 0) (𝓝 uτ) := by
      have hu := hasNTLimit_iff.mp huτ S hS_nt
      rw [PolydiscAglerDecomp.toGeneralizedModel_u, phi3AglerDecomp_v] at hu
      refine hu.comp (tendsto_nhdsWithin_iff.mpr ⟨hγ_lim, ?_⟩)
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      exact ⟨t, ht, rfl⟩
    exact tendsto_nhds_unique hcomp hv_lim
  have hx₁ : uτ = x₁ := hS γ₁ x₁ (fun t ht ↦ ⟨(hbd t ht).1, (hbd t ht).2.2.1⟩) hγ₁ hv₁
  have hx₂ : uτ = x₂ := hS γ₂ x₂ (fun t ht ↦ ⟨(hbd t ht).2.1, (hbd t ht).2.2.2⟩) hγ₂ hv₂
  exact hne (hx₁.symm.trans hx₂)

/-- **Example 10.2 (4) summary:** at `τ = (1, 1, 1)`, Knese's `φ₃`
has a carapoint with Julia limit `2` and non-tangential limit `-1`, is directionally differentiable
with explicit slope `2 e₂(δ) / e₁(δ)` along `-δ` for `δ ∈ posHalfSpace 1`, and its `9`-dimensional
Agler model `(ℂ⁹, v₃)` has `(1, 1, 1)` as a `B`-point of model that is **not** a `C`-point of
model. -/
theorem phi3_directionalDeriv_at_one :
    IsCarapoint phi3 (1 : Fin 3 → ℂ) ∧
    juliaLiminf phi3 (1 : Fin 3 → ℂ) = (2 : EReal) ∧
    HasNTLimit phi3 (1 : Fin 3 → ℂ) (-1 : ℂ) ∧
    (∀ δ ∈ posHalfSpace (1 : Fin 3 → ℂ),
      HasDirDeriv phi3 1 (-δ) (-1) (2 * elemSym2 δ / elemSym1 δ)) ∧
    IsDirectionallyDifferentiableAt phi3 1 (-1) ∧
    IsBPointOfModel phi3AglerDecomp (1 : Fin 3 → ℂ) ∧
    ¬ IsCPointOfModel (PolydiscAglerDecomp.toGeneralizedModel phi3AglerDecomp) (1 : Fin 3 → ℂ) :=
  ⟨isCarapoint_phi3_one, juliaLiminf_phi3_one, hasNTLimit_phi3_one, fun _ hδ ↦
      hasDirDeriv_phi3_one hδ,
    isDirectionallyDifferentiableAt_iff.mpr fun δ hδ ↦
      ⟨2 * elemSym2 (-δ) / elemSym1 (-δ), by simpa using hasDirDeriv_phi3_one hδ⟩,
    isBPointOfModel_phi3AglerDecomp, not_isCPointOfModel_phi3AglerDecomp⟩

end Papers.arxiv_2508_13742
