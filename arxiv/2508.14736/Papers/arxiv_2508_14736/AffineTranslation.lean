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

public import Papers.arxiv_2508_14736.EnergySetup
public import Papers.arxiv_2508_14736.AffineScaling

import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Affine Functions in `W^{1,2}` and Affine-Translation Invariance

This module formalizes affine-translation invariance in Section 2.2 ("Scaling") of *Borderline
regularity in singular free boundary problems* (`arXiv:2508.14736v1`, `ASTU4-FINAL.tex`), under
standard Lean axioms. On any bounded open domain `Ω ⊆ ℝ^{n + 1}`, we represent an affine function
`ℓ(x) = c₀ + ⟪p, x⟫_ℝ` as an element of `W^{1,2}(Ω)` (`Papers.«arxiv-2508.14736».affineW1p`),
prove that subtracting `ℓ` preserves global and local energy minimizers up to shifting the
potential argument, and combine affine translation with `rescaleW1p` to obtain the rescaled
minimizer characterization (`\label{equation for rescaled function}`).

## Main declarations

* `Papers.«arxiv-2508.14736».affineW1p`,
  `Papers.«arxiv-2508.14736».affineW1p_def`,
  `Papers.«arxiv-2508.14736».value_affineW1p_ae`,
  `Papers.«arxiv-2508.14736».gradient_affineW1p_ae`,
  `Papers.«arxiv-2508.14736».restrictL_affineW1p`: affine functions `x ↦ c₀ + ⟪p, x⟫_ℝ` in
  `W^{1,2}(Ω)` on bounded open sets and compatibility with restriction.
* `Papers.«arxiv-2508.14736».integral_norm_gradient_add_const_sq`: expansion of
  `∫_Ω ‖∇w‖²` when `∇w = ∇u + p` almost everywhere on `Ω`.
* `Papers.«arxiv-2508.14736».isEnergyMinimizer_sub_affineW1p_iff`,
  `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_sub_affineW1p_iff`: affine-translation
  invariance for global and local energy minimizers (`\eqref{HongKong}`).
* `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_affineSubRescale_iff`,
  `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_affineSubRescale_zero_iff`,
  `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_affineSubRescale_restrictL`: combined affine
  translation and ball rescaling for local energy minimizers (`\label{equation for rescaled
  function}`).

## Source correspondence

Corresponds to Section 2.2, Lemma 2.1 (`\label{equation for rescaled function}`) and
`\eqref{HongKong}` of `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`).

## Formalization notes

* In `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`, Section 2.2, line 246, Lemma 2.1,
  `\label{equation for rescaled function}`), the rescaled potential is written with `\ell(ax)` as
  `σ_*(x, t) = b^{-2} a^2 σ(x₀ + a x, b t + ℓ(a x))` instead of `\ell(x_0 + ax)`. Because
  `v(x) = (u - ℓ)(x₀ + a x) / b` satisfies `u(x₀ + a x) = b v(x) + ℓ(x₀ + a x)`, the shifted
  argument `ℓ(x₀ + a • x)` holds for general centers `x₀`
  (`isLocalEnergyMinimizer_affineSubRescale_iff`), coinciding with `ℓ(a • x)` at `x₀ = 0`
  (`isLocalEnergyMinimizer_affineSubRescale_zero_iff`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

section AffineTranslation

variable {n : ℕ}

/-! ### Affine functions in `W^{1,2}(Ω)` -/

/-- The affine function `x ↦ c₀ + ⟪p, x⟫_ℝ` as an element of `W^{1,2}(Ω)` on a bounded open set
`Ω`. -/
def affineW1p (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (c₀ : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) : W1p volume Omega 2 :=
  let _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  W1p.const c₀ +
    (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2) hΩ
      (innerSL ℝ p)).choose

/-- Defining formula of `affineW1p`. -/
theorem affineW1p_def (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (c₀ : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    affineW1p Omega hΩ c₀ p =
      let _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
        isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
      W1p.const c₀ +
        (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2) hΩ
          (innerSL ℝ p)).choose := by rfl

/-- Almost everywhere on `Ω`, the value of `affineW1p Omega hΩ c₀ p` is `c₀ + ⟪p, x⟫_ℝ`. -/
theorem value_affineW1p_ae (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (c₀ : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    W1p.value (affineW1p Omega hΩ c₀ p)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun x ↦ c₀ + ⟪p, x⟫_ℝ := by
  let _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hspec := (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2) hΩ
    (innerSL ℝ p)).choose_spec
  rw [affineW1p_def]
  have hc : (W1p.value (W1p.const c₀ : W1p volume Omega 2) :
      EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun _ ↦ c₀ := by
    rw [W1p.value_const]
    exact Lp.coeFn_const 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) c₀
  filter_upwards [W1p.value_add_ae (W1p.const c₀ : W1p volume Omega 2) _, hc, hspec.1]
    with x hadd hconst hlin
  rw [hadd, Pi.add_apply, hconst, hlin, innerSL_apply_apply]

/-- Almost everywhere on `Ω`, the weak gradient of `affineW1p Omega hΩ c₀ p` is the constant
vector `p`. -/
theorem gradient_affineW1p_ae (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (c₀ : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    W1p.gradient (affineW1p Omega hΩ c₀ p)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun _ ↦ p := by
  let _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hspec := (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2) hΩ
    (innerSL ℝ p)).choose_spec
  rw [affineW1p_def, W1p.gradient_add, W1p.gradient_const, zero_add]
  filter_upwards [hspec.2] with x hx
  rw [hx]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm_apply_apply p

/-- Restricting `affineW1p` to an open subset `U ≤ Ω` gives `affineW1p` on `U`. -/
theorem restrictL_affineW1p {Omega U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU : U ≤ Omega)
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (c₀ : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    W1p.restrictL hU (affineW1p Omega hΩ c₀ p) =
      affineW1p U (hΩ.subset (SetLike.coe_subset_coe.2 hU)) c₀ p := by
  refine W1p.ext_value (Lp.ext ?_)
  have hres := W1p.value_restrictL_ae hU (affineW1p Omega hΩ c₀ p)
  have hΩ_val := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU)
    (value_affineW1p_ae Omega hΩ c₀ p)
  have hU_val := value_affineW1p_ae U (hΩ.subset (SetLike.coe_subset_coe.2 hU)) c₀ p
  filter_upwards [hres, hΩ_val, hU_val] with x h1 h2 h3
  rw [h1, h2, h3]

/-! ### Dirichlet energy expansion and affine-translation invariance -/

/-- Expanding the squared `L²` norm of `∇w` when `∇w = ∇u + p` almost everywhere on a bounded
open set `Ω`. -/
theorem integral_norm_gradient_add_const_sq
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (p : EuclideanSpace ℝ (Fin (n + 1))) {u w : W1p volume Omega 2}
    (hw : W1p.gradient w
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun x ↦ W1p.gradient u x + p) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient w x‖ ^ 2) =
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient u x‖ ^ 2) +
        2 * (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ⟪W1p.gradient u x, p⟫_ℝ) +
        (∫ _x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖p‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hcongr :
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient w x‖ ^ 2) =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          (‖W1p.gradient u x‖ ^ 2 + 2 * ⟪W1p.gradient u x, p⟫_ℝ + ‖p‖ ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [hw] with x hx
    rw [hx, norm_add_sq_real]
  have h1 : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ 2)
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
    integrable_norm_gradient_sq u
  have h2 : IntegrableOn (fun x ↦ 2 * ⟪W1p.gradient u x, p⟫_ℝ)
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
    (((Lp.memLp (W1p.gradient u)).inner_const p).integrable one_le_two).const_mul 2
  have h12 : IntegrableOn
      (fun x ↦ ‖W1p.gradient u x‖ ^ 2 + 2 * ⟪W1p.gradient u x, p⟫_ℝ)
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
    h1.add h2
  have h3 : IntegrableOn (fun _x ↦ ‖p‖ ^ 2)
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
    integrable_const _
  rw [hcongr, integral_add h12 h3, integral_add h1 h2, integral_const_mul]

/-- Comparing Dirichlet energies after shifting by an affine function `ℓ(x) = c₀ + ⟪p, x⟫_ℝ`:
for any bounded open `Ω` and `v, w ∈ W^{1,2}(Ω)` with `w - v ∈ W^{1,2}_0(Ω)`, the cross term
`∫_Ω ⟪∇(w - v), p⟫` vanishes, so `∫_Ω |∇(w + ℓ)|² - ∫_Ω |∇(v + ℓ)|² = ∫_Ω |∇w|² - ∫_Ω |∇v|²`. -/
private theorem dirichletEnergy_add_affine_sub_eq
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (c₀ : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1)))
    {v w : W1p volume Omega 2} (hwv : w - v ∈ w1p0Submodule volume Omega 2) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ‖W1p.gradient (w + affineW1p Omega hΩ c₀ p) x‖ ^ 2) -
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ‖W1p.gradient (v + affineW1p Omega hΩ c₀ p) x‖ ^ 2) =
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient w x‖ ^ 2) -
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient v x‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hgrad_w : W1p.gradient (w + affineW1p Omega hΩ c₀ p)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun x ↦ W1p.gradient w x + p := by
    rw [W1p.gradient_add]
    filter_upwards [Lp.coeFn_add (W1p.gradient w) (W1p.gradient (affineW1p Omega hΩ c₀ p)),
      gradient_affineW1p_ae Omega hΩ c₀ p] with x h1 h2
    rw [h1, Pi.add_apply, h2]
  have hgrad_v : W1p.gradient (v + affineW1p Omega hΩ c₀ p)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun x ↦ W1p.gradient v x + p := by
    rw [W1p.gradient_add]
    filter_upwards [Lp.coeFn_add (W1p.gradient v) (W1p.gradient (affineW1p Omega hΩ c₀ p)),
      gradient_affineW1p_ae Omega hΩ c₀ p] with x h1 h2
    rw [h1, Pi.add_apply, h2]
  rw [integral_norm_gradient_add_const_sq hΩ p hgrad_w,
    integral_norm_gradient_add_const_sq hΩ p hgrad_v]
  have hinner_sub :
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ⟪W1p.gradient w x, p⟫_ℝ) -
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ⟪W1p.gradient v x, p⟫_ℝ) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ⟪W1p.gradient (w - v) x, p⟫_ℝ := by
    have hLw : IntegrableOn (fun x ↦ ⟪W1p.gradient w x, p⟫_ℝ)
        (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
      ((Lp.memLp (W1p.gradient w)).inner_const p).integrable one_le_two
    have hLv : IntegrableOn (fun x ↦ ⟪W1p.gradient v x, p⟫_ℝ)
        (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
      ((Lp.memLp (W1p.gradient v)).inner_const p).integrable one_le_two
    rw [← integral_sub hLw hLv]
    refine integral_congr_ae ?_
    rw [W1p.gradient_sub]
    filter_upwards [Lp.coeFn_sub (W1p.gradient w) (W1p.gradient v)] with x hx
    rw [hx, Pi.sub_apply, inner_sub_left]
  have hzero :
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪W1p.gradient (w - v) x, p⟫_ℝ) = 0 :=
    W1p0.setIntegral_inner_gradient_eq_zero hΩ
      ⟨w - v, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hwv⟩ p
  linarith

/-- Energy difference identity after shifting by `affineW1p`. -/
private theorem dirichletPotentialEnergy_add_affine_sub_eq
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    (c₀ : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1)))
    {v w : W1p volume Omega 2} (hwv : w - v ∈ w1p0Submodule volume Omega 2) :
    dirichletPotentialEnergy σ (w + affineW1p Omega hΩ c₀ p) -
        dirichletPotentialEnergy σ (v + affineW1p Omega hΩ c₀ p) =
      dirichletPotentialEnergy (fun x t ↦ σ x (t + (c₀ + ⟪p, x⟫_ℝ))) w -
        dirichletPotentialEnergy (fun x t ↦ σ x (t + (c₀ + ⟪p, x⟫_ℝ))) v := by
  have hΩ_ne : volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ := hΩ.measure_lt_top.ne
  have hσaff_meas :
      Measurable (Function.uncurry (fun x t ↦ σ x (t + (c₀ + ⟪p, x⟫_ℝ)))) := by
    have hmap : Measurable (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
        (q.1, q.2 + (c₀ + ⟪p, q.1⟫_ℝ))) :=
      measurable_fst.prodMk
        (measurable_snd.add
          (measurable_const.add ((innerSL ℝ p).continuous.measurable.comp measurable_fst)))
    exact hσ_meas.comp hmap
  have hσaff_bdd : ∀ x t, |σ x (t + (c₀ + ⟪p, x⟫_ℝ))| ≤ M :=
    fun x t ↦ hσ_bdd x (t + (c₀ + ⟪p, x⟫_ℝ))
  have hpot_w :
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          σ x (W1p.value (w + affineW1p Omega hΩ c₀ p) x)) =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          σ x (W1p.value w x + (c₀ + ⟪p, x⟫_ℝ)) := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_add_ae w (affineW1p Omega hΩ c₀ p),
      value_affineW1p_ae Omega hΩ c₀ p] with x hadd hℓ
    rw [hadd, Pi.add_apply, hℓ]
  have hpot_v :
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          σ x (W1p.value (v + affineW1p Omega hΩ c₀ p) x)) =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          σ x (W1p.value v x + (c₀ + ⟪p, x⟫_ℝ)) := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_add_ae v (affineW1p Omega hΩ c₀ p),
      value_affineW1p_ae Omega hΩ c₀ p] with x hadd hℓ
    rw [hadd, Pi.add_apply, hℓ]
  have heq_w1 := dirichletPotentialEnergy_eq_add (σ := σ)
    (integrableOn_potential_of_bound (σ := σ) hσ_meas hσ_bdd hΩ_ne
      (w + affineW1p Omega hΩ c₀ p))
  have heq_v1 := dirichletPotentialEnergy_eq_add (σ := σ)
    (integrableOn_potential_of_bound (σ := σ) hσ_meas hσ_bdd hΩ_ne
      (v + affineW1p Omega hΩ c₀ p))
  have heq_w2 := dirichletPotentialEnergy_eq_add
    (σ := fun x t ↦ σ x (t + (c₀ + ⟪p, x⟫_ℝ)))
    (integrableOn_potential_of_bound
      (σ := fun x t ↦ σ x (t + (c₀ + ⟪p, x⟫_ℝ))) hσaff_meas hσaff_bdd hΩ_ne w)
  have heq_v2 := dirichletPotentialEnergy_eq_add
    (σ := fun x t ↦ σ x (t + (c₀ + ⟪p, x⟫_ℝ)))
    (integrableOn_potential_of_bound
      (σ := fun x t ↦ σ x (t + (c₀ + ⟪p, x⟫_ℝ))) hσaff_meas hσaff_bdd hΩ_ne v)
  have hdir := dirichletEnergy_add_affine_sub_eq hΩ c₀ p hwv
  linarith

private theorem add_sub_eq_sub_sub_rev {G : Type*} [AddCommGroup G] (w ℓ u : G) :
    (w + ℓ) - u = w - (u - ℓ) := by
  abel

/-- Translation by an affine function `ℓ(x) = c₀ + ⟪p, x⟫_ℝ` preserves global energy minimizers
on any bounded open domain `Ω` with a jointly measurable bounded potential. -/
theorem isEnergyMinimizer_sub_affineW1p_iff
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    (c₀ : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) (u : W1p volume Omega 2) :
    IsEnergyMinimizer σ u ↔
      IsEnergyMinimizer (fun x t ↦ σ x (t + (c₀ + ⟪p, x⟫_ℝ)))
        (u - affineW1p Omega hΩ c₀ p) := by
  rw [isEnergyMinimizer_iff, isEnergyMinimizer_iff]
  constructor
  · intro hu w hw
    have heq_sub : (w + affineW1p Omega hΩ c₀ p) - u =
        w - (u - affineW1p Omega hΩ c₀ p) :=
      add_sub_eq_sub_sub_rev w (affineW1p Omega hΩ c₀ p) u
    have hw_sub : (w + affineW1p Omega hΩ c₀ p) - u ∈ w1p0Submodule volume Omega 2 :=
      Eq.mpr (congrArg (· ∈ w1p0Submodule volume Omega 2) heq_sub) hw
    have hle := hu (w + affineW1p Omega hΩ c₀ p) hw_sub
    have heq := dirichletPotentialEnergy_add_affine_sub_eq hΩ hσ_meas hσ_bdd c₀ p hw
    have hu_eq : dirichletPotentialEnergy σ
          ((u - affineW1p Omega hΩ c₀ p) + affineW1p Omega hΩ c₀ p) =
        dirichletPotentialEnergy σ u :=
      congrArg (dirichletPotentialEnergy σ) (sub_add_cancel u (affineW1p Omega hΩ c₀ p))
    linarith
  · intro hv w hw
    have heq_sub : (w - affineW1p Omega hΩ c₀ p) - (u - affineW1p Omega hΩ c₀ p) = w - u :=
      sub_sub_sub_cancel_right w u (affineW1p Omega hΩ c₀ p)
    have hw_sub : (w - affineW1p Omega hΩ c₀ p) - (u - affineW1p Omega hΩ c₀ p) ∈
        w1p0Submodule volume Omega 2 :=
      Eq.mpr (congrArg (· ∈ w1p0Submodule volume Omega 2) heq_sub) hw
    have hle := hv (w - affineW1p Omega hΩ c₀ p) hw_sub
    have heq := dirichletPotentialEnergy_add_affine_sub_eq hΩ hσ_meas hσ_bdd c₀ p hw_sub
    have hw_eq : dirichletPotentialEnergy σ
          ((w - affineW1p Omega hΩ c₀ p) + affineW1p Omega hΩ c₀ p) =
        dirichletPotentialEnergy σ w :=
      congrArg (dirichletPotentialEnergy σ) (sub_add_cancel w (affineW1p Omega hΩ c₀ p))
    have hu_eq : dirichletPotentialEnergy σ
          ((u - affineW1p Omega hΩ c₀ p) + affineW1p Omega hΩ c₀ p) =
        dirichletPotentialEnergy σ u :=
      congrArg (dirichletPotentialEnergy σ) (sub_add_cancel u (affineW1p Omega hΩ c₀ p))
    linarith

/-- Translation by an affine function `ℓ(x) = c₀ + ⟪p, x⟫_ℝ` preserves local energy minimizers
on any bounded open domain `Ω` with a jointly measurable bounded potential. -/
theorem isLocalEnergyMinimizer_sub_affineW1p_iff
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    (c₀ : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) (u : W1p volume Omega 2) :
    IsLocalEnergyMinimizer σ u ↔
      IsLocalEnergyMinimizer (fun x t ↦ σ x (t + (c₀ + ⟪p, x⟫_ℝ)))
        (u - affineW1p Omega hΩ c₀ p) := by
  rw [isLocalEnergyMinimizer_iff, isLocalEnergyMinimizer_iff]
  constructor <;> intro h U hU
  · have hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      hΩ.subset (SetLike.coe_subset_coe.2 hU)
    have hres : W1p.restrictL hU (u - affineW1p Omega hΩ c₀ p) =
        W1p.restrictL hU u - affineW1p U hU_bdd c₀ p :=
      (ContinuousLinearMap.map_sub (W1p.restrictL hU) u (affineW1p Omega hΩ c₀ p)).trans
        (congrArg (W1p.restrictL hU u - ·) (restrictL_affineW1p hU hΩ c₀ p))
    have hmin := (isEnergyMinimizer_sub_affineW1p_iff hU_bdd hσ_meas hσ_bdd c₀ p
      (W1p.restrictL hU u)).1 (h U hU)
    exact Eq.mpr
      (congrArg (IsEnergyMinimizer (fun x t ↦ σ x (t + (c₀ + ⟪p, x⟫_ℝ)))) hres) hmin
  · have hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      hΩ.subset (SetLike.coe_subset_coe.2 hU)
    have hres : W1p.restrictL hU (u - affineW1p Omega hΩ c₀ p) =
        W1p.restrictL hU u - affineW1p U hU_bdd c₀ p :=
      (ContinuousLinearMap.map_sub (W1p.restrictL hU) u (affineW1p Omega hΩ c₀ p)).trans
        (congrArg (W1p.restrictL hU u - ·) (restrictL_affineW1p hU hΩ c₀ p))
    have hmin : IsEnergyMinimizer (fun x t ↦ σ x (t + (c₀ + ⟪p, x⟫_ℝ)))
        (W1p.restrictL hU u - affineW1p U hU_bdd c₀ p) :=
      Eq.mp
        (congrArg (IsEnergyMinimizer (fun x t ↦ σ x (t + (c₀ + ⟪p, x⟫_ℝ)))) hres) (h U hU)
    exact (isEnergyMinimizer_sub_affineW1p_iff hU_bdd hσ_meas hσ_bdd c₀ p
      (W1p.restrictL hU u)).2 hmin

/-! ### Combined affine translation and ball rescaling -/

/-- Combined affine translation and rescaling invariance for local energy minimizers with the
shifted affine term `ℓ(x₀ + a • x)`: `u` is a local energy minimizer of `σ` on `B_a(x₀)` if and
only if `v(x) = (u(x₀ + a • x) - (c₀ + ⟪p, x₀ + a • x⟫_ℝ)) / b` is a local energy minimizer of
`σ_*(x, t) = (a / b)² σ(x₀ + a • x, b t + c₀ + ⟪p, x₀ + a • x⟫_ℝ)` on `B_1(0)`. -/
theorem isLocalEnergyMinimizer_affineSubRescale_iff
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    (c₀ : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) (u : W1p volume (ballOpen x₀ a) 2) :
    IsLocalEnergyMinimizer σ u ↔
      IsLocalEnergyMinimizer
        (fun x t ↦ (a / b) ^ 2 * σ (x₀ + a • x) (b * t + (c₀ + ⟪p, x₀ + a • x⟫_ℝ)))
        (rescaleW1p x₀ ha hb (u - affineW1p (ballOpen x₀ a) (isBounded_ballOpen x₀ a) c₀ p)) := by
  rw [isLocalEnergyMinimizer_sub_affineW1p_iff (isBounded_ballOpen x₀ a) hσ_meas hσ_bdd c₀ p u,
    isLocalEnergyMinimizer_rescaleW1p_iff x₀ ha hb]

/-- At `x₀ = 0`, `isLocalEnergyMinimizer_affineSubRescale_iff` reduces to the unshifted affine
term `ℓ(a • x) = c₀ + ⟪p, a • x⟫_ℝ`. -/
theorem isLocalEnergyMinimizer_affineSubRescale_zero_iff
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    (c₀ : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1)))
    (u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) a) 2) :
    IsLocalEnergyMinimizer σ u ↔
      IsLocalEnergyMinimizer
        (fun x t ↦ (a / b) ^ 2 * σ (a • x) (b * t + (c₀ + ⟪p, a • x⟫_ℝ)))
        (rescaleW1p (0 : EuclideanSpace ℝ (Fin (n + 1))) ha hb
          (u - affineW1p (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) a)
            (isBounded_ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) a) c₀ p)) := by
  simpa only [zero_add] using
    isLocalEnergyMinimizer_affineSubRescale_iff (0 : EuclideanSpace ℝ (Fin (n + 1)))
      ha hb hσ_meas hσ_bdd c₀ p u

/-- Restricting a local energy minimizer `u` on `Ω` to a ball `B_a(x₀) ≤ Ω`, subtracting an
affine function `ℓ(y) = c₀ + ⟪p, y⟫_ℝ`, and rescaling gives a local energy minimizer on
`B_1(0)`. -/
theorem isLocalEnergyMinimizer_affineSubRescale_restrictL
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hball : ballOpen x₀ a ≤ Omega)
    {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    (c₀ : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) {u : W1p volume Omega 2}
    (hu : IsLocalEnergyMinimizer σ u) :
    IsLocalEnergyMinimizer
      (fun x t ↦ (a / b) ^ 2 * σ (x₀ + a • x) (b * t + (c₀ + ⟪p, x₀ + a • x⟫_ℝ)))
      (rescaleW1p x₀ ha hb
        (W1p.restrictL hball u - affineW1p (ballOpen x₀ a) (isBounded_ballOpen x₀ a) c₀ p)) :=
  (isLocalEnergyMinimizer_affineSubRescale_iff x₀ ha hb hσ_meas hσ_bdd c₀ p
    (W1p.restrictL hball u)).1 (hu.mono hball)

end AffineTranslation

end Papers.arxiv_2508_14736
