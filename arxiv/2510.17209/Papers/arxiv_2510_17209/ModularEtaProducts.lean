module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Chen, Tianjian Xu, "On Bilateral
   Multiple Sums and Rogers-Ramanujan Type Identities", arXiv:2510.17209 (v5),
   https://arxiv.org/abs/2510.17209v5, SIGMA 22 (2026), 038, DOI:
   https://doi.org/10.3842/SIGMA.2026.038 (10.3842/SIGMA.2026.038). Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17209.RobinsModularity

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Data.Rat.Floor
import TauCeti.Analysis.Complex.Fuchsian.Descent

/-!
# Compactified Modular-Curve Descent and Level-24 Generalized Eta Identities

This module descends $\Gamma_1(N)$-invariant generalized Dedekind eta-products to meromorphic
modular functions on the compactified modular curve $X_1(N)$, computes their exact integer orders
at interior points and cusps, and proves the level-12 $q$-Pochhammer dissection and level-24
generalized eta-product identities from Sections 2.2 and 3 of Chen and Xu (*On Bilateral Multiple
Sums and Rogers--Ramanujan Type Identities*, `arXiv:2510.17209v5`, SIGMA 22 (2026), 038):

1. **Meromorphic descent to $X_1(N)$ and exact cusp orders (Theorems 2.1 and 2.3)**:
   `generalizedEtaMeromorphic`, `generalizedEtaMeromorphic_ofQuotient`,
   `generalizedEtaMeromorphic_ne_zero`, `order_generalizedEtaMeromorphic_ofQuotient`, and
   `order_generalizedEtaMeromorphic_ofCusp`, establishing that every generalized Dedekind
   eta-product satisfying `RobinsModularityCond N r` descends to a nonzero meromorphic function on
   `((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient` with zero order at every interior point of
   $\mathbb{H}$ and exact integer cusp order
   $\kappa(a / c, \Gamma_1(N)) \sum_{\delta, g} r_{\delta, g}\,
   \mathrm{ord}(\eta_{\delta, g}; a / c)$ at every cusp $a / c = \gamma \cdot \infty$.
2. **Level-12 product dissection and level-24 generalized eta-product identity**:
   equation (3.4) (`qpochhammer_dissection_level12`), equation (3.5)
   (`generalized_eta_identity_level24`), and verification of Robins's modularity criteria at level
   $N = 24$ (`robinsModularityCond_level24_first`, `robinsModularityCond_level24_second`).

## Main declarations

* `Papers.arxiv_2510_17209.generalizedEtaMeromorphic`,
  `Papers.arxiv_2510_17209.generalizedEtaMeromorphic_ofQuotient`,
  `Papers.arxiv_2510_17209.generalizedEtaMeromorphic_ne_zero`,
  `Papers.arxiv_2510_17209.order_generalizedEtaMeromorphic_ofQuotient`,
  `Papers.arxiv_2510_17209.order_generalizedEtaMeromorphic_ofCusp`.
* `Papers.arxiv_2510_17209.qPochhammerInf_triple_three_eq_quot`,
  `Papers.arxiv_2510_17209.qpochhammer_dissection_level12`,
  `Papers.arxiv_2510_17209.generalized_eta_identity_level24`,
  `Papers.arxiv_2510_17209.level24EtaExpFirst`,
  `Papers.arxiv_2510_17209.level24EtaExpSecond`,
  `Papers.arxiv_2510_17209.robinsModularityCond_level24_first`,
  `Papers.arxiv_2510_17209.robinsModularityCond_level24_second`.

## Source correspondence

Corresponds to `sigma26-038.tex` (`arXiv:2510.17209v5`, SIGMA 22
(2026), 038):

* Section 2.2 (`\subsection{Modular functions}`):
  - Compactified modular-curve descent of Theorems 2.1 and 2.3: `generalizedEtaMeromorphic`,
    `order_generalizedEtaMeromorphic_ofQuotient`,
    `order_generalizedEtaMeromorphic_ofCusp`.
* Section 3 (`\section{The proof of Theorem \ref{main-theorem} and Corollary \ref{cor}}`):
  - Equation (3.4): `qpochhammer_dissection_level12`.
  - Equation (3.5): `generalized_eta_identity_level24`,
    `robinsModularityCond_level24_first`, `robinsModularityCond_level24_second`.
-/

public section

namespace Papers.arxiv_2510_17209

open Asymptotics Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup ModularGroup
  MulAction OnePoint QCalculus Subgroup Subgroup.CompactifiedQuotient TauCeti
  TauCeti.RiemannSurface
open _root_.UpperHalfPlane hiding I
open scoped BigOperators Manifold MatrixGroups ModularForm Real Topology

/-! ### 1. Compactified Modular-Curve Descent and Exact Cusp Orders -/

section ModularCurveDescent

private noncomputable def generalizedEtaRaw (N : ℕ) [NeZero N] (r : ℕ → ℕ → ℚ)
    (hmod : RobinsModularityCond N r) :
    ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient → ℂ
  | ofQuotient p =>
    Quotient.liftOn p (generalizedEtaProduct N r) fun z₁ z₂ hz ↦ by
      obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hz
      obtain ⟨M, hM, hgM⟩ := g.2
      rw [Subgroup.smul_def, ← hgM, _root_.UpperHalfPlane.sl2zToPSL2R_smul]
      exact generalizedEtaProduct_smul_eq hmod hM z₂
  | ofCusp _ => 0

private lemma meromorphicAt_generalizedEtaRaw (N : ℕ) [NeZero N] (r : ℕ → ℕ → ℚ)
    (hmod : RobinsModularityCond N r) :
    ∀ x : ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient,
      RiemannSurface.MeromorphicAt (generalizedEtaRaw N r hmod) x := by
  have hpull : ∀ z : ℍ,
      generalizedEtaRaw N r hmod (ofQuotient (Quotient.mk _ z)) =
        generalizedEtaProduct N r z := fun _ ↦ rfl
  intro x
  cases x with
  | ofQuotient p =>
    obtain ⟨z, rfl⟩ := Quotient.exists_rep p
    rw [Subgroup.CompactifiedQuotient.meromorphicAt_ofQuotient_mk_iff]
    exact RiemannSurface.meromorphicAt_of_eventually_mdifferentiableAt
      (Filter.Eventually.of_forall (mdifferentiable_generalizedEtaProduct N r))
  | ofCusp C =>
    obtain ⟨γ, rfl⟩ := (Gamma1 N).cuspOrbitOfSL2Z_surjective C
    obtain ⟨D, hD_cusp, hD_σ⟩ :=
      ((Gamma1 N).isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
        (σ := sl2zToPSL2R γ⁻¹) (by rw [map_inv, inv_smul_smul])
    have hD_orb : D.cuspOrbit = (Gamma1 N).cuspOrbitOfSL2Z γ :=
      Subtype.ext (by simp [hD_cusp])
    rw [← hD_orb]
    set ρ : ℚ := ∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ,
      r δ g * generalizedEtaCuspOrder δ g (γ 0 0) (γ 1 0)
    obtain ⟨c_lim, hc_pos, htend⟩ := tendsto_norm_generalizedEtaProduct_cusp hmod.1 γ
    set k : ℤ := ⌈-(D.width * (ρ : ℝ))⌉
    have hhol : ∀ᶠ z in atImInfty,
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (generalizedEtaProduct N r) (D.scaling⁻¹ • z) :=
      Filter.Eventually.of_forall fun z ↦
        mdifferentiable_generalizedEtaProduct N r (D.scaling⁻¹ • z)
    have hbound : (fun z : ℍ ↦ generalizedEtaProduct N r (D.scaling⁻¹ • z)) =O[atImInfty]
        fun z ↦ Real.exp (2 * π * (k : ℝ) * z.im / D.width) := by
      rw [isBigO_iff]
      refine ⟨c_lim + 1, ?_⟩
      have hev := (Metric.tendsto_nhds.mp htend) 1 zero_lt_one
      filter_upwards [hev] with z hz
      have hsmul_z : D.scaling⁻¹ • z = γ • z := by
        rw [hD_σ, ← map_inv, inv_inv, _root_.UpperHalfPlane.sl2zToPSL2R_smul]
      rw [hsmul_z, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [Real.dist_eq] at hz
      have hprod_le : ‖generalizedEtaProduct N r (γ • z)‖ *
          Real.exp (2 * π * (ρ : ℝ) * z.im) ≤ c_lim + 1 := by
        linarith [(abs_lt.mp hz).2]
      have hexp_pos : 0 < Real.exp (2 * π * (ρ : ℝ) * z.im) := Real.exp_pos _
      have hle1 : ‖generalizedEtaProduct N r (γ • z)‖ ≤
          (c_lim + 1) * Real.exp (-2 * π * (ρ : ℝ) * z.im) := by
        rw [show -2 * π * (ρ : ℝ) * z.im = -(2 * π * (ρ : ℝ) * z.im) by ring, Real.exp_neg,
          ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
        exact hprod_le
      have hw_pos : 0 < D.width := D.width_pos
      have hk_ge : -(D.width * (ρ : ℝ)) ≤ (k : ℝ) := Int.le_ceil _
      have hexp_le : Real.exp (-2 * π * (ρ : ℝ) * z.im) ≤
          Real.exp (2 * π * (k : ℝ) * z.im / D.width) := by
        apply Real.exp_le_exp.mpr
        rw [le_div_iff₀ hw_pos]
        have him_pos : 0 ≤ 2 * π * z.im := by positivity
        nlinarith
      exact hle1.trans (mul_le_mul_of_nonneg_left hexp_le (by linarith))
    exact Subgroup.CompactifiedQuotient.meromorphicAt_ofCusp_of_isBigO hpull D k hhol hbound

/-- Canonical meromorphic modular function on the compactified modular curve
`((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient` descending from `generalizedEtaProduct N r`
under Robins's modularity hypotheses. -/
noncomputable def generalizedEtaMeromorphic (N : ℕ) [NeZero N] (r : ℕ → ℕ → ℚ)
    (hmod : RobinsModularityCond N r) :
    MeromorphicFunction (((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient) :=
  have : Nonempty (((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient) :=
    ⟨ofCusp ((Gamma1 N).cuspOrbitOfSL2Z 1)⟩
  MeromorphicFunction.ofMeromorphic (meromorphicAt_generalizedEtaRaw N r hmod)

/-- At every interior orbit `ofQuotient ⟦τ⟧` of the upper half-plane, `generalizedEtaMeromorphic`
evaluates to `(generalizedEtaProduct N r τ : OnePoint ℂ)`. -/
theorem generalizedEtaMeromorphic_ofQuotient (N : ℕ) [NeZero N] (r : ℕ → ℕ → ℚ)
    (hmod : RobinsModularityCond N r) (τ : ℍ) :
    generalizedEtaMeromorphic N r hmod (ofQuotient (Quotient.mk _ τ)) =
      (generalizedEtaProduct N r τ : OnePoint ℂ) := by
  have : Nonempty (((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient) :=
    ⟨ofCusp ((Gamma1 N).cuspOrbitOfSL2Z 1)⟩
  have hmd_quot : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (generalizedEtaRaw N r hmod ∘ ofQuotient) :=
    ((Gamma1 N).map sl2zToPSL2R).mdifferentiable_iff_comp_quotientMk.mpr
      (mdifferentiable_generalizedEtaProduct N r)
  have hmd_pt : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (generalizedEtaRaw N r hmod)
      (ofQuotient (Quotient.mk _ τ)) :=
    Subgroup.CompactifiedQuotient.mdifferentiableAt_comp_ofQuotient_iff.mp
      (hmd_quot (Quotient.mk _ τ))
  rw [generalizedEtaMeromorphic]
  exact MeromorphicFunction.ofMeromorphic_apply_of_continuousAt
    (meromorphicAt_generalizedEtaRaw N r hmod) hmd_pt.continuousAt

/-- Nonvanishing of `generalizedEtaMeromorphic N r hmod` in the function field of $X_1(N)$. -/
theorem generalizedEtaMeromorphic_ne_zero (N : ℕ) [NeZero N] (r : ℕ → ℕ → ℚ)
    (hmod : RobinsModularityCond N r) :
    generalizedEtaMeromorphic N r hmod ≠ 0 := by
  intro h0
  let τ₀ : ℍ := ⟨I, by simp⟩
  have hev := generalizedEtaMeromorphic_ofQuotient N r hmod τ₀
  rw [h0, MeromorphicFunction.coe_zero] at hev
  exact generalizedEtaProduct_ne_zero N r τ₀ (OnePoint.coe_injective hev.symm)

/-- Absence of zeros and poles of `generalizedEtaMeromorphic N r hmod` at all interior points of
the modular curve: `order (ofQuotient p) F = 0`. -/
theorem order_generalizedEtaMeromorphic_ofQuotient (N : ℕ) [NeZero N] (r : ℕ → ℕ → ℚ)
    (hmod : RobinsModularityCond N r)
    (p : orbitRel.Quotient ((Gamma1 N).map sl2zToPSL2R) ℍ) :
    MeromorphicFunction.order (ofQuotient p) (generalizedEtaMeromorphic N r hmod) = 0 := by
  obtain ⟨τ, rfl⟩ := Quotient.exists_rep p
  rw [MeromorphicFunction.order_eq_zero_iff, generalizedEtaMeromorphic_ofQuotient]
  exact ⟨fun h ↦ generalizedEtaProduct_ne_zero N r τ (OnePoint.coe_injective h),
    OnePoint.coe_ne_infty _⟩

private lemma real_exp_int_mul (x : ℝ) (k : ℤ) :
    Real.exp ((k : ℝ) * x) = Real.exp x ^ k := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simp [Real.exp_nat_mul]
  · simp [Real.exp_neg, Real.exp_nat_mul]

private lemma norm_qParam_eq {w : ℝ} (τ : ℍ) :
    ‖Function.Periodic.qParam w (τ : ℂ)‖ = Real.exp (-2 * π * τ.im / w) := by
  simp only [Function.Periodic.qParam, Complex.norm_exp]
  congr 1
  rw [div_eq_mul_inv, show ((w : ℂ))⁻¹ = (((w⁻¹ : ℝ) : ℂ)) by push_cast; rfl,
    mul_comm, Complex.re_ofReal_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    zero_mul, add_zero, mul_one, coe_im]
  ring

/-- Exact order of `generalizedEtaMeromorphic N r hmod` at any cusp
$\zeta = a / c = \gamma \cdot \infty$ ($\gamma \in \mathrm{SL}_2(\mathbb{Z})$) on the compactified
modular curve $X_1(N)$: equal to the integer
$\kappa(a / c, \Gamma_1(N)) \sum_{\delta \mid N,\, 0 < g < \delta}
r_{\delta, g}\,\mathrm{ord}(\eta_{\delta, g}; a / c)$. -/
theorem order_generalizedEtaMeromorphic_ofCusp (N : ℕ) [NeZero N] (r : ℕ → ℕ → ℚ)
    (hmod : RobinsModularityCond N r) (γ : SL(2, ℤ)) :
    ∃ m : ℤ,
      MeromorphicFunction.order (ofCusp ((Gamma1 N).cuspOrbitOfSL2Z γ))
        (generalizedEtaMeromorphic N r hmod) = (m : WithTop ℤ) ∧
      (m : ℚ) = (cuspFanWidth N (γ 1 0) : ℚ) *
        ∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ,
          r δ g * generalizedEtaCuspOrder δ g (γ 0 0) (γ 1 0) := by
  let Γ := (Gamma1 N).map sl2zToPSL2R
  have : DiscreteTopology Γ := (Gamma1 N).isCofinite_map_sl2zToPSL2R.discreteTopology
  have : Nonempty Γ.CompactifiedQuotient := ⟨ofCusp ((Gamma1 N).cuspOrbitOfSL2Z 1)⟩
  set F := generalizedEtaMeromorphic N r hmod
  have hF_ne : F ≠ 0 := generalizedEtaMeromorphic_ne_zero N r hmod
  set x_cusp : Γ.CompactifiedQuotient := ofCusp ((Gamma1 N).cuspOrbitOfSL2Z γ)
  have hord_ne_top : MeromorphicFunction.order x_cusp F ≠ ⊤ :=
    (MeromorphicFunction.order x_cusp).ne_top_iff.mpr hF_ne
  set m : ℤ := (MeromorphicFunction.order x_cusp F).untop hord_ne_top
  have hm_ord : MeromorphicFunction.order x_cusp F = (m : WithTop ℤ) :=
    (WithTop.coe_untop _ hord_ne_top).symm
  refine ⟨m, hm_ord, ?_⟩
  obtain ⟨D, hD_cusp, hD_σ⟩ :=
    ((Gamma1 N).isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
      (σ := sl2zToPSL2R γ⁻¹) (by rw [map_inv, inv_smul_smul])
  have hD_orb : D.cuspOrbit = (Gamma1 N).cuspOrbitOfSL2Z γ :=
    Subtype.ext (by simp [hD_cusp])
  have hD_width : D.width = (cuspFanWidth N (γ 1 0) : ℝ) :=
    cuspDatum_width_eq_cuspFanWidth γ D hD_σ
  have hpull : ∀ z : ℍ,
      generalizedEtaRaw N r hmod (ofQuotient (Quotient.mk _ z)) =
        generalizedEtaProduct N r z := fun _ ↦ rfl
  have hmero_raw : RiemannSurface.MeromorphicAt (generalizedEtaRaw N r hmod) (ofCusp D.cuspOrbit) :=
    meromorphicAt_generalizedEtaRaw N r hmod (ofCusp D.cuspOrbit)
  have hmero_ext : _root_.MeromorphicAt
      (TauCeti.Subgroup.CuspDatum.cuspExtension D (generalizedEtaProduct N r)) 0 :=
    (Subgroup.CompactifiedQuotient.meromorphicAt_ofCusp_iff D hpull).mp hmero_raw
  have hord_ext : _root_.meromorphicOrderAt
      (TauCeti.Subgroup.CuspDatum.cuspExtension D (generalizedEtaProduct N r)) 0 =
      (m : WithTop ℤ) := by
    rw [← Subgroup.CompactifiedQuotient.meromorphicOrderAt_ofCusp D hpull, hD_orb]
    have hcongr := RiemannSurface.meromorphicOrderAt_congr
      (MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq
        (meromorphicAt_generalizedEtaRaw N r hmod) x_cusp)
    rw [← hcongr, ← MeromorphicFunction.order_apply, ← generalizedEtaMeromorphic]
    exact hm_ord
  obtain ⟨g_an_fun, hg_an, hg0_ne, hg_eq⟩ := (meromorphicOrderAt_eq_int_iff hmero_ext).mp hord_ext
  have hq_tend : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam D.width (τ : ℂ))
      atImInfty (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      Filter.Eventually.of_forall fun τ ↦ Function.Periodic.qParam_ne_zero _⟩
    have him : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
    have hexp0 : Tendsto (fun τ : ℍ ↦ Real.exp (-(2 * π / D.width) * τ.im))
        atImInfty (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (him.const_mul_atTop_of_neg (neg_neg_of_pos (div_pos (by positivity) D.width_pos)))
    refine squeeze_zero_norm (fun τ ↦ ?_) hexp0
    rw [norm_qParam_eq]
    exact le_of_eq (by congr 1; ring)
  have hstab_inv : ∀ (g : stabilizer Γ D.cusp) (z : ℍ),
      generalizedEtaProduct N r (g • z) = generalizedEtaProduct N r z := by
    intro g z
    obtain ⟨M, hM, hgM⟩ := g.1.2
    rw [Subgroup.smul_def, Subgroup.smul_def, ← hgM, _root_.UpperHalfPlane.sl2zToPSL2R_smul]
    exact generalizedEtaProduct_smul_eq hmod hM z
  have hev_tau :
      (fun τ : ℍ ↦ ‖generalizedEtaProduct N r (γ • τ)‖ *
        Real.exp (2 * π * ((m : ℝ) / D.width) * τ.im)) =ᶠ[atImInfty]
      (fun τ : ℍ ↦ ‖g_an_fun (Function.Periodic.qParam D.width (τ : ℂ))‖) := by
    filter_upwards [hq_tend.eventually hg_eq] with τ hτ
    have hsmul_τ : D.scaling⁻¹ • τ = γ • τ := by
      rw [hD_σ, ← map_inv, inv_inv, _root_.UpperHalfPlane.sl2zToPSL2R_smul]
    have hcoord := TauCeti.Subgroup.CuspDatum.cuspExtension_coordinate D
      (generalizedEtaProduct N r) hstab_inv (D.scaling⁻¹ • τ)
    rw [TauCeti.Subgroup.CuspDatum.coordinate_inv_smul] at hcoord
    rw [← hsmul_τ, ← hcoord, hτ]
    simp only [sub_zero, smul_eq_mul, norm_mul, norm_zpow]
    rw [norm_qParam_eq, ← real_exp_int_mul]
    have hexp_cancel : Real.exp ((m : ℝ) * (-2 * π * τ.im / D.width)) *
        Real.exp (2 * π * ((m : ℝ) / D.width) * τ.im) = 1 := by
      rw [← Real.exp_add, show (m : ℝ) * (-2 * π * τ.im / D.width) +
          2 * π * ((m : ℝ) / D.width) * τ.im = 0 by ring, Real.exp_zero]
    linear_combination ‖g_an_fun (Function.Periodic.qParam D.width (τ : ℂ))‖ * hexp_cancel
  have htend_m : Tendsto (fun τ : ℍ ↦ ‖generalizedEtaProduct N r (γ • τ)‖ *
      Real.exp (2 * π * ((m : ℝ) / D.width) * τ.im)) atImInfty (𝓝 ‖g_an_fun 0‖) :=
    ((hg_an.continuousAt.tendsto.comp
      (tendsto_nhdsWithin_iff.mp hq_tend).1).norm).congr' hev_tau.symm
  set ρ : ℚ := ∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ,
    r δ g * generalizedEtaCuspOrder δ g (γ 0 0) (γ 1 0)
  obtain ⟨c_lim, hc_pos, htend_ρ'⟩ := tendsto_norm_generalizedEtaProduct_cusp hmod.1 γ
  have htend_ρ : Tendsto (fun τ : ℍ ↦ ‖generalizedEtaProduct N r (γ • τ)‖ *
      Real.exp (2 * π * (ρ : ℝ) * τ.im)) atImInfty (𝓝 c_lim) := htend_ρ'
  have hg0_norm_ne : ‖g_an_fun 0‖ ≠ 0 := norm_ne_zero_iff.mpr hg0_ne
  have hquot_tend : Tendsto (fun τ : ℍ ↦
      Real.exp (2 * π * ((ρ : ℝ) - (m : ℝ) / D.width) * τ.im))
      atImInfty (𝓝 (c_lim / ‖g_an_fun 0‖)) := by
    refine (htend_ρ.div htend_m hg0_norm_ne).congr fun τ ↦ ?_
    change (‖generalizedEtaProduct N r (γ • τ)‖ * Real.exp (2 * π * (ρ : ℝ) * τ.im)) /
      (‖generalizedEtaProduct N r (γ • τ)‖ * Real.exp (2 * π * ((m : ℝ) / D.width) * τ.im)) = _
    have hf_ne : ‖generalizedEtaProduct N r (γ • τ)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (generalizedEtaProduct_ne_zero N r (γ • τ))
    rw [mul_div_mul_left _ _ hf_ne, ← Real.exp_sub]
    congr 1; ring
  have hdiff_zero : (ρ : ℝ) - (m : ℝ) / D.width = 0 := by
    have him : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
    rcases lt_trichotomy ((ρ : ℝ) - (m : ℝ) / D.width) 0 with hneg | hz | hpos
    · have hexp0 : Tendsto (fun τ : ℍ ↦
          Real.exp (2 * π * ((ρ : ℝ) - (m : ℝ) / D.width) * τ.im)) atImInfty (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (him.const_mul_atTop_of_neg (mul_neg_of_pos_of_neg (by positivity) hneg))
      have heq0 := tendsto_nhds_unique hquot_tend hexp0
      exact absurd heq0 (div_pos hc_pos (norm_pos_iff.mpr hg0_ne)).ne'
    · exact hz
    · have hexp_top : Tendsto (fun τ : ℍ ↦
          Real.exp (2 * π * ((ρ : ℝ) - (m : ℝ) / D.width) * τ.im)) atImInfty atTop :=
        Real.tendsto_exp_atTop.comp
          (him.const_mul_atTop (mul_pos (by positivity) hpos))
      have hev1 := hexp_top.eventually (eventually_ge_atTop (c_lim / ‖g_an_fun 0‖ + 1))
      have hev2 := hquot_tend.eventually
        (Iio_mem_nhds (by linarith : c_lim / ‖g_an_fun 0‖ < c_lim / ‖g_an_fun 0‖ + 1))
      obtain ⟨τ, h1, h2⟩ := (hev1.and hev2).exists
      linarith [Set.mem_Iio.mp h2]
  rw [hD_width] at hdiff_zero
  have hw_ne : (cuspFanWidth N (γ 1 0) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (cuspFanWidth_pos (NeZero.pos N) (γ 1 0)).ne'
  have hm_real : (m : ℝ) = (cuspFanWidth N (γ 1 0) : ℝ) * (ρ : ℝ) := by
    have h1 : (ρ : ℝ) = (m : ℝ) / (cuspFanWidth N (γ 1 0) : ℝ) := sub_eq_zero.mp hdiff_zero
    rw [h1]; field_simp [hw_ne]
  exact_mod_cast hm_real

end ModularCurveDescent

/-! ### 2. Level-12 Dissection and Level-24 Generalized Eta-Product Identities -/

section EtaProductIdentities

private lemma qPochhammerInf_split_mod_three {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q =
      qPochhammerInf q (q ^ 3) * qPochhammerInf (q ^ 2) (q ^ 3) *
        qPochhammerInf (q ^ 3) (q ^ 3) := by
  have h := qPochhammerInf_eq_mul_cube q hq
  rwa [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring] at h

private lemma qPochhammerInf_split_mod_four {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q =
      qPochhammerInf q (q ^ 4) * qPochhammerInf (q ^ 2) (q ^ 4) *
        qPochhammerInf (q ^ 3) (q ^ 4) * qPochhammerInf (q ^ 4) (q ^ 4) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have h1 := qPochhammerInf_eq_mul_even_odd q hq
  have h2 := qPochhammerInf_eq_mul_even_odd q hq2
  have h3 := qPochhammerInf_eq_mul_even_odd (q * q) hq2
  rw [h1, h2, h3]
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q * q ^ 2 = q ^ 3 by ring,
    show q * q = q ^ 2 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring]
  ring

private lemma qPochhammerInf_split_mod_six {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q =
      qPochhammerInf q (q ^ 6) * qPochhammerInf (q ^ 2) (q ^ 6) *
        qPochhammerInf (q ^ 3) (q ^ 6) * qPochhammerInf (q ^ 4) (q ^ 6) *
        qPochhammerInf (q ^ 5) (q ^ 6) * qPochhammerInf (q ^ 6) (q ^ 6) := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have h1 := qPochhammerInf_split_mod_three hq
  have ha := qPochhammerInf_eq_mul_even_odd q hq3
  have hb := qPochhammerInf_eq_mul_even_odd (q ^ 2) hq3
  have hc := qPochhammerInf_eq_mul_even_odd (q ^ 3) hq3
  rw [h1, ha, hb, hc]
  rw [show q ^ 2 * q ^ 3 = q ^ 5 by ring, show q ^ 3 * q ^ 3 = q ^ 6 by ring,
    show (q ^ 3) ^ 2 = q ^ 6 by ring, show q * q ^ 3 = q ^ 4 by ring]
  ring

/-- Product identity
$(-q, -q^2, q^3; q^3)_\infty =
\frac{(q^3; q^3)_\infty^2 (q^2; q^2)_\infty}{(q^6; q^6)_\infty (q; q)_\infty}$
for $\lVert q \rVert < 1$ on $\mathbb{C}$. -/
theorem qPochhammerInf_triple_three_eq_quot {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q) (q ^ 3) * qPochhammerInf (-q ^ 2) (q ^ 3) *
        qPochhammerInf (q ^ 3) (q ^ 3) =
      (qPochhammerInf (q ^ 3) (q ^ 3) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2)) /
        (qPochhammerInf (q ^ 6) (q ^ 6) * qPochhammerInf q q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hden : qPochhammerInf (q ^ 6) (q ^ 6) * qPochhammerInf q q ≠ 0 :=
    mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq6 hq6)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  rw [eq_div_iff hden]
  have hs1 := qPochhammerInf_sq_eq_mul_neg q hq3
  have hs2 := qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq3
  have hs3 := qPochhammerInf_eq_mul_even_odd (q ^ 3) hq3
  have hs22 := qPochhammerInf_split_mod_three hq2
  have hs11 := qPochhammerInf_split_mod_three hq
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring] at hs1 hs2 hs3
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hs2
  rw [show q ^ 3 * q ^ 3 = q ^ 6 by ring] at hs3
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 2) ^ 3 = q ^ 6 by ring] at hs22
  rw [hs11, hs22, hs3]
  calc (qPochhammerInf (-q) (q ^ 3) * qPochhammerInf (-q ^ 2) (q ^ 3) *
          (qPochhammerInf (q ^ 3) (q ^ 6) * qPochhammerInf (q ^ 6) (q ^ 6))) *
        (qPochhammerInf (q ^ 6) (q ^ 6) *
          (qPochhammerInf q (q ^ 3) * qPochhammerInf (q ^ 2) (q ^ 3) *
            (qPochhammerInf (q ^ 3) (q ^ 6) * qPochhammerInf (q ^ 6) (q ^ 6))))
      = (qPochhammerInf q (q ^ 3) * qPochhammerInf (-q) (q ^ 3)) *
          (qPochhammerInf (q ^ 2) (q ^ 3) * qPochhammerInf (-q ^ 2) (q ^ 3)) *
          qPochhammerInf (q ^ 6) (q ^ 6) ^ 3 * qPochhammerInf (q ^ 3) (q ^ 6) ^ 2 := by ring
    _ = qPochhammerInf (q ^ 2) (q ^ 6) * qPochhammerInf (q ^ 4) (q ^ 6) *
          qPochhammerInf (q ^ 6) (q ^ 6) ^ 3 * qPochhammerInf (q ^ 3) (q ^ 6) ^ 2 := by
        rw [← hs1, ← hs2]
    _ = _ := by ring

private def intParityEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 2 * k + 1)
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
  left_inv x := by
    rcases x with k | k
    · dsimp only [Sum.elim_inl]
      rw [ite_eq_left (by omega), Int.mul_ediv_cancel_left _ (by norm_num)]
    · dsimp only [Sum.elim_inr]
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_right hmod, show 2 * k + 1 - 1 = 2 * k by omega,
        Int.mul_ediv_cancel_left _ (by norm_num)]
  right_inv n := by
    dsimp only
    split_ifs with h <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> omega

private lemma even_odd_dissection_zsum {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = (∑' k : ℤ, f (2 * k)) + (∑' k : ℤ, f (2 * k + 1)) := by
  have hs : Summable (f ∘ intParityEquiv) := intParityEquiv.summable_iff.mpr hf
  rw [← intParityEquiv.tsum_eq f]
  exact (hs.comp_injective Sum.inl_injective).tsum_sum (hs.comp_injective Sum.inr_injective)

/-- Level-12 infinite $q$-Pochhammer dissection identity: for $\lVert q \rVert < 1$ on $\mathbb{C}$,
$(-q^5, -q^7, q^{12}; q^{12})_\infty + q (-q, -q^{11}, q^{12}; q^{12})_\infty =
\frac{(q^3; q^3)_\infty^2 (q^2; q^2)_\infty}{(q^6; q^6)_\infty (q; q)_\infty}$. -/
theorem qpochhammer_dissection_level12 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q ^ 5) (q ^ 12) * qPochhammerInf (-q ^ 7) (q ^ 12) *
        qPochhammerInf (q ^ 12) (q ^ 12) +
      q * (qPochhammerInf (-q) (q ^ 12) * qPochhammerInf (-q ^ 11) (q ^ 12) *
        qPochhammerInf (q ^ 12) (q ^ 12)) =
      (qPochhammerInf (q ^ 3) (q ^ 3) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2)) /
        (qPochhammerInf (q ^ 6) (q ^ 6) * qPochhammerInf q q) := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hq12 : ‖q ^ 12‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hq_pow_ne : ∀ m : ℕ, q ^ m ≠ 0 := fun m ↦ pow_ne_zero m hq0
  rw [← qPochhammerInf_triple_three_eq_quot hq]
  have hjtp0 := tsum_jacobi_triple_product_pos hq3 hq0
  have hquot0 : -(q ^ 3) / q = -q ^ 2 := by field_simp [hq0]
  rw [hquot0] at hjtp0
  have hjtp_even := tsum_jacobi_triple_product_pos hq12 (hq_pow_ne 5)
  have hquot_e : -(q ^ 12) / q ^ 5 = -q ^ 7 := by field_simp [hq_pow_ne 5]
  rw [hquot_e] at hjtp_even
  have hjtp_odd := tsum_jacobi_triple_product_pos hq12 (hq_pow_ne 11)
  have hquot_o : -(q ^ 12) / q ^ 11 = -q := by field_simp [hq_pow_ne 11]
  rw [hquot_o] at hjtp_odd
  have hcomm0 : qPochhammerInf (-q) (q ^ 3) * qPochhammerInf (-q ^ 2) (q ^ 3) *
      qPochhammerInf (q ^ 3) (q ^ 3) =
      qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) (q ^ 3) *
        qPochhammerInf (-q ^ 2) (q ^ 3) := by ring
  have hcomme : qPochhammerInf (-q ^ 5) (q ^ 12) * qPochhammerInf (-q ^ 7) (q ^ 12) *
      qPochhammerInf (q ^ 12) (q ^ 12) =
      qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-q ^ 5) (q ^ 12) *
        qPochhammerInf (-q ^ 7) (q ^ 12) := by ring
  have hcommo : qPochhammerInf (-q) (q ^ 12) * qPochhammerInf (-q ^ 11) (q ^ 12) *
      qPochhammerInf (q ^ 12) (q ^ 12) =
      qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-q ^ 11) (q ^ 12) *
        qPochhammerInf (-q) (q ^ 12) := by ring
  rw [hcomm0, hcomme, hcommo, ← hjtp0, ← hjtp_even, ← hjtp_odd]
  have hs0_norm : Summable fun n : ℤ ↦ ‖(q ^ 3) ^ (n * (n - 1) / 2) * q ^ n‖ :=
    (summable_norm_jacobi_triple_product hq3 hq0).congr fun n ↦ by
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul]
  have hs0 : Summable fun n : ℤ ↦ (q ^ 3) ^ (n * (n - 1) / 2) * q ^ n := hs0_norm.of_norm
  rw [even_odd_dissection_zsum hs0, ← tsum_mul_left]
  congr 1
  · refine tsum_congr fun k ↦ ?_
    have hexp : 3 * ((2 * k) * (2 * k - 1) / 2) + 2 * k =
        12 * (k * (k - 1) / 2) + 5 * k := by
      obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k).two_dvd
      have h1 : (2 * k) * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
      have h2 : k * (k - 1) / 2 = m := by omega
      rw [h1, Int.mul_ediv_cancel_left _ (by norm_num), h2]
      linarith
    rw [← zpow_natCast q 3, ← _root_.zpow_mul, ← zpow_add₀ hq0,
      ← zpow_natCast q 12, ← _root_.zpow_mul, ← zpow_natCast q 5, ← _root_.zpow_mul,
      ← zpow_add₀ hq0]
    exact congrArg (q ^ ·) hexp.symm
  · refine tsum_congr fun k ↦ ?_
    have hexp : 3 * ((2 * k + 1) * ((2 * k + 1) - 1) / 2) + (2 * k + 1) =
        1 + (12 * (k * (k - 1) / 2) + 11 * k) := by
      obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k).two_dvd
      have h1 : (2 * k + 1) * ((2 * k + 1) - 1) = 2 * ((2 * k + 1) * k) := by ring
      have h2 : k * (k - 1) / 2 = m := by omega
      rw [h1, Int.mul_ediv_cancel_left _ (by norm_num), h2]
      linarith
    have hq11 : (q ^ 11 : ℂ) ^ k = q ^ ((11 : ℤ) * k) := by
      have h11 : (q ^ 11 : ℂ) = q ^ ((11 : ℕ) : ℤ) := (zpow_natCast q 11).symm
      rw [h11, ← _root_.zpow_mul]; rfl
    rw [← zpow_natCast q 3, ← _root_.zpow_mul, ← zpow_add₀ hq0,
      ← zpow_natCast q 12, ← _root_.zpow_mul, hq11, ← zpow_add₀ hq0, ← zpow_one_add₀ hq0]
    exact congrArg (q ^ ·) hexp.symm

private lemma periodicBernoulli_two_of_nonneg_lt_one {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Rat.periodicBernoulli 2 t = t ^ 2 - t + 1 / 6 := by
  apply Rat.cast_injective (α := ℝ)
  rw [Real.periodicBernoulli_ratCast, Real.periodicBernoulli_eq_bernoulliFun_fract (by simp)]
  push_cast
  rw [Int.fract_eq_self.mpr ⟨by exact_mod_cast ht0, by exact_mod_cast ht1⟩,
    _root_.bernoulliFun_two]
  ring

private lemma generalizedEta_twentyFour_eq (g : ℕ) (hg : g < 24) (τ : ℍ) :
    ModularForm.generalizedEta 24 (g : ℤ) τ =
      cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / 24) : ℚ) : ℂ) *
          (τ : ℂ)) *
        qPochhammerInf (cexp (2 * π * I * (τ : ℂ)) ^ g) (cexp (2 * π * I * (τ : ℂ)) ^ 24) *
        qPochhammerInf (cexp (2 * π * I * (τ : ℂ)) ^ (24 - g))
          (cexp (2 * π * I * (τ : ℂ)) ^ 24) := by
  set q : ℂ := cexp (2 * π * I * (τ : ℂ))
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := _root_.UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hq24 : ‖q ^ 24‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have him : 0 < ((24 : ℂ) * (τ : ℂ)).im := by
    simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 24) τ.im_pos
  have hq24_eq : cexp (2 * π * I * ((24 : ℂ) * (τ : ℂ))) = q ^ 24 := by
    dsimp only [q]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hwg_eq : cexp (2 * π * I * ((((g : ℤ) : ℝ) / 24 : ℝ) *
      ((24 : ℂ) * (τ : ℂ)))) = q ^ g := by
    dsimp only [q]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hwg_neg : cexp (-(2 * π * I * ((((g : ℤ) : ℝ) / 24 : ℝ) *
      ((24 : ℂ) * (τ : ℂ))))) = q ^ (-(g : ℤ)) := by
    rw [Complex.exp_neg, hwg_eq, _root_.zpow_neg, zpow_natCast]
  have hq_sub : q ^ 24 * q ^ (-(g : ℤ)) = q ^ (24 - g) := by
    rw [← zpow_natCast q 24, ← zpow_add₀ hq0, ← zpow_natCast q (24 - g)]
    congr 1
    omega
  have hber : bernoulliFun 2 (((g : ℤ) : ℝ) / 24) =
      (Rat.periodicBernoulli 2 ((g : ℚ) / 24) : ℝ) := by
    rw [Int.cast_natCast, Real.periodicBernoulli_ratCast,
      Real.periodicBernoulli_eq_bernoulliFun_fract (by simp)]
    push_cast
    rw [Int.fract_eq_self.mpr ⟨by positivity, by
      rw [div_lt_one (by norm_num : (0 : ℝ) < 24)]
      exact_mod_cast hg⟩]
  rw [ModularForm.generalizedEta_eq_neg_siegelFunction (by decide : 0 < 24) (g : ℤ) τ]
  simp only [Nat.cast_ofNat]
  rw [TauCeti.ModularForm.siegelFunction_eq_mul_tprod_mul_tprod _ him]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ofReal_zero,
    mul_zero, zero_mul, add_zero, Complex.exp_zero, mul_one]
  rw [hq24_eq, hwg_eq, hwg_neg, hber]
  have hpoch1 : (1 - q ^ g) * ∏' n : ℕ, (1 - (q ^ 24) ^ (n + 1) * q ^ g) =
      qPochhammerInf (q ^ g) (q ^ 24) := (qPochhammerInf_def (q ^ g) (q ^ 24)).symm
  have hpoch2 : ∏' n : ℕ, (1 - (q ^ 24) ^ (n + 1) * q ^ (-(g : ℤ))) =
      qPochhammerInf (q ^ (24 - g)) (q ^ 24) := by
    rw [tprod_one_sub_pow_mul_eq hq24, hq_sub, ← qPochhammerInf_def]
  have hpref : cexp (π * I * ((Rat.periodicBernoulli 2 ((g : ℚ) / 24) : ℝ) : ℂ) *
      ((24 : ℂ) * (τ : ℂ))) =
      cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / 24) : ℚ) : ℂ) *
        (τ : ℂ)) := by
    congr 1
    rw [Complex.ofReal_ratCast, Rat.cast_mul, Rat.cast_ofNat]
    ring
  rw [hpref, hpoch2]
  calc _ = cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / 24) : ℚ) : ℂ) *
            (τ : ℂ)) *
          ((1 - q ^ g) * ∏' n : ℕ, (1 - (q ^ 24) ^ (n + 1) * q ^ g)) *
          qPochhammerInf (q ^ (24 - g)) (q ^ 24) := by ring
    _ = _ := by rw [hpoch1]

/-- Level-24 generalized Dedekind eta-product identity on $\mathbb{H}$:
$1 - \frac{\eta_{24, 1}(\tau) \eta_{24, 10}(\tau) \eta_{24, 11}(\tau)}
{\eta_{24, 3}(\tau) \eta_{24, 6}(\tau) \eta_{24, 9}(\tau)} -
\frac{\eta_{24, 2}(\tau) \eta_{24, 5}(\tau) \eta_{24, 7}(\tau)}
{\eta_{24, 3}(\tau) \eta_{24, 6}(\tau) \eta_{24, 9}(\tau)} = 0$. -/
theorem generalized_eta_identity_level24 (τ : ℍ) :
    1 - (ModularForm.generalizedEta 24 1 τ * ModularForm.generalizedEta 24 10 τ *
            ModularForm.generalizedEta 24 11 τ) /
          (ModularForm.generalizedEta 24 3 τ * ModularForm.generalizedEta 24 6 τ *
            ModularForm.generalizedEta 24 9 τ) -
        (ModularForm.generalizedEta 24 2 τ * ModularForm.generalizedEta 24 5 τ *
            ModularForm.generalizedEta 24 7 τ) /
          (ModularForm.generalizedEta 24 3 τ * ModularForm.generalizedEta 24 6 τ *
            ModularForm.generalizedEta 24 9 τ) = 0 := by
  have hden : ModularForm.generalizedEta 24 3 τ * ModularForm.generalizedEta 24 6 τ *
      ModularForm.generalizedEta 24 9 τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ModularForm.generalizedEta_ne_zero (by norm_num) (by decide) τ)
      (ModularForm.generalizedEta_ne_zero (by norm_num) (by decide) τ))
      (ModularForm.generalizedEta_ne_zero (by norm_num) (by decide) τ)
  rw [sub_sub, sub_eq_zero, ← add_div, eq_div_iff hden, one_mul]
  have hge1 := generalizedEta_twentyFour_eq 1 (by decide) τ
  have hge10 := generalizedEta_twentyFour_eq 10 (by decide) τ
  have hge11 := generalizedEta_twentyFour_eq 11 (by decide) τ
  have hge3 := generalizedEta_twentyFour_eq 3 (by decide) τ
  have hge6 := generalizedEta_twentyFour_eq 6 (by decide) τ
  have hge9 := generalizedEta_twentyFour_eq 9 (by decide) τ
  have hge2 := generalizedEta_twentyFour_eq 2 (by decide) τ
  have hge5 := generalizedEta_twentyFour_eq 5 (by decide) τ
  have hge7 := generalizedEta_twentyFour_eq 7 (by decide) τ
  simp only [Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hge1 hge10 hge11 hge3
  simp only [Nat.cast_ofNat, Nat.reduceSub] at hge6 hge9 hge2 hge5 hge7
  rw [hge1, hge10, hge11, hge3, hge6, hge9, hge2, hge5, hge7]
  set q := cexp (2 * π * I * (τ : ℂ))
  have hq : ‖q‖ < 1 := _root_.UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hq_lt : ∀ {m : ℕ}, 0 < m → ‖q ^ m‖ < 1 := fun hm ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hm.ne'
  have hdis := qpochhammer_dissection_level12 hq
  have hden2 : qPochhammerInf (q ^ 6) (q ^ 6) * qPochhammerInf q q ≠ 0 :=
    mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one (hq_lt (by norm_num)) (hq_lt (by norm_num)))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  rw [eq_div_iff hden2] at hdis
  let E :=
    cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((3 : ℚ) / 24) : ℚ) : ℂ) * (τ : ℂ)) *
      (cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((6 : ℚ) / 24) : ℚ) : ℂ) *
          (τ : ℂ)) *
        cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((9 : ℚ) / 24) : ℚ) : ℂ) *
          (τ : ℂ)))
  have hexp1 :
      cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((1 : ℚ) / 24) : ℚ) : ℂ) * (τ : ℂ)) *
        (cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((10 : ℚ) / 24) : ℚ) : ℂ) *
            (τ : ℂ)) *
          cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((11 : ℚ) / 24) : ℚ) : ℂ) *
            (τ : ℂ))) = E := by
    have hq_rat : (24 : ℚ) * Rat.periodicBernoulli 2 ((1 : ℚ) / 24) +
        ((24 : ℚ) * Rat.periodicBernoulli 2 ((10 : ℚ) / 24) +
          (24 : ℚ) * Rat.periodicBernoulli 2 ((11 : ℚ) / 24)) =
        (24 : ℚ) * Rat.periodicBernoulli 2 ((3 : ℚ) / 24) +
          ((24 : ℚ) * Rat.periodicBernoulli 2 ((6 : ℚ) / 24) +
            (24 : ℚ) * Rat.periodicBernoulli 2 ((9 : ℚ) / 24)) := by
      repeat rw [periodicBernoulli_two_of_nonneg_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hc_rat : (((24 : ℚ) * Rat.periodicBernoulli 2 ((1 : ℚ) / 24) +
        ((24 : ℚ) * Rat.periodicBernoulli 2 ((10 : ℚ) / 24) +
          (24 : ℚ) * Rat.periodicBernoulli 2 ((11 : ℚ) / 24)) : ℚ) : ℂ) =
        (((24 : ℚ) * Rat.periodicBernoulli 2 ((3 : ℚ) / 24) +
          ((24 : ℚ) * Rat.periodicBernoulli 2 ((6 : ℚ) / 24) +
            (24 : ℚ) * Rat.periodicBernoulli 2 ((9 : ℚ) / 24)) : ℚ) : ℂ) := by
      exact_mod_cast hq_rat
    dsimp only [E]
    simp only [← Complex.exp_add]
    congr 1
    push_cast at hc_rat ⊢
    linear_combination π * I * (τ : ℂ) * hc_rat
  have hexp2 :
      cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((2 : ℚ) / 24) : ℚ) : ℂ) * (τ : ℂ)) *
        (cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((5 : ℚ) / 24) : ℚ) : ℂ) *
            (τ : ℂ)) *
          cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((7 : ℚ) / 24) : ℚ) : ℂ) *
            (τ : ℂ))) =
        q * E := by
    have hq_rat : (24 : ℚ) * Rat.periodicBernoulli 2 ((2 : ℚ) / 24) +
        ((24 : ℚ) * Rat.periodicBernoulli 2 ((5 : ℚ) / 24) +
          (24 : ℚ) * Rat.periodicBernoulli 2 ((7 : ℚ) / 24)) =
        2 + ((24 : ℚ) * Rat.periodicBernoulli 2 ((3 : ℚ) / 24) +
          ((24 : ℚ) * Rat.periodicBernoulli 2 ((6 : ℚ) / 24) +
            (24 : ℚ) * Rat.periodicBernoulli 2 ((9 : ℚ) / 24))) := by
      repeat rw [periodicBernoulli_two_of_nonneg_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hc_rat : (((24 : ℚ) * Rat.periodicBernoulli 2 ((2 : ℚ) / 24) +
        ((24 : ℚ) * Rat.periodicBernoulli 2 ((5 : ℚ) / 24) +
          (24 : ℚ) * Rat.periodicBernoulli 2 ((7 : ℚ) / 24)) : ℚ) : ℂ) =
        ((2 + ((24 : ℚ) * Rat.periodicBernoulli 2 ((3 : ℚ) / 24) +
          ((24 : ℚ) * Rat.periodicBernoulli 2 ((6 : ℚ) / 24) +
            (24 : ℚ) * Rat.periodicBernoulli 2 ((9 : ℚ) / 24))) : ℚ) : ℂ) := by
      exact_mod_cast hq_rat
    dsimp only [q, E]
    simp only [← Complex.exp_add]
    congr 1
    push_cast at hc_rat ⊢
    linear_combination π * I * (τ : ℂ) * hc_rat
  have hsq5 : qPochhammerInf (q ^ 10) (q ^ 24) =
      qPochhammerInf (q ^ 5) (q ^ 12) * qPochhammerInf (-q ^ 5) (q ^ 12) := by
    have h := qPochhammerInf_sq_eq_mul_neg (q ^ 5) (hq_lt (by norm_num : 0 < 12))
    rwa [show (q ^ 5) ^ 2 = q ^ 10 by ring, show (q ^ 12) ^ 2 = q ^ 24 by ring] at h
  have hsq7 : qPochhammerInf (q ^ 14) (q ^ 24) =
      qPochhammerInf (q ^ 7) (q ^ 12) * qPochhammerInf (-q ^ 7) (q ^ 12) := by
    have h := qPochhammerInf_sq_eq_mul_neg (q ^ 7) (hq_lt (by norm_num : 0 < 12))
    rwa [show (q ^ 7) ^ 2 = q ^ 14 by ring, show (q ^ 12) ^ 2 = q ^ 24 by ring] at h
  have hsq1 : qPochhammerInf (q ^ 2) (q ^ 24) =
      qPochhammerInf q (q ^ 12) * qPochhammerInf (-q) (q ^ 12) := by
    have h := qPochhammerInf_sq_eq_mul_neg q (hq_lt (by norm_num : 0 < 12))
    rwa [show (q ^ 12) ^ 2 = q ^ 24 by ring] at h
  have hsq11 : qPochhammerInf (q ^ 22) (q ^ 24) =
      qPochhammerInf (q ^ 11) (q ^ 12) * qPochhammerInf (-q ^ 11) (q ^ 12) := by
    have h := qPochhammerInf_sq_eq_mul_neg (q ^ 11) (hq_lt (by norm_num : 0 < 12))
    rwa [show (q ^ 11) ^ 2 = q ^ 22 by ring, show (q ^ 12) ^ 2 = q ^ 24 by ring] at h
  have heo3 : qPochhammerInf (q ^ 3) (q ^ 12) =
      qPochhammerInf (q ^ 3) (q ^ 24) * qPochhammerInf (q ^ 15) (q ^ 24) := by
    have h := qPochhammerInf_eq_mul_even_odd (q ^ 3) (hq_lt (by norm_num : 0 < 12))
    rwa [show q ^ 3 * q ^ 12 = q ^ 15 by ring, show (q ^ 12) ^ 2 = q ^ 24 by ring] at h
  have heo6 : qPochhammerInf (q ^ 6) (q ^ 12) =
      qPochhammerInf (q ^ 6) (q ^ 24) * qPochhammerInf (q ^ 18) (q ^ 24) := by
    have h := qPochhammerInf_eq_mul_even_odd (q ^ 6) (hq_lt (by norm_num : 0 < 12))
    rwa [show q ^ 6 * q ^ 12 = q ^ 18 by ring, show (q ^ 12) ^ 2 = q ^ 24 by ring] at h
  have heo9 : qPochhammerInf (q ^ 9) (q ^ 12) =
      qPochhammerInf (q ^ 9) (q ^ 24) * qPochhammerInf (q ^ 21) (q ^ 24) := by
    have h := qPochhammerInf_eq_mul_even_odd (q ^ 9) (hq_lt (by norm_num : 0 < 12))
    rwa [show q ^ 9 * q ^ 12 = q ^ 21 by ring, show (q ^ 12) ^ 2 = q ^ 24 by ring] at h
  have heo2 : qPochhammerInf (q ^ 2) (q ^ 2) =
      qPochhammerInf (q ^ 2) (q ^ 6) * qPochhammerInf (q ^ 4) (q ^ 6) *
        qPochhammerInf (q ^ 6) (q ^ 6) := by
    have h := qPochhammerInf_split_mod_three (hq_lt (by norm_num : 0 < 2))
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 2) ^ 3 = q ^ 6 by ring] at h
  have heo3' : qPochhammerInf (q ^ 3) (q ^ 3) =
      qPochhammerInf (q ^ 3) (q ^ 12) * qPochhammerInf (q ^ 6) (q ^ 12) *
        qPochhammerInf (q ^ 9) (q ^ 12) * qPochhammerInf (q ^ 12) (q ^ 12) := by
    have h := qPochhammerInf_split_mod_four (hq_lt (by norm_num : 0 < 3))
    rwa [show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 3) ^ 3 = q ^ 9 by ring,
      show (q ^ 3) ^ 4 = q ^ 12 by ring] at h
  have h1_split : qPochhammerInf q q =
      (qPochhammerInf q (q ^ 12) * qPochhammerInf (q ^ 5) (q ^ 12) *
        qPochhammerInf (q ^ 7) (q ^ 12) * qPochhammerInf (q ^ 11) (q ^ 12)) *
      (qPochhammerInf (q ^ 2) (q ^ 6) * qPochhammerInf (q ^ 4) (q ^ 6) *
        qPochhammerInf (q ^ 6) (q ^ 6)) *
      (qPochhammerInf (q ^ 3) (q ^ 12) * qPochhammerInf (q ^ 9) (q ^ 12)) := by
    have h6 := qPochhammerInf_split_mod_six hq
    have ha1 := qPochhammerInf_eq_mul_even_odd q (hq_lt (by norm_num : 0 < 6))
    have ha3 := qPochhammerInf_eq_mul_even_odd (q ^ 3) (hq_lt (by norm_num : 0 < 6))
    have ha5 := qPochhammerInf_eq_mul_even_odd (q ^ 5) (hq_lt (by norm_num : 0 < 6))
    rw [h6, ha1, ha3, ha5]
    rw [show q * q ^ 6 = q ^ 7 by ring, show q ^ 3 * q ^ 6 = q ^ 9 by ring,
      show q ^ 5 * q ^ 6 = q ^ 11 by ring, show (q ^ 6) ^ 2 = q ^ 12 by ring]
    ring
  have h_even_split : ∀ k : ℕ, 0 < k →
      qPochhammerInf (q ^ k) (q ^ 12) =
        qPochhammerInf (q ^ k) (q ^ 24) * qPochhammerInf (q ^ (k + 12)) (q ^ 24) := fun k _ ↦ by
    have h := qPochhammerInf_eq_mul_even_odd (q ^ k) (hq_lt (by norm_num : 0 < 12))
    rwa [show q ^ k * q ^ 12 = q ^ (k + 12) by rw [← pow_add],
      show (q ^ 12) ^ 2 = q ^ 24 by ring] at h
  have h1_24 : qPochhammerInf q (q ^ 12) =
      qPochhammerInf q (q ^ 24) * qPochhammerInf (q ^ 13) (q ^ 24) := by
    have h := h_even_split 1 (by norm_num)
    rwa [pow_one, show 1 + 12 = 13 from rfl] at h
  have h5_24 : qPochhammerInf (q ^ 5) (q ^ 12) =
      qPochhammerInf (q ^ 5) (q ^ 24) * qPochhammerInf (q ^ 17) (q ^ 24) := by
    have h := h_even_split 5 (by norm_num)
    rwa [show 5 + 12 = 17 from rfl] at h
  have h7_24 : qPochhammerInf (q ^ 7) (q ^ 12) =
      qPochhammerInf (q ^ 7) (q ^ 24) * qPochhammerInf (q ^ 19) (q ^ 24) := by
    have h := h_even_split 7 (by norm_num)
    rwa [show 7 + 12 = 19 from rfl] at h
  have h11_24 : qPochhammerInf (q ^ 11) (q ^ 12) =
      qPochhammerInf (q ^ 11) (q ^ 24) * qPochhammerInf (q ^ 23) (q ^ 24) := by
    have h := h_even_split 11 (by norm_num)
    rwa [show 11 + 12 = 23 from rfl] at h
  have hnum2 : qPochhammerInf (q ^ 3) (q ^ 3) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (qPochhammerInf_ne_zero_of_norm_lt_one (hq_lt (by norm_num))
      (hq_lt (by norm_num))))
      (qPochhammerInf_ne_zero_of_norm_lt_one (hq_lt (by norm_num)) (hq_lt (by norm_num)))
  have h6_eq : qPochhammerInf (q ^ 6) (q ^ 6) =
      qPochhammerInf (q ^ 6) (q ^ 12) * qPochhammerInf (q ^ 12) (q ^ 12) := by
    have h := qPochhammerInf_eq_mul_even_odd (q ^ 6) (hq_lt (by norm_num : 0 < 6))
    rwa [show q ^ 6 * q ^ 6 = q ^ 12 by ring, show (q ^ 6) ^ 2 = q ^ 12 by ring] at h
  have hterm1 :
      (cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((1 : ℚ) / 24) : ℚ) : ℂ) * (τ : ℂ)) *
          qPochhammerInf q (q ^ 24) * qPochhammerInf (q ^ 23) (q ^ 24)) *
        (cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((10 : ℚ) / 24) : ℚ) : ℂ) *
            (τ : ℂ)) *
          qPochhammerInf (q ^ 10) (q ^ 24) * qPochhammerInf (q ^ 14) (q ^ 24)) *
        (cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((11 : ℚ) / 24) : ℚ) : ℂ) *
            (τ : ℂ)) *
          qPochhammerInf (q ^ 11) (q ^ 24) * qPochhammerInf (q ^ 13) (q ^ 24)) *
        (qPochhammerInf (q ^ 3) (q ^ 3) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2)) =
      E * (qPochhammerInf (q ^ 3) (q ^ 24) * qPochhammerInf (q ^ 21) (q ^ 24) *
        (qPochhammerInf (q ^ 6) (q ^ 24) * qPochhammerInf (q ^ 18) (q ^ 24) *
          (qPochhammerInf (q ^ 9) (q ^ 24) * qPochhammerInf (q ^ 15) (q ^ 24)))) *
        (qPochhammerInf (-q ^ 5) (q ^ 12) * qPochhammerInf (-q ^ 7) (q ^ 12) *
          qPochhammerInf (q ^ 12) (q ^ 12) *
          (qPochhammerInf (q ^ 6) (q ^ 6) * qPochhammerInf q q)) := by
    calc _ = (cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((1 : ℚ) / 24) : ℚ) : ℂ) *
                (τ : ℂ)) *
              (cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((10 : ℚ) / 24) : ℚ) : ℂ) *
                  (τ : ℂ)) *
                cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((11 : ℚ) / 24) : ℚ) : ℂ) *
                  (τ : ℂ)))) *
            (qPochhammerInf q (q ^ 24) * qPochhammerInf (q ^ 13) (q ^ 24)) *
            (qPochhammerInf (q ^ 11) (q ^ 24) * qPochhammerInf (q ^ 23) (q ^ 24)) *
            qPochhammerInf (q ^ 10) (q ^ 24) * qPochhammerInf (q ^ 14) (q ^ 24) *
            (qPochhammerInf (q ^ 3) (q ^ 3) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2)) := by ring
      _ = E * (qPochhammerInf q (q ^ 12) * qPochhammerInf (q ^ 5) (q ^ 12) *
              qPochhammerInf (q ^ 7) (q ^ 12) * qPochhammerInf (q ^ 11) (q ^ 12)) *
            (qPochhammerInf (-q ^ 5) (q ^ 12) * qPochhammerInf (-q ^ 7) (q ^ 12)) *
            (qPochhammerInf (q ^ 3) (q ^ 3) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2)) := by
          rw [hexp1, ← h1_24, ← h11_24, hsq5, hsq7]; ring
      _ = E * (qPochhammerInf (q ^ 3) (q ^ 12) * qPochhammerInf (q ^ 6) (q ^ 12) *
              qPochhammerInf (q ^ 9) (q ^ 12)) *
            (qPochhammerInf (-q ^ 5) (q ^ 12) * qPochhammerInf (-q ^ 7) (q ^ 12) *
               qPochhammerInf (q ^ 12) (q ^ 12)) *
            (qPochhammerInf (q ^ 6) (q ^ 6) *
              ((qPochhammerInf q (q ^ 12) * qPochhammerInf (q ^ 5) (q ^ 12) *
                  qPochhammerInf (q ^ 7) (q ^ 12) * qPochhammerInf (q ^ 11) (q ^ 12)) *
                (qPochhammerInf (q ^ 2) (q ^ 6) * qPochhammerInf (q ^ 4) (q ^ 6) *
                  (qPochhammerInf (q ^ 6) (q ^ 12) * qPochhammerInf (q ^ 12) (q ^ 12))) *
                (qPochhammerInf (q ^ 3) (q ^ 12) * qPochhammerInf (q ^ 9) (q ^ 12)))) := by
          rw [heo3', heo2]; ring
      _ = _ := by
          rw [← h6_eq, ← h1_split, heo3, heo6, heo9]; ring
  have hterm2 :
      (cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((2 : ℚ) / 24) : ℚ) : ℂ) * (τ : ℂ)) *
          qPochhammerInf (q ^ 2) (q ^ 24) * qPochhammerInf (q ^ 22) (q ^ 24)) *
        (cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((5 : ℚ) / 24) : ℚ) : ℂ) * (τ : ℂ)) *
          qPochhammerInf (q ^ 5) (q ^ 24) * qPochhammerInf (q ^ 19) (q ^ 24)) *
        (cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((7 : ℚ) / 24) : ℚ) : ℂ) * (τ : ℂ)) *
          qPochhammerInf (q ^ 7) (q ^ 24) * qPochhammerInf (q ^ 17) (q ^ 24)) *
        (qPochhammerInf (q ^ 3) (q ^ 3) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2)) =
      E * (qPochhammerInf (q ^ 3) (q ^ 24) * qPochhammerInf (q ^ 21) (q ^ 24) *
        (qPochhammerInf (q ^ 6) (q ^ 24) * qPochhammerInf (q ^ 18) (q ^ 24) *
          (qPochhammerInf (q ^ 9) (q ^ 24) * qPochhammerInf (q ^ 15) (q ^ 24)))) *
        (q * (qPochhammerInf (-q) (q ^ 12) * qPochhammerInf (-q ^ 11) (q ^ 12) *
          qPochhammerInf (q ^ 12) (q ^ 12)) *
          (qPochhammerInf (q ^ 6) (q ^ 6) * qPochhammerInf q q)) := by
    calc _ = (cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((2 : ℚ) / 24) : ℚ) : ℂ) *
                (τ : ℂ)) *
              (cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((5 : ℚ) / 24) : ℚ) : ℂ) *
                  (τ : ℂ)) *
                cexp (π * I * (((24 : ℚ) * Rat.periodicBernoulli 2 ((7 : ℚ) / 24) : ℚ) : ℂ) *
                  (τ : ℂ)))) *
            (qPochhammerInf (q ^ 5) (q ^ 24) * qPochhammerInf (q ^ 17) (q ^ 24)) *
            (qPochhammerInf (q ^ 7) (q ^ 24) * qPochhammerInf (q ^ 19) (q ^ 24)) *
            qPochhammerInf (q ^ 2) (q ^ 24) * qPochhammerInf (q ^ 22) (q ^ 24) *
            (qPochhammerInf (q ^ 3) (q ^ 3) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2)) := by ring
      _ = E * (qPochhammerInf q (q ^ 12) * qPochhammerInf (q ^ 5) (q ^ 12) *
              qPochhammerInf (q ^ 7) (q ^ 12) * qPochhammerInf (q ^ 11) (q ^ 12)) *
            (q * (qPochhammerInf (-q) (q ^ 12) * qPochhammerInf (-q ^ 11) (q ^ 12))) *
            (qPochhammerInf (q ^ 3) (q ^ 3) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2)) := by
          rw [hexp2, ← h5_24, ← h7_24, hsq1, hsq11]; ring
      _ = E * (qPochhammerInf (q ^ 3) (q ^ 12) * qPochhammerInf (q ^ 6) (q ^ 12) *
              qPochhammerInf (q ^ 9) (q ^ 12)) *
            (q * (qPochhammerInf (-q) (q ^ 12) * qPochhammerInf (-q ^ 11) (q ^ 12) *
              qPochhammerInf (q ^ 12) (q ^ 12))) *
            (qPochhammerInf (q ^ 6) (q ^ 6) *
              ((qPochhammerInf q (q ^ 12) * qPochhammerInf (q ^ 5) (q ^ 12) *
                  qPochhammerInf (q ^ 7) (q ^ 12) * qPochhammerInf (q ^ 11) (q ^ 12)) *
                (qPochhammerInf (q ^ 2) (q ^ 6) * qPochhammerInf (q ^ 4) (q ^ 6) *
                  (qPochhammerInf (q ^ 6) (q ^ 12) * qPochhammerInf (q ^ 12) (q ^ 12))) *
                (qPochhammerInf (q ^ 3) (q ^ 12) * qPochhammerInf (q ^ 9) (q ^ 12)))) := by
          rw [heo3', heo2]; ring
      _ = _ := by
          rw [← h6_eq, ← h1_split, heo3, heo6, heo9]; ring
  refine mul_right_cancel₀ hnum2 ?_
  dsimp only [E] at hterm1 hterm2
  rw [add_mul, hterm1, hterm2, ← mul_add, ← add_mul, hdis]
  ring

/-- Exponent table of the first level-24 generalized eta quotient
$\frac{\eta_{24, 1} \eta_{24, 10} \eta_{24, 11}}{\eta_{24, 3} \eta_{24, 6} \eta_{24, 9}}$. -/
def level24EtaExpFirst (δ g : ℕ) : ℚ :=
  if δ = 24 then
    if g = 1 ∨ g = 10 ∨ g = 11 then 1
    else if g = 3 ∨ g = 6 ∨ g = 9 then -1
    else 0
  else 0

/-- Exponent table of the second level-24 generalized eta quotient
$\frac{\eta_{24, 2} \eta_{24, 5} \eta_{24, 7}}{\eta_{24, 3} \eta_{24, 6} \eta_{24, 9}}$. -/
def level24EtaExpSecond (δ g : ℕ) : ℚ :=
  if δ = 24 then
    if g = 2 ∨ g = 5 ∨ g = 7 then 1
    else if g = 3 ∨ g = 6 ∨ g = 9 then -1
    else 0
  else 0

private lemma ioo_zero_twentyFour_eq :
    Finset.Ioo (0 : ℕ) 24 =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} := by
  decide

/-- Verification of Robins's modularity hypotheses at level $N = 24$ for the first generalized
eta quotient $\frac{\eta_{24, 1} \eta_{24, 10} \eta_{24, 11}}
{\eta_{24, 3} \eta_{24, 6} \eta_{24, 9}}$. -/
theorem robinsModularityCond_level24_first : RobinsModularityCond 24 level24EtaExpFirst := by
  refine ⟨?_, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · intro δ hδ g hg
    constructor
    · intro _
      by_cases h1 : δ = 24 ∧ (g = 1 ∨ g = 10 ∨ g = 11)
      · refine ⟨2, ?_⟩
        rcases h1 with ⟨rfl, hg'⟩
        rcases hg' with rfl | rfl | rfl <;> norm_num [level24EtaExpFirst]
      · by_cases h2 : δ = 24 ∧ (g = 3 ∨ g = 6 ∨ g = 9)
        · refine ⟨-2, ?_⟩
          rcases h2 with ⟨rfl, hg'⟩
          rcases hg' with rfl | rfl | rfl <;> norm_num [level24EtaExpFirst]
        · refine ⟨0, ?_⟩
          simp only [level24EtaExpFirst]
          split_ifs with hd hg1 hg2
          · exfalso; exact h1 ⟨hd, hg1⟩
          · exfalso; exact h2 ⟨hd, hg2⟩
          · norm_num
          · norm_num
    · intro _
      by_cases h1 : δ = 24 ∧ (g = 1 ∨ g = 10 ∨ g = 11)
      · refine ⟨1, ?_⟩
        rcases h1 with ⟨rfl, hg'⟩
        rcases hg' with rfl | rfl | rfl <;> norm_num [level24EtaExpFirst]
      · by_cases h2 : δ = 24 ∧ (g = 3 ∨ g = 6 ∨ g = 9)
        · refine ⟨-1, ?_⟩
          rcases h2 with ⟨rfl, hg'⟩
          rcases hg' with rfl | rfl | rfl <;> norm_num [level24EtaExpFirst]
        · refine ⟨0, ?_⟩
          simp only [level24EtaExpFirst]
          split_ifs with hd hg1 hg2
          · exfalso; exact h1 ⟨hd, hg1⟩
          · exfalso; exact h2 ⟨hd, hg2⟩
          · norm_num
          · norm_num
  · rw [Finset.sum_eq_single 24
      (fun δ _ hδ ↦ Finset.sum_eq_zero fun g _ ↦ by simp [level24EtaExpFirst, hδ])
      (fun h24 ↦ absurd (by decide : 24 ∈ Nat.divisors 24) h24), ioo_zero_twentyFour_eq]
    norm_num [level24EtaExpFirst]
    repeat rw [periodicBernoulli_two_of_nonneg_lt_one (by norm_num) (by norm_num)]
    norm_num
  · rw [Finset.sum_eq_single 24
      (fun δ _ hδ ↦ Finset.sum_eq_zero fun g _ ↦ by simp [level24EtaExpFirst, hδ])
      (fun h24 ↦ absurd (by decide : 24 ∈ Nat.divisors 24) h24), ioo_zero_twentyFour_eq]
    norm_num [level24EtaExpFirst]

/-- Verification of Robins's modularity hypotheses at level $N = 24$ for the second generalized
eta quotient $\frac{\eta_{24, 2} \eta_{24, 5} \eta_{24, 7}}
{\eta_{24, 3} \eta_{24, 6} \eta_{24, 9}}$. -/
theorem robinsModularityCond_level24_second : RobinsModularityCond 24 level24EtaExpSecond := by
  refine ⟨?_, ⟨1, ?_⟩, ⟨0, ?_⟩⟩
  · intro δ hδ g hg
    constructor
    · intro _
      by_cases h1 : δ = 24 ∧ (g = 2 ∨ g = 5 ∨ g = 7)
      · refine ⟨2, ?_⟩
        rcases h1 with ⟨rfl, hg'⟩
        rcases hg' with rfl | rfl | rfl <;> norm_num [level24EtaExpSecond]
      · by_cases h2 : δ = 24 ∧ (g = 3 ∨ g = 6 ∨ g = 9)
        · refine ⟨-2, ?_⟩
          rcases h2 with ⟨rfl, hg'⟩
          rcases hg' with rfl | rfl | rfl <;> norm_num [level24EtaExpSecond]
        · refine ⟨0, ?_⟩
          simp only [level24EtaExpSecond]
          split_ifs with hd hg1 hg2
          · exfalso; exact h1 ⟨hd, hg1⟩
          · exfalso; exact h2 ⟨hd, hg2⟩
          · norm_num
          · norm_num
    · intro _
      by_cases h1 : δ = 24 ∧ (g = 2 ∨ g = 5 ∨ g = 7)
      · refine ⟨1, ?_⟩
        rcases h1 with ⟨rfl, hg'⟩
        rcases hg' with rfl | rfl | rfl <;> norm_num [level24EtaExpSecond]
      · by_cases h2 : δ = 24 ∧ (g = 3 ∨ g = 6 ∨ g = 9)
        · refine ⟨-1, ?_⟩
          rcases h2 with ⟨rfl, hg'⟩
          rcases hg' with rfl | rfl | rfl <;> norm_num [level24EtaExpSecond]
        · refine ⟨0, ?_⟩
          simp only [level24EtaExpSecond]
          split_ifs with hd hg1 hg2
          · exfalso; exact h1 ⟨hd, hg1⟩
          · exfalso; exact h2 ⟨hd, hg2⟩
          · norm_num
          · norm_num
  · rw [Finset.sum_eq_single 24
      (fun δ _ hδ ↦ Finset.sum_eq_zero fun g _ ↦ by simp [level24EtaExpSecond, hδ])
      (fun h24 ↦ absurd (by decide : 24 ∈ Nat.divisors 24) h24), ioo_zero_twentyFour_eq]
    norm_num [level24EtaExpSecond]
    repeat rw [periodicBernoulli_two_of_nonneg_lt_one (by norm_num) (by norm_num)]
    norm_num
  · rw [Finset.sum_eq_single 24
      (fun δ _ hδ ↦ Finset.sum_eq_zero fun g _ ↦ by simp [level24EtaExpSecond, hδ])
      (fun h24 ↦ absurd (by decide : 24 ∈ Nat.divisors 24) h24), ioo_zero_twentyFour_eq]
    norm_num [level24EtaExpSecond]

end EtaProductIdentities

end Papers.arxiv_2510_17209
