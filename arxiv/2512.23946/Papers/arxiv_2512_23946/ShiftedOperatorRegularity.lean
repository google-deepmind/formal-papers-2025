module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23946.ShiftedOperator
public import Papers.arxiv_2512_23946.ShiftedOperatorPrimitives

/-!
# $H^4((-1, 1))$ Regularity of the Shifted Operator $Y_\nu$ (Proposition 3.1(iii))

Formalizes Proposition 3.1(iii) (`\label{PropOpe_P}`, lines 334–356 of
`Navier-revision.tex`): for every $k \in \mathbb{R}$,
$\mu > 0$, $\nu \ge \mathrm{shiftedBilinearShift}\,\mu\,\Xi$, and $f \in L^2((-1, 1))$,
the shifted equation $Y_\nu \phi = f$ admits a unique solution $\phi \in H^4((-1, 1))$
satisfying the Navier–slip boundary conditions `\eqref{BoundOde}`.

## Main declarations

* `Papers.arxiv_2512_23946.existsUnique_opYnu_h4_sol`: unique $H^4((-1, 1))$
  solvability of $Y_\nu \phi = f$ under `\eqref{BoundOde}` (Prop. 3.1(iii)).
* `Papers.arxiv_2512_23946.exists_nu_threshold_opYnu_h4_sol`: uniform-in-$k$ threshold
  version over $\nu \ge \nu_0(\mu, \Xi) > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23946

open MeasureTheory Set
open scoped InnerProductSpace

/-- **Proposition 3.1(iii) (`\label{PropOpe_P}`)**: for $k \in \mathbb{R}$, $\mu > 0$,
$\nu \ge \mathrm{shiftedBilinearShift}\,\mu\,\Xi$, and $f \in L^2((-1, 1))$, $Y_\nu \phi = f$
admits a unique $H^4((-1, 1))$ solution satisfying `\eqref{BoundOde}`. -/
theorem existsUnique_opYnu_h4_sol {k μ ν : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) (hν : shiftedBilinearShift μ Ξ ≤ ν) (f : L2Slab1D) :
    ∃! ϕ : H4Slab,
      ϕ.val (-1) = 0 ∧ ϕ.val 1 = 0 ∧
      μ * ϕ.d2 1 = Ξ.2 * ϕ.d1 1 ∧ μ * ϕ.d2 (-1) = -Ξ.1 * ϕ.d1 (-1) ∧
      (opYnu k μ ν ϕ : ℝ → ℝ) =ᵐ[slabMeasure1D] (f : ℝ → ℝ) := by
  let ℓ : H2ZeroHilbert →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ L2Slab1D f).comp
    ((TauCeti.Wkp.valueL 2).comp
      (H2ZeroSlab.toWkpCLM.comp H2ZeroHilbert.equivSlab.toLinearIsometry.toContinuousLinearMap))
  obtain ⟨u, hu_sol⟩ := exists_shiftedBilinearForm_sol (k := k) hμ hν ℓ
  have hu_var (θ : H2ZeroSlab) :
      shiftedBilinearForm k μ Ξ ν u θ = ∫ x in (-1 : ℝ)..1, (f : ℝ → ℝ) x * θ.val x := by
    have hℓv : ℓ ⟨θ⟩ = ⟪f, TauCeti.Wkp.value 2 θ.1⟫_ℝ := by
      dsimp only [ℓ]
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, InnerProductSpace.toDual_apply_apply]
      rw [H2ZeroHilbert.equivSlab_apply, H2ZeroSlab.toWkpCLM_apply, TauCeti.Wkp.valueL_apply]
    exact (hu_sol θ).trans (hℓv.trans (l2Slab_inner_eq_ii f (TauCeti.Wkp.value 2 θ.1) .rfl
      θ.val_ae_eq_value))
  obtain ⟨hF₂_cont, hF₂_m1, F₂_wkp, hF₂_val, hF₂_d2, hF₂_ibp⟩ :=
    exists_wkp2_double_primitive (Lp.memLp f)
  let F₂ (x : ℝ) := ∫ s in (-1 : ℝ)..x, ∫ t in (-1 : ℝ)..s, (f : ℝ → ℝ) t
  have hmem_u := memLp_slab_of_continuousOn u.continuousOn_val
  obtain ⟨hP₂_cont, hP₂_m1, P₂_wkp, hP₂_val, hP₂_d2, hP₂_ibp⟩ :=
    exists_wkp2_double_primitive hmem_u
  let P₂ (x : ℝ) := ∫ s in (-1 : ℝ)..x, ∫ t in (-1 : ℝ)..s, u.val t
  have hmem_one := memLp_slab_of_continuousOn (continuousOn_const (c := (1 : ℝ)))
  have hmem_id := memLp_slab_of_continuousOn continuousOn_id
  have hmem_P₂ := memLp_slab_of_continuousOn hP₂_cont
  have hmem_F₂ := memLp_slab_of_continuousOn hF₂_cont
  let oneL2 := hmem_one.toLp _; let idL2 := hmem_id.toLp _
  let uL2 := hmem_u.toLp _; let P₂L2 := hmem_P₂.toLp _; let F₂L2 := hmem_F₂.toLp _
  let c₁ := 2 * μ * k ^ 2 + ν; let c₀ := μ * k ^ 4 + ν * k ^ 2
  let W := μ • u.deriv2Lp - c₁ • uL2 + c₀ • P₂L2 - F₂L2
  have hvar (θ : H2ZeroSlab) : ⟪W, θ.deriv2Lp⟫_ℝ =
      (Ξ.2 * u.deriv 1 + c₀ * P₂ 1 - F₂ 1) * θ.deriv 1 + Ξ.1 * u.deriv (-1) * θ.deriv (-1) := by
    have hw := hu_var θ
    rw [shiftedBilinearForm_def, navierBilinearForm_split, dirichletForm_split] at hw
    have hibp_d1 : ∫ x in (-1 : ℝ)..1, u.deriv x * θ.deriv x =
        -∫ x in (-1 : ℝ)..1, u.val x * (θ.deriv2Lp : ℝ → ℝ) x := by
      have h := int_d2Lp_mul_val_eq θ u
      rw [intervalIntegral.integral_congr (g := fun x ↦ u.deriv x * θ.deriv x)
        fun _ _ ↦ mul_comm _ _, intervalIntegral.integral_congr
        (g := fun x ↦ u.val x * (θ.deriv2Lp : ℝ → ℝ) x) fun _ _ ↦ mul_comm _ _] at h; linarith
    rw [hibp_d1, hP₂_ibp θ, hF₂_ibp θ] at hw
    simp only [W, inner_add_left, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
    rw [l2Slab_inner_eq_ii _ _ .rfl .rfl, l2Slab_inner_eq_ii _ _ hmem_u.coeFn_toLp.symm .rfl,
      l2Slab_inner_eq_ii _ _ hmem_P₂.coeFn_toLp.symm .rfl,
      l2Slab_inner_eq_ii _ _ hmem_F₂.coeFn_toLp.symm .rfl]
    dsimp only [c₁, c₀, P₂, F₂] at *; linarith
  obtain ⟨a, b, hab⟩ := mem_span_one_id_of_orth_deriv2 hmem_one hmem_id hvar
  have hW_eq : μ • u.deriv2Lp = a • oneL2 + b • idL2 + c₁ • uL2 - c₀ • P₂L2 + F₂L2 := by
    have h : W = a • oneL2 + b • idL2 := hab
    dsimp only [W] at h; rw [← h]; abel
  obtain ⟨oneWkp, hone_val, hone_d2⟩ := exists_one_wkp2
  obtain ⟨idWkp, hid_val, hid_d2⟩ := exists_id_wkp2
  let w : TauCeti.Wkp volume unitIntervalOpens 2 2 :=
    μ⁻¹ • (a • oneWkp + b • idWkp + c₁ • u.1 - c₀ • P₂_wkp + F₂_wkp)
  have hw_val : TauCeti.Wkp.value 2 w = u.deriv2Lp := by
    have hvw : TauCeti.Wkp.value 2 (a • oneWkp + b • idWkp + c₁ • u.1 - c₀ • P₂_wkp + F₂_wkp) =
        μ • u.deriv2Lp := by
      rw [TauCeti.Wkp.value_add 2, TauCeti.Wkp.value_sub 2, TauCeti.Wkp.value_add 2,
        TauCeti.Wkp.value_add 2, TauCeti.Wkp.value_smul 2, TauCeti.Wkp.value_smul 2,
        TauCeti.Wkp.value_smul 2, TauCeti.Wkp.value_smul 2]
      rw [Lp.ext (hone_val.trans hmem_one.coeFn_toLp.symm),
        Lp.ext (hid_val.trans hmem_id.coeFn_toLp.symm),
        Lp.ext (u.val_ae_eq_value.symm.trans hmem_u.coeFn_toLp.symm),
        Lp.ext (hP₂_val.trans hmem_P₂.coeFn_toLp.symm),
        Lp.ext (hF₂_val.trans hmem_F₂.coeFn_toLp.symm), hW_eq]
    dsimp only [w]; rw [TauCeti.Wkp.value_smul, hvw, inv_smul_smul₀ hμ.ne']
  obtain ⟨ϕ, hϕ_prop, hϕ_d4⟩ := H4Slab.exists_of_deriv2_eq_wkp2 u w hw_val
  let g (x : ℝ) := (a + b * x + c₁ * u.val x - c₀ * P₂ x + F₂ x) / μ
  have hgC : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    ((((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.mul u.continuousOn_val)).sub
      (continuousOn_const.mul hP₂_cont)).add hF₂_cont).div_const μ
  have hrhs_ae : ((a • oneL2 + b • idL2 + c₁ • uL2 - c₀ • P₂L2 + F₂L2 : L2Slab1D) : ℝ → ℝ)
      =ᵐ[slabMeasure1D] fun x ↦ a + b * x + c₁ * u.val x - c₀ * P₂ x + F₂ x := by
    have e1 := ae_eq_add_lp (ae_eq_smul_lp a hmem_one.coeFn_toLp)
      (ae_eq_smul_lp b hmem_id.coeFn_toLp)
    have e2 := ae_eq_add_lp e1 (ae_eq_smul_lp c₁ hmem_u.coeFn_toLp)
    have e3 := ae_eq_sub_lp e2 (ae_eq_smul_lp c₀ hmem_P₂.coeFn_toLp)
    exact (ae_eq_add_lp e3 hmem_F₂.coeFn_toLp).trans
      (.of_forall fun _ ↦ by dsimp only [id_eq]; ring)
  have hd2_ae : (u.deriv2Lp : ℝ → ℝ) =ᵐ[slabMeasure1D] g := by
    filter_upwards [ae_eq_smul_lp μ (.rfl : (u.deriv2Lp : ℝ → ℝ) =ᵐ[slabMeasure1D] _),
      (Lp.ext_iff.mp hW_eq).trans hrhs_ae] with x hl hr
    have heq : μ * (u.deriv2Lp : ℝ → ℝ) x = a + b * x + c₁ * u.val x - c₀ * P₂ x + F₂ x :=
      hl.symm.trans hr
    dsimp only [g]; exact (eq_div_iff hμ.ne').mpr (by linarith)
  have hϕ_d2 {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : ϕ.d2 x = g x :=
    (hϕ_prop hx).2.2.trans (rep_firstOrder_eq hgC (hw_val ▸ hd2_ae) hx)
  obtain ⟨hbc1_eq, hbcm1_eq⟩ := opYnu_h4_bc_of_span hmem_one hmem_id hab hvar
  have hbc1 : μ * ϕ.d2 1 = Ξ.2 * ϕ.d1 1 := by
    rw [hϕ_d2 (by norm_num), (hϕ_prop (by norm_num)).2.1]
    dsimp only [g]; rw [u.val_one, mul_div_cancel₀ _ hμ.ne']; linarith
  have hbcm1 : μ * ϕ.d2 (-1) = -Ξ.1 * ϕ.d1 (-1) := by
    rw [hϕ_d2 (by norm_num), (hϕ_prop (by norm_num)).2.1]
    dsimp only [g, P₂, F₂] at *; rw [u.val_neg_one, hP₂_m1, hF₂_m1, mul_div_cancel₀ _ hμ.ne']
    linarith
  have h_ode : (opYnu k μ ν ϕ : ℝ → ℝ) =ᵐ[slabMeasure1D] (f : ℝ → ℝ) := by
    have hd4_lp := opYnu_h4_d4Lp_eq hone_d2 hid_d2 hP₂_d2 hF₂_d2 hmem_u.coeFn_toLp.symm hϕ_d4
    have hd4_ae : (ϕ.d4Lp : ℝ → ℝ) =ᵐ[slabMeasure1D]
        fun x ↦ μ⁻¹ * (c₁ * (u.deriv2Lp : ℝ → ℝ) x - c₀ * u.val x + (f : ℝ → ℝ) x) :=
      (Lp.ext_iff.mp hd4_lp).trans (ae_eq_smul_lp μ⁻¹ (ae_eq_add_lp
        (ae_eq_sub_lp (ae_eq_smul_lp c₁ (.rfl : (u.deriv2Lp : ℝ → ℝ) =ᵐ[slabMeasure1D] _))
          (ae_eq_smul_lp c₀ hmem_u.coeFn_toLp)) .rfl))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hd4_ae, hd2_ae] with x hx hd4 hd2
    rw [opYnu_def, (hϕ_prop (Ioo_subset_Icc_self hx)).1,
      (hϕ_d2 (Ioo_subset_Icc_self hx)).trans hd2.symm, hd4]
    dsimp only [c₁, c₀]; field_simp [hμ.ne']; ring
  exact ⟨ϕ, ⟨(hϕ_prop (by norm_num)).1.trans u.val_neg_one,
    (hϕ_prop (by norm_num)).1.trans u.val_one, hbc1, hbcm1, h_ode⟩, fun ψ hψ ↦
    opYnu_h4_sol_uniq hμ hν hψ ⟨(hϕ_prop (by norm_num)).1.trans u.val_neg_one,
      (hϕ_prop (by norm_num)).1.trans u.val_one, hbc1, hbcm1, h_ode⟩⟩

/-- Threshold version of Proposition 3.1(iii) (`\label{PropOpe_P}`): for $\mu > 0$ and
$\Xi \in \mathbb{R}^2$, there is $\nu_0 > 0$ such that $Y_\nu \phi = f$ has a unique
$H^4((-1, 1))$ solution under `\eqref{BoundOde}` for all $k \in \mathbb{R}$ and $\nu \ge \nu_0$. -/
theorem exists_nu_threshold_opYnu_h4_sol (μ : ℝ) (hμ : 0 < μ) (Ξ : ℝ × ℝ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ {k ν : ℝ}, ν₀ ≤ ν → ∀ f : L2Slab1D,
      ∃! ϕ : H4Slab,
        ϕ.val (-1) = 0 ∧ ϕ.val 1 = 0 ∧
        μ * ϕ.d2 1 = Ξ.2 * ϕ.d1 1 ∧ μ * ϕ.d2 (-1) = -Ξ.1 * ϕ.d1 (-1) ∧
        (opYnu k μ ν ϕ : ℝ → ℝ) =ᵐ[slabMeasure1D] (f : ℝ → ℝ) :=
  ⟨shiftedBilinearShift μ Ξ, by rw [shiftedBilinearShift_def]; positivity,
    fun hν f ↦ existsUnique_opYnu_h4_sol hμ hν f⟩

end Papers.arxiv_2512_23946
