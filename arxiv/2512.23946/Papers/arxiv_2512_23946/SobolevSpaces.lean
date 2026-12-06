module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Canonical 1D Sobolev Spaces $\tilde{H}^1((-1,1))$, $\tilde{H}^2((-1,1))$, and $H^4((-1,1))$

Canonical trace-kernel Sobolev spaces on the 1D slab cross-section $(-1, 1)$ built directly on
`TauCeti.W1p` and `TauCeti.Wkp`, together with continuous representatives, Poincaré inequality,
second-derivative isomorphism `H2ZeroSlab ≃L[ℝ] L2Slab1D`, and `H4Slab` extension/uniqueness
lemmas under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_23946.unitIntervalOpens`, `Papers.arxiv_2512_23946.neg_one_lt_one_slab`,
  `Papers.arxiv_2512_23946.slabMeasure1D`, `Papers.arxiv_2512_23946.L2Slab1D`.
* `Papers.arxiv_2512_23946.H1ZeroSlab`,
  `Papers.arxiv_2512_23946.H1ZeroSlab.integral_sq_le_two_mul_integral_deriv_sq`.
* `Papers.arxiv_2512_23946.h2TraceCLM`, `Papers.arxiv_2512_23946.H2ZeroSlab`,
  `Papers.arxiv_2512_23946.H2ZeroSlab.deriv2CLE`,
  `Papers.arxiv_2512_23946.H2ZeroSlab.ofContDiff2`.
* `Papers.arxiv_2512_23946.H4Slab`, `Papers.arxiv_2512_23946.H4Slab.val_ae_eq_value`,
  `Papers.arxiv_2512_23946.H4Slab.ext_val`,
  `Papers.arxiv_2512_23946.H4Slab.d2_ae_eq_value`,
  `Papers.arxiv_2512_23946.H4Slab.exists_of_deriv2_eq_wkp2`.

## Source correspondence

- `Navier-revision.tex` (`\label{PropMuC}`, `\label{PropOpe_P}`,
  `\label{PropOpe_S}`, `\label{ThmSpectral}`): `unitIntervalOpens`, `L2Slab1D`, `H1ZeroSlab`,
  `H2ZeroSlab`, `H4Slab`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23946

open MeasureTheory Set InnerProductSpace TopologicalSpace
open scoped Interval Topology

/-! ### Canonical 1D Sobolev spaces $\tilde{H}^1((-1,1))$, $\tilde{H}^2((-1,1))$, $H^4((-1,1))$ -/

/-- The open interval $(-1, 1) \subset \mathbb{R}$ as an element of `TopologicalSpace.Opens ℝ`. -/
abbrev unitIntervalOpens : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
/-- Strict endpoint inequality $-1 < 1$ for the slab interval $(-1, 1)$. -/
theorem neg_one_lt_one_slab : (-1 : ℝ) < 1 := by norm_num
/-- Restricted Lebesgue measure on $(-1, 1)$. -/
abbrev slabMeasure1D : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
/-- Canonical real $L^2((-1, 1))$ space on the 1D slab cross-section. -/
abbrev L2Slab1D := Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))

private def repOnIcc1D (v : TauCeti.W1p volume unitIntervalOpens 2) (x : ℝ) : ℝ := by
  classical exact if hx : x ∈ Icc (-1 : ℝ) 1 then
    TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab v ⟨x, hx⟩ else 0
private lemma repOnIcc1D_of_mem {v : TauCeti.W1p volume unitIntervalOpens 2} {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    repOnIcc1D v x = TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab v ⟨x, hx⟩ := by
  classical simp [repOnIcc1D, hx]
private lemma repOnIcc1D_of_not_mem {v : TauCeti.W1p volume unitIntervalOpens 2} {x : ℝ}
    (hx : x ∉ Icc (-1 : ℝ) 1) : repOnIcc1D v x = 0 := by classical simp [repOnIcc1D, hx]
private lemma continuousOn_repOnIcc1D (v : TauCeti.W1p volume unitIntervalOpens 2) :
    ContinuousOn (repOnIcc1D v) (Icc (-1 : ℝ) 1) := by
  refine (((TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab v).continuous.comp
    (continuous_projIcc (h := neg_one_lt_one_slab.le))).continuousOn).congr fun x hx ↦ ?_
  rw [repOnIcc1D_of_mem hx]; simp [projIcc_of_mem neg_one_lt_one_slab.le hx]
private lemma hasDerivAt_repOnIcc1D_of_value_eq_gradient
    {v w : TauCeti.W1p volume unitIntervalOpens 2}
    (hvw : TauCeti.W1p.value w = TauCeti.W1p.gradient v) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (repOnIcc1D v) (repOnIcc1D w x) x := by
  set G : ℝ → ℝ := fun t ↦
    TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab w
      (projIcc (-1) 1 neg_one_lt_one_slab.le t)
  have hGcont : Continuous G :=
    (TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab w).continuous.comp continuous_projIcc
  have hGae : (TauCeti.W1p.gradient v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] G := by
    rw [← hvw]; exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL neg_one_lt_one_slab w
  let vLeft := TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab v
    ⟨-1, left_mem_Icc.mpr neg_one_lt_one_slab.le⟩
  have hprim : HasDerivAt (fun t ↦ vLeft + ∫ s in (-1 : ℝ)..t, G s) (G x) x := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hGcont.intervalIntegrable (-1) x)
      (hGcont.stronglyMeasurableAtFilter volume (𝓝 x)) hGcont.continuousAt).const_add vLeft
  have hEq : repOnIcc1D v =ᶠ[𝓝 x] fun t ↦ vLeft + ∫ s in (-1 : ℝ)..t, G s := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    have htIcc : t ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
      neg_one_lt_one_slab v ⟨-1, left_mem_Icc.mpr neg_one_lt_one_slab.le⟩ ⟨t, htIcc⟩
    have hint : ∫ s in (-1 : ℝ)..t, (TauCeti.W1p.gradient v : ℝ → ℝ) s =
        ∫ s in (-1 : ℝ)..t, G s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hGae] with s hs hsI
      rw [uIoc_of_le ht.1.le] at hsI; exact hs ⟨hsI.1, hsI.2.trans_lt ht.2⟩
    linarith [repOnIcc1D_of_mem (v := v) htIcc]
  have hGx : G x = repOnIcc1D w x := by
    rw [repOnIcc1D_of_mem (Ioo_subset_Icc_self hx)]
    simp [G, projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self hx)]
  rw [← hGx]; exact hprim.congr_of_eventuallyEq hEq

private lemma memLp_two_of_continuousOn_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  (memLp_two_iff_integrable_sq
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mpr
    ((hf.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)

/-- Canonical Hilbert space $\tilde{H}^1((-1, 1)) = \{ u \in H^1((-1, 1)) : u(\pm 1) = 0 \}$. -/
abbrev H1ZeroSlab := ↥(TauCeti.W1p.intervalTraceL (p := 2) neg_one_lt_one_slab).ker

namespace H1ZeroSlab
/-- Continuous linear inclusion $\tilde{H}^1((-1, 1)) \hookrightarrow H^1((-1, 1))$. -/
def toW1pCLM : H1ZeroSlab →L[ℝ] TauCeti.W1p volume unitIntervalOpens 2 :=
  (TauCeti.W1p.intervalTraceL (p := 2) neg_one_lt_one_slab).ker.subtypeL
theorem toW1pCLM_apply (u : H1ZeroSlab) : toW1pCLM u = u.1 := by rfl
/-- Continuous linear map taking $u \in \tilde{H}^1((-1, 1))$ to its $C([-1, 1], \mathbb{R})$
representative. -/
def repCLM : H1ZeroSlab →L[ℝ] C(Icc (-1 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_slab).comp toW1pCLM
@[simp] theorem repCLM_apply (u : H1ZeroSlab) :
    repCLM u = TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab u.1 := by rfl
/-- Continuous representative of $u \in \tilde{H}^1((-1, 1))$ on $[-1, 1]$ ($0$ outside). -/
def val (u : H1ZeroSlab) (x : ℝ) : ℝ := repOnIcc1D u.1 x
theorem val_of_mem {u : H1ZeroSlab} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    val u x = TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab u.1 ⟨x, hx⟩ :=
  repOnIcc1D_of_mem hx
theorem val_apply_of_not_mem {u : H1ZeroSlab} {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) :
    val u x = 0 := repOnIcc1D_of_not_mem hx
@[simp] theorem val_zero (x : ℝ) : val (0 : H1ZeroSlab) x = 0 := by
  classical by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [val_of_mem hx, Submodule.coe_zero, map_zero, ContinuousMap.zero_apply]
  · exact val_apply_of_not_mem hx
theorem val_add (u v : H1ZeroSlab) (x : ℝ) : val (u + v) x = val u x + val v x := by
  classical by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [val_of_mem hx, val_of_mem hx, val_of_mem hx, Submodule.coe_add, map_add,
      ContinuousMap.add_apply]
  · simp [val_apply_of_not_mem hx]
theorem val_smul (c : ℝ) (u : H1ZeroSlab) (x : ℝ) : val (c • u) x = c * val u x := by
  classical by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [val_of_mem hx, val_of_mem hx, Submodule.coe_smul, map_smul, ContinuousMap.smul_apply,
      smul_eq_mul]
  · simp [val_apply_of_not_mem hx]
theorem val_sub (u v : H1ZeroSlab) (x : ℝ) : val (u - v) x = val u x - val v x := by
  rw [sub_eq_add_neg, val_add, show -v = (-1 : ℝ) • v by simp, val_smul]; ring
@[simp] theorem val_neg_one (u : H1ZeroSlab) : val u (-1) = 0 := by
  have htr : TauCeti.W1p.intervalTraceL neg_one_lt_one_slab u.1 = 0 := u.2
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  rw [val_of_mem (left_mem_Icc.mpr neg_one_lt_one_slab.le)]; exact congrArg Prod.fst htr
@[simp] theorem val_one (u : H1ZeroSlab) : val u 1 = 0 := by
  have htr : TauCeti.W1p.intervalTraceL neg_one_lt_one_slab u.1 = 0 := u.2
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  rw [val_of_mem (right_mem_Icc.mpr neg_one_lt_one_slab.le)]; exact congrArg Prod.snd htr
theorem continuousOn_val (u : H1ZeroSlab) : ContinuousOn (val u) (Icc (-1 : ℝ) 1) :=
  continuousOn_repOnIcc1D u.1
theorem val_ae_eq_value (u : H1ZeroSlab) :
    val u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] TauCeti.W1p.value u.1 := by
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL neg_one_lt_one_slab u.1,
    ae_restrict_mem measurableSet_Ioo] with x hx hxI
  rw [hx, val_of_mem (Ioo_subset_Icc_self hxI)]
  simp [projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self hxI)]
/-- Continuous linear weak-derivative map $\tilde{H}^1((-1, 1)) \to L^2((-1, 1))$. -/
def derivLpCLM : H1ZeroSlab →L[ℝ] L2Slab1D := TauCeti.W1p.gradientL.comp toW1pCLM
/-- Weak first derivative $u' \in L^2((-1, 1))$ of $u \in \tilde{H}^1((-1, 1))$. -/
def derivLp (u : H1ZeroSlab) : L2Slab1D := TauCeti.W1p.gradient u.1
theorem derivLp_def (u : H1ZeroSlab) : derivLp u = TauCeti.W1p.gradient u.1 := by rfl
@[simp] theorem derivLpCLM_apply (u : H1ZeroSlab) : derivLpCLM u = derivLp u :=
  TauCeti.W1p.gradientL_apply u.1
@[simp] theorem derivLp_zero : derivLp (0 : H1ZeroSlab) = 0 := by rw [← derivLpCLM_apply, map_zero]
theorem derivLp_add (u v : H1ZeroSlab) : derivLp (u + v) = derivLp u + derivLp v := by
  simp only [← derivLpCLM_apply, map_add]
theorem derivLp_sub (u v : H1ZeroSlab) : derivLp (u - v) = derivLp u - derivLp v := by
  simp only [← derivLpCLM_apply, map_sub]
theorem derivLp_smul (c : ℝ) (u : H1ZeroSlab) : derivLp (c • u) = c • derivLp u := by
  simp only [← derivLpCLM_apply, map_smul]
theorem integral_deriv_eq_val_sub (u : H1ZeroSlab) {s x : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∫ t in s..x, (derivLp u : ℝ → ℝ) t = val u x - val u s := by
  rw [val_of_mem hx, val_of_mem hs, derivLp_def]
  exact TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
    neg_one_lt_one_slab u.1 ⟨s, hs⟩ ⟨x, hx⟩
theorem val_apply_of_mem {u : H1ZeroSlab} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    val u x = ∫ t in (-1 : ℝ)..x, (derivLp u : ℝ → ℝ) t := by
  rw [integral_deriv_eq_val_sub u (by norm_num) hx, val_neg_one u, sub_zero]
theorem integral_deriv_eq_zero (u : H1ZeroSlab) :
    ∫ t in (-1 : ℝ)..1, (derivLp u : ℝ → ℝ) t = 0 := by
  rw [← val_apply_of_mem (u := u) (by norm_num), val_one u]
theorem ext {u v : H1ZeroSlab} (h : derivLp u = derivLp v) : u = v := by
  apply Subtype.ext; apply TauCeti.W1p.intervalRepresentativeL_injective neg_one_lt_one_slab
  ext x; rw [← val_of_mem (u := u) x.2, ← val_of_mem (u := v) x.2,
    val_apply_of_mem x.2, val_apply_of_mem x.2, h]
@[simp] theorem derivLp_eq_zero_iff {u : H1ZeroSlab} : derivLp u = 0 ↔ u = 0 :=
  ⟨fun h ↦ ext (h.trans derivLp_zero.symm), fun h ↦ h ▸ derivLp_zero⟩
theorem integrableOn_deriv_Icc (u : H1ZeroSlab) :
    IntegrableOn (derivLp u : ℝ → ℝ) (Icc (-1 : ℝ) 1) volume :=
  IntegrableOn.congr_set_ae ((Lp.memLp (derivLp u)).integrable one_le_two) Ioo_ae_eq_Icc.symm
theorem intervalIntegrable_deriv (u : H1ZeroSlab) {a b : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    IntervalIntegrable (derivLp u : ℝ → ℝ) volume a b :=
  ((integrableOn_deriv_Icc u).mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- One-dimensional Poincaré inequality on $[-1, 1]$: for every $u \in \tilde{H}^1((-1, 1))$,
$\int_{-1}^1 u(x)^2\,dx \le 2 \int_{-1}^1 (u'(x))^2\,dx$. -/
theorem integral_sq_le_two_mul_integral_deriv_sq (u : H1ZeroSlab) :
    ∫ x in (-1 : ℝ)..1, (val u x) ^ 2 ≤
      2 * ∫ x in (-1 : ℝ)..1, ((derivLp u : ℝ → ℝ) x) ^ 2 := by
  have hsq_ioo : IntegrableOn (fun t ↦ ((derivLp u : ℝ → ℝ) t) ^ 2) (Ioo (-1 : ℝ) 1) volume := by
    change Integrable (fun t ↦ ((derivLp u : ℝ → ℝ) t) ^ 2) (volume.restrict (Ioo (-1 : ℝ) 1))
    simpa [Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (derivLp u)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hsq_int : IntervalIntegrable (fun t ↦ ((derivLp u : ℝ → ℝ) t) ^ 2) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hsq_ioo
  have hpt : ∀ x ∈ Icc (-1 : ℝ) 1,
      (val u x) ^ 2 ≤ (x + 1) * ∫ t in (-1 : ℝ)..1, ((derivLp u : ℝ → ℝ) t) ^ 2 := by
    intro x hx; rw [val_apply_of_mem hx]
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · simp
    · have hpos : 0 < x + 1 := by linarith
      let g : ℝ → ℝ := derivLp u
      set I1 := ∫ t in (-1 : ℝ)..x, g t
      set I2 := ∫ t in (-1 : ℝ)..x, (g t) ^ 2
      set c := I1 / (x + 1)
      have hg_int : IntervalIntegrable g volume (-1) x :=
        intervalIntegrable_deriv u (by norm_num) hx
      have hg2_int : IntervalIntegrable (fun t ↦ (g t) ^ 2) volume (-1) x := hsq_int.mono_set (by
        rw [uIcc_of_le hlt.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right hx.2)
      have hquad : 0 ≤ ∫ t in (-1 : ℝ)..x, (g t - c) * (g t - c) :=
        intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ mul_self_nonneg _
      have hexpand : ∫ t in (-1 : ℝ)..x, (g t - c) * (g t - c) = I2 - I1 * I1 / (x + 1) := by
        rw [show (fun t ↦ (g t - c) * (g t - c)) =
            fun t ↦ ((g t) ^ 2 - (c + c) * g t) + c * c by ext; ring,
          intervalIntegral.integral_add (hg2_int.sub (hg_int.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hg2_int (hg_int.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [I1, I2, sub_neg_eq_add, smul_eq_mul]; dsimp [c]; field_simp [hpos.ne']; ring
      have hcs_x : I1 * I1 ≤ (x + 1) * I2 := by
        rw [hexpand] at hquad
        linarith [(div_le_iff₀ hpos).mp (sub_nonneg.mp hquad), mul_comm I2 (x + 1)]
      have h_mono : I2 ≤ ∫ t in (-1 : ℝ)..1, (g t) ^ 2 :=
        intervalIntegral.integral_mono_interval le_rfl hlt.le hx.2
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int
      rw [sq I1]; exact hcs_x.trans (mul_le_mul_of_nonneg_left h_mono hpos.le)
  set K := ∫ t in (-1 : ℝ)..1, ((derivLp u : ℝ → ℝ) t) ^ 2
  have hint_le : ∫ x in (-1 : ℝ)..1, (val u x) ^ 2 ≤ ∫ x in (-1 : ℝ)..1, K * (x + 1) :=
    intervalIntegral.integral_mono_on (by norm_num)
      (((continuousOn_val u).pow 2).intervalIntegrable_of_Icc (by norm_num))
      (((continuous_id.add continuous_const).const_mul K).intervalIntegrable (-1) 1)
      fun x hx ↦ by simpa [mul_comm] using hpt x hx
  have hlin : ∫ x in (-1 : ℝ)..1, (x + 1) = (2 : ℝ) := by
    have hd : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 2 / 2) (x + 1) x :=
      fun x _ ↦ ((((hasDerivAt_id x).add_const (1 : ℝ)).pow 2).div_const (2 : ℝ)).congr_deriv
        (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.add continuous_const).intervalIntegrable (-1) 1)]; norm_num
  refine hint_le.trans ?_; rw [intervalIntegral.integral_const_mul, hlin, mul_comm]

end H1ZeroSlab

/-- Endpoint trace operator $H^2((-1, 1)) \to \mathbb{R} \times \mathbb{R}$. -/
def h2TraceCLM : TauCeti.Wkp volume unitIntervalOpens 2 2 →L[ℝ] ℝ × ℝ :=
  (TauCeti.W1p.intervalTraceL (p := 2) neg_one_lt_one_slab).comp (TauCeti.Wkp.firstOrderL 1)
theorem h2TraceCLM_apply (u : TauCeti.Wkp volume unitIntervalOpens 2 2) :
    h2TraceCLM u = TauCeti.W1p.intervalTraceL neg_one_lt_one_slab (TauCeti.Wkp.firstOrder 1 u) := by
  rw [h2TraceCLM, ContinuousLinearMap.comp_apply, TauCeti.Wkp.firstOrderL_apply]

/-- Canonical Banach space $\tilde{H}^2((-1, 1)) = \{ u \in H^2((-1, 1)) : u(\pm 1) = 0 \}$. -/
abbrev H2ZeroSlab := ↥h2TraceCLM.ker

namespace H2ZeroSlab
/-- Continuous linear inclusion $\tilde{H}^2((-1, 1)) \hookrightarrow H^2((-1, 1))$. -/
def toWkpCLM : H2ZeroSlab →L[ℝ] TauCeti.Wkp volume unitIntervalOpens 2 2 := h2TraceCLM.ker.subtypeL
theorem toWkpCLM_apply (u : H2ZeroSlab) : toWkpCLM u = u.1 := by rfl
/-- Projection $\tilde{H}^2((-1, 1)) \to \tilde{H}^1((-1, 1))$ forgetting the second derivative. -/
def toH1 (u : H2ZeroSlab) : H1ZeroSlab :=
  ⟨TauCeti.Wkp.firstOrder 1 u.1, by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← h2TraceCLM_apply]; exact u.2⟩
/-- Continuous linear embedding $\tilde{H}^2((-1, 1)) \to \tilde{H}^1((-1, 1))$. -/
def toH1CLM : H2ZeroSlab →L[ℝ] H1ZeroSlab :=
  ((TauCeti.Wkp.firstOrderL 1).comp toWkpCLM).codRestrict _ fun u ↦ u.2
theorem toH1CLM_apply (u : H2ZeroSlab) : toH1CLM u = toH1 u :=
  Subtype.ext (TauCeti.Wkp.firstOrderL_apply 1 u.1)
/-- Continuous representative of $u \in \tilde{H}^2((-1, 1))$ on $[-1, 1]$ ($0$ outside). -/
def val (u : H2ZeroSlab) (x : ℝ) : ℝ := H1ZeroSlab.val (toH1 u) x
theorem val_def (u : H2ZeroSlab) (x : ℝ) : val u x = H1ZeroSlab.val (toH1 u) x := by rfl
/-- Pointwise evaluation at $x \in [-1, 1]$ as a continuous linear functional on `H2ZeroSlab`. -/
def evalCLM (x : Icc (-1 : ℝ) 1) : H2ZeroSlab →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ x).comp (H1ZeroSlab.repCLM.comp toH1CLM)
theorem evalCLM_apply (x : Icc (-1 : ℝ) 1) (u : H2ZeroSlab) : evalCLM x u = val u x.1 := by
  rw [evalCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, toH1CLM_apply,
    H1ZeroSlab.repCLM_apply, ContinuousMap.evalCLM_apply, val, H1ZeroSlab.val_of_mem x.2]
private def derivOnIcc1D (u : TauCeti.Wkp volume unitIntervalOpens 2 2) (x : ℝ) : ℝ :=
  repOnIcc1D (TauCeti.Wkp.derivW1pL (-1) 1 2 u) x
private lemma derivOnIcc1D_of_mem {u : TauCeti.Wkp volume unitIntervalOpens 2 2} {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) : derivOnIcc1D u x =
      TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab
        (TauCeti.Wkp.derivW1pL (-1) 1 2 u) ⟨x, hx⟩ := repOnIcc1D_of_mem hx
private lemma derivOnIcc1D_of_not_mem {u : TauCeti.Wkp volume unitIntervalOpens 2 2} {x : ℝ}
    (hx : x ∉ Icc (-1 : ℝ) 1) : derivOnIcc1D u x = 0 := repOnIcc1D_of_not_mem hx
/-- Continuous linear weak-derivative map $\tilde{H}^2((-1, 1)) \to H^1((-1, 1))$. -/
def toW1pDerivCLM : H2ZeroSlab →L[ℝ] TauCeti.W1p volume unitIntervalOpens 2 :=
  (TauCeti.Wkp.derivW1pL (-1) 1 2).comp toWkpCLM
theorem toW1pDerivCLM_apply (u : H2ZeroSlab) :
    toW1pDerivCLM u = TauCeti.Wkp.derivW1pL (-1) 1 2 u.1 := by rfl
/-- Continuous linear map taking $u \in \tilde{H}^2((-1, 1))$ to its $C([-1, 1], \mathbb{R})$
first-derivative representative. -/
def derivRepCLM : H2ZeroSlab →L[ℝ] C(Icc (-1 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_slab).comp toW1pDerivCLM
theorem derivRepCLM_apply (u : H2ZeroSlab) : derivRepCLM u =
    TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab
      (TauCeti.Wkp.derivW1pL (-1) 1 2 u.1) := by rfl
/-- Continuous representative of the first derivative $u'$ on $[-1, 1]$ ($0$ outside). -/
def deriv (u : H2ZeroSlab) (x : ℝ) : ℝ := derivOnIcc1D u.1 x
/-- Pointwise first-derivative evaluation $u \mapsto u'(x)$ at $x \in [-1, 1]$. -/
def derivAtCLM (x : Icc (-1 : ℝ) 1) : H2ZeroSlab →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ x).comp derivRepCLM
theorem derivAtCLM_apply (x : Icc (-1 : ℝ) 1) (u : H2ZeroSlab) :
    derivAtCLM x u = deriv u x.1 := by
  rw [derivAtCLM, ContinuousLinearMap.comp_apply, derivRepCLM_apply,
    ContinuousMap.evalCLM_apply, deriv, derivOnIcc1D_of_mem x.2]

/-- Continuous linear second-derivative operator $\tilde{H}^2((-1, 1)) \to L^2((-1, 1))$. -/
def deriv2CLM : H2ZeroSlab →L[ℝ] L2Slab1D :=
  TauCeti.W1p.gradientL.comp toW1pDerivCLM

/-- Weak second derivative $u'' \in L^2((-1, 1))$ of $u \in \tilde{H}^2((-1, 1))$. -/
def deriv2Lp (u : H2ZeroSlab) : L2Slab1D :=
  TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL (-1) 1 2 u.1)
theorem deriv2Lp_def (u : H2ZeroSlab) :
    deriv2Lp u = TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL (-1) 1 2 u.1) := by rfl
theorem deriv2CLM_apply (u : H2ZeroSlab) : deriv2CLM u = deriv2Lp u :=
  TauCeti.W1p.gradientL_apply _
@[simp] theorem val_zero (x : ℝ) : val (0 : H2ZeroSlab) x = 0 := by
  rw [val, ← toH1CLM_apply, map_zero, H1ZeroSlab.val_zero]
theorem val_add (u v : H2ZeroSlab) (x : ℝ) : val (u + v) x = val u x + val v x := by
  simp only [val, ← toH1CLM_apply, map_add, H1ZeroSlab.val_add]
theorem val_smul (c : ℝ) (u : H2ZeroSlab) (x : ℝ) : val (c • u) x = c * val u x := by
  simp only [val, ← toH1CLM_apply, map_smul, H1ZeroSlab.val_smul]
theorem val_sub (u v : H2ZeroSlab) (x : ℝ) : val (u - v) x = val u x - val v x := by
  simp only [val, ← toH1CLM_apply, map_sub, H1ZeroSlab.val_sub]
@[simp] theorem val_neg_one (u : H2ZeroSlab) : val u (-1) = 0 := H1ZeroSlab.val_neg_one (toH1 u)
@[simp] theorem val_one (u : H2ZeroSlab) : val u 1 = 0 := H1ZeroSlab.val_one (toH1 u)
theorem val_apply_of_not_mem {u : H2ZeroSlab} {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) :
    val u x = 0 := H1ZeroSlab.val_apply_of_not_mem hx
theorem continuousOn_val (u : H2ZeroSlab) : ContinuousOn (val u) (Icc (-1 : ℝ) 1) :=
  H1ZeroSlab.continuousOn_val (toH1 u)
theorem val_ae_eq_value (u : H2ZeroSlab) :
    val u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] TauCeti.Wkp.value 2 u.1 := by
  rw [← TauCeti.Wkp.value_firstOrder 1 u.1]; exact H1ZeroSlab.val_ae_eq_value (toH1 u)
theorem deriv_of_mem {u : H2ZeroSlab} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    deriv u x =
      TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab
        (TauCeti.Wkp.derivW1pL (-1) 1 2 u.1) ⟨x, hx⟩ :=
  derivOnIcc1D_of_mem hx
theorem deriv_apply_of_not_mem {u : H2ZeroSlab} {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) :
    deriv u x = 0 := derivOnIcc1D_of_not_mem hx
@[simp] theorem deriv_zero (x : ℝ) : deriv (0 : H2ZeroSlab) x = 0 := by
  classical
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [← derivAtCLM_apply ⟨x, hx⟩, map_zero]
  · exact deriv_apply_of_not_mem hx
theorem deriv_add (u v : H2ZeroSlab) (x : ℝ) : deriv (u + v) x = deriv u x + deriv v x := by
  classical
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · simp only [← derivAtCLM_apply ⟨x, hx⟩, map_add]
  · simp [deriv_apply_of_not_mem hx]
theorem deriv_smul (c : ℝ) (u : H2ZeroSlab) (x : ℝ) : deriv (c • u) x = c * deriv u x := by
  classical
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · simp only [← derivAtCLM_apply ⟨x, hx⟩, map_smul, smul_eq_mul]
  · simp [deriv_apply_of_not_mem hx]
theorem deriv_sub (u v : H2ZeroSlab) (x : ℝ) : deriv (u - v) x = deriv u x - deriv v x := by
  rw [sub_eq_add_neg, deriv_add, show -v = (-1 : ℝ) • v by simp, deriv_smul]; ring
theorem continuousOn_deriv (u : H2ZeroSlab) : ContinuousOn (deriv u) (Icc (-1 : ℝ) 1) :=
  continuousOn_repOnIcc1D (TauCeti.Wkp.derivW1pL (-1) 1 2 u.1)

private lemma value_derivW1pL_eq_firstOrder (u : TauCeti.Wkp volume unitIntervalOpens 2 2) :
    TauCeti.W1p.value (TauCeti.Wkp.derivW1pL (-1) 1 2 u) =
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) := by
  have h := TauCeti.Wkp.value_derivW1pL u; rwa [← TauCeti.Wkp.firstOrder_one u] at h

theorem deriv_ae_eq_derivLp (u : H2ZeroSlab) :
    deriv u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (H1ZeroSlab.derivLp (toH1 u) : ℝ → ℝ) := by
  have hval := TauCeti.W1p.value_ae_eq_intervalRepresentativeL neg_one_lt_one_slab
    (TauCeti.Wkp.derivW1pL (-1) 1 2 u.1)
  rw [value_derivW1pL_eq_firstOrder u.1] at hval
  filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hxI
  rw [H1ZeroSlab.derivLp_def, toH1, hx, deriv_of_mem (Ioo_subset_Icc_self hxI)]
  simp [projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self hxI)]

theorem hasDerivAt_val (u : H2ZeroSlab) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (val u) (deriv u x) x := by
  rw [deriv_of_mem (Ioo_subset_Icc_self hx), ← repOnIcc1D_of_mem (Ioo_subset_Icc_self hx)]
  exact hasDerivAt_repOnIcc1D_of_value_eq_gradient (value_derivW1pL_eq_firstOrder u.1) hx

@[simp] theorem deriv2Lp_zero : deriv2Lp (0 : H2ZeroSlab) = 0 := by rw [← deriv2CLM_apply, map_zero]
theorem deriv2Lp_add (u v : H2ZeroSlab) : deriv2Lp (u + v) = deriv2Lp u + deriv2Lp v := by
  simp only [← deriv2CLM_apply, map_add]
theorem deriv2Lp_sub (u v : H2ZeroSlab) : deriv2Lp (u - v) = deriv2Lp u - deriv2Lp v := by
  simp only [← deriv2CLM_apply, map_sub]
theorem deriv2Lp_smul (c : ℝ) (u : H2ZeroSlab) : deriv2Lp (c • u) = c • deriv2Lp u := by
  simp only [← deriv2CLM_apply, map_smul]

theorem integral_deriv2_eq_deriv_sub (u : H2ZeroSlab) {s x : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∫ t in s..x, (deriv2Lp u : ℝ → ℝ) t = deriv u x - deriv u s := by
  rw [deriv_of_mem hx, deriv_of_mem hs, deriv2Lp_def]
  exact TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
    neg_one_lt_one_slab (TauCeti.Wkp.derivW1pL (-1) 1 2 u.1) ⟨s, hs⟩ ⟨x, hx⟩

/-- First primitive $H_1(x) = \int_{-1}^x u''(t)\,dt$ on $[-1, 1]$. -/
def prim1 (u : H2ZeroSlab) (x : ℝ) : ℝ := ∫ t in (-1 : ℝ)..x, (deriv2Lp u : ℝ → ℝ) t

/-- Second primitive $H_2(x) = \int_{-1}^x H_1(s)\,ds$ on $[-1, 1]$. -/
def prim2 (u : H2ZeroSlab) (x : ℝ) : ℝ := ∫ s in (-1 : ℝ)..x, prim1 u s

theorem prim1_def (u : H2ZeroSlab) (x : ℝ) :
    prim1 u x = ∫ t in (-1 : ℝ)..x, (deriv2Lp u : ℝ → ℝ) t := by rfl

theorem prim2_def (u : H2ZeroSlab) (x : ℝ) : prim2 u x = ∫ s in (-1 : ℝ)..x, prim1 u s := by rfl

private lemma val_eq_prim2_add_deriv_neg_one (u : H2ZeroSlab) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    val u x = prim2 u x + (x + 1) * deriv u (-1) := by
  have hint_ae : ∫ s in (-1 : ℝ)..x, (H1ZeroSlab.derivLp (toH1 u) : ℝ → ℝ) s =
      ∫ s in (-1 : ℝ)..x, deriv u s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (deriv_ae_eq_derivLp u).symm,
      volume.ae_ne x] with s hs hne hsI
    rw [uIoc_of_le hx.1] at hsI; exact hs ⟨hsI.1, (lt_of_le_of_ne hsI.2 hne).trans_le hx.2⟩
  have hcongr : ∫ s in (-1 : ℝ)..x, deriv u s = ∫ s in (-1 : ℝ)..x, (prim1 u s + deriv u (-1)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.1] at hs
      have hsub := integral_deriv2_eq_deriv_sub u (s := -1) (x := s) (by norm_num)
        ⟨hs.1, hs.2.trans hx.2⟩
      rw [← prim1_def] at hsub; linarith
  have hp1_cont : ContinuousOn (prim1 u) (Icc (-1 : ℝ) 1) :=
    ((continuousOn_deriv u).sub (continuousOn_const (c := deriv u (-1)))).congr fun s hs ↦ by
      rw [prim1_def, integral_deriv2_eq_deriv_sub u (s := -1) (x := s) (by norm_num) hs]; rfl
  have hp1_ii : IntervalIntegrable (prim1 u) volume (-1) x :=
    (hp1_cont.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  rw [val, H1ZeroSlab.val_apply_of_mem hx, hint_ae, hcongr,
    intervalIntegral.integral_add hp1_ii intervalIntegrable_const,
    intervalIntegral.integral_const, ← prim2_def]
  simp only [smul_eq_mul]; ring

theorem deriv_neg_one (u : H2ZeroSlab) : deriv u (-1) = -prim2 u 1 / 2 := by
  have h1 := val_eq_prim2_add_deriv_neg_one u (x := 1) (by norm_num)
  rw [val_one u] at h1; linarith

theorem deriv_apply_of_mem {u : H2ZeroSlab} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    deriv u x = prim1 u x - prim2 u 1 / 2 := by
  have h := integral_deriv2_eq_deriv_sub u (s := -1) (x := x) (by norm_num) hx
  rw [← prim1_def, deriv_neg_one u] at h; linarith

theorem deriv_one (u : H2ZeroSlab) : deriv u 1 = prim1 u 1 - prim2 u 1 / 2 :=
  deriv_apply_of_mem (by norm_num)

theorem val_apply_of_mem {u : H2ZeroSlab} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    val u x = prim2 u x - (x + 1) / 2 * prim2 u 1 := by
  rw [val_eq_prim2_add_deriv_neg_one u hx, deriv_neg_one u]; ring

theorem ext {u v : H2ZeroSlab} (h : deriv2Lp u = deriv2Lp v) : u = v := by
  apply Subtype.ext; apply TauCeti.Wkp.ext_lowerOrder 1
  rw [← TauCeti.Wkp.firstOrder_one u.1, ← TauCeti.Wkp.firstOrder_one v.1]
  have htoH1 : toH1 u = toH1 v := by
    apply Subtype.ext; apply TauCeti.W1p.intervalRepresentativeL_injective neg_one_lt_one_slab
    ext x
    have hp1 : prim1 u = prim1 v := by ext y; simp [prim1_def, h]
    have hp2 : prim2 u = prim2 v := by ext y; simp [prim2_def, hp1]
    have hv := val_apply_of_mem (u := u) x.2
    have hw := val_apply_of_mem (u := v) x.2
    rw [hp2] at hv
    have heq : H1ZeroSlab.val (toH1 u) x.1 = H1ZeroSlab.val (toH1 v) x.1 := hv.trans hw.symm
    rwa [H1ZeroSlab.val_of_mem x.2, H1ZeroSlab.val_of_mem x.2] at heq
  exact congrArg Subtype.val htoH1

@[simp]
theorem deriv2Lp_eq_zero_iff {u : H2ZeroSlab} : deriv2Lp u = 0 ↔ u = 0 :=
  ⟨fun h ↦ ext (h.trans deriv2Lp_zero.symm), fun h ↦ h ▸ deriv2Lp_zero⟩

theorem deriv2Lp_ne_zero_iff {u : H2ZeroSlab} : deriv2Lp u ≠ 0 ↔ u ≠ 0 :=
  not_congr deriv2Lp_eq_zero_iff

private lemma deriv2CLM_surjective : Function.Surjective deriv2CLM := by
  intro g
  have hg_int : IntegrableOn (g : ℝ → ℝ) (Ioo (-1 : ℝ) 1) volume :=
    (Lp.memLp g).integrable one_le_two
  let H1 : ℝ → ℝ := fun x ↦ ∫ t in (-1 : ℝ)..x, (g : ℝ → ℝ) t
  have hH1_cont : ContinuousOn H1 (Icc (-1 : ℝ) 1) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hg_int
      (by norm_num)
  let c : ℝ := (∫ s in (-1 : ℝ)..1, H1 s) / 2
  let u' : ℝ → ℝ := fun x ↦ H1 x - c
  have hu'_cont : ContinuousOn u' (Icc (-1 : ℝ) 1) := hH1_cont.sub continuousOn_const
  have hu'_memLp : MemLp u' 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_two_of_continuousOn_Icc hu'_cont
  have hu'_int : IntegrableOn u' (Ioo (-1 : ℝ) 1) volume := hu'_memLp.integrable one_le_two
  let u₀ : ℝ → ℝ := fun x ↦ ∫ s in (-1 : ℝ)..x, u' s
  have hu₀_cont : ContinuousOn u₀ (Icc (-1 : ℝ) 1) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hu'_int
      (by norm_num)
  have hu₀_memLp : MemLp u₀ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_two_of_continuousOn_Icc hu₀_cont
  have hd₂ : TauCeti.HasWeakLineDerivOn volume unitIntervalOpens u' g 1 :=
    ((TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg_int).sub
      (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := unitIntervalOpens) (v := 1) c))
      |>.congr_ae_deriv (Filter.EventuallyEq.of_eq (sub_zero _))
  obtain ⟨w, hw0, _, hw2⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hu₀_memLp hu'_memLp
    (Lp.memLp g) (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hu'_int) hd₂
  let u₀Map : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun t ↦ u₀ t.1, hu₀_cont.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab
      (TauCeti.Wkp.firstOrder 1 w) = u₀Map := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, TauCeti.Wkp.value_firstOrder 1 w]
    filter_upwards [hw0, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht]; simp [projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self htI)]; rfl
  have hu₀_1 : u₀ 1 = 0 := by
    dsimp [u₀, u', c]
    rw [intervalIntegral.integral_sub (hH1_cont.intervalIntegrable_of_Icc (by norm_num))
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  have hw_ker : w ∈ h2TraceCLM.ker := by
    change h2TraceCLM w = 0
    rw [h2TraceCLM_apply, TauCeti.W1p.intervalTraceL_apply, hrep]
    exact Prod.ext intervalIntegral.integral_same hu₀_1
  refine ⟨⟨w, hw_ker⟩, ?_⟩
  rw [deriv2CLM_apply, deriv2Lp_def]
  exact Lp.ext ((TauCeti.Wkp.gradient_derivW1pL_ae w).trans hw2)

/-- Continuous linear isomorphism $\tilde{H}^2((-1, 1)) \simeq_L L^2((-1, 1))$
given by $u \mapsto u''$. -/
def deriv2CLE : H2ZeroSlab ≃L[ℝ] L2Slab1D :=
  ContinuousLinearEquiv.ofBijective deriv2CLM
    (LinearMap.ker_eq_bot.mpr fun _ _ h ↦ ext (by
      rw [ContinuousLinearMap.coe_coe, deriv2CLM_apply, deriv2CLM_apply] at h; exact h))
    (LinearMap.range_eq_top.mpr deriv2CLM_surjective)

/-- Inverse continuous linear isomorphism $L^2((-1, 1)) \simeq_L \tilde{H}^2((-1, 1))$. -/
def ofDeriv2CLE : L2Slab1D ≃L[ℝ] H2ZeroSlab := deriv2CLE.symm

/-- Linear equivalence $L^2((-1, 1)) \simeq_{\mathbb{R}} \tilde{H}^2((-1, 1))$ reconstructing
$u \in \tilde{H}^2((-1, 1))$ from its second weak derivative in $L^2((-1, 1))$. -/
def ofDeriv2Lp : L2Slab1D ≃ₗ[ℝ] H2ZeroSlab := ofDeriv2CLE.toLinearEquiv

theorem deriv2Lp_ofDeriv2Lp (g : L2Slab1D) : deriv2Lp (ofDeriv2Lp g) = g := by
  rw [← deriv2CLM_apply]; exact deriv2CLE.apply_symm_apply g

theorem ofDeriv2Lp_deriv2Lp (u : H2ZeroSlab) : ofDeriv2Lp (deriv2Lp u) = u := by
  rw [← deriv2CLM_apply]; exact deriv2CLE.symm_apply_apply u

/-- Construct an element of `H2ZeroSlab` from a classical $C^2(\mathbb{R})$ function $w$ vanishing
at $x = \pm 1$. -/
def ofContDiff2 {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (_hwm1 : w (-1) = 0) (_hw1 : w 1 = 0) :
    H2ZeroSlab :=
  have hc2 : Continuous (_root_.deriv (_root_.deriv w)) :=
    (hw.deriv' (n := 1)).continuous_deriv le_rfl
  ofDeriv2Lp ((memLp_two_of_continuousOn_Icc hc2.continuousOn).toLp
    (_root_.deriv (_root_.deriv w)))

theorem deriv2Lp_ofContDiff2_ae {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hwm1 : w (-1) = 0) (hw1 : w 1 = 0) :
    (deriv2Lp (ofContDiff2 hw hwm1 hw1) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      _root_.deriv (_root_.deriv w) := by
  dsimp [ofContDiff2]; rw [deriv2Lp_ofDeriv2Lp]; exact MemLp.coeFn_toLp _

private lemma prim_ofContDiff2 {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hwm1 : w (-1) = 0) (hw1 : w 1 = 0) :
    (∀ x ∈ Icc (-1 : ℝ) 1,
      prim1 (ofContDiff2 hw hwm1 hw1) x = _root_.deriv w x - _root_.deriv w (-1)) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1,
      prim2 (ofContDiff2 hw hwm1 hw1) x = w x - (x + 1) * _root_.deriv w (-1)) := by
  have hc2 : Continuous (_root_.deriv (_root_.deriv w)) :=
    (hw.deriv' (n := 1)).continuous_deriv le_rfl
  have hc1 : Continuous (_root_.deriv w) := hw.continuous_deriv (by decide)
  have hd1 : ∀ x, HasDerivAt w (_root_.deriv w x) x := fun x ↦
    (hw.differentiable (by decide) x).hasDerivAt
  have hd2 : ∀ x, HasDerivAt (_root_.deriv w) (_root_.deriv (_root_.deriv w) x) x := fun x ↦
    ((hw.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have hae := deriv2Lp_ofContDiff2_ae hw hwm1 hw1
  have hp1 : ∀ x ∈ Icc (-1 : ℝ) 1,
      prim1 (ofContDiff2 hw hwm1 hw1) x = _root_.deriv w x - _root_.deriv w (-1) := fun x hx ↦ by
    have hcongr : ∫ t in (-1 : ℝ)..x, (deriv2Lp (ofContDiff2 hw hwm1 hw1) : ℝ → ℝ) t =
        ∫ t in (-1 : ℝ)..x, _root_.deriv (_root_.deriv w) t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae, volume.ae_ne x] with t ht hne htI
      rw [uIoc_of_le hx.1] at htI; exact ht ⟨htI.1, (lt_of_le_of_ne htI.2 hne).trans_le hx.2⟩
    rw [prim1_def, hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd2 t)
      (hc2.intervalIntegrable (-1) x)
  refine ⟨hp1, fun x hx ↦ ?_⟩
  rw [prim2_def, intervalIntegral.integral_congr (g := fun s ↦ _root_.deriv w s -
        _root_.deriv w (-1))
      (fun s hs ↦ by rw [uIcc_of_le hx.1] at hs; exact hp1 s ⟨hs.1, hs.2.trans hx.2⟩),
    intervalIntegral.integral_sub (hc1.intervalIntegrable (-1) x) intervalIntegrable_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd1 s)
      (hc1.intervalIntegrable (-1) x), intervalIntegral.integral_const, hwm1]
  simp only [smul_eq_mul]; ring

theorem val_ofContDiff2 {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hwm1 : w (-1) = 0) (hw1 : w 1 = 0) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    val (ofContDiff2 hw hwm1 hw1) x = w x := by
  rcases prim_ofContDiff2 hw hwm1 hw1 with ⟨_, hp2⟩
  rw [val_apply_of_mem hx, hp2 x hx, hp2 1 (by norm_num), hw1]; ring

theorem deriv_ofContDiff2 {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hwm1 : w (-1) = 0) (hw1 : w 1 = 0) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    deriv (ofContDiff2 hw hwm1 hw1) x = _root_.deriv w x := by
  rcases prim_ofContDiff2 hw hwm1 hw1 with ⟨hp1, hp2⟩
  rw [deriv_apply_of_mem hx, hp1 x hx, hp2 1 (by norm_num), hw1]; ring

end H2ZeroSlab

/-- Canonical Banach Sobolev space $H^4((-1, 1)) = W^{4, 2}((-1, 1))$ on $(-1, 1)$. -/
abbrev H4Slab := TauCeti.Wkp volume unitIntervalOpens 2 4

namespace H4Slab

private abbrev ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
private abbrev ev2 : (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ev1.comp (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ))
private abbrev ev3 : (ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ev2.comp (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (1 : ℝ))

/-- Lower-order projection $H^4((-1, 1)) \to H^3((-1, 1))$. -/
abbrev toWkp3 (u : H4Slab) : TauCeti.Wkp volume unitIntervalOpens 2 3 := TauCeti.Wkp.lowerOrder 3 u
/-- Lower-order projection $H^4((-1, 1)) \to H^2((-1, 1))$. -/
abbrev toWkp2 (u : H4Slab) : TauCeti.Wkp volume unitIntervalOpens 2 2 :=
  TauCeti.Wkp.lowerOrder 2 (toWkp3 u)
/-- Lower-order projection $H^4((-1, 1)) \to H^1((-1, 1))$. -/
abbrev toW1p (u : H4Slab) : TauCeti.W1p volume unitIntervalOpens 2 :=
  TauCeti.Wkp.firstOrder 1 (toWkp2 u)
/-- Weak first derivative of $u \in H^4((-1, 1))$ as an element of $H^1((-1, 1))$. -/
abbrev d1W1p (u : H4Slab) : TauCeti.W1p volume unitIntervalOpens 2 :=
  TauCeti.Wkp.derivW1pL (-1) 1 2 (toWkp2 u)

/-- Weak second derivative of $u \in H^4((-1, 1))$ as an element of $H^1((-1, 1))$. -/
def d2W1p (u : H4Slab) : TauCeti.W1p volume unitIntervalOpens 2 :=
  let g : L2Slab1D := ev1.compLpL 2 slabMeasure1D (TauCeti.Wkp.iteratedGradient 1 (toWkp2 u))
  let h : L2Slab1D := ev2.compLpL 2 slabMeasure1D (TauCeti.Wkp.iteratedGradient 2 (toWkp3 u))
  TauCeti.W1p.mk g h <| by
    refine (((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 1 (toWkp3 u)).clm_comp ev1).congr_ae
      (ev1.coeFn_compLpL _).symm).congr_ae_deriv ?_
    filter_upwards [ev2.coeFn_compLpL (p := 2) (μ := slabMeasure1D)
      (TauCeti.Wkp.iteratedGradient 2 (toWkp3 u))] with x hx
    ext; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial, one_mul]; exact hx.symm

/-- Weak third derivative of $u \in H^4((-1, 1))$ as an element of $H^1((-1, 1))$. -/
def d3W1p (u : H4Slab) : TauCeti.W1p volume unitIntervalOpens 2 :=
  let g : L2Slab1D := ev2.compLpL 2 slabMeasure1D (TauCeti.Wkp.iteratedGradient 2 (toWkp3 u))
  let h : L2Slab1D := ev3.compLpL 2 slabMeasure1D (TauCeti.Wkp.iteratedGradient 3 u)
  TauCeti.W1p.mk g h <| by
    refine (((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 2 u).clm_comp ev2).congr_ae
      (ev2.coeFn_compLpL _).symm).congr_ae_deriv ?_
    filter_upwards [ev3.coeFn_compLpL (p := 2) (μ := slabMeasure1D)
      (TauCeti.Wkp.iteratedGradient 3 u)] with x hx
    ext; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial, one_mul]; exact hx.symm

/-- Continuous representative of $u \in H^4((-1, 1))$ on $[-1, 1]$ ($0$ outside). -/
def val (u : H4Slab) (x : ℝ) : ℝ := repOnIcc1D (toW1p u) x
/-- Continuous representative of $u'$ for $u \in H^4((-1, 1))$ on $[-1, 1]$ ($0$ outside). -/
def d1 (u : H4Slab) (x : ℝ) : ℝ := repOnIcc1D (d1W1p u) x
/-- Continuous representative of $u''$ for $u \in H^4((-1, 1))$ on $[-1, 1]$ ($0$ outside). -/
def d2 (u : H4Slab) (x : ℝ) : ℝ := repOnIcc1D (d2W1p u) x
/-- Continuous representative of $u'''$ for $u \in H^4((-1, 1))$ on $[-1, 1]$ ($0$ outside). -/
def d3 (u : H4Slab) (x : ℝ) : ℝ := repOnIcc1D (d3W1p u) x
/-- Fourth weak derivative $u^{(4)} \in L^2((-1, 1))$ of $u \in H^4((-1, 1))$. -/
def d4Lp (u : H4Slab) : L2Slab1D := TauCeti.W1p.gradient (d3W1p u)

theorem continuousOn_val (u : H4Slab) : ContinuousOn (val u) (Icc (-1 : ℝ) 1) :=
  continuousOn_repOnIcc1D (toW1p u)
theorem continuousOn_d1 (u : H4Slab) : ContinuousOn (d1 u) (Icc (-1 : ℝ) 1) :=
  continuousOn_repOnIcc1D (d1W1p u)
theorem continuousOn_d2 (u : H4Slab) : ContinuousOn (d2 u) (Icc (-1 : ℝ) 1) :=
  continuousOn_repOnIcc1D (d2W1p u)
theorem continuousOn_d3 (u : H4Slab) : ContinuousOn (d3 u) (Icc (-1 : ℝ) 1) :=
  continuousOn_repOnIcc1D (d3W1p u)

theorem val_ae_eq_value (u : H4Slab) :
    val u =ᵐ[slabMeasure1D] (TauCeti.Wkp.value 4 u : ℝ → ℝ) := by
  have hval : TauCeti.Wkp.value 4 u = TauCeti.W1p.value (toW1p u) := by
    rw [TauCeti.Wkp.value_succ, TauCeti.Wkp.value_succ, TauCeti.Wkp.value_firstOrder]
  rw [hval]
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL neg_one_lt_one_slab (toW1p u),
    ae_restrict_mem measurableSet_Ioo] with x hx hxI
  rw [hx, val, repOnIcc1D_of_mem (Ioo_subset_Icc_self hxI),
    projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self hxI)]

theorem ext_val {u v : H4Slab} (h : ∀ x ∈ Icc (-1 : ℝ) 1, val u x = val v x) : u = v := by
  apply TauCeti.Wkp.ext 4; apply Lp.ext
  filter_upwards [val_ae_eq_value u, val_ae_eq_value v,
    ae_restrict_mem measurableSet_Ioo] with x hu hv hx
  exact hu.symm.trans ((h x (Ioo_subset_Icc_self hx)).trans hv)

theorem d2_ae_eq_value (u : H4Slab) :
    d2 u =ᵐ[slabMeasure1D] (TauCeti.W1p.value (d2W1p u) : ℝ → ℝ) := by
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL neg_one_lt_one_slab (d2W1p u),
    ae_restrict_mem measurableSet_Ioo] with x hx hxI
  rw [hx, d2, repOnIcc1D_of_mem (Ioo_subset_Icc_self hxI),
    projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self hxI)]

theorem hasDerivAt_val (u : H4Slab) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (val u) (d1 u x) x := by
  have hval := TauCeti.Wkp.value_derivW1pL (toWkp2 u)
  rw [← TauCeti.Wkp.firstOrder_one (toWkp2 u)] at hval
  exact hasDerivAt_repOnIcc1D_of_value_eq_gradient hval hx
theorem hasDerivAt_d1 (u : H4Slab) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (d1 u) (d2 u x) x := by
  have hval : TauCeti.W1p.value (d2W1p u) = TauCeti.W1p.gradient (d1W1p u) := by
    refine (TauCeti.W1p.value_mk _ _ _).trans ?_; apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (E := ℝ →L[ℝ] ℝ) (F := ℝ) (p := 2)
      (μ := slabMeasure1D) ev1 (TauCeti.Wkp.iteratedGradient 1 (toWkp2 u)),
      TauCeti.Wkp.gradient_derivW1pL_ae (toWkp2 u)] with t ht1 ht2
    exact ht1.trans ht2.symm
  exact hasDerivAt_repOnIcc1D_of_value_eq_gradient hval hx
theorem hasDerivAt_d2 (u : H4Slab) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (d2 u) (d3 u x) x :=
  hasDerivAt_repOnIcc1D_of_value_eq_gradient
    ((TauCeti.W1p.value_mk _ _ _).trans (TauCeti.W1p.gradient_mk _ _ _).symm) hx

theorem integral_d4_eq (u : H4Slab) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∫ t in (-1 : ℝ)..x, (d4Lp u : ℝ → ℝ) t = d3 u x - d3 u (-1) := by
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rw [d3, d3, repOnIcc1D_of_mem hx, repOnIcc1D_of_mem hm1, d4Lp]
  exact TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
    neg_one_lt_one_slab (d3W1p u) ⟨-1, hm1⟩ ⟨x, hx⟩

private def smulId (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] (ℝ →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight v
      map_add' := fun x y ↦ by ext; simp [smul_add]
      map_smul' := fun c x ↦ by ext; simp [smul_comm] }
    1 fun v ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t ↦ by
      simp [norm_smul, mul_comm]

private lemma smulId_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : F) (t : ℝ) : smulId F v t = t • v := by simp [smulId]

private lemma smulId_apply_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ →L[ℝ] F) : smulId F (A 1) = A := by ext; simp [smulId_apply]

private abbrev smulId2 : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
  (smulId (ℝ →L[ℝ] ℝ)).comp (smulId ℝ)

private def postCompSmulId2 : (ℝ →L[ℝ] ℝ) →L[ℝ] (ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ smulId2.comp A
      map_add' := fun A B ↦ by ext; simp [ContinuousLinearMap.comp_apply]
      map_smul' := fun c A ↦ by ext; simp [ContinuousLinearMap.comp_apply] }
    ‖smulId2‖ fun A ↦ ContinuousLinearMap.opNorm_comp_le smulId2 A

private lemma ev3_postCompSmulId2 (A : ℝ →L[ℝ] ℝ) : ev3 (postCompSmulId2 A) = A 1 := by
  simp [ev3, ev2, ev1, postCompSmulId2, smulId2, smulId_apply]

/-- Lift an `H2ZeroSlab` function `u` whose weak second derivative agrees with `w ∈ H^2((-1, 1))`
to an element `ϕ : H4Slab` preserving `u.val`, `u.deriv`, `w`, and `w''`. -/
theorem exists_of_deriv2_eq_wkp2 (u : H2ZeroSlab) (w : TauCeti.Wkp volume unitIntervalOpens 2 2)
    (hw : TauCeti.Wkp.value 2 w = u.deriv2Lp) :
    ∃ ϕ : H4Slab,
      (∀ {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1),
        ϕ.val x = u.val x ∧ ϕ.d1 x = u.deriv x ∧
        ϕ.d2 x = TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab
          (TauCeti.Wkp.firstOrder 1 w) ⟨x, hx⟩) ∧
      (ϕ.d4Lp : ℝ → ℝ) =ᵐ[slabMeasure1D] fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1 := by
  let w₁ : TauCeti.Wkp volume unitIntervalOpens 2 1 := TauCeti.Wkp.lowerOrder 1 w
  let D₂ : Lp (TauCeti.IteratedGradient ℝ 2) 2 slabMeasure1D :=
    smulId2.compLpL 2 slabMeasure1D (TauCeti.Wkp.iteratedGradient 0 w₁)
  have h₂ : TauCeti.HasWeakFDerivOn volume unitIntervalOpens
      (TauCeti.Wkp.iteratedGradient 1 u.1) D₂ := by
    have hbase := (TauCeti.Wkp.hasWeakFDerivOn_value w₁).clm_comp (smulId ℝ)
    refine (hbase.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae u.1] with x hx
      have hvw : (TauCeti.Wkp.value 1 w₁ : ℝ → ℝ) x =
          TauCeti.Wkp.iteratedGradient 1 u.1 x 1 := by
        rw [← TauCeti.Wkp.value_succ 1 w, hw]; exact hx
      rw [hvw, smulId_apply_one]
    · filter_upwards [smulId2.coeFn_compLpL (p := 2) (μ := slabMeasure1D)
        (TauCeti.Wkp.iteratedGradient 0 w₁)] with x hx
      rw [hx]; ext; simp [smulId2, smulId_apply, innerSL_apply_apply]
  let u₃ : TauCeti.Wkp volume unitIntervalOpens 2 3 := TauCeti.Wkp.mk 1 u.1 D₂ h₂
  let D₃ : Lp (TauCeti.IteratedGradient ℝ 3) 2 slabMeasure1D :=
    postCompSmulId2.compLpL 2 slabMeasure1D (TauCeti.Wkp.iteratedGradient 1 w)
  have h₃ : TauCeti.HasWeakFDerivOn volume unitIntervalOpens
      (TauCeti.Wkp.iteratedGradient 2 u₃) D₃ := by
    have hbase := (TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 w).clm_comp smulId2
    refine (hbase.congr_ae ?_).congr_ae_deriv ?_
    · rw [TauCeti.Wkp.iteratedGradient_mk]
      exact (smulId2.coeFn_compLpL (p := 2) (μ := slabMeasure1D)
        (TauCeti.Wkp.iteratedGradient 0 w₁)).symm
    · exact (postCompSmulId2.coeFn_compLpL (p := 2) (μ := slabMeasure1D)
        (TauCeti.Wkp.iteratedGradient 1 w)).symm
  let ϕ : H4Slab := TauCeti.Wkp.mk 2 u₃ D₃ h₃
  have hw3 : toWkp3 ϕ = u₃ := TauCeti.Wkp.lowerOrder_mk 2 u₃ D₃ h₃
  have hw2 : toWkp2 ϕ = u.1 := by rw [toWkp2, hw3, TauCeti.Wkp.lowerOrder_mk]
  have hd2W1p : d2W1p ϕ = TauCeti.Wkp.firstOrder 1 w := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    dsimp only [d2W1p]
    rw [TauCeti.W1p.value_mk, TauCeti.Wkp.value_firstOrder 1 w, hw]
    filter_upwards [ev1.coeFn_compLpL (p := 2) (μ := slabMeasure1D)
        (TauCeti.Wkp.iteratedGradient 1 (toWkp2 ϕ)),
      TauCeti.Wkp.gradient_derivW1pL_ae u.1] with t ht1 ht2
    rw [ht1, hw2]; exact ht2.symm
  refine ⟨ϕ, fun {x} hx ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [val, toW1p, hw2, H2ZeroSlab.val, H1ZeroSlab.val, H2ZeroSlab.toH1]
  · simp [d1, d1W1p, hw2, H2ZeroSlab.deriv, H2ZeroSlab.derivOnIcc1D]
  · rw [d2, repOnIcc1D_of_mem hx, hd2W1p]
  · have hd4 : d4Lp ϕ = ev3.compLpL 2 slabMeasure1D (TauCeti.Wkp.iteratedGradient 3 ϕ) :=
      TauCeti.W1p.gradient_mk _ _ _
    have hig3 : TauCeti.Wkp.iteratedGradient 3 ϕ = D₃ := TauCeti.Wkp.iteratedGradient_mk 2 u₃ D₃ h₃
    rw [hd4, hig3]
    filter_upwards [ev3.coeFn_compLpL (p := 2) (μ := slabMeasure1D) D₃,
      postCompSmulId2.coeFn_compLpL (p := 2) (μ := slabMeasure1D)
        (TauCeti.Wkp.iteratedGradient 1 w)] with t ht1 ht2
    rw [ht1, ht2, ev3_postCompSmulId2]

end H4Slab

end Papers.arxiv_2512_23946
