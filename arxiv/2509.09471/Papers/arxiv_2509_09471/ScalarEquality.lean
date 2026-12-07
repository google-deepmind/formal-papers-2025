module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "The Schwarz lemma for
   holomorphic and minimal disks at the boundary", arXiv:2509.09471,
   https://arxiv.org/abs/2509.09471. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AngularDerivative

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
# Julia's Inequality Equality Case and Scalar Boundary Schwarz Rigidity

Formalization of Proposition `prop:julia` and Theorem `th:scalar-equality-intro` from David Kalaj,
*Boundary Schwarz lemmas for holomorphic and conformal minimal disks* (`arXiv:2509.09471v4`).

## Main results

- `Papers.arxiv_2509_09471.julia_inequality` and `julia_inequality_zero`: Julia's horocycle
  inequality and its specialization at the origin (`prop:julia`).
- `Papers.arxiv_2509_09471.eq_mobius_of_julia_eq` and
  `julia_inequality_eq_iff_disk_automorphism`: equality at a single interior point holds if and
  only if `f` is a holomorphic automorphism of the open unit disk (`prop:julia`).
- `Papers.arxiv_2509_09471.eq_real_automorphism_of_julia_eq_zero`: real-parameter specialization
  at the origin yielding `f z = (z + a) / (1 + a * z)`.
- `Papers.arxiv_2509_09471.scalar_boundary_schwarz_equality`,
  `scalar_boundary_schwarz_converse_id`, `scalar_boundary_schwarz_converse_blaschke`, and
  `scalar_boundary_schwarz_equality_iff`: complete classification of scalar centered boundary
  Schwarz extremals (`th:scalar-equality-intro`).
-/

public section

namespace Papers.arxiv_2509_09471

open Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### Private Algebraic and Cayley-Transform Helpers -/

private lemma one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  intro h0
  have h1 : z = 1 := (sub_eq_zero.mp h0).symm
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  simp [h1] at hlt

private lemma one_sub_sq_norm_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

private lemma re_cayley_eq (z : ℂ) :
    ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
  congr 1
  have hz2 : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq] at hz2
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im]
  nlinarith

private lemma cayley_eq_iff {u v : ℂ} (hu : 1 - u ≠ 0) (hv : 1 - v ≠ 0) :
    (1 + u) / (1 - u) = (1 + v) / (1 - v) ↔ u = v := by
  constructor
  · intro h
    rw [div_eq_div_iff hu hv] at h
    have h2 : (2 : ℂ) * (u - v) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  · rintro rfl; rfl

private lemma add_one_ne_zero_of_re_pos {ζ : ℂ} (hζ : 0 < ζ.re) : ζ + 1 ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith

private lemma invCayley_mem_ball {ζ : ℂ} (hζ : 0 < ζ.re) :
    (ζ - 1) / (ζ + 1) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr (add_one_ne_zero_of_re_pos hζ))]
  have hsq : ‖ζ - 1‖ ^ 2 < ‖ζ + 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im]
    nlinarith
  nlinarith [norm_nonneg (ζ - 1), norm_nonneg (ζ + 1)]

private lemma cayley_invCayley {ζ : ℂ} (hζ : 0 < ζ.re) :
    (1 + (ζ - 1) / (ζ + 1)) / (1 - (ζ - 1) / (ζ + 1)) = ζ := by
  have hne : ζ + 1 ≠ 0 := add_one_ne_zero_of_re_pos hζ
  have hnum : (1 : ℂ) + (ζ - 1) / (ζ + 1) = 2 * ζ / (ζ + 1) := by field_simp [hne]; ring
  have hden : (1 : ℂ) - (ζ - 1) / (ζ + 1) = 2 / (ζ + 1) := by field_simp [hne]; ring
  rw [hnum, hden]
  field_simp [hne]

private lemma invCayley_cayley {z : ℂ} (hz : 1 - z ≠ 0) :
    ((1 + z) / (1 - z) - 1) / ((1 + z) / (1 - z) + 1) = z := by
  have hnum : (1 + z) / (1 - z) - 1 = 2 * z / (1 - z) := by field_simp [hz]; ring
  have hden : (1 + z) / (1 - z) + 1 = 2 / (1 - z) := by field_simp [hz]; ring
  rw [hnum, hden]
  field_simp [hz]

private lemma d_re_eq_norm {f : ℂ → ℂ} {d : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hderiv : Complex.HasAngularDerivAt f 1 1 d) :
    0 < d.re ∧ d.re = ‖d‖ ∧ d = (d.re : ℂ) := by
  obtain ⟨hpos, heq⟩ := hderiv.eq_real_of_fixedPt hf hmaps
  have hre : d.re = ‖d‖ := by
    have h := congrArg Complex.re heq
    simpa using h
  exact ⟨hre ▸ hpos, hre, by rwa [hre]⟩

private lemma hasAngularDerivAt_congr_on_ball {f g : ℂ → ℂ} {d : ℂ}
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = g z)
    (hg : Complex.HasAngularDerivAt g 1 1 d) :
    Complex.HasAngularDerivAt f 1 1 d := by
  rw [Complex.hasAngularDerivAt_iff] at hg ⊢
  refine ⟨hg.1, hg.2.1, Complex.hasNontangentialLimit_iff.mpr fun M hM ↦ ?_⟩
  refine ((Complex.hasNontangentialLimit_iff.mp hg.2.2) M hM).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [hfg z (Complex.stolzRegion_subset_ball 1 M hz)]

/-! ### Section 1: Julia's Inequality and Its Equality Case (`prop:julia`) -/

/-- **Julia's inequality** (`prop:julia`, eq. `eq:julia`): if `f : 𝔻 → 𝔻` is holomorphic with
nontangential limit `1` and finite angular derivative `d` at `1`, then
`‖1 - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2) ≤ d.re * (‖1 - z‖ ^ 2 / (1 - ‖z‖ ^ 2))` for all `z ∈ 𝔻`. -/
theorem julia_inequality {f : ℂ → ℂ} {d : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hderiv : Complex.HasAngularDerivAt f 1 1 d) :
    ∀ z ∈ ball (0 : ℂ) 1,
      ‖1 - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2) ≤ d.re * (‖1 - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  obtain ⟨_, hre, _⟩ := d_re_eq_norm hf hmaps hderiv
  rw [hre]
  exact Complex.julia_lemma_of_hasAngularDerivAt hf hmaps hderiv

/-- Specialization of Julia's inequality at the origin (`prop:julia`):
`‖1 - f 0‖ ^ 2 / (1 - ‖f 0‖ ^ 2) ≤ d.re`. -/
theorem julia_inequality_zero {f : ℂ → ℂ} {d : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hderiv : Complex.HasAngularDerivAt f 1 1 d) :
    ‖1 - f 0‖ ^ 2 / (1 - ‖f 0‖ ^ 2) ≤ d.re := by
  have h0 := julia_inequality hf hmaps hderiv 0 (mem_ball_self one_pos)
  simpa using h0

private lemma cayley_eq_of_julia_eq {f : ℂ → ℂ} {d z₀ : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hderiv : Complex.HasAngularDerivAt f 1 1 d)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (heq : ‖1 - f z₀‖ ^ 2 / (1 - ‖f z₀‖ ^ 2) =
      d.re * (‖1 - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) :
    ∃ c : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      (1 + f z) / (1 - f z) =
        ((d.re⁻¹ : ℝ) : ℂ) * ((1 + z) / (1 - z)) + (c : ℂ) * Complex.I := by
  obtain ⟨hd_pos, _, _⟩ := d_re_eq_norm hf hmaps hderiv
  let H : ℂ → ℂ := fun z ↦
    (1 + f z) / (1 - f z) - ((d.re⁻¹ : ℝ) : ℂ) * ((1 + z) / (1 - z))
  have hH_diff : DifferentiableOn ℂ H (ball 0 1) :=
    (((differentiableOn_const (1 : ℂ)).add hf).div
      ((differentiableOn_const (1 : ℂ)).sub hf)
      (fun _ hz ↦ one_sub_ne_zero_of_mem_ball (hmaps hz))).sub
      ((((differentiableOn_const (1 : ℂ)).add differentiableOn_id).div
        ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id)
        (fun _ hz ↦ one_sub_ne_zero_of_mem_ball hz)).const_mul _)
  have hH_re_eq : ∀ z : ℂ,
      (H z).re = (1 - ‖f z‖ ^ 2) / ‖1 - f z‖ ^ 2 - d.re⁻¹ * ((1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2) := by
    intro z
    simp only [H, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, re_cayley_eq]
  have hH_re_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (H z).re := fun z hz ↦ by
    rw [hH_re_eq z, sub_nonneg]
    have h1z := one_sub_sq_norm_pos hz
    have h1fz := one_sub_sq_norm_pos (hmaps hz)
    have hnz : 0 < ‖1 - z‖ ^ 2 := pow_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball hz)) 2
    have hnfz : 0 < ‖1 - f z‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball (hmaps hz))) 2
    have hj := julia_inequality hf hmaps hderiv z hz
    rw [mul_div_assoc', div_le_div_iff₀ h1fz h1z] at hj
    rw [← div_eq_inv_mul, div_div, div_le_div_iff₀ (mul_pos hnz hd_pos) hnfz]
    nlinarith
  have hH_z₀_re : (H z₀).re = 0 := by
    rw [hH_re_eq z₀, sub_eq_zero]
    have h1z := one_sub_sq_norm_pos hz₀
    have h1fz := one_sub_sq_norm_pos (hmaps hz₀)
    have hnz : 0 < ‖1 - z₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball hz₀)) 2
    have hnfz : 0 < ‖1 - f z₀‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball (hmaps hz₀))) 2
    rw [mul_div_assoc', div_eq_div_iff h1fz.ne' h1z.ne'] at heq
    rw [← div_eq_inv_mul, div_div, div_eq_div_iff hnfz.ne' (mul_pos hnz hd_pos).ne']
    linarith
  have hψ_eq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hH_diff.neg.cexp hz₀ fun z hz ↦ by
      simp only [Function.comp_apply, Pi.neg_apply, Complex.norm_exp, Complex.neg_re, hH_z₀_re,
        neg_zero, Real.exp_zero, Real.exp_le_one_iff, neg_nonpos]
      exact hH_re_nn z hz
  have hH_re_zero : ∀ z ∈ ball (0 : ℂ) 1, (H z).re = 0 := fun z hz ↦ by
    have h := hψ_eq hz
    simp only [Function.comp_apply, Function.const_apply, Pi.neg_apply, Complex.norm_exp,
      Complex.neg_re, hH_z₀_re, neg_zero, Real.exp_zero] at h
    linarith [Real.exp_injective (h.trans Real.exp_zero.symm)]
  obtain ⟨C, hC⟩ := (hH_diff.analyticOnNhd isOpen_ball).eq_const_of_re_eq_const (c₀ := 0)
    hH_re_zero isOpen_ball ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
  have hC_re : C.re = 0 := by rw [← hC z₀ hz₀, hH_z₀_re]
  have hC_eq : C = (C.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hC_re]
  refine ⟨C.im, fun z hz ↦ ?_⟩
  have hz_eq : H z = (C.im : ℂ) * Complex.I := (hC z hz).trans hC_eq
  dsimp only [H] at hz_eq
  exact sub_eq_iff_eq_add'.mp hz_eq

/-- **Julia equality case (explicit Möbius form)** (`prop:julia`): if equality holds in Julia's
inequality at a single interior point `z₀ ∈ 𝔻`, then `f` is a holomorphic bijection of `𝔻` onto
itself satisfying both the Cayley-transform affine identity and the standard Möbius disk
automorphism formula. -/
theorem eq_mobius_of_julia_eq {f : ℂ → ℂ} {d z₀ : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hderiv : Complex.HasAngularDerivAt f 1 1 d)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (heq : ‖1 - f z₀‖ ^ 2 / (1 - ‖f z₀‖ ^ 2) =
      d.re * (‖1 - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) :
    BijOn f (ball 0 1) (ball 0 1) ∧
      (∃ c : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 + f z) / (1 - f z) =
          ((d.re⁻¹ : ℝ) : ℂ) * ((1 + z) / (1 - z)) + (c : ℂ) * Complex.I) ∧
      (∃ u : ℂ, ‖u‖ = 1 ∧ ∃ a ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
        f z = u * ((z - a) / (1 - starRingEnd ℂ a * z))) := by
  obtain ⟨hd_pos, _, _⟩ := d_re_eq_norm hf hmaps hderiv
  obtain ⟨c, hc⟩ := cayley_eq_of_julia_eq hf hmaps hderiv hz₀ heq
  let ξ : ℂ → ℂ := fun w ↦ (d.re : ℂ) * ((1 + w) / (1 - w) - (c : ℂ) * Complex.I)
  let g : ℂ → ℂ := fun w ↦ (ξ w - 1) / (ξ w + 1)
  have hξ_re : ∀ w ∈ ball (0 : ℂ) 1, 0 < (ξ w).re := fun w hw ↦ by
    have hre : (ξ w).re = d.re * ((1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2) := by
      simp [ξ, re_cayley_eq]
    rw [hre]
    exact mul_pos hd_pos (div_pos (one_sub_sq_norm_pos hw)
      (pow_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball hw)) 2))
  have hg_maps : MapsTo g (ball 0 1) (ball 0 1) :=
    fun w hw ↦ invCayley_mem_ball (hξ_re w hw)
  have hξ_diff : DifferentiableOn ℂ ξ (ball 0 1) :=
    ((((differentiableOn_const (1 : ℂ)).add differentiableOn_id).div
      ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id)
      (fun _ hw ↦ one_sub_ne_zero_of_mem_ball hw)).sub
      (differentiableOn_const _)).const_mul _
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    (hξ_diff.sub (differentiableOn_const 1)).div (hξ_diff.add (differentiableOn_const 1))
      fun _ hw ↦ add_one_ne_zero_of_re_pos (hξ_re _ hw)
  have hd_coe_ne : (d.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hgf : LeftInvOn g f (ball 0 1) := fun z hz ↦ by
    have hξfz : ξ (f z) = (1 + z) / (1 - z) := by
      dsimp only [ξ]
      rw [hc z hz, add_sub_cancel_right]
      simp only [Complex.ofReal_inv]
      field_simp [hd_coe_ne]
    dsimp only [g]
    rw [hξfz, invCayley_cayley (one_sub_ne_zero_of_mem_ball hz)]
  have hfg : RightInvOn g f (ball 0 1) := fun w hw ↦ by
    have hgw := hg_maps hw
    have h1 : (1 + f (g w)) / (1 - f (g w)) = (1 + w) / (1 - w) := by
      rw [hc (g w) hgw, cayley_invCayley (hξ_re w hw)]
      dsimp only [ξ]
      simp only [Complex.ofReal_inv]
      field_simp [hd_coe_ne]
      ring
    exact (cayley_eq_iff (one_sub_ne_zero_of_mem_ball (hmaps hgw))
      (one_sub_ne_zero_of_mem_ball hw)).mp h1
  have hbij : BijOn f (ball 0 1) (ball 0 1) := InvOn.bijOn ⟨hgf, hfg⟩ hmaps hg_maps
  obtain ⟨u, a, _, hstd⟩ :=
    TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
      hf hg_diff hmaps hg_maps hgf hfg
  refine ⟨hbij, ⟨c, hc⟩, (u : ℂ), Circle.norm_coe u, (a : ℂ),
    mem_ball_zero_iff.mpr a.norm_lt_one, fun z hz ↦ ?_⟩
  let zd : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
  have hz_eq := hstd zd
  change f z = (TauCeti.unitDiscStandardAutomorphismEquiv u a zd : ℂ) at hz_eq
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at hz_eq
  simpa [zd] using hz_eq

/-- **Julia equality characterization** (`prop:julia`): for a holomorphic self-map `f : 𝔻 → 𝔻`
with nontangential limit `1` and finite angular derivative `d` at `1`, equality holds in Julia's
inequality at some interior point `z₀ ∈ 𝔻` if and only if `f` is a disk automorphism. -/
theorem julia_inequality_eq_iff_disk_automorphism {f : ℂ → ℂ} {d : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hderiv : Complex.HasAngularDerivAt f 1 1 d) :
    (∃ z₀ ∈ ball (0 : ℂ) 1,
        ‖1 - f z₀‖ ^ 2 / (1 - ‖f z₀‖ ^ 2) = d.re * (‖1 - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ↔
      BijOn f (ball 0 1) (ball 0 1) := by
  constructor
  · rintro ⟨z₀, hz₀, heq⟩
    exact (eq_mobius_of_julia_eq hf hmaps hderiv hz₀ heq).1
  · intro hbij
    let g := Function.invFunOn f (ball 0 1)
    have hg_diff : DifferentiableOn ℂ g (ball 0 1) := by
      simpa [hbij.image_eq] using hf.invFunOn isOpen_ball hbij.injOn
    have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := fun w hw ↦ by
      have hw' : w ∈ f '' ball 0 1 := by rwa [hbij.image_eq]
      exact Function.invFunOn_mem hw'
    have hgf : LeftInvOn g f (ball 0 1) := fun z hz ↦ hbij.injOn.leftInvOn_invFunOn hz
    have hfg : RightInvOn g f (ball 0 1) := fun w hw ↦ by
      have hw' : w ∈ f '' ball 0 1 := by rwa [hbij.image_eq]
      exact Function.invFunOn_eq hw'
    obtain ⟨u, a, _, hstd⟩ :=
      TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
        hf hg_diff hmaps hg_maps hgf hfg
    set u₀ : ℂ := (u : ℂ)
    set a₀ : ℂ := (a : ℂ)
    have ha_lt : ‖a₀‖ < 1 := a.norm_lt_one
    have hf_eq : ∀ z ∈ ball (0 : ℂ) 1, f z = u₀ * ((z - a₀) / (1 - starRingEnd ℂ a₀ * z)) :=
      fun z hz ↦ by
        let zd : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
        have h := hstd zd
        change f z = (TauCeti.unitDiscStandardAutomorphismEquiv u a zd : ℂ) at h
        rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at h
        simpa [zd, u₀, a₀] using h
    have h1a_ne : 1 - a₀ ≠ 0 := one_sub_ne_zero_of_mem_ball (mem_ball_zero_iff.mpr ha_lt)
    have h1ca_ne : 1 - starRingEnd ℂ a₀ ≠ 0 := by
      refine one_sub_ne_zero_of_mem_ball (mem_ball_zero_iff.mpr ?_)
      simpa using ha_lt
    have hF_lim : Complex.HasNontangentialLimit f 1 (u₀ * ((1 - a₀) / (1 - starRingEnd ℂ a₀))) :=
      Complex.hasNontangentialLimit_iff.mpr fun M _ ↦ by
        have hcont : ContinuousAt
            (fun z : ℂ ↦ u₀ * ((z - a₀) / (1 - starRingEnd ℂ a₀ * z))) 1 :=
          continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
            (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
            (by simpa using h1ca_ne))
        have ht : Tendsto (fun z : ℂ ↦ u₀ * ((z - a₀) / (1 - starRingEnd ℂ a₀ * z)))
            (𝓝[Complex.stolzRegion 1 M] 1)
            (𝓝 (u₀ * ((1 - a₀) / (1 - starRingEnd ℂ a₀)))) := by
          simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (hf_eq z (Complex.stolzRegion_subset_ball 1 M hz)).symm
    have hu_eq : u₀ = (1 - starRingEnd ℂ a₀) / (1 - a₀) := by
      have h1 := hF_lim.unique norm_one hderiv.hasNontangentialLimit
      rw [eq_div_iff h1a_ne]
      have h2 := congrArg (· * (1 - starRingEnd ℂ a₀)) h1
      rw [mul_assoc, div_mul_cancel₀ _ h1ca_ne, one_mul] at h2
      exact h2
    have hmul_conj : a₀ * starRingEnd ℂ a₀ = (‖a₀‖ : ℂ) ^ 2 := Complex.mul_conj' a₀
    have h1f_eq : ∀ z ∈ ball (0 : ℂ) 1,
        1 - f z = ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) * (1 - z) / ((1 - a₀) * (1 - starRingEnd ℂ a₀ * z)) :=
      fun z hz ↦ by
        have hden : 1 - starRingEnd ℂ a₀ * z ≠ 0 := by
          intro h0
          have h1 : starRingEnd ℂ a₀ * z = 1 := (sub_eq_zero.mp h0).symm
          have hlt : ‖starRingEnd ℂ a₀ * z‖ < 1 := by
            rw [norm_mul, Complex.norm_conj]
            nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg a₀, norm_nonneg z]
          simp [h1] at hlt
        rw [hf_eq z hz, hu_eq]
        field_simp [h1a_ne, hden]
        push_cast
        linear_combination (z - 1) * hmul_conj
    have hquot_lim : Complex.HasAngularDerivAt f 1 1
        (((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) / ((1 - a₀) * (1 - starRingEnd ℂ a₀))) := by
      rw [Complex.hasAngularDerivAt_iff]
      refine ⟨norm_one, norm_one, Complex.hasNontangentialLimit_iff.mpr fun M _ ↦ ?_⟩
      have hcont : ContinuousAt
          (fun z : ℂ ↦ ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) / ((1 - a₀) * (1 - starRingEnd ℂ a₀ * z))) 1 :=
        continuousAt_const.div (continuousAt_const.mul
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))
          (mul_ne_zero h1a_ne (by simpa using h1ca_ne))
      have ht : Tendsto
          (fun z : ℂ ↦ ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) / ((1 - a₀) * (1 - starRingEnd ℂ a₀ * z)))
          (𝓝[Complex.stolzRegion 1 M] 1)
          (𝓝 (((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) / ((1 - a₀) * (1 - starRingEnd ℂ a₀)))) := by
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hzb : z ∈ ball (0 : ℂ) 1 := Complex.stolzRegion_subset_ball 1 M hz
      rw [h1f_eq z hzb]
      have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hzb
      field_simp [h1z]
    have hd_val : d = (((1 - ‖a₀‖ ^ 2) / ‖1 - a₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [hderiv.unique_deriv hquot_lim]
      have hprod : (1 - a₀) * (1 - starRingEnd ℂ a₀) = ((‖1 - a₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [show (1 - starRingEnd ℂ a₀ : ℂ) = starRingEnd ℂ (1 - a₀) by simp, Complex.mul_conj',
          Complex.ofReal_pow]
      rw [hprod, Complex.ofReal_div]
    have hd_re : d.re = (1 - ‖a₀‖ ^ 2) / ‖1 - a₀‖ ^ 2 := by
      rw [hd_val, Complex.ofReal_re]
    refine ⟨0, mem_ball_self one_pos, ?_⟩
    have hf0_norm : ‖f 0‖ = ‖a₀‖ := by
      rw [hf_eq 0 (mem_ball_self one_pos)]
      simp [u₀, Circle.norm_coe]
    have h1f0 : ‖1 - f 0‖ = (1 - ‖a₀‖ ^ 2) / ‖1 - a₀‖ := by
      rw [h1f_eq 0 (mem_ball_self one_pos)]
      have hpos : 0 < 1 - ‖a₀‖ ^ 2 := one_sub_sq_norm_pos (mem_ball_zero_iff.mpr ha_lt)
      simp only [sub_zero, mul_one, mul_zero, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hpos.le]
    have hpos : 0 < 1 - ‖a₀‖ ^ 2 := one_sub_sq_norm_pos (mem_ball_zero_iff.mpr ha_lt)
    have h1a_norm : ‖1 - a₀‖ ≠ 0 := norm_ne_zero_iff.mpr h1a_ne
    rw [hf0_norm, h1f0, hd_re]
    simp only [sub_zero, norm_one, one_pow, norm_zero, zero_pow two_ne_zero, div_one, mul_one]
    field_simp [hpos.ne', h1a_norm]

/-- **Real-automorphism specialization of Julia equality**: if `f : 𝔻 → 𝔻` is holomorphic with
`f 0 = a ∈ [0, 1)`, nontangential limit `1` at `1`, and real angular derivative `(1 - a) / (1 + a)`,
then `f z = (z + a) / (1 + a * z)` on `𝔻`. -/
theorem eq_real_automorphism_of_julia_eq_zero {f : ℂ → ℂ} {d : ℂ} {a : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hderiv : Complex.HasAngularDerivAt f 1 1 d)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hf0 : f 0 = (a : ℂ)) (hd : d.re = (1 - a) / (1 + a)) :
    ∀ z ∈ ball (0 : ℂ) 1, f z = (z + (a : ℂ)) / (1 + (a : ℂ) * z) := by
  have h1pa_pos : 0 < 1 + a := by linarith
  have h1ma_pos : 0 < 1 - a := by linarith
  have heq0 : ‖1 - f 0‖ ^ 2 / (1 - ‖f 0‖ ^ 2) =
      d.re * (‖1 - (0 : ℂ)‖ ^ 2 / (1 - ‖(0 : ℂ)‖ ^ 2)) := by
    rw [hf0, hd]
    have hnorm1 : ‖1 - (a : ℂ)‖ = 1 - a := by
      rw [show (1 : ℂ) - (a : ℂ) = ((1 - a : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg h1ma_pos.le]
    have hnorma : ‖(a : ℂ)‖ = a := by
      rw [Complex.norm_real, Real.norm_of_nonneg ha0]
    rw [hnorm1, hnorma]
    simp only [sub_zero, norm_one, one_pow, norm_zero, zero_pow two_ne_zero, div_one, mul_one]
    field_simp [h1pa_pos.ne', (show (1 - a ^ 2 : ℝ) ≠ 0 by nlinarith)]
    ring
  obtain ⟨_, ⟨c, hc⟩, _⟩ := eq_mobius_of_julia_eq hf hmaps hderiv (mem_ball_self one_pos) heq0
  have hd_inv : ((d.re⁻¹ : ℝ) : ℂ) = (1 + (a : ℂ)) / (1 - (a : ℂ)) := by
    rw [hd, inv_div, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
  have hc0 : c = 0 := by
    have h0 := hc 0 (mem_ball_self one_pos)
    rw [hf0, hd_inv] at h0
    simp only [add_zero, sub_zero, div_one, mul_one, left_eq_add, mul_eq_zero,
      Complex.I_ne_zero, or_false, Complex.ofReal_eq_zero] at h0
    exact h0
  intro z hz
  have hcz := hc z hz
  rw [hc0, Complex.ofReal_zero, zero_mul, add_zero, hd_inv] at hcz
  have h1fz : 1 - f z ≠ 0 := one_sub_ne_zero_of_mem_ball (hmaps hz)
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have h1ma_c : (1 : ℂ) - (a : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) - (a : ℂ) = ((1 - a : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr h1ma_pos.ne'
  have h1az : 1 + (a : ℂ) * z ≠ 0 := by
    intro h0
    have h1 : (a : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h0
    have hlt : ‖(a : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0]
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    simp [h1] at hlt
  rw [div_mul_div_comm, div_eq_div_iff h1fz (mul_ne_zero h1ma_c h1z)] at hcz
  rw [eq_div_iff h1az]
  have h2 : (2 : ℂ) * (f z * (1 + (a : ℂ) * z) - (z + (a : ℂ))) = 0 := by linear_combination hcz
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-! ### Section 2: Scalar Boundary Schwarz Rigidity (`th:scalar-equality-intro`) -/

private lemma hasAngularDerivAt_dslope {f : ℂ → ℂ} {d : ℂ}
    (hf0 : f 0 = 0) (hderiv : Complex.HasAngularDerivAt f 1 1 d) :
    Complex.HasAngularDerivAt (dslope f 0) 1 1 (d - 1) := by
  rw [Complex.hasAngularDerivAt_iff] at hderiv ⊢
  refine ⟨norm_one, norm_one, Complex.hasNontangentialLimit_iff.mpr fun M hM ↦ ?_⟩
  have hlim : Tendsto (fun z : ℂ ↦ ((1 - f z) / (1 - z) - 1) / z)
      (𝓝[Complex.stolzRegion 1 M] 1) (𝓝 (d - 1)) := by
    have h1 : Tendsto (fun z : ℂ ↦ (1 - f z) / (1 - z) - 1)
        (𝓝[Complex.stolzRegion 1 M] 1) (𝓝 (d - 1)) :=
      ((Complex.hasNontangentialLimit_iff.mp hderiv.2.2) M hM).sub tendsto_const_nhds
    have h2 : Tendsto (fun z : ℂ ↦ z) (𝓝[Complex.stolzRegion 1 M] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hdiv : Tendsto (fun z : ℂ ↦ ((1 - f z) / (1 - z) - 1) / z)
        (𝓝[Complex.stolzRegion 1 M] 1) (𝓝 ((d - 1) / 1)) :=
      (h1.div h2 one_ne_zero).congr fun _ ↦ rfl
    rwa [div_one] at hdiv
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with z hz hz0
  have hfz : z * dslope f 0 z = f z := by
    have h := sub_smul_dslope f 0 z
    simpa [hf0, smul_eq_mul] using h
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball (Complex.stolzRegion_subset_ball 1 M hz)
  rw [← hfz]
  field_simp [h1z, hz0]
  ring

private lemma eq_norm_of_norm_one_sub_sq_le {a : ℂ} (h : ‖1 - a‖ ^ 2 ≤ (1 - ‖a‖) ^ 2) :
    a = (‖a‖ : ℂ) := by
  have h1 : ‖1 - a‖ ^ 2 = 1 - 2 * a.re + ‖a‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have ha2 : ‖a‖ ^ 2 = a.re * a.re + a.im * a.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linarith
  have hre_ge : ‖a‖ ≤ a.re := by nlinarith
  have hre_eq : a.re = ‖a‖ := le_antisymm (Complex.re_le_norm a) hre_ge
  have him_sq : a.im ^ 2 = 0 := by
    have ha2 : ‖a‖ ^ 2 = a.re * a.re + a.im * a.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [hre_eq]
  have him_eq : a.im = 0 := sq_eq_zero_iff.mp him_sq
  apply Complex.ext <;> simp [hre_eq, him_eq]

/-- **Scalar equality case (necessity)** (`th:scalar-equality-intro`): if `f : 𝔻 → 𝔻` is
holomorphic with `f 0 = 0`, nontangential limit `1` and angular derivative `d` at `1`, and
`‖d‖ = 2 / (1 + ‖deriv f 0‖)`, then either `f z = z` on `𝔻` or
`f z = z * ((z + a) / (1 + a * z))` on `𝔻` for some `a ∈ [0, 1)`. -/
theorem scalar_boundary_schwarz_equality {f : ℂ → ℂ} {d : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hf0 : f 0 = 0) (hderiv : Complex.HasAngularDerivAt f 1 1 d)
    (heq : ‖d‖ = 2 / (1 + ‖deriv f 0‖)) :
    (∀ z ∈ ball (0 : ℂ) 1, f z = z) ∨
      ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = z * ((z + (a : ℂ)) / (1 + (a : ℂ) * z)) := by
  let g : ℂ → ℂ := dslope f 0
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf
  have hmaps_cl : MapsTo f (ball 0 1) (closedBall (f 0) 1) :=
    hf0.symm ▸ fun _ hz ↦ ball_subset_closedBall (hmaps hz)
  have hg_le : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
    simpa [g] using Complex.norm_dslope_le_div_of_mapsTo_ball hf hmaps_cl hz
  have hfz_eq : ∀ z : ℂ, f z = z * g z := fun z ↦ by
    have h := sub_smul_dslope f 0 z
    simpa [g, hf0, smul_eq_mul] using h.symm
  by_cases hmax : ∃ z₀ ∈ ball (0 : ℂ) 1, ‖g z₀‖ = 1
  · left
    obtain ⟨z₀, hz₀, hgz₀⟩ := hmax
    have hg_const : EqOn g (Function.const ℂ (g z₀)) (ball 0 1) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg_diff hz₀
        (fun z hz ↦ by simpa [hgz₀] using hg_le z hz)
    have hlim_c : Tendsto f (𝓝[Complex.stolzRegion 1 2] 1) (𝓝 (g z₀)) := by
      have ht : Tendsto (fun z : ℂ ↦ z * g z₀) (𝓝[Complex.stolzRegion 1 2] 1) (𝓝 (g z₀)) := by
        simpa using ((tendsto_id (x := 𝓝 (1 : ℂ))).mono_left nhdsWithin_le_nhds).mul_const (g z₀)
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hfz_eq z, hg_const (Complex.stolzRegion_subset_ball 1 2 hz), Function.const_apply]
    have : (𝓝[Complex.stolzRegion 1 2] (1 : ℂ)).NeBot :=
      Complex.stolzRegion_nhdsWithin_neBot norm_one one_lt_two
    have hc1 : g z₀ = 1 := tendsto_nhds_unique hlim_c
      ((Complex.hasNontangentialLimit_iff.mp hderiv.hasNontangentialLimit) 2 one_lt_two)
    intro z hz
    rw [hfz_eq z, hg_const hz, Function.const_apply, hc1, mul_one]
  · right
    push Not at hmax
    have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := fun z hz ↦
      mem_ball_zero_iff.mpr ((hg_le z hz).lt_of_ne (hmax z hz))
    have hg_deriv : Complex.HasAngularDerivAt g 1 1 (d - 1) :=
      hasAngularDerivAt_dslope hf0 hderiv
    set a₀ : ℂ := g 0
    have ha₀_eq : a₀ = deriv f 0 := dslope_same f 0
    have ha₀_lt : ‖a₀‖ < 1 := mem_ball_zero_iff.mp (hg_maps (mem_ball_self one_pos))
    obtain ⟨_, hd_re_norm, _⟩ := d_re_eq_norm hf hmaps hderiv
    have hd1_re : (d - 1).re = (1 - ‖a₀‖) / (1 + ‖a₀‖) := by
      have hpos : 0 < 1 + ‖a₀‖ := by positivity
      rw [Complex.sub_re, Complex.one_re, hd_re_norm, heq, ← ha₀_eq]
      field_simp [hpos.ne']
      ring
    have hjulia := julia_inequality_zero hg_diff hg_maps hg_deriv
    rw [hd1_re] at hjulia
    have h1a2 : 0 < 1 - ‖a₀‖ ^ 2 := by nlinarith [norm_nonneg a₀]
    have hsq_le : ‖1 - a₀‖ ^ 2 ≤ (1 - ‖a₀‖) ^ 2 := by
      rw [div_le_iff₀ h1a2] at hjulia
      have hrhs : (1 - ‖a₀‖) / (1 + ‖a₀‖) * (1 - ‖a₀‖ ^ 2) = (1 - ‖a₀‖) ^ 2 := by
        have hpos : 0 < 1 + ‖a₀‖ := by positivity
        field_simp [hpos.ne']
        ring
      linarith
    have ha₀_real : g 0 = (‖a₀‖ : ℂ) := eq_norm_of_norm_one_sub_sq_le hsq_le
    have hg_formula := eq_real_automorphism_of_julia_eq_zero hg_diff hg_maps hg_deriv
      (norm_nonneg a₀) ha₀_lt ha₀_real hd1_re
    exact ⟨‖a₀‖, norm_nonneg a₀, ha₀_lt, fun z hz ↦ by rw [hfz_eq z, hg_formula z hz]⟩

/-- **Scalar equality converse (identity map)** (`th:scalar-equality-intro`): the identity map
`z ↦ z` satisfies all hypotheses and attains equality in the centered boundary Schwarz estimate. -/
theorem scalar_boundary_schwarz_converse_id :
    DifferentiableOn ℂ (id : ℂ → ℂ) (ball 0 1) ∧
      MapsTo (id : ℂ → ℂ) (ball 0 1) (ball 0 1) ∧
      (id : ℂ → ℂ) 0 = 0 ∧
      Complex.HasAngularDerivAt (id : ℂ → ℂ) 1 1 1 ∧
      ‖(1 : ℂ)‖ = 2 / (1 + ‖deriv (id : ℂ → ℂ) 0‖) := by
  refine ⟨differentiableOn_id, mapsTo_id _, rfl, Complex.hasAngularDerivAt_id norm_one, ?_⟩
  rw [deriv_id]
  norm_num

/-- **Scalar equality converse (Blaschke family)** (`th:scalar-equality-intro`): for `a ∈ [0, 1)`,
the Blaschke-type map `z ↦ z * ((z + a) / (1 + a * z))` satisfies all hypotheses, has
`deriv f 0 = a`, angular derivative `2 / (1 + a)` at `1`, and attains equality in the centered
boundary Schwarz estimate. -/
theorem scalar_boundary_schwarz_converse_blaschke {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    let f : ℂ → ℂ := fun z ↦ z * ((z + (a : ℂ)) / (1 + (a : ℂ) * z))
    DifferentiableOn ℂ f (ball 0 1) ∧
      MapsTo f (ball 0 1) (ball 0 1) ∧
      f 0 = 0 ∧
      Complex.HasAngularDerivAt f 1 1 ((2 / (1 + a) : ℝ) : ℂ) ∧
      deriv f 0 = (a : ℂ) ∧
      ‖((2 / (1 + a) : ℝ) : ℂ)‖ = 2 / (1 + ‖deriv f 0‖) := by
  intro f
  have hden_ne : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 + (a : ℂ) * z ≠ 0 := fun z hz h0 ↦ by
    have h1 : (a : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h0
    have hlt : ‖(a : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0]
      nlinarith [norm_nonneg z]
    simp [h1] at hlt
  have hdiff : DifferentiableOn ℂ f (ball 0 1) :=
    differentiableOn_id.mul
      ((differentiableOn_id.add (differentiableOn_const (a : ℂ))).div
        ((differentiableOn_const (1 : ℂ)).add (differentiableOn_id.const_mul (a : ℂ)))
        fun z hz ↦ hden_ne z (mem_ball_zero_iff.mp hz).le)
  have hmaps : MapsTo f (ball 0 1) (ball 0 1) := fun z hz ↦ by
    have hna : ‖(-(a : ℂ))‖ < 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0]; exact ha1
    have hmob : (z + (a : ℂ)) / (1 + (a : ℂ) * z) ∈ ball (0 : ℂ) 1 := by
      simpa [sub_neg_eq_add, map_neg, neg_mul] using
        TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hna hz
    rw [mem_ball_zero_iff, show f z = z * ((z + (a : ℂ)) / (1 + (a : ℂ) * z)) from rfl, norm_mul]
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hm_lt : ‖(z + (a : ℂ)) / (1 + (a : ℂ) * z)‖ < 1 := mem_ball_zero_iff.mp hmob
    nlinarith [norm_nonneg z, norm_nonneg ((z + (a : ℂ)) / (1 + (a : ℂ) * z))]
  have hf0 : f 0 = 0 := by simp [f]
  have h1pa_pos : 0 < 1 + a := by linarith
  have hang : Complex.HasAngularDerivAt f 1 1 ((2 / (1 + a) : ℝ) : ℂ) := by
    rw [Complex.hasAngularDerivAt_iff]
    refine ⟨norm_one, norm_one, Complex.hasNontangentialLimit_iff.mpr fun M _ ↦ ?_⟩
    have hcont : ContinuousAt (fun z : ℂ ↦ (1 + z) / (1 + (a : ℂ) * z)) 1 :=
      (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (by simpa using hden_ne 1 (by simp))
    have hval : (1 + (1 : ℂ)) / (1 + (a : ℂ) * 1) = ((2 / (1 + a) : ℝ) : ℂ) := by
      push_cast; ring
    have ht : Tendsto (fun z : ℂ ↦ (1 + z) / (1 + (a : ℂ) * z))
        (𝓝[Complex.stolzRegion 1 M] 1) (𝓝 (((2 / (1 + a) : ℝ) : ℂ))) :=
      hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzb : z ∈ ball (0 : ℂ) 1 := Complex.stolzRegion_subset_ball 1 M hz
    have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hzb
    have hdz : 1 + (a : ℂ) * z ≠ 0 := hden_ne z (mem_ball_zero_iff.mp hzb).le
    dsimp only [f]
    rw [div_eq_div_iff hdz h1z, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hdz]
    ring
  have hderiv0 : deriv f 0 = (a : ℂ) := by
    have hh : DifferentiableAt ℂ (fun z : ℂ ↦ (z + (a : ℂ)) / (1 + (a : ℂ) * z)) 0 :=
      (differentiableAt_id.add (differentiableAt_const (a : ℂ))).div
        ((differentiableAt_const (1 : ℂ)).add (differentiableAt_id.const_mul (a : ℂ)))
        (by simp)
    have hd : HasDerivAt f
        (1 * ((0 + (a : ℂ)) / (1 + (a : ℂ) * 0)) +
          0 * deriv (fun z : ℂ ↦ (z + (a : ℂ)) / (1 + (a : ℂ) * z)) 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).fun_mul hh.hasDerivAt
    simpa [f] using hd.deriv
  have heq : ‖((2 / (1 + a) : ℝ) : ℂ)‖ = 2 / (1 + ‖deriv f 0‖) := by
    rw [hderiv0, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg zero_le_two h1pa_pos.le), Real.norm_of_nonneg ha0]
  exact ⟨hdiff, hmaps, hf0, hang, hderiv0, heq⟩

/-- **Scalar equality case (complete characterization)** (`th:scalar-equality-intro`): a centered
holomorphic self-map `f : 𝔻 → 𝔻` with nontangential limit `1` and angular derivative `d` at `1`
attains `‖d‖ = 2 / (1 + ‖deriv f 0‖)` if and only if on `𝔻` either `f z = z` or
`f z = z * ((z + a) / (1 + a * z))` for some `a ∈ [0, 1)`. -/
theorem scalar_boundary_schwarz_equality_iff {f : ℂ → ℂ} {d : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hf0 : f 0 = 0) (hderiv : Complex.HasAngularDerivAt f 1 1 d) :
    ‖d‖ = 2 / (1 + ‖deriv f 0‖) ↔
      (∀ z ∈ ball (0 : ℂ) 1, f z = z) ∨
        ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
          ∀ z ∈ ball (0 : ℂ) 1, f z = z * ((z + (a : ℂ)) / (1 + (a : ℂ) * z)) := by
  constructor
  · exact scalar_boundary_schwarz_equality hf hmaps hf0 hderiv
  · rintro (hid | ⟨a, ha0, ha1, hbl⟩)
    · obtain ⟨_, _, _, hang_id, heq_id⟩ := scalar_boundary_schwarz_converse_id
      have hd1 : d = 1 := hderiv.unique_deriv (hasAngularDerivAt_congr_on_ball hid hang_id)
      have hder : deriv f 0 = deriv (id : ℂ → ℂ) 0 :=
        Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hid)
      rw [hd1, hder]
      exact heq_id
    · obtain ⟨_, _, _, hang_b, _, heq_b⟩ := scalar_boundary_schwarz_converse_blaschke ha0 ha1
      have hdb : d = ((2 / (1 + a) : ℝ) : ℂ) :=
        hderiv.unique_deriv (hasAngularDerivAt_congr_on_ball hbl hang_b)
      have hder : deriv f 0 =
          deriv (fun z : ℂ ↦ z * ((z + (a : ℂ)) / (1 + (a : ℂ) * z))) 0 :=
        Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hbl)
      rw [hdb, hder]
      exact heq_b

end Papers.arxiv_2509_09471
