module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Preeti Kumari, P. Muthukumar, Jaydeb
   Sarkar, "New norm estimate for composition operators", arXiv:2509.14655 (v2),
   https://arxiv.org/abs/2509.14655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import Papers.arxiv_2509_14655.Defs

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Analysis.Complex.AngularDerivative
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic

/-!
# Operator-Theoretic Properties, Riemann Maps, and Exact Norms for Section 5

Formalizes the operator-theoretic and function-theoretic claims of Section 5 and Remark 5.6 of
`arXiv:2509.14655v2`:
- **Riemann mappings onto Example 5.1, 5.2, and 5.4 domains (`bddCO.tex:721, 755, 798`)**:
  simple connectivity of `lunarDomain` and `inscribedSquareDomain` and existence of biholomorphic
  maps `φ : 𝔻 → Ω` with prescribed basepoint value `φ(0) = z₀` (hence satisfying
  `closure (φ '' ball 0 1) = closure Ω` unconditionally).
- **Compactness criteria (`bddCO.tex:745-747, 759-760, 802`)**: Hilbert–Schmidt compactness of
  `discCompositionOp φ` when `discSupNorm φ < 1` and polygonal compactness for any analytic map
  into `inscribedSquareDomain`.
- **Non-compactness and boundary behavior (`bddCO.tex:740-745, 828`)**: weak-null Szegő kernel
  criterion for non-compactness, non-compactness of `C_φ` for Deddens's symbol
  `deddensHalfMap` and any conformal map onto `lunarDomain`, together with non-innerness and
  positive-measure unimodular boundary values (`‖innerRadialMap φ ζ‖ = 1`) for Example 5.1.

## Source correspondence

- `bddCO.tex:721-747`: Example 5.1 Riemann map, boundary modulus `1` on positive measure,
  non-innerness, non-compactness of `C_φ`, and compactness when `‖φ‖_∞ < 1`.
- `bddCO.tex:754-760, 798-802`: Examples 5.2 and 5.4 Riemann maps and polygonal compactness.
- `bddCO.tex:828`: Example 5.5 non-compactness of `C_{deddensHalfMap}`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2509_14655

/-! ### Part 1: Simply Connected Domains and Riemann Maps for Examples 5.1, 5.2, and 5.4 -/

/-- The lunar domain $\Omega = \{z \in \mathbb{D} : |z - 1| > 1/2\}$ is contained in the open
unit disc $\mathbb{D}$ (`bddCO.tex:718`). -/
theorem lunarDomain_subset_ball : lunarDomain ⊆ ball (0 : ℂ) 1 :=
  fun _ hz ↦ (mem_lunarDomain_iff.mp hz).1

/-- Every point $z \in \overline{\Omega}$ in the closure of the lunar domain satisfies
$|z - 1| \ge 1/2$ (`bddCO.tex:733`). -/
theorem half_le_norm_sub_one_of_mem_closure_lunarDomain
    {z : ℂ} (hz : z ∈ closure lunarDomain) :
    (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
  have hsub : closure lunarDomain ⊆ {w : ℂ | (1 / 2 : ℝ) ≤ ‖w - 1‖} := by
    refine closure_minimal (fun w hw ↦ (mem_lunarDomain_iff.mp hw).2.le) ?_
    exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  exact hsub hz

/-- Any analytic map $\varphi : \mathbb{C} \to \mathbb{C}$ mapping $\mathbb{D}$ into
`lunarDomain` is an analytic self-map of $\mathbb{D}$ (`bddCO.tex:721`). -/
theorem isDiscSelfMap_of_mapsTo_lunarDomain
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_lunar : MapsTo φ (ball (0 : ℂ) 1) lunarDomain) :
    IsDiscSelfMap φ :=
  isDiscSelfMap_iff.mpr ⟨hφ_diff, hφ_lunar.mono_right lunarDomain_subset_ball⟩

/-- The lunar domain $\Omega = \{z \in \mathbb{D} : |z - 1| > 1/2\}$ is open in $\mathbb{C}$. -/
theorem isOpen_lunarDomain : IsOpen lunarDomain := by
  have h : lunarDomain = ball (0 : ℂ) 1 ∩ {z : ℂ | (1 / 2 : ℝ) < ‖z - 1‖} := by
    ext z; simp [mem_lunarDomain_iff]
  rw [h]
  exact isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)

/-- The point $1/4$ lies in `lunarDomain` (`bddCO.tex:723`). -/
theorem one_fourth_mem_lunarDomain : (1 / 4 : ℂ) ∈ lunarDomain := by
  rw [mem_lunarDomain_iff, mem_ball_zero_iff]
  have h1 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have h2 : ‖(1 / 4 : ℂ) - 1‖ = 3 / 4 := by
    rw [show (1 / 4 : ℂ) - 1 = (-3 / 4 : ℝ) by push_cast; ring, Complex.norm_real]
    norm_num
  constructor <;> linarith

/-- The point $-1/2$ lies in `lunarDomain`. -/
theorem neg_half_mem_lunarDomain : (-1 / 2 : ℂ) ∈ lunarDomain := by
  rw [mem_lunarDomain_iff, mem_ball_zero_iff]
  have h1 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (-1 / 2 : ℂ) = (-1 / 2 : ℝ) by push_cast; ring, Complex.norm_real]; norm_num
  have h2 : ‖(-1 / 2 : ℂ) - 1‖ = 3 / 2 := by
    rw [show (-1 / 2 : ℂ) - 1 = (-3 / 2 : ℝ) by push_cast; ring, Complex.norm_real]; norm_num
  constructor <;> linarith

private lemma joinedIn_lunarDomain_neg_half_of_re_nonpos {z : ℂ}
    (hz : z ∈ lunarDomain) (hre : z.re ≤ 0) :
    JoinedIn lunarDomain z (-1 / 2 : ℂ) := by
  let f : ℝ → ℂ := fun t ↦ (1 - t) • z + t • (-1 / 2 : ℂ)
  refine JoinedIn.ofLine (f := f) (by fun_prop) (by simp [f]) (by simp [f]) ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_lunarDomain_iff]
  have hzball : z ∈ ball (0 : ℂ) 1 := (mem_lunarDomain_iff.mp hz).1
  have hnegball : (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 :=
    (mem_lunarDomain_iff.mp neg_half_mem_lunarDomain).1
  refine ⟨convex_ball (0 : ℂ) 1 hzball hnegball (sub_nonneg.mpr ht.2) ht.1 (by ring), ?_⟩
  have hfre : (f t).re ≤ 0 := by
    have h1 : (-1 / 2 : ℂ).re = -1 / 2 := by norm_num
    simp only [f, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, h1]
    nlinarith [ht.1, ht.2]
  have hge1 : (1 : ℝ) ≤ ‖f t - 1‖ := by
    have hsub_re : (1 : ℝ) ≤ |(f t - 1).re| := by
      have heq : (f t - 1).re = (f t).re - 1 := by simp
      rw [heq, abs_of_nonpos (by linarith)]
      linarith
    exact hsub_re.trans (Complex.abs_re_le_norm (f t - 1))
  linarith

private lemma norm_sub_one_sq_of_polar (r θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 =
      r ^ 2 + 1 - 2 * r * Real.cos θ := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) = Real.cos θ + Complex.I * Real.sin θ := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hexp]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.I_re, Complex.I_im, one_mul, mul_zero, Complex.one_re,
    Complex.sub_im, Complex.add_im, Complex.mul_im, add_zero, Complex.one_im]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- The lunar domain `lunarDomain` is path-connected. -/
theorem isPathConnected_lunarDomain : IsPathConnected lunarDomain := by
  rw [isPathConnected_iff]
  refine ⟨⟨-1 / 2, neg_half_mem_lunarDomain⟩, fun x hx y hy ↦ ?_⟩
  suffices h : ∀ z ∈ lunarDomain, JoinedIn lunarDomain z (-1 / 2 : ℂ) from
    (h x hx).trans (h y hy).symm
  intro z hz
  by_cases hre : z.re ≤ 0
  · exact joinedIn_lunarDomain_neg_half_of_re_nonpos hz hre
  have hre_pos : 0 < z.re := lt_of_not_ge hre
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hre_pos
  have hz_ball : ‖z‖ < 1 := mem_ball_zero_iff.mp (mem_lunarDomain_iff.mp hz).1
  have hz_lunar : (1 / 2 : ℝ) < ‖z - 1‖ := (mem_lunarDomain_iff.mp hz).2
  have harg_abs : |z.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
  by_cases him : 0 ≤ z.im
  · have harg_nn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr him
    have harg_le : z.arg ≤ π / 2 := (le_abs_self z.arg).trans harg_abs.le
    let f : ℝ → ℂ := fun t ↦
      (‖z‖ : ℂ) * Complex.exp (Complex.I * (((1 - t) * z.arg + t * (π / 2) : ℝ) : ℂ))
    have hf0 : f 0 = z := by
      simp only [f, sub_zero, one_mul, zero_mul, add_zero]
      rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
    have hf1_re : (f 1).re ≤ 0 := by
      have hexp : Complex.exp (Complex.I * (↑π / 2)) = Complex.I := by
        rw [mul_comm, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
      have harg1 : (((1 - (1 : ℝ)) * z.arg + 1 * (π / 2) : ℝ) : ℂ) = ↑π / 2 := by
        push_cast; ring
      dsimp [f]; rw [harg1, hexp]; simp
    have hf_sub : f '' unitInterval ⊆ lunarDomain := by
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_lunarDomain_iff, mem_ball_zero_iff]
      set θ : ℝ := (1 - t) * z.arg + t * (π / 2)
      have hnorm_f : ‖f t‖ = ‖z‖ := by
        dsimp [f]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨hnorm_f.symm ▸ hz_ball, ?_⟩
      have hθ_ge : z.arg ≤ θ := by
        dsimp [θ]
        nlinarith [ht.1, ht.2, harg_le]
      have hθ_le : θ ≤ π := by
        dsimp [θ]
        nlinarith [ht.1, ht.2, harg_le, Real.pi_pos]
      have hcos : Real.cos θ ≤ Real.cos z.arg :=
        Real.cos_le_cos_of_nonneg_of_le_pi harg_nn hθ_le hθ_ge
      have hsq : ‖z - 1‖ ^ 2 ≤ ‖f t - 1‖ ^ 2 := by
        have hz_eq : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) := by
          rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
        rw [norm_sub_one_sq_of_polar]
        nth_rw 1 [hz_eq]
        rw [norm_sub_one_sq_of_polar]
        nlinarith [norm_nonneg z]
      have hsq_pos : (1 / 2 : ℝ) ^ 2 < ‖f t - 1‖ ^ 2 :=
        lt_of_lt_of_le (by nlinarith [hz_lunar]) hsq
      nlinarith [norm_nonneg (f t - 1)]
    have hf1_mem : f 1 ∈ lunarDomain := hf_sub ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
    exact (JoinedIn.ofLine (f := f) (by fun_prop) hf0 rfl hf_sub).trans
      (joinedIn_lunarDomain_neg_half_of_re_nonpos hf1_mem hf1_re)
  · have him_lt : z.im < 0 := lt_of_not_ge him
    have harg_neg : z.arg < 0 := Complex.arg_neg_iff.mpr him_lt
    have harg_ge : -(π / 2) ≤ z.arg := by linarith [neg_abs_le z.arg, harg_abs]
    let f : ℝ → ℂ := fun t ↦
      (‖z‖ : ℂ) * Complex.exp (Complex.I * (((1 - t) * z.arg + t * (-(π / 2)) : ℝ) : ℂ))
    have hf0 : f 0 = z := by
      simp only [f, sub_zero, one_mul, zero_mul, add_zero]
      rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
    have hf1_re : (f 1).re ≤ 0 := by
      have hexp : Complex.exp (Complex.I * (-(↑π / 2))) = -Complex.I := by
        rw [mul_comm, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
      have harg1 : (((1 - (1 : ℝ)) * z.arg + 1 * (-(π / 2)) : ℝ) : ℂ) = -(↑π / 2) := by
        push_cast; ring
      dsimp [f]; rw [harg1, hexp]; simp
    have hf_sub : f '' unitInterval ⊆ lunarDomain := by
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_lunarDomain_iff, mem_ball_zero_iff]
      set θ : ℝ := (1 - t) * z.arg + t * (-(π / 2))
      have hnorm_f : ‖f t‖ = ‖z‖ := by
        dsimp [f]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨hnorm_f.symm ▸ hz_ball, ?_⟩
      have hθ_ge : -(π / 2) ≤ θ := by
        dsimp [θ]
        nlinarith [ht.1, ht.2, harg_ge]
      have hθ_le : θ ≤ z.arg := by
        dsimp [θ]
        nlinarith [ht.1, ht.2, harg_ge]
      have hcos : Real.cos θ ≤ Real.cos z.arg := by
        rw [← Real.cos_neg θ, ← Real.cos_neg z.arg]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          (by linarith)
      have hsq : ‖z - 1‖ ^ 2 ≤ ‖f t - 1‖ ^ 2 := by
        have hz_eq : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) := by
          rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
        rw [norm_sub_one_sq_of_polar]
        nth_rw 1 [hz_eq]
        rw [norm_sub_one_sq_of_polar]
        nlinarith [norm_nonneg z]
      have hsq_pos : (1 / 2 : ℝ) ^ 2 < ‖f t - 1‖ ^ 2 :=
        lt_of_lt_of_le (by nlinarith [hz_lunar]) hsq
      nlinarith [norm_nonneg (f t - 1)]
    have hf1_mem : f 1 ∈ lunarDomain := hf_sub ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
    exact (JoinedIn.ofLine (f := f) (by fun_prop) hf0 rfl hf_sub).trans
      (joinedIn_lunarDomain_neg_half_of_re_nonpos hf1_mem hf1_re)

private lemma isPathConnected_norm_ge_one : IsPathConnected {w : ℂ | (1 : ℝ) ≤ ‖w‖} := by
  rw [isPathConnected_iff]
  refine ⟨⟨1, by simp⟩, fun x hx y hy ↦ ?_⟩
  suffices h : ∀ w ∈ {w : ℂ | (1 : ℝ) ≤ ‖w‖}, JoinedIn {w : ℂ | (1 : ℝ) ≤ ‖w‖} w 1 from
    (h x hx).trans (h y hy).symm
  intro w hw
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  let u : ℂ := w / (‖w‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le, div_self hw_pos.ne']
  have h1 : JoinedIn {w : ℂ | (1 : ℝ) ≤ ‖w‖} w u := by
    let f : ℝ → ℂ := fun t ↦ ((1 - t + t / ‖w‖ : ℝ) : ℂ) * w
    refine JoinedIn.ofLine (f := f) (by fun_prop) (by simp [f])
      (by simp [f, u, div_eq_mul_inv, mul_comm]) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hc_nn : 0 ≤ 1 - t + t / ‖w‖ := add_nonneg (sub_nonneg.mpr ht.2) (div_nonneg ht.1 hw_pos.le)
    rw [mem_ofPred_eq] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nn, add_mul,
      div_mul_cancel₀ t hw_pos.ne']
    nlinarith [ht.1, ht.2, hw]
  have h2 : JoinedIn {w : ℂ | (1 : ℝ) ≤ ‖w‖} u 1 := by
    let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (((1 - t) * u.arg : ℝ) : ℂ))
    have hg0 : g 0 = u := by
      simp only [g, sub_zero, one_mul]
      have hmul := Complex.norm_mul_exp_arg_mul_I u
      rw [hu_norm, Complex.ofReal_one, one_mul, mul_comm] at hmul
      exact hmul
    refine JoinedIn.ofLine (f := g) (by fun_prop) hg0 (by simp [g]) ?_
    rintro _ ⟨t, _, rfl⟩
    dsimp [g]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  exact h1.trans h2

/-- The lunar domain `lunarDomain` is simply connected (`bddCO.tex:721`). -/
theorem isSimplyConnected_lunarDomain : IsSimplyConnected lunarDomain := by
  have hconn : IsConnected lunarDomain := isPathConnected_lunarDomain.isConnected
  have hcompl : lunarDomainᶜ = {w : ℂ | (1 : ℝ) ≤ ‖w‖} ∪ closedBall (1 : ℂ) (1 / 2) := by
    ext w
    simp only [mem_compl_iff, mem_lunarDomain_iff, mem_ball_zero_iff, not_and, not_lt,
      mem_union, mem_ofPred_eq, mem_closedBall, dist_eq_norm]
    by_cases h : ‖w‖ < 1
    · simp [h]
    · exact ⟨fun _ ↦ Or.inl (not_lt.mp h), fun _ hlt ↦ absurd hlt h⟩
  have hpre : IsPreconnected (lunarDomainᶜ) := by
    rw [hcompl]
    refine isPathConnected_norm_ge_one.isConnected.isPreconnected.union'
      ⟨(1 : ℂ), by simp, by simp⟩ (convex_closedBall (1 : ℂ) (1 / 2)).isPreconnected
  have hunbdd : ¬ Bornology.IsBounded (lunarDomainᶜ) := by
    intro hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : ℂ)
    let w : ℂ := ((max 1 (R + 1) : ℝ) : ℂ)
    have hw_mem : w ∈ lunarDomainᶜ := by
      rw [hcompl]
      refine Or.inl ?_
      rw [mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact le_max_left _ _
    have hw_ball := mem_ball_zero_iff.mp (hR hw_mem)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hw_ball
    linarith [le_max_right (1 : ℝ) (R + 1)]
  exact TauCeti.isSimplyConnected_of_filledHull_subset isOpen_lunarDomain hconn
    (TauCeti.filledHull_eq_self hpre hunbdd).subset

/-- **Example 5.1 Riemann Mapping Theorem (`bddCO.tex:721-723`)**: for every basepoint
`z₀ ∈ lunarDomain` (in particular `z₀ = 1 / 4`), there exists a biholomorphic map `φ : 𝔻 → Ω` onto
`lunarDomain` with `φ(0) = z₀` and holomorphic inverse `Function.invFunOn φ (ball 0 1)`. -/
theorem exists_riemannMap_lunarDomain {z₀ : ℂ} (hz₀ : z₀ ∈ lunarDomain) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      BijOn φ (ball (0 : ℂ) 1) lunarDomain ∧
      DifferentiableOn ℂ (Function.invFunOn φ (ball (0 : ℂ) 1)) lunarDomain ∧
      φ 0 = z₀ := by
  have hne : lunarDomain ≠ univ := fun h ↦ by
    have : (1 : ℂ) ∈ lunarDomain := h ▸ mem_univ 1
    rw [mem_lunarDomain_iff] at this
    norm_num at this
  obtain ⟨f, hf⟩ := TauCeti.exists_isNormalizedRiemannMapOn isOpen_lunarDomain
    isSimplyConnected_lunarDomain hne hz₀
  let φ : ℂ → ℂ := Function.invFunOn f lunarDomain
  have hφ_bij : BijOn φ (ball (0 : ℂ) 1) lunarDomain :=
    BijOn.symm hf.bijOn.invOn_invFunOn.symm hf.bijOn
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := by
    have hinv := DifferentiableOn.invFunOn hf.differentiableOn isOpen_lunarDomain hf.injOn
    rwa [hf.image_eq] at hinv
  have hinv_diff : DifferentiableOn ℂ (Function.invFunOn φ (ball (0 : ℂ) 1)) lunarDomain := by
    have hinv := DifferentiableOn.invFunOn hφ_diff isOpen_ball hφ_bij.injOn
    rwa [hφ_bij.image_eq] at hinv
  have hφ0 : φ 0 = z₀ := by
    dsimp [φ]
    rw [← hf.map_base]
    exact hf.injOn.leftInvOn_invFunOn hz₀
  exact ⟨φ, hφ_diff, hφ_bij, hinv_diff, hφ0⟩

/-- The inscribed square domain
$\Omega = \{z \in \mathbb{C} : |\mathrm{Re} z| < 1/\sqrt{2},\,
|\mathrm{Im} z| < 1/\sqrt{2}\}$ is contained in the open unit disc $\mathbb{D}$
(`bddCO.tex:754`). -/
theorem inscribedSquareDomain_subset_ball : inscribedSquareDomain ⊆ ball (0 : ℂ) 1 := by
  intro z hz
  rw [mem_inscribedSquareDomain_iff] at hz
  rw [mem_ball_zero_iff]
  rcases hz with ⟨hz_re, hz_im⟩
  have hre : z.re ^ 2 < 1 / 2 := by
    have h1 : |z.re| ^ 2 < (1 / Real.sqrt 2) ^ 2 := by gcongr
    rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
    exact h1
  have him : z.im ^ 2 < 1 / 2 := by
    have h1 : |z.im| ^ 2 < (1 / Real.sqrt 2) ^ 2 := by gcongr
    rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
    exact h1
  have hsq : ‖z‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  nlinarith [norm_nonneg z]

/-- Any analytic map $\varphi : \mathbb{C} \to \mathbb{C}$ mapping $\mathbb{D}$ into
`inscribedSquareDomain` is an analytic self-map of $\mathbb{D}$ (`bddCO.tex:755`). -/
theorem isDiscSelfMap_of_mapsTo_inscribedSquareDomain
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_sq : MapsTo φ (ball (0 : ℂ) 1) inscribedSquareDomain) :
    IsDiscSelfMap φ :=
  isDiscSelfMap_iff.mpr ⟨hφ_diff, hφ_sq.mono_right inscribedSquareDomain_subset_ball⟩

/-- The inscribed square domain `inscribedSquareDomain` is open in $\mathbb{C}$. -/
theorem isOpen_inscribedSquareDomain : IsOpen inscribedSquareDomain := by
  have h : inscribedSquareDomain =
      (Complex.re ⁻¹' {t : ℝ | |t| < 1 / Real.sqrt 2}) ∩
        (Complex.im ⁻¹' {t : ℝ | |t| < 1 / Real.sqrt 2}) := by
    ext z; simp [mem_inscribedSquareDomain_iff]
  have hopen : IsOpen {t : ℝ | |t| < 1 / Real.sqrt 2} := isOpen_lt continuous_abs continuous_const
  rw [h]
  exact (hopen.preimage Complex.continuous_re).inter (hopen.preimage Complex.continuous_im)

/-- The inscribed square domain `inscribedSquareDomain` is convex over $\mathbb{R}$. -/
theorem convex_inscribedSquareDomain : Convex ℝ inscribedSquareDomain := by
  have hconv : ∀ {u v a b : ℝ}, |u| < 1 / Real.sqrt 2 → |v| < 1 / Real.sqrt 2 →
      0 ≤ a → 0 ≤ b → a + b = 1 → |a * u + b * v| < 1 / Real.sqrt 2 := by
    intro u v a b hu hv ha hb hab
    calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * (1 / Real.sqrt 2) + b * (1 / Real.sqrt 2) := by
          by_cases ha0 : a = 0
          · have hb1 : b = 1 := by linarith
            rw [ha0, hb1]; nlinarith [hv]
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            linarith [mul_lt_mul_of_pos_left hu ha_pos, mul_le_mul_of_nonneg_left hv.le hb]
      _ = 1 / Real.sqrt 2 := by rw [← add_mul, hab, one_mul]
  intro x hx y hy a b ha hb hab
  rw [mem_inscribedSquareDomain_iff] at hx hy ⊢
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
  exact ⟨hconv hx.1 hy.1 ha hb hab, hconv hx.2 hy.2 ha hb hab⟩

/-- The origin `0` belongs to `inscribedSquareDomain`. -/
theorem zero_mem_inscribedSquareDomain : (0 : ℂ) ∈ inscribedSquareDomain := by
  rw [mem_inscribedSquareDomain_iff]
  simp only [Complex.zero_re, Complex.zero_im, abs_zero]
  exact ⟨by positivity, by positivity⟩

private lemma one_fourth_lt_inv_sqrt_two : (1 / 4 : ℝ) < 1 / Real.sqrt 2 := by
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  have h4 : (4 : ℝ) = Real.sqrt 16 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  rw [h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The point `1/4` belongs to `inscribedSquareDomain` (`bddCO.tex:757`). -/
theorem one_fourth_mem_inscribedSquareDomain : (1 / 4 : ℂ) ∈ inscribedSquareDomain := by
  rw [mem_inscribedSquareDomain_iff]
  have h14 : |(1 / 4 : ℂ).re| = 1 / 4 := by norm_num
  have him : |(1 / 4 : ℂ).im| = 0 := by norm_num
  exact ⟨h14.symm ▸ one_fourth_lt_inv_sqrt_two, him.symm ▸ by positivity⟩

/-- The point `(1 + I) / 4` belongs to `inscribedSquareDomain` (`bddCO.tex:800`). -/
theorem one_add_I_div_four_mem_inscribedSquareDomain :
    (1 + Complex.I) / 4 ∈ inscribedSquareDomain := by
  rw [mem_inscribedSquareDomain_iff]
  have hre : ((1 + Complex.I) / (4 : ℂ)).re = 1 / 4 := by norm_num
  have him : ((1 + Complex.I) / (4 : ℂ)).im = 1 / 4 := by norm_num
  rw [hre, him, abs_of_pos (by norm_num)]
  exact ⟨one_fourth_lt_inv_sqrt_two, one_fourth_lt_inv_sqrt_two⟩

/-- The inscribed square domain `inscribedSquareDomain` is simply connected (`bddCO.tex:755`). -/
theorem isSimplyConnected_inscribedSquareDomain : IsSimplyConnected inscribedSquareDomain :=
  convex_inscribedSquareDomain.isSimplyConnected ⟨0, zero_mem_inscribedSquareDomain⟩

/-- **Examples 5.2 and 5.4 Riemann Mapping Theorem (`bddCO.tex:755, 798`)**: for every basepoint
`z₀ ∈ inscribedSquareDomain` (in particular `z₀ = 1/4` or `z₀ = (1 + I)/4`), there exists a
biholomorphic map `φ : 𝔻 → Ω` onto `inscribedSquareDomain` with `φ(0) = z₀` and holomorphic inverse
`Function.invFunOn φ (ball 0 1)`. -/
theorem exists_riemannMap_inscribedSquareDomain {z₀ : ℂ} (hz₀ : z₀ ∈ inscribedSquareDomain) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      BijOn φ (ball (0 : ℂ) 1) inscribedSquareDomain ∧
      DifferentiableOn ℂ (Function.invFunOn φ (ball (0 : ℂ) 1)) inscribedSquareDomain ∧
      φ 0 = z₀ := by
  have hne : inscribedSquareDomain ≠ univ := fun h ↦ by
    have : (1 : ℂ) ∈ inscribedSquareDomain := h ▸ mem_univ 1
    rw [mem_inscribedSquareDomain_iff] at this
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlt : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hsqrt
    simp only [Complex.one_re, abs_one] at this
    linarith [this.1]
  obtain ⟨f, hf⟩ := TauCeti.exists_isNormalizedRiemannMapOn isOpen_inscribedSquareDomain
    isSimplyConnected_inscribedSquareDomain hne hz₀
  let φ : ℂ → ℂ := Function.invFunOn f inscribedSquareDomain
  have hφ_bij : BijOn φ (ball (0 : ℂ) 1) inscribedSquareDomain :=
    BijOn.symm hf.bijOn.invOn_invFunOn.symm hf.bijOn
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := by
    have hinv := DifferentiableOn.invFunOn hf.differentiableOn isOpen_inscribedSquareDomain hf.injOn
    rwa [hf.image_eq] at hinv
  have hinv_diff :
      DifferentiableOn ℂ (Function.invFunOn φ (ball (0 : ℂ) 1)) inscribedSquareDomain := by
    have hinv := DifferentiableOn.invFunOn hφ_diff isOpen_ball hφ_bij.injOn
    rwa [hφ_bij.image_eq] at hinv
  have hφ0 : φ 0 = z₀ := by
    dsimp [φ]
    rw [← hf.map_base]
    exact hf.injOn.leftInvOn_invFunOn hz₀
  exact ⟨φ, hφ_diff, hφ_bij, hinv_diff, hφ0⟩

/-! ### Part 2: Hilbert–Schmidt Compactness and Polygonal Compactness on `H²(𝔻)` -/

private lemma isCompactOperator_of_summable_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℂ H) (D : H →L[ℂ] H)
    (hsum : Summable fun n : ℕ ↦ ‖D (b n)‖ ^ 2) :
    IsCompactOperator D := by
  have hcomp_fin : ∀ n : ℕ, IsCompactOperator (D.comp (b.finiteProjection n)) := fun n ↦ by
    rw [← b.finiteInclusion_comp_coordinateCutoff n, ← ContinuousLinearMap.comp_assoc]
    exact ((isCompactOperator_of_locallyCompactSpace_rng
      (b.finiteInclusion n).toContinuousLinearMap).clm_comp D).comp_clm (b.coordinateCutoff n)
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun n : ℕ ↦ D.comp (b.finiteProjection n)) ?_ (Eventually.of_forall hcomp_fin)
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖D (b (k + (N + 1)))‖ ^ 2) atTop (𝓝 0) := by
    have hshift : ∀ M : ℕ, ∑' k : ℕ, ‖D (b (k + M))‖ ^ 2 =
        (∑' i : ℕ, ‖D (b i)‖ ^ 2) - ∑ i ∈ Finset.range M, ‖D (b i)‖ ^ 2 := fun M ↦ by
      linarith [hsum.sum_add_tsum_nat_add M]
    have hbase : Tendsto (fun M : ℕ ↦ ∑' k : ℕ, ‖D (b (k + M))‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hshift]
      have hsub_t :=
        (tendsto_const_nhds (x := ∑' i : ℕ, ‖D (b i)‖ ^ 2)).sub hsum.hasSum.tendsto_sum_nat
      rwa [sub_self] at hsub_t
    exact hbase.comp (tendsto_add_atTop_nat 1)
  have hsqrt_lim : Tendsto (fun N : ℕ ↦ √(∑' k : ℕ, ‖D (b (k + (N + 1)))‖ ^ 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htail_lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hsqrt_lim
  rw [norm_sub_rev]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  set g : H := x - b.finiteProjection N x
  have hDg_eq : (D - D.comp (b.finiteProjection N)) x = D g := by
    rw [sub_apply, ContinuousLinearMap.comp_apply, ← map_sub]
  rw [hDg_eq]
  have hg_repr : ∀ i : ℕ, b.repr g i = if i < N + 1 then 0 else b.repr x i := fun i ↦ by
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, b.repr_finiteProjection]; split_ifs <;> simp
  let tseq : ℕ → ℝ := fun i ↦ if i < N + 1 then 0 else ‖D (b i)‖
  have ht_sq_sum : Summable fun i : ℕ ↦ tseq i ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun i ↦ by dsimp [tseq]; split_ifs; · simp
                  exact le_rfl) hsum
  have ht_tsum : ∑' i : ℕ, tseq i ^ 2 = ∑' k : ℕ, ‖D (b (k + (N + 1)))‖ ^ 2 := by
    rw [← ht_sq_sum.sum_add_tsum_nat_add (N + 1),
      Finset.sum_eq_zero fun i hi ↦ by
        rw [show tseq i = 0 from ite_eq_left (Finset.mem_range.mp hi), zero_pow two_ne_zero],
      zero_add]
    refine tsum_congr fun k ↦ ?_
    dsimp only [tseq]
    rw [ite_eq_right (by omega)]
  let uLp : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun i ↦ ‖b.repr x i‖,
    memℓp_gen (by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (b.repr x)).summable (by norm_num))⟩
  let vLp : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨tseq,
    memℓp_gen (by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using ht_sq_sum)⟩
  have hu_norm : ‖uLp‖ = ‖x‖ := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) uLp
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr x)
    simp only [uLp, ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      norm_norm] at h1 h2
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp (h1.trans h2.symm)
  have hv_norm : ‖vLp‖ = √(∑' k : ℕ, ‖D (b (k + (N + 1)))‖ ^ 2) := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) vLp
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h1
    rw [ht_tsum] at h1
    rw [← h1, Real.sqrt_sq (norm_nonneg vLp)]
  have hmul_sum : Summable fun i : ℕ ↦ ‖b.repr x i‖ * tseq i := by
    simpa [uLp, vLp, mul_comm] using lp.summable_inner (𝕜 := ℝ) vLp uLp
  have hterm_le : ∀ i : ℕ, ‖b.repr g i • D (b i)‖ ≤ ‖b.repr x i‖ * tseq i := fun i ↦ by
    rw [norm_smul, hg_repr i]
    dsimp [tseq]
    split_ifs <;> simp
  have hDg_sum : HasSum (fun i : ℕ ↦ b.repr g i • D (b i)) (D g) := by
    simpa only [Function.comp_def, map_smul] using (b.hasSum_repr g).map D D.continuous
  have hDg_norm : ‖D g‖ ≤ ∑' i : ℕ, ‖b.repr x i‖ * tseq i := by
    rw [← hDg_sum.tsum_eq]
    exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      hmul_sum)).trans ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
        hmul_sum).tsum_le_tsum hterm_le hmul_sum)
  have hinner_eq : ∑' i : ℕ, ‖b.repr x i‖ * tseq i = ⟪vLp, uLp⟫_ℝ := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun i ↦ ?_
    change ‖b.repr x i‖ * tseq i = ⟪tseq i, ‖b.repr x i‖⟫_ℝ
    simp [RCLike.inner_apply]
  calc ‖D g‖ ≤ ⟪vLp, uLp⟫_ℝ := hDg_norm.trans_eq hinner_eq
    _ ≤ ‖⟪vLp, uLp⟫_ℝ‖ := le_abs_self _
    _ ≤ ‖vLp‖ * ‖uLp‖ := norm_inner_le_norm vLp uLp
    _ = √(∑' k : ℕ, ‖D (b (k + (N + 1)))‖ ^ 2) * ‖x‖ := by rw [hv_norm, hu_norm]

private lemma tendsto_circleAverage_norm_pow_two_mul
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (n : ℕ) :
    Tendsto (fun r : ℝ ↦ Real.circleAverage (fun z : ℂ ↦ ‖φ z‖ ^ (2 * n)) 0 r)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖discCompositionOp φ hφ (TauCeti.hardyBasis n)‖ ^ 2)) := by
  have hlim :=
    TauCeti.HardySpace.tendsto_circleAverage_norm_sq_diskFunction
      (discCompositionOp φ hφ (TauCeti.hardyBasis n))
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
  have hzball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_sphere, dist_zero_right, abs_of_pos hr.1] at hz
    rw [mem_ball_zero_iff, hz]
    exact hr.2
  rw [diskFunction_discCompositionOp hφ _ hzball, TauCeti.HardySpace.diskFunction_hardyBasis,
    norm_pow, ← pow_mul, mul_comm n 2]

/-- If $\|\varphi\|_\infty < 1$, then the composition operator $C_\varphi$ is Hilbert–Schmidt and
hence compact on $H^2(\mathbb{D})$ (`bddCO.tex:745-747`). -/
theorem isCompactOperator_discCompositionOp_of_discSupNorm_lt_one
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hsup : discSupNorm φ < 1) :
    IsCompactOperator (discCompositionOp φ hφ) := by
  refine isCompactOperator_of_summable_norm_sq TauCeti.hardyBasis _ ?_
  have hle : ∀ n : ℕ,
      ‖discCompositionOp φ hφ (TauCeti.hardyBasis n)‖ ^ 2 ≤
        (discSupNorm φ ^ 2) ^ n := by
    intro n
    have havg_le : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
        Real.circleAverage (fun z : ℂ ↦ ‖φ z‖ ^ (2 * n)) 0 r ≤ (discSupNorm φ ^ 2) ^ n := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz ↦ ?_
      · have hcont : ContinuousOn (fun z : ℂ ↦ ‖φ z‖ ^ (2 * n)) (sphere (0 : ℂ) |r|) := by
          have hs : sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
            rw [mem_sphere, dist_zero_right, abs_of_pos hr.1] at hz
            rw [mem_ball_zero_iff, hz]
            exact hr.2
          exact ((hφ.differentiableOn.continuousOn.mono hs).norm).pow (2 * n)
        exact hcont.circleIntegrable'
      · have hzball : z ∈ ball (0 : ℂ) 1 := by
          rw [mem_sphere, dist_zero_right, abs_of_pos hr.1] at hz
          rw [mem_ball_zero_iff, hz]
          exact hr.2
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (norm_nonneg _) (hφ.norm_le_discSupNorm hzball) 2) n
    exact le_of_tendsto (tendsto_circleAverage_norm_pow_two_mul hφ n) havg_le
  have hsum : Summable fun n : ℕ ↦ (discSupNorm φ ^ 2) ^ n := by
    refine summable_geometric_of_lt_one (sq_nonneg _) ?_
    have h0 : 0 ≤ discSupNorm φ := discSupNorm_nonneg hφ.bddAbove_norm_image_ball
    nlinarith
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hsum

private noncomputable def squareVertex (s₁ s₂ : ℝ) : ℂ :=
  ((s₁ : ℂ) + (s₂ : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)

private lemma norm_squareVertex {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    ‖squareVertex s₁ s₂‖ = 1 := by
  have hs₁_sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂_sq : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hsq : ‖squareVertex s₁ s₂‖ ^ 2 = 1 := by
    rw [squareVertex, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, Real.sq_sqrt (by norm_num),
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    linarith
  nlinarith [norm_nonneg (squareVertex s₁ s₂)]

private lemma one_sub_conj_squareVertex_mul_re_pos {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (hs₂ : s₂ = 1 ∨ s₂ = -1) {w : ℂ} (hw : w ∈ inscribedSquareDomain) :
    0 < (1 - starRingEnd ℂ (squareVertex s₁ s₂) * w).re ∧
      ((1 - starRingEnd ℂ (squareVertex s₁ s₂) * w)⁻¹).re > 0 := by
  have hw' := mem_inscribedSquareDomain_iff.mp hw
  have ha : 0 < 1 / Real.sqrt 2 - s₁ * w.re := by
    have h : s₁ * w.re ≤ |w.re| := by
      rcases hs₁ with rfl | rfl
      · simpa using le_abs_self w.re
      · simpa using neg_le_abs w.re
    linarith [hw'.1]
  have hb : 0 < 1 / Real.sqrt 2 - s₂ * w.im := by
    have h : s₂ * w.im ≤ |w.im| := by
      rcases hs₂ with rfl | rfl
      · simpa using le_abs_self w.im
      · simpa using neg_le_abs w.im
    linarith [hw'.2]
  have hstar : starRingEnd ℂ (squareVertex s₁ s₂) =
      ((s₁ : ℂ) - (s₂ : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ) := by
    simp only [squareVertex, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hstar_re : (starRingEnd ℂ (squareVertex s₁ s₂)).re = s₁ / Real.sqrt 2 := by
    rw [hstar, Complex.div_ofReal_re]
    simp
  have hstar_im : (starRingEnd ℂ (squareVertex s₁ s₂)).im = -(s₂ / Real.sqrt 2) := by
    rw [hstar, Complex.div_ofReal_im]
    simp [neg_div]
  have hre : (1 - starRingEnd ℂ (squareVertex s₁ s₂) * w).re =
      ((1 / Real.sqrt 2 - s₁ * w.re) + (1 / Real.sqrt 2 - s₂ * w.im)) / Real.sqrt 2 := by
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [Complex.sub_re, Complex.one_re, Complex.mul_re, hstar_re, hstar_im]
    field_simp [hsqrt_ne]
    nlinarith [hsq2]
  have hre_pos : 0 < (1 - starRingEnd ℂ (squareVertex s₁ s₂) * w).re := by
    rw [hre]
    exact div_pos (add_pos ha hb) (by positivity)
  have hinv_pos : 0 < ((1 - starRingEnd ℂ (squareVertex s₁ s₂) * w)⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hre_pos (Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at hre_pos)
  exact ⟨hre_pos, hinv_pos⟩

private lemma inv_one_sub_norm_sq_le_sum_vertices {w : ℂ} (hw : w ∈ inscribedSquareDomain) :
    (1 - ‖w‖ ^ 2)⁻¹ ≤
      2 * (((1 - starRingEnd ℂ (squareVertex 1 1) * w)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex 1 (-1)) * w)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex (-1) 1) * w)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex (-1) (-1)) * w)⁻¹).re) := by
  let s₁ : ℝ := if 0 ≤ w.re then 1 else -1
  let s₂ : ℝ := if 0 ≤ w.im then 1 else -1
  have hs₁ : s₁ = 1 ∨ s₁ = -1 := by dsimp [s₁]; split_ifs <;> simp
  have hs₂ : s₂ = 1 ∨ s₂ = -1 := by dsimp [s₂]; split_ifs <;> simp
  have hs₁_re : s₁ * w.re = |w.re| := by
    dsimp [s₁]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hs₂_im : s₂ * w.im = |w.im| := by
    dsimp [s₂]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hw' := mem_inscribedSquareDomain_iff.mp hw
  let a : ℝ := 1 / Real.sqrt 2 - |w.re|
  let b : ℝ := 1 / Real.sqrt 2 - |w.im|
  have ha_pos : 0 < a := sub_pos.mpr hw'.1
  have hb_pos : 0 < b := sub_pos.mpr hw'.2
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hw_sq_lb : (a + b) / Real.sqrt 2 ≤ 1 - ‖w‖ ^ 2 := by
    have hnorm_eq : ‖w‖ ^ 2 = |w.re| ^ 2 + |w.im| ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]
      ring
    have hdecomp : 1 - ‖w‖ ^ 2 =
        (1 / Real.sqrt 2 + |w.re|) * a + (1 / Real.sqrt 2 + |w.im|) * b := by
      rw [hnorm_eq]
      dsimp [a, b]
      have hhalf : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    have h1 : (1 / Real.sqrt 2) * a ≤ (1 / Real.sqrt 2 + |w.re|) * a := by
      nlinarith [abs_nonneg w.re, ha_pos]
    have h2 : (1 / Real.sqrt 2) * b ≤ (1 / Real.sqrt 2 + |w.im|) * b := by
      nlinarith [abs_nonneg w.im, hb_pos]
    have hdiv_eq : (a + b) / Real.sqrt 2 = (1 / Real.sqrt 2) * a + (1 / Real.sqrt 2) * b := by ring
    linarith
  have hw_ball : ‖w‖ < 1 := mem_ball_zero_iff.mp (inscribedSquareDomain_subset_ball hw)
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  have hinv_ub : (1 - ‖w‖ ^ 2)⁻¹ ≤ Real.sqrt 2 / (a + b) := by
    rw [le_div_iff₀ hab_pos, inv_mul_le_iff₀ h1w_pos]
    calc a + b = ((a + b) / Real.sqrt 2) * Real.sqrt 2 := (div_mul_cancel₀ _ hsqrt_pos.ne').symm
      _ ≤ (1 - ‖w‖ ^ 2) * Real.sqrt 2 := mul_le_mul_of_nonneg_right hw_sq_lb hsqrt_pos.le
  have hstar : starRingEnd ℂ (squareVertex s₁ s₂) =
      ((s₁ : ℂ) - (s₂ : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ) := by
    simp only [squareVertex, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hstar_re : (starRingEnd ℂ (squareVertex s₁ s₂)).re = s₁ / Real.sqrt 2 := by
    rw [hstar, Complex.div_ofReal_re]
    simp
  have hstar_im : (starRingEnd ℂ (squareVertex s₁ s₂)).im = -(s₂ / Real.sqrt 2) := by
    rw [hstar, Complex.div_ofReal_im]
    simp [neg_div]
  set ζ : ℂ := 1 - starRingEnd ℂ (squareVertex s₁ s₂) * w
  have hζ_re : ζ.re = (a + b) / Real.sqrt 2 := by
    dsimp [ζ, a, b]; simp only [Complex.mul_re, hstar_re, hstar_im]
    field_simp [hsqrt_pos.ne']; nlinarith [hsq2, hs₁_re, hs₂_im]
  have hζ_normSq : Complex.normSq ζ = a ^ 2 + b ^ 2 := by
    have hζ_im_sq : ζ.im ^ 2 = (a - b) ^ 2 / 2 := by
      have him_eq : ζ.im = -(s₁ * w.im - s₂ * w.re) / Real.sqrt 2 := by
        dsimp [ζ]; simp only [Complex.mul_im, hstar_re, hstar_im]; ring
      rw [him_eq, div_pow, Real.sq_sqrt (by norm_num)]
      have hsq_id : (s₁ * w.im - s₂ * w.re) ^ 2 = (a - b) ^ 2 := by
        have hmul : (s₁ * w.im - s₂ * w.re) ^ 2 = (|w.re| - |w.im|) ^ 2 := by
          have : (s₁ * s₂) * (s₁ * w.im - s₂ * w.re) = s₂ * w.im - s₁ * w.re := by
            rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2 <;> simp [h1, h2] <;> ring
          calc (s₁ * w.im - s₂ * w.re) ^ 2
              = (s₁ * s₂) ^ 2 * (s₁ * w.im - s₂ * w.re) ^ 2 := by
                rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2 <;> simp [h1, h2]
            _ = ((s₁ * s₂) * (s₁ * w.im - s₂ * w.re)) ^ 2 := by ring
            _ = (s₂ * w.im - s₁ * w.re) ^ 2 := by rw [this]
            _ = (|w.re| - |w.im|) ^ 2 := by rw [hs₁_re, hs₂_im]; ring
        have hab_eq : a - b = |w.im| - |w.re| := by dsimp [a, b]; ring
        rw [hmul, hab_eq]
        ring
      rw [neg_sq, hsq_id]
    rw [Complex.normSq_apply, hζ_re, ← sq, div_pow, Real.sq_sqrt (by norm_num), ← sq, hζ_im_sq]
    ring
  have hζ_normSq_pos : 0 < Complex.normSq ζ := by rw [hζ_normSq]; positivity
  have hζ_inv_lb : 1 / (Real.sqrt 2 * (a + b)) ≤ (ζ⁻¹).re := by
    rw [Complex.inv_re, hζ_re, hζ_normSq]
    have hden : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith [ha_pos, hb_pos]
    have hdiv :
        ((a + b) / Real.sqrt 2) / ((a + b) ^ 2) ≤ ((a + b) / Real.sqrt 2) / (a ^ 2 + b ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have heq : ((a + b) / Real.sqrt 2) / ((a + b) ^ 2) = 1 / (Real.sqrt 2 * (a + b)) := by
      field_simp [hab_pos.ne', hsqrt_pos.ne']
    linarith
  have hchosen_le : (ζ⁻¹).re ≤
      ((1 - starRingEnd ℂ (squareVertex 1 1) * w)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex 1 (-1)) * w)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex (-1) 1) * w)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex (-1) (-1)) * w)⁻¹).re := by
    have h11 := (one_sub_conj_squareVertex_mul_re_pos (Or.inl rfl) (Or.inl rfl) hw).2
    have h1m := (one_sub_conj_squareVertex_mul_re_pos (Or.inl rfl) (Or.inr rfl) hw).2
    have hm1 := (one_sub_conj_squareVertex_mul_re_pos (Or.inr rfl) (Or.inl rfl) hw).2
    have hmm := (one_sub_conj_squareVertex_mul_re_pos (Or.inr rfl) (Or.inr rfl) hw).2
    dsimp [ζ, s₁, s₂]
    split_ifs <;> linarith
  have h2mul : Real.sqrt 2 / (a + b) = 2 * (1 / (Real.sqrt 2 * (a + b))) := by
    field_simp [hsqrt_pos.ne', hab_pos.ne']
    linarith [hsq2]
  linarith

private lemma circleAverage_inv_one_sub_conj_vertex_re
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (hs₂ : s₂ = 1 ∨ s₂ = -1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun z : ℂ ↦ ((1 - starRingEnd ℂ (squareVertex s₁ s₂) * φ z)⁻¹).re) 0 r =
      ((1 - starRingEnd ℂ (squareVertex s₁ s₂) * φ 0)⁻¹).re := by
  let v := squareVertex s₁ s₂
  have hv : ‖v‖ = 1 := norm_squareVertex hs₁ hs₂
  let h : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ v * φ z)⁻¹
  have hsub_ball : closedBall (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
    rw [abs_of_pos hr0]
    exact closedBall_subset_ball hr1
  have hne : ∀ z ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ v * φ z ≠ 0 := fun z hz h0 ↦ by
    have heq : starRingEnd ℂ v * φ z = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm heq
    rw [norm_mul, Complex.norm_conj, hv, one_mul, norm_one] at hnorm
    exact (hφ.norm_apply_lt_one hz).ne hnorm
  have hdiff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := fun z hz ↦
    ((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const (starRingEnd ℂ v)).mul
        (hφ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)))).inv
      (hne z hz) |>.differentiableWithinAt
  have hdc : DiffContOnCl ℂ h (ball (0 : ℂ) |r|) :=
    ⟨hdiff.mono (ball_subset_ball (by rw [abs_of_pos hr0]; exact hr1.le)),
      (hdiff.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub_ball))⟩
  have hmvp : Real.circleAverage h 0 r = h 0 := hdc.circleAverage
  have hsph : sphere (0 : ℂ) |r| ⊆ closure (ball (0 : ℂ) |r|) :=
    Metric.sphere_subset_closedBall.trans
      (by rw [closure_ball (0 : ℂ) (abs_ne_zero.mpr hr0.ne')])
  have hint : CircleIntegrable h 0 r := (hdc.continuousOn.mono hsph).circleIntegrable'
  have hre_avg := Complex.reCLM.circleAverage_comp_comm hint
  simpa only [Function.comp_def, Complex.reCLM_apply, hmvp, h] using hre_avg

/-- **Polygonal Compactness Theorem (`bddCO.tex:759-760, 802`)**: every analytic map
$\varphi : \mathbb{D} \to \Omega$ into the inscribed square domain `inscribedSquareDomain`
induces a compact (in fact Hilbert–Schmidt) composition operator $C_\varphi$ on
$H^2(\mathbb{D})$. -/
theorem isCompactOperator_discCompositionOp_of_mapsTo_inscribedSquareDomain
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_sq : MapsTo φ (ball (0 : ℂ) 1) inscribedSquareDomain) :
    IsCompactOperator
      (discCompositionOp φ (isDiscSelfMap_of_mapsTo_inscribedSquareDomain hφ_diff hφ_sq)) := by
  let hφ := isDiscSelfMap_of_mapsTo_inscribedSquareDomain hφ_diff hφ_sq
  refine isCompactOperator_of_summable_norm_sq TauCeti.hardyBasis _ ?_
  let M : ℝ := 2 * (((1 - starRingEnd ℂ (squareVertex 1 1) * φ 0)⁻¹).re +
    ((1 - starRingEnd ℂ (squareVertex 1 (-1)) * φ 0)⁻¹).re +
    ((1 - starRingEnd ℂ (squareVertex (-1) 1) * φ 0)⁻¹).re +
    ((1 - starRingEnd ℂ (squareVertex (-1) (-1)) * φ 0)⁻¹).re)
  refine summable_of_sum_range_le (c := M) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have hlim_sum : Tendsto
      (fun r : ℝ ↦ ∑ n ∈ Finset.range N, Real.circleAverage (fun z ↦ ‖φ z‖ ^ (2 * n)) 0 r)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∑ n ∈ Finset.range N,
        ‖discCompositionOp φ hφ (TauCeti.hardyBasis n)‖ ^ 2)) :=
    tendsto_finsetSum _ fun n _ ↦ tendsto_circleAverage_norm_pow_two_mul hφ n
  refine le_of_tendsto hlim_sum ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hsphere : sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_sphere, dist_zero_right, abs_of_pos hr.1] at hz
    rw [mem_ball_zero_iff, hz]
    exact hr.2
  have hpow_int : ∀ n ∈ Finset.range N,
      CircleIntegrable (fun z : ℂ ↦ ‖φ z‖ ^ (2 * n)) 0 r := fun n _ ↦
    ((hφ.differentiableOn.continuousOn.mono hsphere).norm.pow (2 * n)).circleIntegrable'
  have hv_int : ∀ (s₁ s₂ : ℝ),
      (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      CircleIntegrable (fun z : ℂ ↦ ((1 - starRingEnd ℂ (squareVertex s₁ s₂) * φ z)⁻¹).re)
        0 r := fun s₁ s₂ hs₁ hs₂ ↦ by
    have hv := norm_squareVertex hs₁ hs₂
    refine ContinuousOn.circleIntegrable' ?_
    refine Complex.continuous_re.continuousOn.comp ?_ (mapsTo_univ _ _)
    refine ContinuousOn.inv₀ ?_ fun z hz h0 ↦ ?_
    · exact continuousOn_const.sub
        (continuousOn_const.mul (hφ.differentiableOn.continuousOn.mono hsphere))
    · have heq : starRingEnd ℂ (squareVertex s₁ s₂) * φ z = 1 := (sub_eq_zero.mp h0).symm
      have hnorm := congrArg norm heq
      rw [norm_mul, Complex.norm_conj, hv, one_mul, norm_one] at hnorm
      exact (hφ.norm_apply_lt_one (hsphere hz)).ne hnorm
  have hrhs_int : CircleIntegrable (fun z : ℂ ↦
      2 * (((1 - starRingEnd ℂ (squareVertex 1 1) * φ z)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex 1 (-1)) * φ z)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex (-1) 1) * φ z)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex (-1) (-1)) * φ z)⁻¹).re)) 0 r :=
    (((hv_int 1 1 (Or.inl rfl) (Or.inl rfl)).add
      (hv_int 1 (-1) (Or.inl rfl) (Or.inr rfl))).add
      (hv_int (-1) 1 (Or.inr rfl) (Or.inl rfl))).add
      (hv_int (-1) (-1) (Or.inr rfl) (Or.inr rfl)) |>.const_mul 2
  have hrhs_eval : Real.circleAverage (fun z : ℂ ↦
      2 * (((1 - starRingEnd ℂ (squareVertex 1 1) * φ z)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex 1 (-1)) * φ z)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex (-1) 1) * φ z)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex (-1) (-1)) * φ z)⁻¹).re)) 0 r = M := by
    rw [show (fun z : ℂ ↦ 2 * (((1 - starRingEnd ℂ (squareVertex 1 1) * φ z)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex 1 (-1)) * φ z)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex (-1) 1) * φ z)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex (-1) (-1)) * φ z)⁻¹).re)) =
        (2 : ℝ) • fun z : ℂ ↦ ((1 - starRingEnd ℂ (squareVertex 1 1) * φ z)⁻¹).re +
          ((1 - starRingEnd ℂ (squareVertex 1 (-1)) * φ z)⁻¹).re +
          ((1 - starRingEnd ℂ (squareVertex (-1) 1) * φ z)⁻¹).re +
          ((1 - starRingEnd ℂ (squareVertex (-1) (-1)) * φ z)⁻¹).re from rfl,
      Real.circleAverage_smul, smul_eq_mul]
    have h11 := hv_int 1 1 (Or.inl rfl) (Or.inl rfl)
    have h1m := hv_int 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have hm1 := hv_int (-1) 1 (Or.inr rfl) (Or.inl rfl)
    have hmm := hv_int (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    have h12 : CircleIntegrable (fun z ↦
        ((1 - starRingEnd ℂ (squareVertex 1 1) * φ z)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex 1 (-1)) * φ z)⁻¹).re) 0 r := h11.add h1m
    have h123 : CircleIntegrable (fun z ↦
        ((1 - starRingEnd ℂ (squareVertex 1 1) * φ z)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex 1 (-1)) * φ z)⁻¹).re +
        ((1 - starRingEnd ℂ (squareVertex (-1) 1) * φ z)⁻¹).re) 0 r := h12.add hm1
    rw [Real.circleAverage_fun_add h123 hmm, Real.circleAverage_fun_add h12 hm1,
      Real.circleAverage_fun_add h11 h1m,
      circleAverage_inv_one_sub_conj_vertex_re hφ (Or.inl rfl) (Or.inl rfl) hr.1 hr.2,
      circleAverage_inv_one_sub_conj_vertex_re hφ (Or.inl rfl) (Or.inr rfl) hr.1 hr.2,
      circleAverage_inv_one_sub_conj_vertex_re hφ (Or.inr rfl) (Or.inl rfl) hr.1 hr.2,
      circleAverage_inv_one_sub_conj_vertex_re hφ (Or.inr rfl) (Or.inr rfl) hr.1 hr.2]
  have hsum_int :
      CircleIntegrable (fun z : ℂ ↦ ∑ n ∈ Finset.range N, ‖φ z‖ ^ (2 * n)) 0 r := by
    convert CircleIntegrable.sum (Finset.range N) hpow_int; simp
  rw [← Real.circleAverage_fun_sum hpow_int, ← hrhs_eval]
  refine Real.circleAverage_mono hsum_int hrhs_int fun z hz ↦ ?_
  have hzball : z ∈ ball (0 : ℂ) 1 := hsphere hz
  have hgeom : ∑ n ∈ Finset.range N, ‖φ z‖ ^ (2 * n) ≤ (1 - ‖φ z‖ ^ 2)⁻¹ := by
    have h1 : ∀ n : ℕ, ‖φ z‖ ^ (2 * n) = (‖φ z‖ ^ 2) ^ n := fun n ↦ by rw [pow_mul]
    simp_rw [h1]
    have hr1 : ‖φ z‖ ^ 2 < 1 := by
      have := hφ.norm_apply_lt_one hzball
      nlinarith [norm_nonneg (φ z)]
    have hgeom_eq := geom_sum_mul (‖φ z‖ ^ 2) N
    have hdiff_pos : 0 < 1 - ‖φ z‖ ^ 2 := sub_pos.mpr hr1
    rw [← one_div, le_div_iff₀ hdiff_pos]
    have : (∑ i ∈ Finset.range N, (‖φ z‖ ^ 2) ^ i) * (1 - ‖φ z‖ ^ 2) =
        1 - (‖φ z‖ ^ 2) ^ N := by
      nlinarith [hgeom_eq]
    rw [this]
    linarith [pow_nonneg (sq_nonneg ‖φ z‖) N]
  exact hgeom.trans (inv_one_sub_norm_sq_le_sum_vertices (hφ_sq hzball))

/-! ### Part 3: Non-Compactness and Boundary Behavior of Example 5.1 and Example 5.5 -/

private lemma tendsto_inner_normalize_reproducingKernel_zero
    {z : ℕ → ball (0 : ℂ) 1} (hz : Tendsto (fun n ↦ ‖(z n : ℂ)‖) atTop (𝓝 1))
    (y : TauCeti.HardySpace) :
    Tendsto (fun n ↦ ⟪NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel (z n)), y⟫_ℂ)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let b := TauCeti.hardyBasis
  have hproj_lim : Tendsto (fun M : ℕ ↦ ‖y - b.finiteProjection M y‖) atTop (𝓝 0) := by
    have h := b.tendsto_finiteProjection y
    simpa [tendsto_iff_norm_sub_tendsto_zero, norm_sub_rev] using h
  obtain ⟨M, hM⟩ := (Metric.tendsto_nhds.mp hproj_lim (ε / 2) (half_pos hε)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hM
  let yM := b.finiteProjection M y
  have hyM_bd : ∃ C : ℝ, ∀ w ∈ ball (0 : ℂ) 1, ‖yM.diskFunction w‖ ≤ C := by
    refine ⟨∑ k ∈ Finset.range (M + 1), ‖b.repr y k‖, fun w hw ↦ ?_⟩
    have hyM_eq : yM = ∑ k ∈ Finset.range (M + 1), b.repr y k • b k := by
      dsimp [yM]; rw [b.finiteProjection_apply M y]
      exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ b.repr y k • b k) (M + 1)
    have hdisk : yM.diskFunction w = ∑ k ∈ Finset.range (M + 1), b.repr y k * w ^ k := by
      have hfun : ∀ (S : Finset ℕ) (f : ℕ → ℂ),
          (∑ k ∈ S, f k • b k).diskFunction w = ∑ k ∈ S, f k * w ^ k := by
        intro S f
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has,
            TauCeti.HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hw),
            TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis, ih]
      rw [hyM_eq]
      exact hfun _ _
    rw [hdisk]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le)
  rcases hyM_bd with ⟨C, hC⟩
  have hsqrt_lim : Tendsto (fun n ↦ √(1 - ‖(z n : ℂ)‖ ^ 2) * C) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 1 - ‖(z n : ℂ)‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hz.pow 2))
    simpa [zero_mul] using ((Real.continuous_sqrt.tendsto 0).comp h1).mul_const C
  filter_upwards [Metric.tendsto_nhds.mp hsqrt_lim (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    ((norm_nonneg _).trans (hC 0 (mem_ball_self zero_lt_one))))] at hn
  rw [dist_zero_right]
  let x := NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel (z n))
  have hx_norm : ‖x‖ = 1 := TauCeti.HardySpace.norm_normalize_reproducingKernel (z n)
  have hdecomp : ⟪x, y⟫_ℂ = ⟪x, yM⟫_ℂ + ⟪x, y - yM⟫_ℂ := by
    rw [← inner_add_right, add_sub_cancel]
  have h1 : ‖⟪x, yM⟫_ℂ‖ < ε / 2 := by
    rw [TauCeti.HardySpace.inner_normalize_reproducingKernel, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hle : √(1 - ‖(z n : ℂ)‖ ^ 2) * ‖yM.diskFunction (z n)‖ ≤
        √(1 - ‖(z n : ℂ)‖ ^ 2) * C :=
      mul_le_mul_of_nonneg_left (hC (z n).1 (z n).2) (Real.sqrt_nonneg _)
    exact hle.trans_lt hn
  have h2 : ‖⟪x, y - yM⟫_ℂ‖ < ε / 2 := by
    have hle := norm_inner_le_norm (𝕜 := ℂ) x (y - yM)
    rw [hx_norm, one_mul] at hle
    exact hle.trans_lt hM
  calc ‖⟪x, y⟫_ℂ‖ = ‖⟪x, yM⟫_ℂ + ⟪x, y - yM⟫_ℂ‖ := by rw [hdecomp]
    _ ≤ ‖⟪x, yM⟫_ℂ‖ + ‖⟪x, y - yM⟫_ℂ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma not_isCompactOperator_of_tendsto_norm_reproducingKernel_sq
    {T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace}
    {z : ℕ → ball (0 : ℂ) 1} (hz : Tendsto (fun n ↦ ‖(z n : ℂ)‖) atTop (𝓝 1))
    {c : ℝ} (hc : 0 < c)
    (hlb : ∀ n : ℕ, c ≤ ‖T.adjoint (NormedSpace.normalize
      (TauCeti.HardySpace.reproducingKernel (z n)))‖ ^ 2) :
    ¬ IsCompactOperator T := by
  intro hcomp
  let x : ℕ → TauCeti.HardySpace :=
    fun n ↦ NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel (z n))
  let δ : ℝ := √c
  have hδ : 0 < δ := Real.sqrt_pos.mpr hc
  have hδ_le : ∀ n : ℕ, δ ≤ ‖T.adjoint (x n)‖ := fun n ↦ by
    have h1 := Real.sqrt_le_sqrt (hlb n)
    rwa [Real.sqrt_sq (norm_nonneg _)] at h1
  let u : ℕ → TauCeti.HardySpace := fun n ↦ (‖T.adjoint (x n)‖⁻¹ : ℂ) • T.adjoint (x n)
  have hu_mem : ∀ n : ℕ, u n ∈ closedBall (0 : TauCeti.HardySpace) 1 := fun n ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    have hne : ‖T.adjoint (x n)‖ ≠ 0 := (hδ.trans_le (hδ_le n)).ne'
    rw [inv_mul_cancel₀ hne]
  have hcpt : IsCompact (closure ((T : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) ''
      closedBall (0 : TauCeti.HardySpace) 1)) :=
    hcomp.isCompact_closure_image_closedBall 1
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ :=
    hcpt.isSeqCompact fun n ↦ subset_closure ⟨u n, hu_mem n, rfl⟩
  have hT_lim : Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 y) := hφ_lim
  have hweak_lim : Tendsto (fun k ↦ ⟪x (φ k), y⟫_ℂ) atTop (𝓝 0) :=
    (tendsto_inner_normalize_reproducingKernel_zero hz y).comp hφ_mono.tendsto_atTop
  have hdiff_lim : Tendsto (fun k ↦ ⟪x (φ k), T (u (φ k)) - y⟫_ℂ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp
      (by simpa using hT_lim.sub (tendsto_const_nhds (x := y))))
    have hle := norm_inner_le_norm (𝕜 := ℂ) (x (φ k)) (T (u (φ k)) - y)
    rwa [TauCeti.HardySpace.norm_normalize_reproducingKernel, one_mul] at hle
  have hinner_lim : Tendsto (fun k ↦ ‖⟪x (φ k), T (u (φ k))⟫_ℂ‖) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k ↦ ⟪x (φ k), T (u (φ k)) - y⟫_ℂ + ⟪x (φ k), y⟫_ℂ) atTop (𝓝 0) := by
      simpa using hdiff_lim.add hweak_lim
    have heq : (fun k ↦ ⟪x (φ k), T (u (φ k)) - y⟫_ℂ + ⟪x (φ k), y⟫_ℂ) =
        fun k ↦ ⟪x (φ k), T (u (φ k))⟫_ℂ := by
      ext k; rw [← inner_add_right, sub_add_cancel]
    rw [heq] at hsum; simpa using hsum.norm
  have hge_δ : ∀ k : ℕ, δ ≤ ‖⟪x (φ k), T (u (φ k))⟫_ℂ‖ := fun k ↦ by
    have hadj : ⟪T (u (φ k)), x (φ k)⟫_ℂ = (‖T.adjoint (x (φ k))‖ : ℂ) := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      dsimp [u]; simp only [inner_smul_left, map_inv₀, Complex.conj_ofReal]
      have hnn : 0 < ‖T.adjoint (x (φ k))‖ := hδ.trans_le (hδ_le (φ k))
      rw [inner_self_eq_norm_sq_to_K]; simp only [Complex.coe_algebraMap]
      field_simp [hnn.ne']
    have hnorm_eq : ‖⟪x (φ k), T (u (φ k))⟫_ℂ‖ = ‖T.adjoint (x (φ k))‖ := by
      rw [← inner_conj_symm, Complex.norm_conj, hadj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
    rw [hnorm_eq]; exact hδ_le (φ k)
  exact absurd (ge_of_tendsto hinner_lim (Eventually.of_forall hge_δ)) hδ.not_ge

private lemma norm_adjoint_discCompositionOp_normalize_sq
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (w : ball (0 : ℂ) 1) :
    ‖(discCompositionOp φ hφ).adjoint
        (NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel w))‖ ^ 2 =
      (1 - ‖(w : ℂ)‖ ^ 2) / (1 - ‖φ w‖ ^ 2) := by
  rw [TauCeti.HardySpace.normalize_reproducingKernel, map_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), adjoint_discCompositionOp_reproducingKernel,
    mul_pow, Real.sq_sqrt (by nlinarith [norm_nonneg (w : ℂ), mem_ball_zero_iff.mp w.2]),
    TauCeti.HardySpace.norm_reproducingKernel_sq]
  ring

private lemma one_sub_norm_sq_div_of_ratio {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hr : c ≤ (1 - a) / (1 - b)) :
    c / 2 ≤ (1 - a ^ 2) / (1 - b ^ 2) := by
  have h1 : 1 - a ^ 2 = (1 + a) * (1 - a) := by ring
  have h2 : 1 - b ^ 2 = (1 + b) * (1 - b) := by ring
  rw [h1, h2]
  have h1a : 1 ≤ 1 + a := by linarith
  have h1b : 1 + b ≤ 2 := by linarith
  have hb_pos : 0 < 1 - b := sub_pos.mpr hb1
  have h1b_pos : 0 < 1 + b := by linarith
  calc c / 2 ≤ ((1 - a) / (1 - b)) / 2 := by linarith
    _ = (1 * (1 - a)) / (2 * (1 - b)) := by rw [div_div, mul_comm (1 - b) 2, one_mul]
    _ ≤ ((1 + a) * (1 - a)) / ((1 + b) * (1 - b)) := by
        refine div_le_div₀ (by positivity) (by nlinarith [sub_nonneg.mpr ha1.le])
          (mul_pos h1b_pos hb_pos) (by nlinarith)

/-- `deddensHalfMap` is an analytic self-map of $\mathbb{D}$ (`bddCO.tex:816`). -/
theorem isDiscSelfMap_deddensHalfMap : IsDiscSelfMap deddensHalfMap := by
  refine isDiscSelfMap_iff.mpr ⟨?_, fun z hz ↦ ?_⟩
  · have hfun : deddensHalfMap = fun z : ℂ ↦ (1 + z) / 2 := funext deddensHalfMap_apply
    rw [hfun]
    fun_prop
  · rw [mem_ball_zero_iff] at hz ⊢
    rw [deddensHalfMap_apply, norm_div, Complex.norm_ofNat]
    have hle : ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le 1 z
    rw [norm_one] at hle
    linarith

/-- **Example 5.5 Non-Compactness (`bddCO.tex:828`)**: for Deddens's boundary-touching symbol
`deddensHalfMap z = (1 + z) / 2`, the composition operator $C_\varphi$ on $H^2(\mathbb{D})$ is
not compact. -/
theorem not_isCompactOperator_discCompositionOp_deddensHalfMap :
    ¬ IsCompactOperator
      (discCompositionOp deddensHalfMap isDiscSelfMap_deddensHalfMap) := by
  let zseq : ℕ → ball (0 : ℂ) 1 := fun n ↦
    ⟨((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ), mem_ball_zero_iff.mpr (by
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])⟩
  have hz_lim : Tendsto (fun n ↦ ‖(zseq n : ℂ)‖) atTop (𝓝 1) := by
    have hnorm : (fun n ↦ ‖(zseq n : ℂ)‖) = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) := by
      ext n
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hnorm]
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  refine not_isCompactOperator_of_tendsto_norm_reproducingKernel_sq hz_lim (c := 1) one_pos
    fun n ↦ ?_
  rw [norm_adjoint_discCompositionOp_normalize_sq]
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hval : deddensHalfMap (zseq n : ℂ) = ((1 - 1 / (2 * ((n : ℝ) + 2)) : ℝ) : ℂ) := by
    simp only [zseq, deddensHalfMap_apply]
    push_cast
    field_simp [hpos.ne']
    ring
  have hz_norm : ‖(zseq n : ℂ)‖ = 1 - 1 / ((n : ℝ) + 2) := by
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hφ_norm : ‖deddensHalfMap (zseq n : ℂ)‖ = 1 - 1 / (2 * ((n : ℝ) + 2)) := by
    have hle2 : 1 / (2 * ((n : ℝ) + 2)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 : (2 : ℝ) ≤ (1 - ‖(zseq n : ℂ)‖) / (1 - ‖deddensHalfMap (zseq n : ℂ)‖) := by
    rw [hz_norm, hφ_norm]
    have heq : (1 - (1 - 1 / ((n : ℝ) + 2))) / (1 - (1 - 1 / (2 * ((n : ℝ) + 2)))) = 2 := by
      field_simp [hpos.ne']
      ring
    linarith
  have h2 := one_sub_norm_sq_div_of_ratio (norm_nonneg _) (mem_ball_zero_iff.mp (zseq n).2)
    (norm_nonneg _) (isDiscSelfMap_deddensHalfMap.norm_apply_lt_one (zseq n).2) h1
  linarith

/-- **Example 5.1 Non-Compactness (`bddCO.tex:744`)**: for any biholomorphic map
`φ : 𝔻 → lunarDomain`, the composition operator $C_\varphi$ on $H^2(\mathbb{D})$ is not
compact. -/
theorem not_isCompactOperator_discCompositionOp_of_bijOn_lunarDomain
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_bij : BijOn φ (ball (0 : ℂ) 1) lunarDomain) :
    ¬ IsCompactOperator
      (discCompositionOp φ (isDiscSelfMap_of_mapsTo_lunarDomain hφ_diff hφ_bij.mapsTo)) := by
  let hφ := isDiscSelfMap_of_mapsTo_lunarDomain hφ_diff hφ_bij.mapsTo
  let ψ : ℂ → ℂ := Function.invFunOn φ (ball (0 : ℂ) 1)
  have hψ_bij : BijOn ψ lunarDomain (ball (0 : ℂ) 1) :=
    BijOn.symm hφ_bij.invOn_invFunOn.symm hφ_bij
  have hψ_diff : DifferentiableOn ℂ ψ lunarDomain := by
    have h := DifferentiableOn.invFunOn hφ_diff isOpen_ball hφ_bij.injOn
    rwa [hφ_bij.image_eq] at h
  have hball_sub : ball (-1 / 2 : ℂ) (1 / 2) ⊆ lunarDomain := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_lunarDomain_iff, mem_ball_zero_iff]
    refine ⟨?_, ?_⟩
    · have hnorm12 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by
        rw [show (-1 / 2 : ℂ) = (-1 / 2 : ℝ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonpos (by norm_num)]
        norm_num
      have htri : ‖w‖ ≤ ‖(-1 / 2 : ℂ)‖ + ‖w - (-1 / 2 : ℂ)‖ := norm_le_insert' w (-1 / 2)
      linarith
    · have hnorm32 : ‖(-3 / 2 : ℂ)‖ = 3 / 2 := by
        rw [show (-3 / 2 : ℂ) = (-3 / 2 : ℝ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonpos (by norm_num)]
        norm_num
      have hrew : w - 1 = (-3 / 2 : ℂ) - (-(w - (-1 / 2 : ℂ))) := by ring
      rw [hrew]
      have htri := norm_sub_norm_le (-3 / 2 : ℂ) (-(w - (-1 / 2 : ℂ)))
      rw [norm_neg, hnorm32] at htri
      linarith
  let wseq : ℕ → ℂ := fun n ↦ -((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hw_ball : ∀ n : ℕ, wseq n ∈ ball (-1 / 2 : ℂ) (1 / 2) := fun n ↦ by
    rw [mem_ball, dist_eq_norm]
    have hrew : wseq n - (-1 / 2 : ℂ) = ((-(1 / 2 - 1 / ((n : ℝ) + 2)) : ℝ) : ℂ) := by
      dsimp [wseq]; push_cast; ring
    rw [hrew, Complex.norm_real, Real.norm_of_nonpos (by
      have : (n : ℝ) + 2 ≥ 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith)]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hw_lunar : ∀ n : ℕ, wseq n ∈ lunarDomain := fun n ↦ hball_sub (hw_ball n)
  let zseq : ℕ → ball (0 : ℂ) 1 := fun n ↦ ⟨ψ (wseq n), hψ_bij.mapsTo (hw_lunar n)⟩
  have hφz : ∀ n : ℕ, φ (zseq n : ℂ) = wseq n := fun n ↦
    hφ_bij.surjOn.rightInvOn_invFunOn (hw_lunar n)
  have hz_lim : Tendsto (fun n ↦ ‖(zseq n : ℂ)‖) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hw_lim : Tendsto wseq atTop (𝓝 (-1 : ℂ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      simpa only [wseq, Function.comp_def, Complex.ofReal_one] using
        ((Complex.continuous_ofReal.tendsto 1).comp hsub).neg
    have hneg1_not : (-1 : ℂ) ∉ lunarDomain := by
      rw [mem_lunarDomain_iff, mem_ball_zero_iff]; norm_num
    let r : ℝ := max 0 (1 - ε / 2)
    have hr_lt : r < 1 := by rw [max_lt_iff]; exact ⟨zero_lt_one, by linarith⟩
    have hK_cpt : IsCompact (closedBall (0 : ℂ) r) := isCompact_closedBall 0 r
    have hK_sub : closedBall (0 : ℂ) r ⊆ ψ '' lunarDomain := by
      rw [hψ_bij.image_eq]; exact closedBall_subset_ball hr_lt
    have hev := TauCeti.eventually_notMem_of_tendsto_of_notMem isOpen_lunarDomain hψ_diff
      hψ_bij.injOn (Eventually.of_forall hw_lunar) hw_lim hneg1_not hK_cpt hK_sub
    filter_upwards [hev] with n hn
    rw [mem_closedBall_zero_iff, not_le] at hn
    have hlt1 : ‖(zseq n : ℂ)‖ < 1 := mem_ball_zero_iff.mp (zseq n).2
    have hgt : 1 - ε < ‖(zseq n : ℂ)‖ :=
      lt_of_le_of_lt (by linarith [le_max_right (0 : ℝ) (1 - ε / 2)]) hn
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt1)]
    linarith
  let g : ℂ → ℂ := fun u ↦ ψ ((-1 / 2 : ℂ) + (1 / 2 : ℂ) * u)
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun u hu ↦
    hψ_bij.mapsTo (hball_sub (by
      rw [mem_ball, dist_eq_norm]
      have hrew : (-1 / 2 : ℂ) + (1 / 2 : ℂ) * u - (-1 / 2 : ℂ) = (1 / 2 : ℂ) * u := by ring
      rw [hrew, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      linarith [mem_ball_zero_iff.mp hu]))
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
    refine hψ_diff.comp (by fun_prop) fun u hu ↦ hball_sub (by
      rw [mem_ball, dist_eq_norm]
      have hrew : (-1 / 2 : ℂ) + (1 / 2 : ℂ) * u - (-1 / 2 : ℂ) = (1 / 2 : ℂ) * u := by ring
      rw [hrew, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      linarith [mem_ball_zero_iff.mp hu])
  let a : ℝ := ‖ψ (-1 / 2 : ℂ)‖
  have ha1 : a < 1 := mem_ball_zero_iff.mp (hψ_bij.mapsTo neg_half_mem_lunarDomain)
  have hc_pos : 0 < (1 - a) / 2 := by linarith
  refine not_isCompactOperator_of_tendsto_norm_reproducingKernel_sq hz_lim hc_pos fun n ↦ ?_
  rw [norm_adjoint_discCompositionOp_normalize_sq, hφz n]
  let u : ℂ := -((1 - 2 / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hu_ball : u ∈ ball (0 : ℂ) 1 := by
    dsimp [u]; rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : (0 : ℝ) < 2 / ((n : ℝ) + 2) := by positivity
    have hle1 : 2 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hn_ge (by positivity)
    constructor <;> linarith
  have hgu : g u = (zseq n : ℂ) := by
    dsimp [g, zseq, u, wseq]; congr 1; push_cast; ring
  have hschwarz := Complex.norm_le_div_of_mapsTo_ball hg_diff hg_maps hu_ball
  have hg0 : g 0 = ψ (-1 / 2 : ℂ) := by simp [g]
  rw [hgu, hg0] at hschwarz
  have hu_norm : ‖u‖ = |1 - 2 / ((n : ℝ) + 2)| := by
    dsimp [u]; rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have h1u : 1 - ‖u‖ ≤ 2 / ((n : ℝ) + 2) := by
    rw [hu_norm]; have : 1 - 2 / ((n : ℝ) + 2) ≤ |1 - 2 / ((n : ℝ) + 2)| := le_abs_self _; linarith
  have h1w : 1 - ‖wseq n‖ = 1 / ((n : ℝ) + 2) := by
    have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    dsimp [wseq]; rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; ring
  have h1z : (1 - a) * (1 - ‖u‖) / 2 ≤ 1 - ‖(zseq n : ℂ)‖ := by
    have hden_le : 1 + ‖u‖ * a ≤ 2 := by
      have : ‖u‖ < 1 := mem_ball_zero_iff.mp hu_ball
      nlinarith [norm_nonneg u, norm_nonneg (ψ (-1 / 2 : ℂ))]
    have hden_pos : 0 < 1 + ‖u‖ * a := by positivity
    change ‖(zseq n : ℂ)‖ ≤ (‖u‖ + a) / (1 + ‖u‖ * a) at hschwarz
    have hsub : 1 - (‖u‖ + a) / (1 + ‖u‖ * a) ≤ 1 - ‖(zseq n : ℂ)‖ := by linarith
    have hid : 1 - (‖u‖ + a) / (1 + ‖u‖ * a) = (1 - a) * (1 - ‖u‖) / (1 + ‖u‖ * a) := by
      field_simp [hden_pos.ne']; ring
    rw [hid] at hsub
    have hdiv : (1 - a) * (1 - ‖u‖) / 2 ≤ (1 - a) * (1 - ‖u‖) / (1 + ‖u‖ * a) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (by linarith) (by linarith [mem_ball_zero_iff.mp hu_ball]))
        hden_pos hden_le
    linarith
  have hu_norm_eq : ‖u‖ = 1 - 2 / ((n : ℝ) + 2) := by
    rw [hu_norm, abs_of_nonneg]
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle1 : 2 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hn_ge (by positivity)
    linarith
  have hratio : 1 - a ≤ (1 - ‖(zseq n : ℂ)‖) / (1 - ‖wseq n‖) := by
    have h2eq : (1 - ‖u‖) / 2 = 1 / ((n : ℝ) + 2) := by rw [hu_norm_eq]; ring
    rw [show (1 - a) * (1 - ‖u‖) / 2 = (1 - a) * ((1 - ‖u‖) / 2) by ring, h2eq] at h1z
    rw [h1w, le_div_iff₀ (by positivity)]
    exact h1z
  exact one_sub_norm_sq_div_of_ratio (norm_nonneg _) (mem_ball_zero_iff.mp (zseq n).2)
    (norm_nonneg _) (mem_ball_zero_iff.mp (lunarDomain_subset_ball (hw_lunar n))) hratio

private lemma unitCircleMeasure_Ioo_image_pos {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hb2 : b ≤ 2 * π) {S : Set ℂ} (hS : MeasurableSet S)
    (hinc : ∀ θ ∈ Ioo a b, Complex.unitCircleParam θ ∈ S) :
    0 < Complex.unitCircleMeasure S := by
  have hsub : Ioo a b ⊆ Ioc 0 (2 * π) ∩ Complex.unitCircleParam ⁻¹' S := fun θ hθ ↦
    ⟨⟨lt_of_le_of_lt ha0 hθ.1, hθ.2.le.trans hb2⟩, hinc θ hθ⟩
  have hvol_pos : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hmap_pos : 0 < Measure.map Complex.unitCircleParam (volume.restrict (Ioc 0 (2 * π))) S := by
    rw [Measure.map_apply Complex.measurable_unitCircleParam hS,
      Measure.restrict_apply (Complex.measurable_unitCircleParam hS), Set.inter_comm]
    exact lt_of_lt_of_le hvol_pos (measure_mono hsub)
  rw [Complex.unitCircleMeasure_def, smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne' hmap_pos.ne'

/-- **Example 5.1 Non-Innerness (`bddCO.tex:740`)**: no biholomorphic map `φ : 𝔻 → lunarDomain`
is an inner function. -/
theorem not_isInnerFunction_of_bijOn_lunarDomain
    {φ : ℂ → ℂ} (hφ_bij : BijOn φ (ball (0 : ℂ) 1) lunarDomain) :
    ¬ Complex.IsInnerFunction φ := by
  intro hinn
  let S : Set ℂ := sphere (0 : ℂ) 1 ∩ ball (1 : ℂ) (1 / 2)
  have hS_meas : MeasurableSet S := isClosed_sphere.measurableSet.inter isOpen_ball.measurableSet
  have hS_pos : 0 < Complex.unitCircleMeasure S := by
    refine unitCircleMeasure_Ioo_image_pos (le_refl 0) (by norm_num : (0 : ℝ) < 1 / 4)
      (by linarith [Real.two_le_pi]) hS_meas fun θ hθ ↦ ?_
    refine ⟨Complex.unitCircleParam_mem_unitCircleSet θ, ?_⟩
    rw [mem_ball, dist_eq_norm]
    have hnorm_le : ‖Complex.unitCircleParam θ - 1‖ ≤ θ := by
      have hsq : ‖Complex.unitCircleParam θ - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
        rw [Complex.unitCircleParam_def, ← one_mul (Complex.exp _)]
        nth_rw 1 [← Complex.ofReal_one]
        rw [norm_sub_one_sq_of_polar]; ring
      have hcos_lb : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
      have hsq_le : ‖Complex.unitCircleParam θ - 1‖ ^ 2 ≤ θ ^ 2 := by linarith
      nlinarith [norm_nonneg (Complex.unitCircleParam θ - 1), hθ.1]
    linarith [hθ.2]
  have hharm_pos : 0 < Complex.diskHarmonicMeasure (φ 0) S := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero,
      Complex.diskHarmonicMeasure_eq_zero_iff (hinn.mapsTo (mem_ball_self zero_lt_one)) hS_meas]
      at h0
    exact hS_pos.ne' h0
  have hpre_pos : 0 < Complex.unitCircleMeasure (Complex.innerRadialMap φ ⁻¹' S) := by
    rw [← Measure.map_apply hinn.measurable_innerRadialMap hS_meas,
      hinn.map_innerRadialMap_unitCircleMeasure]; exact hharm_pos
  let A : Set ℂ := {ξ : ℂ | Tendsto (fun r : ℝ ↦ φ ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ))
    (𝓝 (Complex.innerRadialMap φ ξ))} ∩ Complex.unitCircleSet
  have hA_ae : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ξ ∈ A :=
    hinn.ae_tendsto_innerRadialMap.and Complex.ae_mem_unitCircleSet
  have hinter_ne : (A ∩ (Complex.innerRadialMap φ ⁻¹' S)).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Complex.innerRadialMap φ ⁻¹' S ⊆ Aᶜ := fun ξ hξ hA ↦ by
      have hmem : ξ ∈ A ∩ (Complex.innerRadialMap φ ⁻¹' S) := ⟨hA, hξ⟩
      rw [hemp] at hmem; exact hmem
    exact hpre_pos.ne' (measure_mono_null hsub (ae_iff.mp hA_ae))
  rcases hinter_ne with ⟨ξ, ⟨hlim, hξ⟩, hSξ⟩
  have hmem_clos : Complex.innerRadialMap φ ξ ∈ closure (φ '' ball (0 : ℂ) 1) := by
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    refine ⟨(r : ℂ) * ξ, mem_ball_zero_iff.mpr ?_, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      Complex.mem_unitCircleSet_iff.mp hξ, mul_one]; exact hr.2
  rw [hφ_bij.image_eq] at hmem_clos
  have hge := half_le_norm_sub_one_of_mem_closure_lunarDomain hmem_clos
  have hlt := mem_ball.mp hSξ.2; rw [dist_eq_norm] at hlt; linarith

/-- **Example 5.1 Unimodular Boundary Values (`bddCO.tex:740-744`)**: for any biholomorphic map
`φ : 𝔻 → lunarDomain`, its radial boundary map satisfies `|φ(e^{it})| = 1` on a subset of the
unit circle of strictly positive Lebesgue measure. -/
theorem unitCircleMeasure_norm_innerRadialMap_eq_one_pos_of_bijOn_lunarDomain
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_bij : BijOn φ (ball (0 : ℂ) 1) lunarDomain) :
    0 < Complex.unitCircleMeasure {ξ : ℂ | ‖Complex.innerRadialMap φ ξ‖ = 1} := by
  let hφ := isDiscSelfMap_of_mapsTo_lunarDomain hφ_diff hφ_bij.mapsTo
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have hae_lim := Complex.ae_exists_radial_limit_of_isBoundedHolomorphicOn hφ.isBoundedHolomorphicOn
  have hae_not_one : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ‖Complex.innerRadialMap φ ξ‖ ≠ 1 := by
    rw [ae_iff]
    simpa using h0
  let g : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) / (φ z - 1)
  have hφ_sub1_ne : ∀ z ∈ ball (0 : ℂ) 1, φ z - 1 ≠ 0 := fun z hz hzero ↦ by
    have hmem := (mem_lunarDomain_iff.mp (hφ_bij.mapsTo hz)).2
    rw [hzero, norm_zero] at hmem
    linarith
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := fun z hz ↦
    ((differentiableAt_const _).div
      ((hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).sub (differentiableAt_const _))
      (hφ_sub1_ne z hz)).differentiableWithinAt
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    dsimp [g]
    rw [norm_div, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, div_lt_one]
    · exact (mem_lunarDomain_iff.mp (hφ_bij.mapsTo hz)).2
    · exact lt_trans (by norm_num) (mem_lunarDomain_iff.mp (hφ_bij.mapsTo hz)).2
  have hg_ae_lim : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ∃ w ∈ Complex.unitCircleSet,
      Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w) := by
    filter_upwards [hae_lim, Complex.ae_mem_unitCircleSet, hae_not_one] with ξ hlim hξ hne1
    let w := Complex.innerRadialMap φ ξ
    have hw_clos : w ∈ closure lunarDomain := by
      rw [← hφ_bij.image_eq]
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      refine ⟨(r : ℂ) * ξ, mem_ball_zero_iff.mpr ?_, rfl⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Complex.mem_unitCircleSet_iff.mp hξ, mul_one]
      exact hr.2
    have hw_not_mem : w ∉ lunarDomain := by
      intro hw_in
      obtain ⟨δ, hδ, hball⟩ := isOpen_lunarDomain.mem_nhds hw_in |> Metric.mem_nhds_iff.mp
      have hK_cpt : IsCompact (closedBall w (δ / 2)) := isCompact_closedBall w (δ / 2)
      have hK_sub : closedBall w (δ / 2) ⊆ φ '' ball (0 : ℂ) 1 := by
        rw [hφ_bij.image_eq]
        exact (closedBall_subset_ball (by linarith)).trans hball
      have hpath_in : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          Complex.mem_unitCircleSet_iff.mp hξ, mul_one]
        exact hr.2
      have hpath_lim : Tendsto (fun r : ℝ ↦ (r : ℂ) * ξ) (𝓝[<] (1 : ℝ)) (𝓝 ξ) := by
        have hc : Continuous fun r : ℝ ↦ (r : ℂ) * ξ := by fun_prop
        simpa using (hc.tendsto' 1 ξ (by simp)).mono_left nhdsWithin_le_nhds
      have hξ_not : ξ ∉ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.mem_unitCircleSet_iff.mp hξ]
        exact lt_irrefl 1
      have hev_out := TauCeti.eventually_notMem_of_tendsto_of_notMem isOpen_ball hφ_diff
        hφ_bij.injOn hpath_in hpath_lim hξ_not hK_cpt hK_sub
      have hev_in : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), φ ((r : ℂ) * ξ) ∈ closedBall w (δ / 2) :=
        hlim.eventually (closedBall_mem_nhds w (half_pos hδ))
      exact ((hev_in.and hev_out).exists).elim fun _ ⟨h1, h2⟩ ↦ h2 h1
    have hw_norm_le : ‖w‖ ≤ 1 := by
      have hsub : closure lunarDomain ⊆ closedBall (0 : ℂ) 1 :=
        closure_minimal (fun u hu ↦ ball_subset_closedBall (lunarDomain_subset_ball hu))
          isClosed_closedBall
      exact mem_closedBall_zero_iff.mp (hsub hw_clos)
    have hw_norm_lt : ‖w‖ < 1 := lt_of_le_of_ne hw_norm_le hne1
    have hw_sub1_le : ‖w - 1‖ ≤ 1 / 2 := by
      by_contra hgt
      push Not at hgt
      exact hw_not_mem (mem_lunarDomain_iff.mpr ⟨mem_ball_zero_iff.mpr hw_norm_lt, hgt⟩)
    have hw_sub1_eq : ‖w - 1‖ = 1 / 2 :=
      le_antisymm hw_sub1_le (half_le_norm_sub_one_of_mem_closure_lunarDomain hw_clos)
    have hw_sub1_ne : w - 1 ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hw_sub1_eq
      norm_num at hw_sub1_eq
    refine ⟨(1 / 2 : ℂ) / (w - 1), ?_, ?_⟩
    · rw [Complex.mem_unitCircleSet_iff, norm_div, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
        hw_sub1_eq, div_self (by norm_num)]
    · exact tendsto_const_nhds.div (hlim.sub tendsto_const_nhds) hw_sub1_ne
  have hg_inner : Complex.IsInnerFunction g := ⟨hg_diff, hg_maps, hg_ae_lim⟩
  have hg_re_neg : ∀ z ∈ ball (0 : ℂ) 1, (g z).re < 0 := fun z hz ↦ by
    have hz1 : ‖φ z‖ < 1 := hφ.norm_apply_lt_one hz
    have hre1 : (φ z - 1).re < 0 := by
      have := (Complex.re_le_norm (φ z)).trans_lt hz1
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hdiv : g z = (1 / 2 : ℝ) • (φ z - 1)⁻¹ := by
      simp only [g, Complex.real_smul, div_eq_mul_inv]; push_cast; rfl
    rw [hdiv, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.inv_re]
    exact mul_neg_of_pos_of_neg (by norm_num)
      (div_neg_of_neg_of_pos hre1 (Complex.normSq_pos.mpr (hφ_sub1_ne z hz)))
  have hg_ae_nonpos : ∀ᵐ ξ ∂Complex.unitCircleMeasure, (Complex.innerRadialMap g ξ).re ≤ 0 := by
    filter_upwards [hg_inner.ae_tendsto_innerRadialMap, Complex.ae_mem_unitCircleSet] with ξ hlim hξ
    have hre_lim : Tendsto (fun r : ℝ ↦ (g ((r : ℂ) * ξ)).re) (𝓝[<] (1 : ℝ))
        (𝓝 (Complex.innerRadialMap g ξ).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hlim
    refine le_of_tendsto hre_lim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hball : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Complex.mem_unitCircleSet_iff.mp hξ, mul_one]
      exact hr.2
    exact (hg_re_neg _ hball).le
  let S : Set ℂ := {ζ : ℂ | ‖ζ‖ = 1 ∧ 0 < ζ.re}
  have hS_meas : MeasurableSet S :=
    (isClosed_eq continuous_norm continuous_const).measurableSet.inter
      (isOpen_lt continuous_const Complex.continuous_re).measurableSet
  have hS_pos : 0 < Complex.unitCircleMeasure S := by
    refine unitCircleMeasure_Ioo_image_pos (le_refl 0) (by positivity : (0 : ℝ) < π / 4)
      (by linarith [Real.pi_pos]) hS_meas fun θ hθ ↦ ?_
    refine ⟨Complex.norm_unitCircleParam θ, ?_⟩
    rw [Complex.unitCircleParam_def, mul_comm, Complex.exp_mul_I, Complex.add_re,
      Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im]
    simp only [mul_zero, zero_mul, sub_zero, add_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hharm_pos : 0 < Complex.diskHarmonicMeasure (g 0) S := by
    by_contra hzero
    rw [not_lt, nonpos_iff_eq_zero,
      Complex.diskHarmonicMeasure_eq_zero_iff (hg_maps (mem_ball_self zero_lt_one)) hS_meas]
      at hzero
    exact hS_pos.ne' hzero
  have hpre_pos : 0 < Complex.unitCircleMeasure (Complex.innerRadialMap g ⁻¹' S) := by
    rw [← Measure.map_apply hg_inner.measurable_innerRadialMap hS_meas,
      hg_inner.map_innerRadialMap_unitCircleMeasure]; exact hharm_pos
  exact hpre_pos.ne' (measure_mono_null (fun ξ hξ ↦ hξ.2.not_ge) (ae_iff.mp hg_ae_nonpos))

end Papers.arxiv_2509_14655
