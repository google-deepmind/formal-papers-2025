module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas A. Buchheit, Jonathan K. Busse,
   Torsten Keßler, Filipp N. Rybakov, "Zeta expansion for long-range interactions under
   periodic boundary conditions with applications to micromagnetics", arXiv:2509.26274,
   https://arxiv.org/abs/2509.26274, DOI: https://doi.org/10.1016/j.jcp.2026.114885. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26274.MomentsAndIntegralRep
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Mellin-Gaussian Integral Representation for Cuboid Interaction Summands

Formalization under standard Lean axioms of Appendix B (`app:cuboids_integral`) from
Andreas A. Buchheit, Jonathan K. Busse, Torsten Keßler, and Filipp N. Rybakov,
*Zeta expansion for long-range interactions under periodic boundary conditions with applications to
micromagnetics* (`arXiv:2509.26274v3`).

## Main declarations

- `Papers.«arxiv-2509.26274».cuboidErfKernel`,
  `Papers.«arxiv-2509.26274».hasDerivAt_cuboidErfKernel`,
  `Papers.«arxiv-2509.26274».deriv_cuboidErfKernel`,
  `Papers.«arxiv-2509.26274».deriv_deriv_cuboidErfKernel`,
  `Papers.«arxiv-2509.26274».contDiff_cuboidErfKernel`: Gaussian-error-function kernel
  $f(r) = \frac{e^{-\pi r^2}}{2\pi} + \frac{r\,\mathrm{erf}(\sqrt{\pi} r)}{2}$, its first two
  derivatives, and $C^\infty$ regularity.
- `Papers.«arxiv-2509.26274».cuboidPsi`,
  `Papers.«arxiv-2509.26274».cuboidPsi_eq_cuboidErfKernel`: one-dimensional cuboid Mellin-Gaussian
  factor $\psi_m(r, t, c)$ and its closed-form evaluation via finite differences of
  `deriv^[m] cuboidErfKernel` for all $m \in \mathbb{N}$ and $t, c > 0$.
- `Papers.«arxiv-2509.26274».coordDeriv`, `Papers.«arxiv-2509.26274».multiCoordDeriv`,
  `Papers.«arxiv-2509.26274».interactionSummand`,
  `Papers.«arxiv-2509.26274».interactionSummand_eq_translated`: coordinatewise partial derivative
  operator $\nabla^{\bm m}$ and interaction summand $S^{(\bm m)}(\bm r)$.
- `Papers.«arxiv-2509.26274».interactionSummand_closedCuboid_eq_mellin`,
  `Papers.«arxiv-2509.26274».interactionSummand_one_closedCuboid_eq_mellin`: exact Mellin-Gaussian
  integral representation of $S^{(\bm m)}(\bm r)$ with prefactor $\pi^{\nu/2} / \Gamma(\nu/2)$
  for all $\nu > 0$ and its specialization to the micromagnetic Coulomb exponent $\nu = 1$.
- `Papers.«arxiv-2509.26274».cuboidShiftTwo_add_sub_ne_zero`,
  `Papers.«arxiv-2509.26274».cuboidShiftTwo_notMem_sub`,
  `Papers.«arxiv-2509.26274».interactionSummand_two_eq_pi_mul_unprefactored`,
  `Papers.«arxiv-2509.26274».interactionSummand_two_ne_unprefactored`: witness at $d = 1, c = (1),
  r = (2), m = (0), \nu = 2$ showing that omitting the factor $\pi^{\nu/2} / \Gamma(\nu/2) = \pi$
  breaks the identity for $\nu \ne 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26274v3`),
Appendix B (`app:cuboids_integral`, lines 1423–1451).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Pointwise

namespace Papers.arxiv_2509_26274

/-- The Gaussian-error-function kernel
$f(r) = \frac{e^{-\pi r^2}}{2\pi} + \frac{r\,\mathrm{erf}(\sqrt{\pi} r)}{2}$ governing the
one-dimensional cuboid factors $\psi_m(r, t, c)$. -/
def cuboidErfKernel (r : ℝ) : ℝ :=
  Real.exp (-Real.pi * r ^ 2) / (2 * Real.pi) +
    r * TauCeti.Real.erf (Real.sqrt Real.pi * r) / 2

/-- Defining formula for `Papers.«arxiv-2509.26274».cuboidErfKernel`. -/
theorem cuboidErfKernel_def (r : ℝ) :
    cuboidErfKernel r =
      Real.exp (-Real.pi * r ^ 2) / (2 * Real.pi) +
        r * TauCeti.Real.erf (Real.sqrt Real.pi * r) / 2 := (rfl)

private lemma hasDerivAt_erf_sqrt_pi_mul (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ TauCeti.Real.erf (Real.sqrt Real.pi * s))
      (2 * Real.exp (-Real.pi * r ^ 2)) r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hc := (TauCeti.Real.hasDerivAt_erf (Real.sqrt Real.pi * r)).comp r
    ((hasDerivAt_id r).const_mul (Real.sqrt Real.pi))
  change HasDerivAt (fun s : ℝ ↦ TauCeti.Real.erf (Real.sqrt Real.pi * s)) _ r at hc
  convert hc using 1
  rw [show -(Real.sqrt Real.pi * r) ^ 2 = -Real.pi * r ^ 2 by
    rw [mul_pow, Real.sq_sqrt hpi.le]; ring]
  field_simp

/-- `Papers.«arxiv-2509.26274».cuboidErfKernel` has first derivative
$\mathrm{erf}(\sqrt{\pi} r) / 2$. -/
theorem hasDerivAt_cuboidErfKernel (r : ℝ) :
    HasDerivAt cuboidErfKernel (TauCeti.Real.erf (Real.sqrt Real.pi * r) / 2) r := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-Real.pi * s ^ 2) / (2 * Real.pi))
      (-r * Real.exp (-Real.pi * r ^ 2)) r := by
    have hexp := ((Real.hasDerivAt_exp (-Real.pi * r ^ 2)).comp r
      ((hasDerivAt_pow 2 r).const_mul (-Real.pi))).div_const (2 * Real.pi)
    change HasDerivAt (fun s ↦ Real.exp (-Real.pi * s ^ 2) / (2 * Real.pi)) _ r at hexp
    convert hexp using 1; field_simp; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ s * TauCeti.Real.erf (Real.sqrt Real.pi * s) / 2)
      (TauCeti.Real.erf (Real.sqrt Real.pi * r) / 2 + r * Real.exp (-Real.pi * r ^ 2)) r := by
    have hmul := ((hasDerivAt_id r).mul (hasDerivAt_erf_sqrt_pi_mul r)).div_const 2
    change HasDerivAt (fun s ↦ s * TauCeti.Real.erf (Real.sqrt Real.pi * s) / 2) _ r at hmul
    convert hmul using 1; simp only [id_eq]; ring
  rw [funext cuboidErfKernel_def]
  convert h1.add h2 using 1; ring

@[simp, grind =]
theorem deriv_cuboidErfKernel (r : ℝ) :
    deriv cuboidErfKernel r = TauCeti.Real.erf (Real.sqrt Real.pi * r) / 2 :=
  (hasDerivAt_cuboidErfKernel r).deriv

private lemma hasDerivAt_deriv_cuboidErfKernel (r : ℝ) :
    HasDerivAt (deriv cuboidErfKernel) (Real.exp (-Real.pi * r ^ 2)) r := by
  rw [show deriv cuboidErfKernel = fun s ↦ TauCeti.Real.erf (Real.sqrt Real.pi * s) / 2 from
    funext deriv_cuboidErfKernel]
  convert (hasDerivAt_erf_sqrt_pi_mul r).div_const 2 using 1; ring

@[simp, grind =]
theorem deriv_deriv_cuboidErfKernel (r : ℝ) :
    deriv (deriv cuboidErfKernel) r = Real.exp (-Real.pi * r ^ 2) :=
  (hasDerivAt_deriv_cuboidErfKernel r).deriv

/-- `Papers.«arxiv-2509.26274».cuboidErfKernel` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_cuboidErfKernel : ContDiff ℝ ∞ cuboidErfKernel := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_cuboidErfKernel r).differentiableAt, ?_⟩
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_deriv_cuboidErfKernel r).differentiableAt, ?_⟩
  rw [show deriv (deriv cuboidErfKernel) = fun r ↦ Real.exp (-Real.pi * r ^ 2) from
    funext deriv_deriv_cuboidErfKernel]
  fun_prop

private lemma iterated_deriv_comp_add_div {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) {t : ℝ} (ht : t ≠ 0) (m : ℕ) :
    deriv^[m] (fun s ↦ f ((s + a) / t)) =
      fun s ↦ t ^ (-(m : ℤ)) * (deriv^[m] f) ((s + a) / t) := by
  induction m with
  | zero => ext s; simp
  | succ m ih =>
    ext s; rw [Function.iterate_succ_apply', ih]
    have hd_at : HasDerivAt (deriv^[m] f) (deriv (deriv^[m] f) ((s + a) / t)) ((s + a) / t) :=
      ((contDiff_infty_iff_deriv.mp (hf.iterate_deriv m)).1 ((s + a) / t)).hasDerivAt
    have hinner : HasDerivAt (fun u : ℝ ↦ (u + a) / t) t⁻¹ s := by
      have h := ((hasDerivAt_id s).add_const a).div_const t
      change HasDerivAt (fun u : ℝ ↦ (u + a) / t) _ s at h
      convert h using 1; ring
    have hcomp := (hd_at.comp s hinner).const_mul (t ^ (-(m : ℤ)))
    have heq : deriv (fun y ↦ t ^ (-(m : ℤ)) * deriv^[m] f ((y + a) / t)) s =
        t ^ (-(m : ℤ)) * (deriv (deriv^[m] f) ((s + a) / t) * t⁻¹) := hcomp.deriv
    rw [heq, Function.iterate_succ_apply',
      show t ^ (-((m + 1 : ℕ) : ℤ)) = t ^ (-(m : ℤ)) * t⁻¹ by
        rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ ht, zpow_neg_one]]
    ring

private lemma iterated_deriv_const_mul_sub {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (a : ℝ) (m : ℕ) :
    deriv^[m] (fun s ↦ a * (f s - g s)) =
      fun s ↦ a * ((deriv^[m] f) s - (deriv^[m] g) s) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext s; rw [Function.iterate_succ_apply', ih]
    have hdf := ((contDiff_infty_iff_deriv.mp (hf.iterate_deriv m)).1 s).hasDerivAt
    have hdg := ((contDiff_infty_iff_deriv.mp (hg.iterate_deriv m)).1 s).hasDerivAt
    have hcomb := (hdf.sub hdg).const_mul a
    change HasDerivAt (fun s ↦ a * ((deriv^[m] f) s - (deriv^[m] g) s)) _ s at hcomb
    rw [hcomb.deriv, Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- The one-dimensional cuboid Mellin-Gaussian factor
$\psi_m(r, t, c) = \frac{1}{c^2} \int_{-c/2}^{c/2} \big(\partial_s^m \int_{-c/2}^{c/2}
e^{-\pi (s - r'')^2 / t^2}\,\mathrm{d}r''\big)(r + r')\,\mathrm{d}r'$. -/
def cuboidPsi (m : ℕ) (r t c : ℝ) : ℝ :=
  (1 / c ^ 2) * ∫ r' in (-c / 2)..(c / 2),
    (deriv^[m] (fun s ↦ ∫ r'' in (-c / 2)..(c / 2),
      Real.exp (-Real.pi * (s - r'') ^ 2 / t ^ 2))) (r + r')

/-- Defining formula for `Papers.«arxiv-2509.26274».cuboidPsi`. -/
theorem cuboidPsi_def (m : ℕ) (r t c : ℝ) :
    cuboidPsi m r t c =
      (1 / c ^ 2) * ∫ r' in (-c / 2)..(c / 2),
        (deriv^[m] (fun s ↦ ∫ r'' in (-c / 2)..(c / 2),
          Real.exp (-Real.pi * (s - r'') ^ 2 / t ^ 2))) (r + r') := (rfl)

private def cuboidInnerGauss (t c s : ℝ) : ℝ :=
  ∫ r'' in (-c / 2)..(c / 2), Real.exp (-Real.pi * (s - r'') ^ 2 / t ^ 2)

private lemma cuboidInnerGauss_eq_deriv_cuboidErfKernel {t : ℝ} (ht : 0 < t) (c s : ℝ) :
    cuboidInnerGauss t c s =
      t * (deriv cuboidErfKernel ((s + c / 2) / t) -
        deriv cuboidErfKernel ((s - c / 2) / t)) := by
  have ht0 : t ≠ 0 := ht.ne'
  rw [cuboidInnerGauss,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r'' ↦ -t * deriv cuboidErfKernel ((s - r'') / t))
      (fun r'' _ ↦ by
        have hinner : HasDerivAt (fun u : ℝ ↦ (s - u) / t) (-t⁻¹) r'' := by
          have h := ((hasDerivAt_id r'').const_sub s).div_const t
          change HasDerivAt (fun u : ℝ ↦ (s - u) / t) _ r'' at h
          convert h using 1; ring
        have hcomp := ((hasDerivAt_deriv_cuboidErfKernel ((s - r'') / t)).comp r''
          hinner).const_mul (-t)
        change HasDerivAt (fun y ↦ -t * deriv cuboidErfKernel ((s - y) / t)) _ r'' at hcomp
        convert hcomp using 1
        have hsq : -Real.pi * (s - r'') ^ 2 / t ^ 2 = -Real.pi * ((s - r'') / t) ^ 2 := by
          field_simp
        rw [hsq]; field_simp)
      ((by fun_prop : Continuous fun r'' ↦
        Real.exp (-Real.pi * (s - r'') ^ 2 / t ^ 2)).intervalIntegrable _ _)]
  rw [show s - -c / 2 = s + c / 2 by ring]; ring

private lemma iterated_deriv_cuboidInnerGauss (m : ℕ) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    deriv^[m] (cuboidInnerGauss t c) =
      fun s ↦ t * t ^ (-(m : ℤ)) *
        ((deriv^[m + 1] cuboidErfKernel) ((s + c / 2) / t) -
          (deriv^[m + 1] cuboidErfKernel) ((s - c / 2) / t)) := by
  have hfun : cuboidInnerGauss t c = fun s ↦
      t * (deriv cuboidErfKernel ((s + c / 2) / t) -
        deriv cuboidErfKernel ((s - c / 2) / t)) :=
    funext (cuboidInnerGauss_eq_deriv_cuboidErfKernel ht c)
  have hdf : ContDiff ℝ ∞ (deriv cuboidErfKernel) :=
    (contDiff_infty_iff_deriv.mp contDiff_cuboidErfKernel).2
  have hc1 : ContDiff ℝ ∞ (fun s ↦ deriv cuboidErfKernel ((s + c / 2) / t)) :=
    hdf.comp (by fun_prop)
  have hc2 : ContDiff ℝ ∞ (fun s ↦ deriv cuboidErfKernel ((s - c / 2) / t)) :=
    hdf.comp (by fun_prop)
  rw [hfun, iterated_deriv_const_mul_sub hc1 hc2 t m]
  have h1 := iterated_deriv_comp_add_div hdf (c / 2) ht.ne' m
  have h2 := iterated_deriv_comp_add_div hdf (-c / 2) ht.ne' m
  rw [show (fun s ↦ deriv cuboidErfKernel ((s - c / 2) / t)) =
      fun s ↦ deriv cuboidErfKernel ((s + (-c / 2)) / t) by ext s; ring_nf, h1, h2]
  ext s
  have hid1 : deriv^[m] (deriv cuboidErfKernel) ((s + c / 2) / t) =
      (deriv^[m + 1] cuboidErfKernel) ((s + c / 2) / t) := by
    rw [Function.iterate_succ_apply]
  have hid2 : deriv^[m] (deriv cuboidErfKernel) ((s + (-c / 2)) / t) =
      (deriv^[m + 1] cuboidErfKernel) ((s - c / 2) / t) := by
    rw [Function.iterate_succ_apply, show (s + (-c / 2)) / t = (s - c / 2) / t by ring]
  simp only [hid1, hid2]
  ring

/-- Closed-form evaluation of $\psi_m(r, t, c)$ in terms of the $m$-th derivative of
`Papers.«arxiv-2509.26274».cuboidErfKernel` for all $m \in \mathbb{N}$ and $t, c > 0$. -/
theorem cuboidPsi_eq_cuboidErfKernel (m : ℕ) (r : ℝ) {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    cuboidPsi m r t c =
      t ^ (-(m : ℤ)) * (t / c) ^ 2 *
        ((deriv^[m] cuboidErfKernel) ((r - c) / t) -
          2 * (deriv^[m] cuboidErfKernel) (r / t) +
          (deriv^[m] cuboidErfKernel) ((r + c) / t)) := by
  have ht0 : t ≠ 0 := ht.ne'; have hc0 : c ≠ 0 := hc.ne'
  rw [cuboidPsi_def]
  change (1 / c ^ 2) * (∫ r' in (-c / 2)..(c / 2),
    (deriv^[m] (cuboidInnerGauss t c)) (r + r')) = _
  rw [iterated_deriv_cuboidInnerGauss m ht c]
  have hdm : ContDiff ℝ ∞ (deriv^[m] cuboidErfKernel) := contDiff_cuboidErfKernel.iterate_deriv m
  have hc_dm1 : Continuous (deriv^[m + 1] cuboidErfKernel) :=
    (contDiff_cuboidErfKernel.iterate_deriv (m + 1)).continuous
  have hPrim : ∀ a : ℝ,
      (∫ r' in (-c / 2)..(c / 2), (deriv^[m + 1] cuboidErfKernel) ((r + r' + a) / t)) =
        t * ((deriv^[m] cuboidErfKernel) ((r + c / 2 + a) / t) -
          (deriv^[m] cuboidErfKernel) ((r + (-c / 2) + a) / t)) := fun a ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -c / 2) (b := c / 2)
      (f := fun r' ↦ t * (deriv^[m] cuboidErfKernel) ((r + r' + a) / t))
      (f' := fun r' ↦ (deriv^[m + 1] cuboidErfKernel) ((r + r' + a) / t))
      (fun r' _ ↦ by
        have hd_at : HasDerivAt (deriv^[m] cuboidErfKernel)
            ((deriv^[m + 1] cuboidErfKernel) ((r + r' + a) / t)) ((r + r' + a) / t) := by
          rw [Function.iterate_succ_apply']
          exact ((contDiff_infty_iff_deriv.mp hdm).1 _).hasDerivAt
        have hinner : HasDerivAt (fun u : ℝ ↦ (r + u + a) / t) t⁻¹ r' := by
          have h := (((hasDerivAt_id r').const_add r).add_const a).div_const t
          change HasDerivAt (fun u : ℝ ↦ (r + u + a) / t) _ r' at h
          convert h using 1; ring
        have hcomp := (hd_at.comp r' hinner).const_mul t
        change HasDerivAt (fun y ↦ t * (deriv^[m] cuboidErfKernel) ((r + y + a) / t)) _ r'
          at hcomp
        convert hcomp using 1; field_simp)
      ((hc_dm1.comp (by fun_prop : Continuous fun u : ℝ ↦ (r + u + a) / t)).intervalIntegrable
        _ _)
    rw [hftc]; ring
  have hIntEq :
      (∫ r' in (-c / 2)..(c / 2),
          t * t ^ (-(m : ℤ)) *
            ((deriv^[m + 1] cuboidErfKernel) ((r + r' + c / 2) / t) -
              (deriv^[m + 1] cuboidErfKernel) ((r + r' - c / 2) / t))) =
        t * t ^ (-(m : ℤ)) *
          ((∫ r' in (-c / 2)..(c / 2),
              (deriv^[m + 1] cuboidErfKernel) ((r + r' + c / 2) / t)) -
            ∫ r' in (-c / 2)..(c / 2),
              (deriv^[m + 1] cuboidErfKernel) ((r + r' + (-c / 2)) / t)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hsubf : (fun r' : ℝ ↦
        (deriv^[m + 1] cuboidErfKernel) ((r + r' + c / 2) / t) -
          (deriv^[m + 1] cuboidErfKernel) ((r + r' - c / 2) / t)) =
        fun r' ↦ (deriv^[m + 1] cuboidErfKernel) ((r + r' + c / 2) / t) -
          (deriv^[m + 1] cuboidErfKernel) ((r + r' + (-c / 2)) / t) := by
      ext r'; ring_nf
    rw [hsubf]
    exact intervalIntegral.integral_sub
      ((hc_dm1.comp (by fun_prop : Continuous fun x : ℝ ↦ (r + x + c / 2) / t)).intervalIntegrable
        _ _)
      ((hc_dm1.comp (by fun_prop : Continuous fun x : ℝ ↦
        (r + x + (-c / 2)) / t)).intervalIntegrable _ _)
  rw [hIntEq, hPrim (c / 2), hPrim (-c / 2),
    show (r + c / 2 + c / 2) / t = (r + c) / t by ring,
    show (r + (-c / 2) + c / 2) / t = r / t by ring,
    show (r + c / 2 + (-c / 2)) / t = r / t by ring,
    show (r + (-c / 2) + (-c / 2)) / t = (r - c) / t by ring]
  field_simp; ring

/-- Directional partial derivative along the $i$-th coordinate axis in $\mathbb{R}^d$. -/
def coordDeriv {d : ℕ} (i : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ g (WithLp.toLp 2 (Function.update x.ofLp i s))) (x.ofLp i)

/-- Defining formula for `Papers.«arxiv-2509.26274».coordDeriv`. -/
theorem coordDeriv_def {d : ℕ} (i : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i g x =
      deriv (fun s ↦ g (WithLp.toLp 2 (Function.update x.ofLp i s))) (x.ofLp i) := (rfl)

/-- Iterated multi-index partial derivative $\nabla^{\bm m} g$ on $\mathbb{R}^d$, defined by
folding `Papers.«arxiv-2509.26274».coordDeriv` across coordinates $0, \dots, d - 1$. -/
def multiCoordDeriv {d : ℕ} (m : Fin d → ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Fin.foldl d (fun h i ↦ (coordDeriv i)^[m i] h) g

/-- Defining formula for `Papers.«arxiv-2509.26274».multiCoordDeriv`. -/
theorem multiCoordDeriv_def {d : ℕ} (m : Fin d → ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiCoordDeriv m g =
      Fin.foldl d
        (fun h i ↦ (fun f x ↦
          deriv (fun s ↦ f (WithLp.toLp 2 (Function.update x.ofLp i s))) (x.ofLp i))^[m i] h)
        g := (rfl)

@[simp, grind =]
theorem multiCoordDeriv_zero {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiCoordDeriv 0 g = g := by
  have haux : ∀ n : ℕ, Fin.foldl n (fun (h : EuclideanSpace ℝ (Fin d) → ℝ) (_ : Fin n) ↦ h) g = g :=
    fun n ↦ by induction n with | zero => rfl | succ n ih => rw [Fin.foldl_succ_last, ih]
  exact haux d

/-- Single-body Riesz interaction summand
$S^{(\bm m)}(\bm r) = \int_\Omega \nabla_{\bm r}^{\bm m}\big(\int_{\Omega + \bm r}
\|\bm r' - \bm r''\|^{-\nu}\,\mathrm{d}\bm r'\big)\,\mathrm{d}\bm r''$. -/
def interactionSummand {d : ℕ} (ν : ℝ) (m : Fin d → ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ r'' in Ω,
    multiCoordDeriv m (fun w ↦ ∫ r' in (w + ·) '' Ω, ‖r' - r''‖ ^ (-ν)) r

/-- Defining formula for `Papers.«arxiv-2509.26274».interactionSummand`. -/
theorem interactionSummand_def {d : ℕ} (ν : ℝ) (m : Fin d → ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) :
    interactionSummand ν m Ω r =
      ∫ r'' in Ω,
        multiCoordDeriv m (fun w ↦ ∫ r' in (w + ·) '' Ω, ‖r' - r''‖ ^ (-ν)) r := (rfl)

/-- Translation-normalized form of `Papers.«arxiv-2509.26274».interactionSummand`:
$S^{(\bm m)}(\bm r) = \int_\Omega \nabla_{\bm r}^{\bm m}\big(\int_\Omega
\|\bm r + \bm z' - \bm r''\|^{-\nu}\,\mathrm{d}\bm z'\big)\,\mathrm{d}\bm r''$. -/
theorem interactionSummand_eq_translated {d : ℕ} (ν : ℝ) (m : Fin d → ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) :
    interactionSummand ν m Ω r =
      ∫ r'' in Ω,
        multiCoordDeriv m (fun w ↦ ∫ z' in Ω, ‖w + z' - r''‖ ^ (-ν)) r := by
  rw [interactionSummand_def]; congr 1 with r''; congr 1; ext w
  exact (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d)))
    w).setIntegral_image_emb (Homeomorph.addLeft w).measurableEmbedding
    (fun r' ↦ ‖r' - r''‖ ^ (-ν)) Ω

private lemma integral_Ioi_rpow_neg_exp_inv_sq {α b : ℝ} (hα : 0 < α) (hb : 0 < b) :
    (∫ t in Ioi (0 : ℝ), t ^ (-α - 1) * Real.exp (-b / t ^ 2)) =
      b ^ (-α / 2) * (1 / 2) * Real.Gamma (α / 2) := by
  have hcomp := integral_comp_rpow_Ioi
    (fun x : ℝ ↦ x ^ (α - 1) * Real.exp (-b * x ^ 2)) (p := (-1 : ℝ)) (by norm_num)
  have hcongr :
      (∫ t in Ioi (0 : ℝ),
          (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) •
            ((t ^ (-1 : ℝ)) ^ (α - 1) * Real.exp (-b * (t ^ (-1 : ℝ)) ^ 2))) =
        ∫ t in Ioi (0 : ℝ), t ^ (-α - 1) * Real.exp (-b / t ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_; have ht0 : 0 < t := ht
    have hneg : (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) = t ^ (-2 : ℝ) := by
      rw [abs_neg, abs_one, one_mul, show (-1 : ℝ) - 1 = -2 by ring]
    have hpow1 : t ^ (-2 : ℝ) * (t ^ (-1 : ℝ)) ^ (α - 1) = t ^ (-α - 1) := by
      rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]; congr 1; ring
    have hpow2 : -b * (t ^ (-1 : ℝ)) ^ 2 = -b / t ^ 2 := by
      rw [Real.rpow_neg_one, inv_pow, div_eq_mul_inv]
    rw [smul_eq_mul, hneg, ← mul_assoc, hpow1, hpow2]
  rw [← hcongr, hcomp]
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := α - 1) (b := b)
    (by norm_num) (by linarith) hb
  convert hgam using 2
  · ext x; rw [Real.rpow_two]
  · congr 2; ring
  · congr 2; ring

private lemma integrableOn_Ioi_rpow_neg_exp_inv_sq {α b : ℝ} (hα : 0 < α) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1) * Real.exp (-b / t ^ 2)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_Ioi_rpow_neg_exp_inv_sq hα hb]
  exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hb _) (by norm_num))
    (Real.Gamma_pos_of_pos (by positivity))).ne'

private lemma rpow_neg_eq_mellin_gaussian {z : ℝ} (hz : 0 < z) {ν : ℝ} (hν : 0 < ν) :
    z ^ (-ν) =
      (Real.pi ^ (ν / 2) / Real.Gamma (ν / 2)) * 2 *
        ∫ t in Ioi (0 : ℝ), t ^ (-ν - 1) * Real.exp (-Real.pi * z ^ 2 / t ^ 2) := by
  have hInt := integral_Ioi_rpow_neg_exp_inv_sq hν (by positivity : 0 < Real.pi * z ^ 2)
  rw [show (fun t : ℝ ↦ t ^ (-ν - 1) * Real.exp (-Real.pi * z ^ 2 / t ^ 2)) =
      fun t ↦ t ^ (-ν - 1) * Real.exp (-(Real.pi * z ^ 2) / t ^ 2) by ext t; ring_nf, hInt]
  have hgam_ne : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpow : (Real.pi * z ^ 2) ^ (-ν / 2) = Real.pi ^ (-ν / 2) * z ^ (-ν) := by
    rw [Real.mul_rpow hpi_pos.le (sq_nonneg z), ← Real.rpow_natCast z 2,
      ← Real.rpow_mul hz.le]
    congr 2; push_cast; ring
  have hpi_cancel : Real.pi ^ (ν / 2) * Real.pi ^ (-ν / 2) = 1 := by
    rw [← Real.rpow_add hpi_pos, show ν / 2 + -ν / 2 = 0 by ring, Real.rpow_zero]
  rw [hpow]
  calc
    z ^ (-ν) = (Real.pi ^ (ν / 2) * Real.pi ^ (-ν / 2)) *
        (Real.Gamma (ν / 2) / Real.Gamma (ν / 2)) * z ^ (-ν) := by
      rw [hpi_cancel, div_self hgam_ne, one_mul, one_mul]
    _ = (Real.pi ^ (ν / 2) / Real.Gamma (ν / 2)) * 2 *
        (Real.pi ^ (-ν / 2) * z ^ (-ν) * (1 / 2) * Real.Gamma (ν / 2)) := by ring

private lemma exists_poly_iterated_deriv_gauss (k : ℕ) :
    ∃ P : Polynomial ℝ,
      deriv^[k] (fun y : ℝ ↦ Real.exp (-Real.pi * y ^ 2)) =
        fun y ↦ P.eval y * Real.exp (-Real.pi * y ^ 2) := by
  induction k with
  | zero => exact ⟨1, by ext y; simp⟩
  | succ k ih =>
    rcases ih with ⟨P, hP⟩
    refine ⟨P.derivative - Polynomial.C (2 * Real.pi) * Polynomial.X * P, ?_⟩
    ext y; rw [Function.iterate_succ_apply', hP]
    have hd1 : HasDerivAt (fun u ↦ P.eval u) (P.derivative.eval y) y := P.hasDerivAt y
    have hd2 : HasDerivAt (fun u ↦ Real.exp (-Real.pi * u ^ 2))
        ((-2 * Real.pi * y) * Real.exp (-Real.pi * y ^ 2)) y := by
      have hexp := (Real.hasDerivAt_exp (-Real.pi * y ^ 2)).comp y
        ((hasDerivAt_pow 2 y).const_mul (-Real.pi))
      change HasDerivAt (fun u ↦ Real.exp (-Real.pi * u ^ 2)) _ y at hexp
      convert hexp using 1; ring
    have hmul := hd1.mul hd2
    change HasDerivAt (fun y ↦ P.eval y * Real.exp (-Real.pi * y ^ 2)) _ y at hmul
    rw [hmul.deriv]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; ring

private lemma abs_pow_mul_exp_neg_half_pi_sq_le (n : ℕ) (y : ℝ) :
    |y| ^ n * Real.exp (-(Real.pi / 2) * y ^ 2) ≤ max 1 ((2 * n / Real.pi) ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, one_mul, le_max_iff]
    left; exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg y])
  · by_cases hy : |y| ≤ 1
    · refine le_trans ?_ (le_max_left _ _)
      have h1 : |y| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
      have h2 : Real.exp (-(Real.pi / 2) * y ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg y])
      nlinarith [Real.exp_pos (-(Real.pi / 2) * y ^ 2)]
    · push Not at hy; refine le_trans ?_ (le_max_right _ _)
      have hy_sq : |y| ≤ y ^ 2 := by
        simpa [sq_abs, sq] using mul_le_mul_of_nonneg_left hy.le (abs_nonneg y)
      have hpow_le : |y| ^ n ≤ (y ^ 2) ^ n := pow_le_pow_left₀ (abs_nonneg y) hy_sq n
      have hpi_pos : 0 < Real.pi := Real.pi_pos; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hu_nonneg : 0 ≤ (Real.pi / (2 * n)) * y ^ 2 := by positivity
      have hexp_n : ((Real.pi / (2 * n)) * y ^ 2) ^ n ≤ Real.exp ((Real.pi / 2) * y ^ 2) := by
        calc ((Real.pi / (2 * n)) * y ^ 2) ^ n
            ≤ (Real.exp ((Real.pi / (2 * n)) * y ^ 2)) ^ n :=
              pow_le_pow_left₀ hu_nonneg (le_trans (by linarith) (Real.add_one_le_exp _)) n
          _ = Real.exp (n * ((Real.pi / (2 * n)) * y ^ 2)) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp ((Real.pi / 2) * y ^ 2) := by congr 1; field_simp
      have hprod : (y ^ 2) ^ n * Real.exp (-(Real.pi / 2) * y ^ 2) ≤ (2 * n / Real.pi) ^ n := by
        have hc_pos : 0 < (Real.pi / (2 * n)) ^ n := by positivity
        rw [mul_pow] at hexp_n
        have hmul := mul_le_mul_of_nonneg_right hexp_n
          (Real.exp_pos (-(Real.pi / 2) * y ^ 2)).le
        rw [← Real.exp_add, show (Real.pi / 2) * y ^ 2 + -(Real.pi / 2) * y ^ 2 = 0 by ring,
          Real.exp_zero] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hc_pos).le
        rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul, mul_one,
          show ((Real.pi / (2 * n)) ^ n)⁻¹ = (2 * n / Real.pi) ^ n by
            rw [← inv_pow, inv_div]] at hmul2
      exact le_trans (mul_le_mul_of_nonneg_right hpow_le
        (Real.exp_pos (-(Real.pi / 2) * y ^ 2)).le) hprod

private lemma exists_bound_iterated_deriv_gauss (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ,
      |(deriv^[k] (fun u : ℝ ↦ Real.exp (-Real.pi * u ^ 2))) y| ≤
        M * Real.exp (-(Real.pi / 2) * y ^ 2) := by
  rcases exists_poly_iterated_deriv_gauss k with ⟨P, hP⟩
  let M : ℝ := 1 + ∑ n ∈ P.support, |P.coeff n| * max 1 ((2 * n / Real.pi) ^ n)
  have hM_pos : 0 < M := by
    have hsum_nonneg : 0 ≤ ∑ n ∈ P.support, |P.coeff n| * max 1 ((2 * n / Real.pi) ^ n) :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
    linarith
  refine ⟨M, hM_pos, fun y ↦ ?_⟩
  rw [hP, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_split : Real.exp (-Real.pi * y ^ 2) =
      Real.exp (-(Real.pi / 2) * y ^ 2) * Real.exp (-(Real.pi / 2) * y ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Polynomial.eval_eq_sum]
  calc |(∑ n ∈ P.support, P.coeff n * y ^ n)| * Real.exp (-(Real.pi / 2) * y ^ 2)
      ≤ (∑ n ∈ P.support, |P.coeff n| * |y| ^ n) * Real.exp (-(Real.pi / 2) * y ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ by
          rw [abs_mul, abs_pow])
    _ = ∑ n ∈ P.support, |P.coeff n| * (|y| ^ n * Real.exp (-(Real.pi / 2) * y ^ 2)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ by ring
    _ ≤ ∑ n ∈ P.support, |P.coeff n| * max 1 ((2 * n / Real.pi) ^ n) :=
        Finset.sum_le_sum fun n _ ↦
          mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_half_pi_sq_le n y) (abs_nonneg _)
    _ ≤ M := by simp only [M]; linarith

private lemma exists_bound_iterated_deriv_cuboidInnerGauss (p : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ K : ℝ, 0 < K ∧
      (∀ {t : ℝ}, 0 < t → ∀ u : ℝ,
        |(deriv^[p] (cuboidInnerGauss t c₀)) u| ≤ K * t ^ (-((p - 1 : ℕ) : ℤ))) ∧
      (∀ {t η : ℝ}, 0 < t → 0 < η → ∀ u : ℝ,
        (∀ r'' ∈ Icc (-c₀ / 2) (c₀ / 2), η ≤ |u - r''|) →
        |(deriv^[p] (cuboidInnerGauss t c₀)) u| ≤
          K * t ^ (-((p - 1 : ℕ) : ℤ)) * Real.exp (-(Real.pi / 2) * η ^ 2 / t ^ 2)) := by
  cases p with
  | zero =>
    refine ⟨c₀, hc₀, ?_, ?_⟩
    · intro t ht u
      simp only [Nat.zero_sub, Nat.cast_zero, neg_zero, zpow_zero, mul_one,
        Function.iterate_zero_apply, cuboidInnerGauss]
      have hle : -c₀ / 2 ≤ c₀ / 2 := by linarith
      rw [intervalIntegral.integral_of_le hle]
      have hbnd : ∀ r'' ∈ Ioc (-c₀ / 2) (c₀ / 2),
          ‖Real.exp (-Real.pi * (u - r'') ^ 2 / t ^ 2)‖ ≤ 1 := fun r'' _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (by nlinarith [Real.pi_pos, sq_nonneg (u - r'')]) (sq_nonneg t))
      have h1 := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume)) hbnd
      rw [Real.norm_eq_abs, one_mul, Real.volume_real_Ioc_of_le hle] at h1; linarith
    · intro t η ht hη u hsep
      simp only [Nat.zero_sub, Nat.cast_zero, neg_zero, zpow_zero, mul_one,
        Function.iterate_zero_apply, cuboidInnerGauss]
      have hle : -c₀ / 2 ≤ c₀ / 2 := by linarith
      rw [intervalIntegral.integral_of_le hle]
      have hbnd : ∀ r'' ∈ Ioc (-c₀ / 2) (c₀ / 2),
          ‖Real.exp (-Real.pi * (u - r'') ^ 2 / t ^ 2)‖ ≤
            Real.exp (-(Real.pi / 2) * η ^ 2 / t ^ 2) := fun r'' hr'' ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        have hsq : η ^ 2 ≤ (u - r'') ^ 2 :=
          sq_le_sq.mpr (by simpa [abs_of_pos hη] using hsep r'' (Ioc_subset_Icc_self hr''))
        exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (sq_nonneg t)
      have h1 := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume)) hbnd
      rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hle,
        show c₀ / 2 - -c₀ / 2 = c₀ by ring, mul_comm] at h1
      exact h1
  | succ k =>
    rcases exists_bound_iterated_deriv_gauss k with ⟨M, hM, hMbnd⟩
    have hdk : deriv^[k + 2] cuboidErfKernel =
        deriv^[k] (fun y : ℝ ↦ Real.exp (-Real.pi * y ^ 2)) := by
      have h2 : deriv^[2] cuboidErfKernel = fun y : ℝ ↦ Real.exp (-Real.pi * y ^ 2) :=
        funext deriv_deriv_cuboidErfKernel
      rw [Function.iterate_add_apply, h2]
    refine ⟨2 * M, by positivity, ?_, ?_⟩
    · intro t ht u; simp only [Nat.add_sub_cancel]
      rw [iterated_deriv_cuboidInnerGauss (k + 1) ht c₀, hdk]
      have ht_pow : t * t ^ (-((k + 1 : ℕ) : ℤ)) = t ^ (-(k : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ ht.ne', zpow_neg_one]
        field_simp [ht.ne']
      rw [ht_pow, abs_mul, abs_of_pos (zpow_pos ht _)]
      have hb1 : |(deriv^[k] fun y ↦ Real.exp (-Real.pi * y ^ 2)) ((u + c₀ / 2) / t)| ≤ M :=
        (hMbnd _).trans (mul_le_of_le_one_right hM.le
          (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ((u + c₀ / 2) / t)])))
      have hb2 : |(deriv^[k] fun y ↦ Real.exp (-Real.pi * y ^ 2)) ((u - c₀ / 2) / t)| ≤ M :=
        (hMbnd _).trans (mul_le_of_le_one_right hM.le
          (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ((u - c₀ / 2) / t)])))
      calc t ^ (-(k : ℤ)) *
            |(deriv^[k] fun y ↦ Real.exp (-Real.pi * y ^ 2)) ((u + c₀ / 2) / t) -
              (deriv^[k] fun y ↦ Real.exp (-Real.pi * y ^ 2)) ((u - c₀ / 2) / t)|
          ≤ t ^ (-(k : ℤ)) * (M + M) :=
            mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hb1 hb2)) (zpow_pos ht _).le
        _ = 2 * M * t ^ (-(k : ℤ)) := by ring
    · intro t η ht hη u hsep; simp only [Nat.add_sub_cancel]
      rw [iterated_deriv_cuboidInnerGauss (k + 1) ht c₀, hdk]
      have ht_pow : t * t ^ (-((k + 1 : ℕ) : ℤ)) = t ^ (-(k : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ ht.ne', zpow_neg_one]
        field_simp [ht.ne']
      rw [ht_pow, abs_mul, abs_of_pos (zpow_pos ht _)]
      have hs1 : η ^ 2 / t ^ 2 ≤ ((u + c₀ / 2) / t) ^ 2 := by
        rw [div_pow]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
        have h1 := hsep (-c₀ / 2) ⟨le_rfl, by linarith⟩
        rw [show u - -c₀ / 2 = u + c₀ / 2 by ring] at h1
        exact sq_le_sq.mpr (by simpa [abs_of_pos hη] using h1)
      have hs2 : η ^ 2 / t ^ 2 ≤ ((u - c₀ / 2) / t) ^ 2 := by
        rw [div_pow]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
        exact sq_le_sq.mpr (by simpa [abs_of_pos hη] using hsep (c₀ / 2) ⟨by linarith, le_rfl⟩)
      have hb1 : |(deriv^[k] fun y ↦ Real.exp (-Real.pi * y ^ 2)) ((u + c₀ / 2) / t)| ≤
          M * Real.exp (-(Real.pi / 2) * η ^ 2 / t ^ 2) :=
        (hMbnd _).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by rw [mul_div_assoc]; nlinarith [Real.pi_pos])) hM.le)
      have hb2 : |(deriv^[k] fun y ↦ Real.exp (-Real.pi * y ^ 2)) ((u - c₀ / 2) / t)| ≤
          M * Real.exp (-(Real.pi / 2) * η ^ 2 / t ^ 2) :=
        (hMbnd _).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by rw [mul_div_assoc]; nlinarith [Real.pi_pos])) hM.le)
      calc t ^ (-(k : ℤ)) *
            |(deriv^[k] fun y ↦ Real.exp (-Real.pi * y ^ 2)) ((u + c₀ / 2) / t) -
              (deriv^[k] fun y ↦ Real.exp (-Real.pi * y ^ 2)) ((u - c₀ / 2) / t)|
          ≤ t ^ (-(k : ℤ)) *
              (M * Real.exp (-(Real.pi / 2) * η ^ 2 / t ^ 2) +
                M * Real.exp (-(Real.pi / 2) * η ^ 2 / t ^ 2)) :=
            mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hb1 hb2)) (zpow_pos ht _).le
        _ = 2 * M * t ^ (-(k : ℤ)) * Real.exp (-(Real.pi / 2) * η ^ 2 / t ^ 2) := by ring

private lemma exists_coord_gt_of_cuboid_separated {d : ℕ} {c : Fin d → ℝ}
    {r : EuclideanSpace ℝ (Fin d)}
    (hr : ∀ z' ∈ closedCuboid c, ∀ z'' ∈ closedCuboid c, r + z' - z'' ≠ 0) :
    ∃ ℓ₀ : Fin d, c ℓ₀ < |r.ofLp ℓ₀| := by
  by_contra h; push Not at h
  let z' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun ℓ ↦ -r.ofLp ℓ / 2)
  let z'' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun ℓ ↦ r.ofLp ℓ / 2)
  refine hr z' (mem_closedCuboid.mpr fun ℓ ↦ by
    have hℓ := abs_le.mp (h ℓ); simp only [z', mem_Icc]; constructor <;> linarith)
    z'' (mem_closedCuboid.mpr fun ℓ ↦ by
    have hℓ := abs_le.mp (h ℓ); simp only [z'', mem_Icc]; constructor <;> linarith) ?_
  ext ℓ; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, z', z'']; ring

private lemma coordDeriv_congr_open {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (i : Fin d) {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} (heq : ∀ x ∈ U, f₁ x = f₂ x) :
    ∀ x ∈ U, coordDeriv i f₁ x = coordDeriv i f₂ x := fun x hx ↦ by
  rw [coordDeriv_def, coordDeriv_def]
  have hcont : Continuous (fun s : ℝ ↦ WithLp.toLp 2 (Function.update x.ofLp i s)) := by fun_prop
  have hnhds : (fun s : ℝ ↦ WithLp.toLp 2 (Function.update x.ofLp i s)) ⁻¹' U ∈ 𝓝 (x.ofLp i) :=
    (hU.preimage hcont).mem_nhds (by simp [hx])
  exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hnhds fun s hs ↦ heq _ hs)

private lemma iterate_coordDeriv_congr_open {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (i : Fin d) (k : ℕ) {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : ∀ x ∈ U, f₁ x = f₂ x) :
    ∀ x ∈ U, ((coordDeriv i)^[k] f₁) x = ((coordDeriv i)^[k] f₂) x := by
  induction k with
  | zero => exact heq
  | succ k ih =>
    intro x hx; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact coordDeriv_congr_open hU i ih x hx

private lemma multiCoordDeriv_congr_open {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (m : Fin d → ℕ) {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : ∀ x ∈ U, f₁ x = f₂ x) :
    ∀ x ∈ U, multiCoordDeriv m f₁ x = multiCoordDeriv m f₂ x := by
  suffices ∀ (n : ℕ) (hn : n ≤ d), ∀ x ∈ U,
      Fin.foldl n (fun h (j : Fin n) ↦
        (coordDeriv ⟨j.1, j.2.trans_le hn⟩)^[m ⟨j.1, j.2.trans_le hn⟩] h) f₁ x =
      Fin.foldl n (fun h (j : Fin n) ↦
        (coordDeriv ⟨j.1, j.2.trans_le hn⟩)^[m ⟨j.1, j.2.trans_le hn⟩] h) f₂ x from
    this d le_rfl
  intro n; induction n with
  | zero => intro _ x hx; exact heq x hx
  | succ n ih =>
    intro hn x hx; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    exact iterate_coordDeriv_congr_open hU ⟨n, hn⟩ (m ⟨n, hn⟩)
      (ih (Nat.le_of_succ_le hn)) x hx

private lemma multiCoordDeriv_const_mul {d : ℕ} (a : ℝ) (m : Fin d → ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiCoordDeriv m (fun w ↦ a * g w) = fun w ↦ a * multiCoordDeriv m g w := by
  have h1 : ∀ (i : Fin d) (h : EuclideanSpace ℝ (Fin d) → ℝ),
      coordDeriv i (fun w ↦ a * h w) = fun w ↦ a * coordDeriv i h w := fun i h ↦ by
    ext w; rw [coordDeriv_def, coordDeriv_def, deriv_const_mul_field]
  have hit : ∀ (i : Fin d) (k : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℝ),
      (coordDeriv i)^[k] (fun w ↦ a * h w) = fun w ↦ a * ((coordDeriv i)^[k] h) w := by
    intro i k; induction k with
    | zero => intro h; rfl
    | succ k ih => intro h; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h1]
  suffices ∀ (n : ℕ) (hn : n ≤ d),
      Fin.foldl n (fun h (j : Fin n) ↦
        (coordDeriv ⟨j.1, j.2.trans_le hn⟩)^[m ⟨j.1, j.2.trans_le hn⟩] h)
          (fun w ↦ a * g w) =
      fun w ↦ a * Fin.foldl n (fun h (j : Fin n) ↦
        (coordDeriv ⟨j.1, j.2.trans_le hn⟩)^[m ⟨j.1, j.2.trans_le hn⟩] h) g w from
    this d le_rfl
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hfold1 :
        Fin.foldl (n + 1) (fun h (j : Fin (n + 1)) ↦
          (coordDeriv ⟨j.1, j.2.trans_le hn⟩)^[m ⟨j.1, j.2.trans_le hn⟩] h) (fun w ↦ a * g w) =
        (coordDeriv ⟨n, hn⟩)^[m ⟨n, hn⟩]
          (Fin.foldl n (fun h (j : Fin n) ↦
            (coordDeriv ⟨j.1, j.2.trans_le (Nat.le_of_succ_le hn)⟩)^[m
              ⟨j.1, j.2.trans_le (Nat.le_of_succ_le hn)⟩] h) (fun w ↦ a * g w)) :=
      Fin.foldl_succ_last _ _
    have hfold2 :
        Fin.foldl (n + 1) (fun h (j : Fin (n + 1)) ↦
          (coordDeriv ⟨j.1, j.2.trans_le hn⟩)^[m ⟨j.1, j.2.trans_le hn⟩] h) g =
        (coordDeriv ⟨n, hn⟩)^[m ⟨n, hn⟩]
          (Fin.foldl n (fun h (j : Fin n) ↦
            (coordDeriv ⟨j.1, j.2.trans_le (Nat.le_of_succ_le hn)⟩)^[m
              ⟨j.1, j.2.trans_le (Nat.le_of_succ_le hn)⟩] h) g) :=
      Fin.foldl_succ_last _ _
    rw [hfold1, hfold2, ih (Nat.le_of_succ_le hn), hit]

private def cuboidMellinProdIntegrand {d : ℕ} (ν : ℝ) (μ : Fin d → ℕ) (c : Fin d → ℝ)
    (z'' w : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  t ^ (-ν - 1) *
    ∏ ℓ : Fin d, (deriv^[μ ℓ] (cuboidInnerGauss t (c ℓ))) (w.ofLp ℓ - z''.ofLp ℓ)

private def cuboidMellinProdIntegral {d : ℕ} (ν : ℝ) (μ : Fin d → ℕ) (c : Fin d → ℝ)
    (z'' w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Ioi (0 : ℝ), cuboidMellinProdIntegrand ν μ c z'' w t

private lemma exists_dominating_bound_cuboidMellinProdIntegrand {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    (μ : Fin d → ℕ) {c : Fin d → ℝ} (hc : ∀ ℓ, 0 < c ℓ) (ℓ₀ : Fin d) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
      ∀ (z'' : EuclideanSpace ℝ (Fin d)), z'' ∈ closedCuboid c →
        ∀ (w : EuclideanSpace ℝ (Fin d)),
          (∀ r'' ∈ Icc (-c ℓ₀ / 2) (c ℓ₀ / 2), η ≤ |w.ofLp ℓ₀ - z''.ofLp ℓ₀ - r''|) →
          ∀ t ∈ Ioi (0 : ℝ), |cuboidMellinProdIntegrand ν μ c z'' w t| ≤ B t := by
  classical
  have hex : ∀ ℓ : Fin d, ∃ K : ℝ, 0 < K ∧
      (∀ {t : ℝ}, 0 < t → ∀ u : ℝ,
        |(deriv^[μ ℓ] (cuboidInnerGauss t (c ℓ))) u| ≤ K * t ^ (-((μ ℓ - 1 : ℕ) : ℤ))) ∧
      (∀ {t : ℝ}, 0 < t → ∀ u : ℝ,
        (∀ r'' ∈ Icc (-c ℓ / 2) (c ℓ / 2), η ≤ |u - r''|) →
        |(deriv^[μ ℓ] (cuboidInnerGauss t (c ℓ))) u| ≤
          K * t ^ (-((μ ℓ - 1 : ℕ) : ℤ)) * Real.exp (-(Real.pi / 2) * η ^ 2 / t ^ 2)) := fun ℓ ↦ by
    rcases exists_bound_iterated_deriv_cuboidInnerGauss (μ ℓ) (hc ℓ) with ⟨K, hK, hb1, hb2⟩
    exact ⟨K, hK, hb1, fun ht u hsep ↦ hb2 ht hη u hsep⟩
  choose K hK_pos hb_glob hb_sep using hex
  let S : ℕ := ∑ ℓ : Fin d, (μ ℓ - 1)
  let C : ℝ := ∏ ℓ : Fin d, K ℓ
  let B : ℝ → ℝ := fun t ↦ C * (t ^ (-(ν + S) - 1) * Real.exp (-(Real.pi / 2 * η ^ 2) / t ^ 2))
  refine ⟨B, (integrableOn_Ioi_rpow_neg_exp_inv_sq (by positivity)
    (by positivity : 0 < Real.pi / 2 * η ^ 2)).const_mul C, fun z'' _ w hw t ht ↦ ?_⟩
  have ht0 : 0 < t := ht
  rw [cuboidMellinProdIntegrand, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _), Finset.abs_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀)]
  have h_at_ℓ₀ := hb_sep ℓ₀ ht0 (w.ofLp ℓ₀ - z''.ofLp ℓ₀) hw
  have h_rest :
      (∏ ℓ ∈ Finset.univ.erase ℓ₀,
          |(deriv^[μ ℓ] (cuboidInnerGauss t (c ℓ))) (w.ofLp ℓ - z''.ofLp ℓ)|) ≤
        ∏ ℓ ∈ Finset.univ.erase ℓ₀, (K ℓ * t ^ (-((μ ℓ - 1 : ℕ) : ℤ))) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun ℓ _ ↦ hb_glob ℓ ht0 _
  have hprod_le := mul_le_mul h_at_ℓ₀ h_rest (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    (by have := hK_pos ℓ₀; positivity)
  have hK_prod : K ℓ₀ * (∏ ℓ ∈ Finset.univ.erase ℓ₀, K ℓ) = C :=
    Finset.mul_prod_erase Finset.univ K (Finset.mem_univ ℓ₀)
  have hpow_prod :
      t ^ (-((μ ℓ₀ - 1 : ℕ) : ℤ)) * (∏ ℓ ∈ Finset.univ.erase ℓ₀, t ^ (-((μ ℓ - 1 : ℕ) : ℤ))) =
        t ^ (-(S : ℝ)) := by
    rw [Finset.mul_prod_erase Finset.univ (fun ℓ : Fin d ↦ t ^ (-((μ ℓ - 1 : ℕ) : ℤ)))
      (Finset.mem_univ ℓ₀)]
    simp_rw [show ∀ ℓ : Fin d, t ^ (-((μ ℓ - 1 : ℕ) : ℤ)) = t ^ (-((μ ℓ - 1 : ℕ) : ℝ)) by
      intro ℓ; rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]]
    rw [← Real.rpow_sum_of_pos ht0]; congr 1; simp only [S, Nat.cast_sum, Finset.sum_neg_distrib]
  refine (mul_le_mul_of_nonneg_left hprod_le (Real.rpow_pos_of_pos ht0 _).le).trans_eq ?_
  rw [Finset.prod_mul_distrib]
  calc t ^ (-ν - 1) *
        ((K ℓ₀ * t ^ (-((μ ℓ₀ - 1 : ℕ) : ℤ)) * Real.exp (-(Real.pi / 2) * η ^ 2 / t ^ 2)) *
          ((∏ ℓ ∈ Finset.univ.erase ℓ₀, K ℓ) *
            ∏ ℓ ∈ Finset.univ.erase ℓ₀, t ^ (-((μ ℓ - 1 : ℕ) : ℤ))))
      = (K ℓ₀ * ∏ ℓ ∈ Finset.univ.erase ℓ₀, K ℓ) *
          (t ^ (-ν - 1) *
            (t ^ (-((μ ℓ₀ - 1 : ℕ) : ℤ)) *
              ∏ ℓ ∈ Finset.univ.erase ℓ₀, t ^ (-((μ ℓ - 1 : ℕ) : ℤ))) *
            Real.exp (-(Real.pi / 2 * η ^ 2) / t ^ 2)) := by ring_nf
    _ = B t := by
      rw [hK_prod, hpow_prod, ← Real.rpow_add ht0]; simp only [B]; congr 3; ring

private lemma continuous_cuboidMellinProdIntegrand {d : ℕ} (ν : ℝ) (μ : Fin d → ℕ)
    {c : Fin d → ℝ} (z'' w : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (cuboidMellinProdIntegrand ν μ c z'' w) (Ioi 0) := by
  refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl
    (mem_Ioi.mp ht).ne') (continuousOn_finsetProd _ fun ℓ _ t ht ↦ ?_)
  have ht0 : 0 < t := ht
  have hc_dm1 : Continuous (deriv^[μ ℓ + 1] cuboidErfKernel) :=
    (contDiff_cuboidErfKernel.iterate_deriv (μ ℓ + 1)).continuous
  have hloc : ∀ᶠ u : ℝ in 𝓝 t,
      (deriv^[μ ℓ] (cuboidInnerGauss u (c ℓ))) (w.ofLp ℓ - z''.ofLp ℓ) =
        u * u ^ (-(μ ℓ : ℤ)) *
          ((deriv^[μ ℓ + 1] cuboidErfKernel) ((w.ofLp ℓ - z''.ofLp ℓ + c ℓ / 2) / u) -
            (deriv^[μ ℓ + 1] cuboidErfKernel) ((w.ofLp ℓ - z''.ofLp ℓ - c ℓ / 2) / u)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht0] with u hu
    rw [iterated_deriv_cuboidInnerGauss (μ ℓ) hu (c ℓ)]
  refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ (EventuallyEq.symm hloc))
  refine ContinuousAt.mul (continuousAt_id.mul (continuousAt_zpow₀ _ _ (Or.inl ht0.ne'))) ?_
  exact (hc_dm1.continuousAt.comp (continuousAt_const.div continuousAt_id ht0.ne')).sub
    (hc_dm1.continuousAt.comp (continuousAt_const.div continuousAt_id ht0.ne'))

private lemma coordDeriv_cuboidMellinProdIntegral_eq {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    (μ : Fin d → ℕ) {c : Fin d → ℝ} (hc : ∀ ℓ, 0 < c ℓ)
    (ℓ₀ i : Fin d) {δ : ℝ} (hδ : 0 < δ) {r z'' : EuclideanSpace ℝ (Fin d)}
    (hr_sep : c ℓ₀ + δ ≤ |r.ofLp ℓ₀|) (hz'' : z'' ∈ closedCuboid c)
    {w : EuclideanSpace ℝ (Fin d)} (hw : |w.ofLp ℓ₀ - r.ofLp ℓ₀| < δ / 2) :
    coordDeriv i (cuboidMellinProdIntegral ν μ c z'') w =
      cuboidMellinProdIntegral ν (Function.update μ i (μ i + 1)) c z'' w := by
  classical
  let μ' := Function.update μ i (μ i + 1)
  let ε : ℝ := (δ / 2 - |w.ofLp ℓ₀ - r.ofLp ℓ₀|) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  let η : ℝ := δ / 2
  have hη : 0 < η := by positivity
  rcases exists_dominating_bound_cuboidMellinProdIntegrand hν μ hc ℓ₀ hη with ⟨B₀, hB₀_int, hB₀⟩
  rcases exists_dominating_bound_cuboidMellinProdIntegrand hν μ' hc ℓ₀ hη with ⟨B₁, hB₁_int, hB₁⟩
  let w_upd : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ WithLp.toLp 2 (Function.update w.ofLp i s)
  have hw_sep : ∀ s ∈ Metric.ball (w.ofLp i) ε,
      ∀ r'' ∈ Icc (-c ℓ₀ / 2) (c ℓ₀ / 2),
        η ≤ |(w_upd s).ofLp ℓ₀ - z''.ofLp ℓ₀ - r''| := fun s hs r'' hr'' ↦ by
    have hz''_ℓ₀ := mem_closedCuboid.mp hz'' ℓ₀
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hshift : |(w_upd s).ofLp ℓ₀ - r.ofLp ℓ₀| ≤ δ / 2 := by
      simp only [w_upd]
      by_cases hi : ℓ₀ = i
      · subst hi; rw [Function.update_self]
        have htri := abs_add_le (s - w.ofLp ℓ₀) (w.ofLp ℓ₀ - r.ofLp ℓ₀)
        rw [show s - w.ofLp ℓ₀ + (w.ofLp ℓ₀ - r.ofLp ℓ₀) = s - r.ofLp ℓ₀ by ring] at htri
        have hε_def : |s - w.ofLp ℓ₀| < (δ / 2 - |w.ofLp ℓ₀ - r.ofLp ℓ₀|) / 2 := hs
        linarith
      · rw [Function.update_of_ne hi]; exact hw.le
    have hcz : |z''.ofLp ℓ₀ + r''| ≤ c ℓ₀ := by
      rw [mem_Icc] at hz''_ℓ₀ hr''; rw [abs_le]; constructor <;> linarith
    have hdecomp : r.ofLp ℓ₀ = ((w_upd s).ofLp ℓ₀ - z''.ofLp ℓ₀ - r'') -
        ((w_upd s).ofLp ℓ₀ - r.ofLp ℓ₀) + (z''.ofLp ℓ₀ + r'') := by ring
    have ht1 := abs_add_le (((w_upd s).ofLp ℓ₀ - z''.ofLp ℓ₀ - r'') -
      ((w_upd s).ofLp ℓ₀ - r.ofLp ℓ₀)) (z''.ofLp ℓ₀ + r'')
    have ht2 := abs_sub ((w_upd s).ofLp ℓ₀ - z''.ofLp ℓ₀ - r'') ((w_upd s).ofLp ℓ₀ - r.ofLp ℓ₀)
    rw [← hdecomp] at ht1; simp only [η]; linarith
  let F : ℝ → ℝ → ℝ := fun s t ↦ cuboidMellinProdIntegrand ν μ c z'' (w_upd s) t
  let F' : ℝ → ℝ → ℝ := fun s t ↦ cuboidMellinProdIntegrand ν μ' c z'' (w_upd s) t
  have hF_meas : ∀ᶠ s in 𝓝 (w.ofLp i), AEStronglyMeasurable (F s) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun s ↦
      (continuous_cuboidMellinProdIntegrand ν μ z'' (w_upd s)).aestronglyMeasurable
        measurableSet_Ioi
  have hF0_int : Integrable (F (w.ofLp i)) (volume.restrict (Ioi 0)) := by
    have hmeas : AEStronglyMeasurable (F (w.ofLp i)) (volume.restrict (Ioi 0)) :=
      (continuous_cuboidMellinProdIntegrand ν μ z'' (w_upd (w.ofLp i))).aestronglyMeasurable
        measurableSet_Ioi
    refine Integrable.mono' hB₀_int hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact hB₀ z'' hz'' (w_upd (w.ofLp i)) (hw_sep (w.ofLp i) (Metric.mem_ball_self hε)) t ht
  have hF'_meas : AEStronglyMeasurable (F' (w.ofLp i)) (volume.restrict (Ioi 0)) :=
    (continuous_cuboidMellinProdIntegrand ν μ' z'' (w_upd (w.ofLp i))).aestronglyMeasurable
      measurableSet_Ioi
  have h_bound : ∀ᵐ t ∂volume.restrict (Ioi 0),
      ∀ s ∈ Metric.ball (w.ofLp i) ε, ‖F' s t‖ ≤ B₁ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    rw [Real.norm_eq_abs]; exact hB₁ z'' hz'' (w_upd s) (hw_sep s hs) t ht
  have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 0),
      ∀ s ∈ Metric.ball (w.ofLp i) ε, HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have ht0 : 0 < t := ht
    let R : ℝ := ∏ ℓ ∈ Finset.univ.erase i,
      (deriv^[μ ℓ] (cuboidInnerGauss t (c ℓ))) (w.ofLp ℓ - z''.ofLp ℓ)
    have hFeq : (fun u ↦ F u t) = fun u ↦
        (t ^ (-ν - 1) * R) * (deriv^[μ i] (cuboidInnerGauss t (c i))) (u - z''.ofLp i) := by
      ext u; simp only [F, cuboidMellinProdIntegrand, w_upd]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
        Finset.prod_congr rfl fun ℓ hℓ ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hℓ)]]
      ring
    have hF'eq : F' s t =
        (t ^ (-ν - 1) * R) *
          (deriv^[μ i + 1] (cuboidInnerGauss t (c i))) (s - z''.ofLp i) := by
      simp only [F', μ', cuboidMellinProdIntegrand, w_upd]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
        Function.update_self, Finset.prod_congr rfl fun ℓ hℓ ↦ by
        have hne := Finset.ne_of_mem_erase hℓ
        rw [Function.update_of_ne hne, Function.update_of_ne hne]]
      ring
    rw [hFeq, hF'eq]
    have hcg_smooth : ContDiff ℝ ∞ (cuboidInnerGauss t (c i)) := by
      rw [funext (cuboidInnerGauss_eq_deriv_cuboidErfKernel ht0 (c i))]
      have hdf : ContDiff ℝ ∞ (deriv cuboidErfKernel) :=
        (contDiff_infty_iff_deriv.mp contDiff_cuboidErfKernel).2
      exact contDiff_const.mul ((hdf.comp (by fun_prop)).sub (hdf.comp (by fun_prop)))
    have hdm_smooth : ContDiff ℝ ∞ (deriv^[μ i] (cuboidInnerGauss t (c i))) :=
      hcg_smooth.iterate_deriv (μ i)
    have hd1 : HasDerivAt (deriv^[μ i] (cuboidInnerGauss t (c i)))
        ((deriv^[μ i + 1] (cuboidInnerGauss t (c i))) (s - z''.ofLp i)) (s - z''.ofLp i) := by
      rw [Function.iterate_succ_apply']
      exact ((contDiff_infty_iff_deriv.mp hdm_smooth).1 _).hasDerivAt
    have hd2 := hd1.comp s ((hasDerivAt_id s).sub_const (z''.ofLp i))
    rw [mul_one] at hd2; exact hd2.const_mul (t ^ (-ν - 1) * R)
  have hRes := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds _ hε)
    hF_meas hF0_int hF'_meas h_bound hB₁_int h_diff).2.deriv
  have hw_self : w_upd (w.ofLp i) = w := by ext j; simp [w_upd]
  simpa [coordDeriv_def, cuboidMellinProdIntegral, F, F', μ', w_upd, hw_self] using hRes

/-- Exact Mellin-Gaussian integral representation of the cuboid interaction summand
$S^{(\bm m)}(\bm r)$ for $\nu > 0$, $c_\ell > 0$, and shift $\bm r$ disjoint from
$\Omega - \Omega$. -/
theorem interactionSummand_closedCuboid_eq_mellin {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    (m : Fin d → ℕ) {c : Fin d → ℝ} (hc : ∀ ℓ, 0 < c ℓ)
    {r : EuclideanSpace ℝ (Fin d)}
    (hr : ∀ z' ∈ closedCuboid c, ∀ z'' ∈ closedCuboid c, r + z' - z'' ≠ 0) :
    interactionSummand ν m (closedCuboid c) r =
      (Real.pi ^ (ν / 2) / Real.Gamma (ν / 2)) * 2 * (∏ ℓ, c ℓ ^ 2) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-ν - 1) * ∏ ℓ, cuboidPsi (m ℓ) (r.ofLp ℓ) t (c ℓ) := by
  classical
  rcases exists_coord_gt_of_cuboid_separated hr with ⟨ℓ₀, hℓ₀⟩
  let δ : ℝ := |r.ofLp ℓ₀| - c ℓ₀
  have hδ : 0 < δ := sub_pos.mpr hℓ₀
  have hr_sep : c ℓ₀ + δ ≤ |r.ofLp ℓ₀| := by simp only [δ]; linarith
  let U : Set (EuclideanSpace ℝ (Fin d)) := {w | |w.ofLp ℓ₀ - r.ofLp ℓ₀| < δ / 2}
  have hU_open : IsOpen U :=
    isOpen_lt (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
      |w.ofLp ℓ₀ - r.ofLp ℓ₀|) continuous_const
  have hr_mem : r ∈ U := by simp [U, hδ]
  let pref : ℝ := (Real.pi ^ (ν / 2) / Real.Gamma (ν / 2)) * 2
  have hBase : ∀ z'' ∈ closedCuboid c, ∀ w ∈ U,
      (∫ z' in closedCuboid c, ‖w + z' - z''‖ ^ (-ν)) =
        pref * cuboidMellinProdIntegral ν 0 c z'' w := fun z'' hz'' w hw ↦ by
    have hw_norm : ∀ z' ∈ closedCuboid c, δ / 2 ≤ ‖w + z' - z''‖ := fun z' hz' ↦ by
      have hz'_ℓ₀ := mem_Icc.mp (mem_closedCuboid.mp hz' ℓ₀)
      have hz''_ℓ₀ := mem_Icc.mp (mem_closedCuboid.mp hz'' ℓ₀)
      have hw_lt : |w.ofLp ℓ₀ - r.ofLp ℓ₀| < δ / 2 := hw
      have hcoord : δ / 2 ≤ |(w + z' - z'').ofLp ℓ₀| := by
        simp only [PiLp.sub_apply, PiLp.add_apply]
        have hcz : |z'.ofLp ℓ₀ - z''.ofLp ℓ₀| ≤ c ℓ₀ := by rw [abs_le]; constructor <;> linarith
        have hdecomp : r.ofLp ℓ₀ = (w.ofLp ℓ₀ + z'.ofLp ℓ₀ - z''.ofLp ℓ₀) -
            (w.ofLp ℓ₀ - r.ofLp ℓ₀) - (z'.ofLp ℓ₀ - z''.ofLp ℓ₀) := by ring
        have ht1 := abs_sub ((w.ofLp ℓ₀ + z'.ofLp ℓ₀ - z''.ofLp ℓ₀) -
          (w.ofLp ℓ₀ - r.ofLp ℓ₀)) (z'.ofLp ℓ₀ - z''.ofLp ℓ₀)
        have ht2 := abs_sub (w.ofLp ℓ₀ + z'.ofLp ℓ₀ - z''.ofLp ℓ₀) (w.ofLp ℓ₀ - r.ofLp ℓ₀)
        rw [← hdecomp] at ht1; linarith
      exact hcoord.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w + z' - z'') ℓ₀)
    have hpt : ∀ z' ∈ closedCuboid c,
        ‖w + z' - z''‖ ^ (-ν) =
          pref * ∫ t in Ioi (0 : ℝ),
            t ^ (-ν - 1) * Real.exp (-Real.pi * ‖w + z' - z''‖ ^ 2 / t ^ 2) := fun z' hz' ↦
      rpow_neg_eq_mellin_gaussian (lt_of_lt_of_le (by positivity) (hw_norm z' hz')) hν
    rw [setIntegral_congr_fun (isCompact_closedCuboid c).isClosed.measurableSet hpt,
      integral_const_mul]
    congr 1
    have hProdInt : Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          p.2 ^ (-ν - 1) * Real.exp (-Real.pi * ‖w + p.1 - z''‖ ^ 2 / p.2 ^ 2))
        ((volume.restrict (closedCuboid c)).prod (volume.restrict (Ioi 0))) := by
      let g2 : ℝ → ℝ := fun t ↦ t ^ (-ν - 1) * Real.exp (-(Real.pi * (δ / 2) ^ 2) / t ^ 2)
      have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
          (volume.restrict (closedCuboid c)) :=
        (continuousOn_const.integrableOn_compact (isCompact_closedCuboid c))
      have hDom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (1 : ℝ) * g2 p.2)
          ((volume.restrict (closedCuboid c)).prod (volume.restrict (Ioi 0))) :=
        h1.mul_prod (integrableOn_Ioi_rpow_neg_exp_inv_sq hν (by positivity))
      have hMeas : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            p.2 ^ (-ν - 1) * Real.exp (-Real.pi * ‖w + p.1 - z''‖ ^ 2 / p.2 ^ 2))
          ((volume.restrict (closedCuboid c)).prod (volume.restrict (Ioi 0))) := by
        rw [Measure.prod_restrict]
        refine ContinuousOn.aestronglyMeasurable ?_
          ((isCompact_closedCuboid c).isClosed.measurableSet.prod measurableSet_Ioi)
        refine ContinuousOn.mul
          (ContinuousOn.rpow_const continuousOn_snd fun p hp ↦ Or.inl (mem_Ioi.mp hp.2).ne')
          (Real.continuous_exp.comp_continuousOn
            (ContinuousOn.div (by fun_prop) (continuousOn_snd.pow 2) fun p hp ↦
              pow_ne_zero 2 (mem_Ioi.mp hp.2).ne'))
      refine hDom.mono hMeas ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem
        ((isCompact_closedCuboid c).isClosed.measurableSet.prod measurableSet_Ioi)] with p hp
      rcases p with ⟨z', t⟩; have ht0 : 0 < t := hp.2
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.exp_pos _)),
        abs_of_pos (show 0 < (1 : ℝ) * g2 t from
          mul_pos one_pos (mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.exp_pos _))),
        one_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_pos_of_pos ht0 _).le
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
      have hsq : (δ / 2) ^ 2 ≤ ‖w + z' - z''‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hw_norm z' hp.1) 2
      nlinarith [Real.pi_pos]
    rw [integral_integral_swap hProdInt]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [integral_const_mul]
    simp only [cuboidMellinProdIntegrand, Pi.zero_apply, Function.iterate_zero_apply]
    congr 1
    have hFactor : ∀ z' : EuclideanSpace ℝ (Fin d),
        Real.exp (-Real.pi * ‖w + z' - z''‖ ^ 2 / t ^ 2) =
          ∏ ℓ : Fin d,
            Real.exp (-Real.pi * (w.ofLp ℓ - z''.ofLp ℓ + z'.ofLp ℓ) ^ 2 / t ^ 2) := fun z' ↦ by
      rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]; congr 1
      rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]; simp only [PiLp.sub_apply, PiLp.add_apply]; ring
    simp_rw [hFactor]
    rw [setIntegral_closedCuboid_prod c
      (fun ℓ u ↦ Real.exp (-Real.pi * (w.ofLp ℓ - z''.ofLp ℓ + u) ^ 2 / t ^ 2))]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    have hle : -c ℓ / 2 ≤ c ℓ / 2 := by linarith [hc ℓ]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hneg := intervalIntegral.integral_comp_neg (a := -c ℓ / 2) (b := c ℓ / 2)
      (fun r'' : ℝ ↦ Real.exp (-Real.pi * (w.ofLp ℓ - z''.ofLp ℓ + r'') ^ 2 / t ^ 2))
    rw [show -(-c ℓ / 2) = c ℓ / 2 by ring, show -(c ℓ / 2) = -c ℓ / 2 by ring] at hneg
    rw [← hneg]
    simp only [cuboidInnerGauss]
    refine intervalIntegral.integral_congr fun r'' _ ↦ ?_; ring_nf
  have hIterCoord : ∀ (μ : Fin d → ℕ) (i : Fin d), μ i = 0 → ∀ (k : ℕ),
      ∀ z'' ∈ closedCuboid c, ∀ w ∈ U,
        ((coordDeriv i)^[k] (cuboidMellinProdIntegral ν μ c z'')) w =
          cuboidMellinProdIntegral ν (Function.update μ i k) c z'' w := by
    intro μ i hμ0 k; induction k with
    | zero =>
      intro z'' _ w _
      rw [Function.update_eq_self_iff.mpr hμ0.symm, Function.iterate_zero_apply]
    | succ k ih =>
      intro z'' hz'' w hw
      rw [Function.iterate_succ_apply', coordDeriv_congr_open hU_open i (ih z'' hz'') w hw,
        coordDeriv_cuboidMellinProdIntegral_eq hν (Function.update μ i k) hc ℓ₀ i hδ hr_sep hz'' hw]
      simp only [Function.update_self, Function.update_idem]
  let truncIdx : ℕ → Fin d → ℕ := fun n ℓ ↦ if ℓ.1 < n then m ℓ else 0
  have hFold : ∀ (n : ℕ) (hn : n ≤ d),
      ∀ z'' ∈ closedCuboid c, ∀ w ∈ U,
        Fin.foldl n (fun h (j : Fin n) ↦
          (coordDeriv ⟨j.1, j.2.trans_le hn⟩)^[m ⟨j.1, j.2.trans_le hn⟩] h)
          (cuboidMellinProdIntegral ν 0 c z'') w =
        cuboidMellinProdIntegral ν (truncIdx n) c z'' w := by
    intro n; induction n with
    | zero =>
      intro _ z'' _ w _; rw [show truncIdx 0 = 0 by ext ℓ; simp [truncIdx]]; rfl
    | succ n ih =>
      intro hn z'' hz'' w hw
      have hfold :
          Fin.foldl (n + 1) (fun h (j : Fin (n + 1)) ↦
            (coordDeriv ⟨j.1, j.2.trans_le hn⟩)^[m ⟨j.1, j.2.trans_le hn⟩] h)
            (cuboidMellinProdIntegral ν 0 c z'') =
          (coordDeriv ⟨n, hn⟩)^[m ⟨n, hn⟩]
            (Fin.foldl n (fun h (j : Fin n) ↦
              (coordDeriv ⟨j.1, j.2.trans_le (Nat.le_of_succ_le hn)⟩)^[m
                ⟨j.1, j.2.trans_le (Nat.le_of_succ_le hn)⟩] h)
              (cuboidMellinProdIntegral ν 0 c z'')) :=
        Fin.foldl_succ_last _ _
      rw [hfold, iterate_coordDeriv_congr_open hU_open ⟨n, hn⟩ (m ⟨n, hn⟩)
          (ih (Nat.le_of_succ_le hn) z'' hz'') w hw,
        hIterCoord (truncIdx n) ⟨n, hn⟩ (by simp [truncIdx]) (m ⟨n, hn⟩) z'' hz'' w hw]
      have hupd : Function.update (truncIdx n) ⟨n, hn⟩ (m ⟨n, hn⟩) = truncIdx (n + 1) := by
        ext ℓ; by_cases hℓ : ℓ = ⟨n, hn⟩
        · subst hℓ; simp [truncIdx]
        · have hne_val : ℓ.1 ≠ n := fun hv ↦ hℓ (Fin.ext hv)
          rw [Function.update_of_ne hℓ]; simp only [truncIdx]
          simp [show (ℓ.1 < n) ↔ (ℓ.1 < n + 1) by omega]
      rw [hupd]
  have hPointwise : ∀ z'' ∈ closedCuboid c,
      multiCoordDeriv m (fun w ↦ ∫ z' in closedCuboid c, ‖w + z' - z''‖ ^ (-ν)) r =
        pref * cuboidMellinProdIntegral ν m c z'' r := fun z'' hz'' ↦ by
    rw [multiCoordDeriv_congr_open hU_open m (hBase z'' hz'') r hr_mem, multiCoordDeriv_const_mul]
    have htd : truncIdx d = m := by ext ℓ; simp [truncIdx, ℓ.2]
    have hf := hFold d le_rfl z'' hz'' r hr_mem
    have heq_fold : multiCoordDeriv m (cuboidMellinProdIntegral ν 0 c z'') r =
        Fin.foldl d (fun h (j : Fin d) ↦
          (coordDeriv ⟨j.1, j.2.trans_le le_rfl⟩)^[m ⟨j.1, j.2.trans_le le_rfl⟩] h)
          (cuboidMellinProdIntegral ν 0 c z'') r := rfl
    exact congrArg (pref * ·)
      (heq_fold.trans (hf.trans (congrArg (cuboidMellinProdIntegral ν · c z'' r) htd)))
  rw [interactionSummand_eq_translated,
    setIntegral_congr_fun (isCompact_closedCuboid c).isClosed.measurableSet hPointwise,
    integral_const_mul]
  let η : ℝ := δ / 2
  rcases exists_dominating_bound_cuboidMellinProdIntegrand hν m hc ℓ₀ (by positivity : 0 < η) with
    ⟨B, hB_int, hB⟩
  have hr_sep_z'' : ∀ z'' ∈ closedCuboid c,
      ∀ r'' ∈ Icc (-c ℓ₀ / 2) (c ℓ₀ / 2), η ≤ |r.ofLp ℓ₀ - z''.ofLp ℓ₀ - r''| := by
    intro z'' hz'' r'' hr''
    have hz''_ℓ₀ := mem_Icc.mp (mem_closedCuboid.mp hz'' ℓ₀); rw [mem_Icc] at hr''
    have hcz : |z''.ofLp ℓ₀ + r''| ≤ c ℓ₀ := by rw [abs_le]; constructor <;> linarith
    have ht1 := abs_add_le (r.ofLp ℓ₀ - z''.ofLp ℓ₀ - r'') (z''.ofLp ℓ₀ + r'')
    rw [show r.ofLp ℓ₀ - z''.ofLp ℓ₀ - r'' + (z''.ofLp ℓ₀ + r'') = r.ofLp ℓ₀ by ring] at ht1
    simp only [η]; linarith
  have hJointInt : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ cuboidMellinProdIntegrand ν m c p.1 r p.2)
      ((volume.restrict (closedCuboid c)).prod (volume.restrict (Ioi 0))) := by
    have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
        (volume.restrict (closedCuboid c)) :=
      (continuousOn_const.integrableOn_compact (isCompact_closedCuboid c))
    have hDom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (1 : ℝ) * B p.2)
        ((volume.restrict (closedCuboid c)).prod (volume.restrict (Ioi 0))) :=
      h1.mul_prod hB_int
    have hMeas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ cuboidMellinProdIntegrand ν m c p.1 r p.2)
        ((volume.restrict (closedCuboid c)).prod (volume.restrict (Ioi 0))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_
        ((isCompact_closedCuboid c).isClosed.measurableSet.prod measurableSet_Ioi)
      intro ⟨z₀, t₀⟩ ⟨_, ht₀⟩; have ht0 : 0 < t₀ := ht₀
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.mul (ContinuousAt.rpow_const continuousAt_snd (Or.inl ht0.ne'))
        (tendsto_finsetProd Finset.univ fun ℓ _ ↦ ?_)
      have hc_dm1 : Continuous (deriv^[m ℓ + 1] cuboidErfKernel) :=
        (contDiff_cuboidErfKernel.iterate_deriv (m ℓ + 1)).continuous
      have hloc : ∀ᶠ p : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (z₀, t₀),
          (deriv^[m ℓ] (cuboidInnerGauss p.2 (c ℓ))) (r.ofLp ℓ - p.1.ofLp ℓ) =
            p.2 * p.2 ^ (-(m ℓ : ℤ)) *
              ((deriv^[m ℓ + 1] cuboidErfKernel) ((r.ofLp ℓ - p.1.ofLp ℓ + c ℓ / 2) / p.2) -
                (deriv^[m ℓ + 1] cuboidErfKernel) ((r.ofLp ℓ - p.1.ofLp ℓ - c ℓ / 2) / p.2)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht0] with p hp
        rw [iterated_deriv_cuboidInnerGauss (m ℓ) hp (c ℓ)]
      refine ContinuousAt.congr ?_ (EventuallyEq.symm hloc)
      have hnum1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          r.ofLp ℓ - p.1.ofLp ℓ + c ℓ / 2) (z₀, t₀) := by fun_prop
      have hnum2 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          r.ofLp ℓ - p.1.ofLp ℓ - c ℓ / 2) (z₀, t₀) := by fun_prop
      exact (continuousAt_snd.mul (continuousAt_snd.zpow₀ _
        (Or.inl ht0.ne'))).mul
        ((hc_dm1.continuousAt.comp (hnum1.div continuousAt_snd ht0.ne')).sub
          (hc_dm1.continuousAt.comp (hnum2.div continuousAt_snd ht0.ne')))
    refine hDom.mono hMeas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
      ((isCompact_closedCuboid c).isClosed.measurableSet.prod measurableSet_Ioi)] with p hp
    rw [Real.norm_eq_abs, one_mul]
    exact (hB p.1 hp.1 r (hr_sep_z'' p.1 hp.1) p.2 hp.2).trans (le_abs_self _)
  rw [show (∫ z'' in closedCuboid c, cuboidMellinProdIntegral ν m c z'' r) =
      ∫ t in Ioi (0 : ℝ), ∫ z'' in closedCuboid c, cuboidMellinProdIntegrand ν m c z'' r t from
    integral_integral_swap hJointInt]
  have hInnerZ : ∀ t ∈ Ioi (0 : ℝ),
      (∫ z'' in closedCuboid c, cuboidMellinProdIntegrand ν m c z'' r t) =
        (∏ ℓ, c ℓ ^ 2) * (t ^ (-ν - 1) * ∏ ℓ, cuboidPsi (m ℓ) (r.ofLp ℓ) t (c ℓ)) := by
    intro t _; simp only [cuboidMellinProdIntegrand]
    rw [integral_const_mul, setIntegral_closedCuboid_prod c
      (fun ℓ u ↦ (deriv^[m ℓ] (cuboidInnerGauss t (c ℓ))) (r.ofLp ℓ - u))]
    have hEach : ∀ ℓ : Fin d,
        (∫ u in Icc (-c ℓ / 2) (c ℓ / 2),
            (deriv^[m ℓ] (cuboidInnerGauss t (c ℓ))) (r.ofLp ℓ - u)) =
          c ℓ ^ 2 * cuboidPsi (m ℓ) (r.ofLp ℓ) t (c ℓ) := fun ℓ ↦ by
      have hc0 : c ℓ ≠ 0 := (hc ℓ).ne'; have hle : -c ℓ / 2 ≤ c ℓ / 2 := by linarith [hc ℓ]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
      have hneg := intervalIntegral.integral_comp_neg (a := -c ℓ / 2) (b := c ℓ / 2)
        (fun r' : ℝ ↦ (deriv^[m ℓ] (cuboidInnerGauss t (c ℓ))) (r.ofLp ℓ + r'))
      rw [show -(-c ℓ / 2) = c ℓ / 2 by ring, show -(c ℓ / 2) = -c ℓ / 2 by ring] at hneg
      have hsub_eq :
          (∫ u in (-c ℓ / 2)..(c ℓ / 2),
              (deriv^[m ℓ] (cuboidInnerGauss t (c ℓ))) (r.ofLp ℓ - u)) =
            ∫ r' in (-c ℓ / 2)..(c ℓ / 2),
              (deriv^[m ℓ] (cuboidInnerGauss t (c ℓ))) (r.ofLp ℓ + r') := by
        rw [← hneg]
        exact intervalIntegral.integral_congr fun u _ ↦ by ring_nf
      rw [hsub_eq, cuboidPsi_def]
      change ∫ r' in (-c ℓ / 2)..(c ℓ / 2),
          (deriv^[m ℓ] (cuboidInnerGauss t (c ℓ))) (r.ofLp ℓ + r') =
        c ℓ ^ 2 * ((1 / c ℓ ^ 2) * ∫ r' in (-c ℓ / 2)..(c ℓ / 2),
          (deriv^[m ℓ] (cuboidInnerGauss t (c ℓ))) (r.ofLp ℓ + r'))
      field_simp
    simp_rw [hEach, Finset.prod_mul_distrib]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hInnerZ, integral_const_mul]
  simp only [pref]; ring

/-- Specialization of `Papers.«arxiv-2509.26274».interactionSummand_closedCuboid_eq_mellin` to the
micromagnetic Coulomb exponent $\nu = 1$, where $\pi^{1/2} / \Gamma(1/2) = 1$. -/
theorem interactionSummand_one_closedCuboid_eq_mellin {d : ℕ}
    (m : Fin d → ℕ) {c : Fin d → ℝ} (hc : ∀ ℓ, 0 < c ℓ)
    {r : EuclideanSpace ℝ (Fin d)}
    (hr : ∀ z' ∈ closedCuboid c, ∀ z'' ∈ closedCuboid c, r + z' - z'' ≠ 0) :
    interactionSummand 1 m (closedCuboid c) r =
      2 * (∏ ℓ, c ℓ ^ 2) *
        ∫ t in Set.Ioi (0 : ℝ),
          t ^ (-(1 : ℝ) - 1) * ∏ ℓ, cuboidPsi (m ℓ) (r.ofLp ℓ) t (c ℓ) := by
  rw [interactionSummand_closedCuboid_eq_mellin zero_lt_one m hc hr]
  have hpi : Real.pi ^ ((1 : ℝ) / 2) / Real.Gamma ((1 : ℝ) / 2) = 1 := by
    rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
      div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [hpi, one_mul]

/-! #### Non-Unit Prefactor Witness at $\nu = 2$ -/

/-- For $d = 1$, $c = (1)$, and $r = (2)$, every difference $r + z' - z''$ with
$z', z'' \in [-1/2, 1/2]$ is nonzero. -/
theorem cuboidShiftTwo_add_sub_ne_zero :
    ∀ z' ∈ closedCuboid (![1] : Fin 1 → ℝ),
      ∀ z'' ∈ closedCuboid (![1] : Fin 1 → ℝ),
        WithLp.toLp 2 (![2] : Fin 1 → ℝ) + z' - z'' ≠ 0 := by
  intro z' hz' z'' hz'' h0
  have h00 : (WithLp.toLp 2 (![2] : Fin 1 → ℝ) + z' - z'').ofLp 0 = 0 := by rw [h0]; rfl
  have hz'0 := mem_Icc.mp (mem_closedCuboid.mp hz' 0)
  have hz''0 := mem_Icc.mp (mem_closedCuboid.mp hz'' 0)
  simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.cons_val_zero] at h00 hz'0 hz''0; linarith

/-- Equivalently, the shift $r = (2)$ does not belong to the Minkowski difference
$\mathrm{closedCuboid}\,(1) - \mathrm{closedCuboid}\,(1)$. -/
theorem cuboidShiftTwo_notMem_sub :
    WithLp.toLp 2 (![2] : Fin 1 → ℝ) ∉
      closedCuboid (![1] : Fin 1 → ℝ) - closedCuboid (![1] : Fin 1 → ℝ) := by
  rintro ⟨z'', hz'', z', hz', heq⟩
  refine cuboidShiftTwo_add_sub_ne_zero z' hz' z'' hz'' ?_
  ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp i) heq
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at hi ⊢; linarith

private lemma interactionSummand_two_shiftTwo_pos :
    0 < interactionSummand 2 ![0] (closedCuboid (![1] : Fin 1 → ℝ))
      (WithLp.toLp 2 (![2] : Fin 1 → ℝ)) := by
  let Ω := closedCuboid (![1] : Fin 1 → ℝ)
  let r₀ := WithLp.toLp 2 (![2] : Fin 1 → ℝ)
  rw [interactionSummand_eq_translated, show (![0] : Fin 1 → ℕ) = 0 by ext i; fin_cases i; rfl]
  simp only [multiCoordDeriv_zero]
  have hΩ_comp : IsCompact Ω := isCompact_closedCuboid _
  have hΩ_meas : MeasurableSet Ω := hΩ_comp.isClosed.measurableSet
  have hLowerPt : ∀ z' ∈ Ω, ∀ z'' ∈ Ω, (1 / 9 : ℝ) ≤ ‖r₀ + z' - z''‖ ^ (-(2 : ℝ)) := by
    intro z' hz' z'' hz''
    have hz'0 := mem_Icc.mp (mem_closedCuboid.mp hz' 0)
    have hz''0 := mem_Icc.mp (mem_closedCuboid.mp hz'' 0)
    simp only [Matrix.cons_val_zero] at hz'0 hz''0
    have hnorm_eq : ‖r₀ + z' - z''‖ = |2 + z'.ofLp 0 - z''.ofLp 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      simp [r₀]
    have hge1 : 1 ≤ ‖r₀ + z' - z''‖ := by rw [hnorm_eq, abs_of_pos (by linarith)]; linarith
    have hle3 : ‖r₀ + z' - z''‖ ≤ 3 := by rw [hnorm_eq, abs_of_pos (by linarith)]; linarith
    rw [Real.rpow_neg (by linarith), Real.rpow_two, show (1 / 9 : ℝ) = (3 ^ 2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hle3 2)
  have hVol : volume.real Ω = 1 := by
    have h1 : ∫ _ in Ω, (1 : ℝ) = 1 := by
      have hprod1 : (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) =
          fun r ↦ ∏ _ : Fin 1, (1 : ℝ) := by ext r; simp
      rw [hprod1, setIntegral_closedCuboid_prod (![1] : Fin 1 → ℝ) (fun _ _ ↦ (1 : ℝ)),
        Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      norm_num
    simpa using h1
  have hInnerGe : ∀ z'' ∈ Ω, (1 / 9 : ℝ) ≤ ∫ z' in Ω, ‖r₀ + z' - z''‖ ^ (-(2 : ℝ)) := by
    intro z'' hz''
    have hInt : IntegrableOn (fun z' ↦ ‖r₀ + z' - z''‖ ^ (-(2 : ℝ))) Ω := by
      refine ContinuousOn.integrableOn_compact hΩ_comp ?_
      refine ContinuousOn.rpow_const (by fun_prop) fun z' hz' ↦ Or.inl ?_
      have hle := hLowerPt z' hz' z'' hz''; intro h0; rw [h0] at hle; norm_num at hle
    simpa [hVol] using setIntegral_mono_on (continuousOn_const.integrableOn_compact hΩ_comp) hInt
      hΩ_meas fun z' hz' ↦ hLowerPt z' hz' z'' hz''
  have hOuterInt : IntegrableOn (fun z'' ↦ ∫ z' in Ω, ‖r₀ + z' - z''‖ ^ (-(2 : ℝ))) Ω := by
    have hJoint : IntegrableOn
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ‖r₀ + p.2 - p.1‖ ^ (-(2 : ℝ))) (Ω ×ˢ Ω) := by
      refine ContinuousOn.integrableOn_compact (hΩ_comp.prod hΩ_comp) ?_
      refine ContinuousOn.rpow_const (by fun_prop) fun p hp ↦ Or.inl ?_
      have hle := hLowerPt p.2 hp.2 p.1 hp.1; intro h0; rw [h0] at hle; norm_num at hle
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hJoint
    exact hJoint.integral_prod_left
  have h2 : (1 / 9 : ℝ) ≤ ∫ z'' in Ω, ∫ z' in Ω, ‖r₀ + z' - z''‖ ^ (-(2 : ℝ)) := by
    simpa [hVol] using setIntegral_mono_on (continuousOn_const.integrableOn_compact hΩ_comp)
      hOuterInt hΩ_meas hInnerGe
  linarith

/-- At $d = 1$, $c = (1)$, $m = (0)$, $r = (2)$, and $\nu = 2$, the cuboid interaction summand
equals $\pi$ times the unprefactored Mellin-Gaussian integral. -/
theorem interactionSummand_two_eq_pi_mul_unprefactored :
    interactionSummand 2 ![0] (closedCuboid (![1] : Fin 1 → ℝ))
      (WithLp.toLp 2 (![2] : Fin 1 → ℝ)) =
      Real.pi *
        (2 * (∏ ℓ : Fin 1, (![1] : Fin 1 → ℝ) ℓ ^ 2) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (-(2 : ℝ) - 1) * cuboidPsi 0 2 t 1) := by
  have hc : ∀ ℓ : Fin 1, 0 < (![1] : Fin 1 → ℝ) ℓ := fun ℓ ↦ by fin_cases ℓ; norm_num
  rw [interactionSummand_closedCuboid_eq_mellin (by norm_num : (0 : ℝ) < 2) ![0] hc
    cuboidShiftTwo_add_sub_ne_zero]
  have hpref : Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2) = Real.pi := by
    rw [div_self two_ne_zero, Real.rpow_one, Real.Gamma_one, div_one]
  rw [hpref]; simp only [Fin.prod_univ_one, Matrix.cons_val_zero]; ring

/-- The unprefactored Mellin-Gaussian integral at $d = 1$, $c = (1)$, $m = (0)$, $r = (2)$, and
$\nu = 2$ is strictly positive. -/
theorem unprefactoredCuboidMellin_two_pos :
    0 < 2 * (∏ ℓ : Fin 1, (![1] : Fin 1 → ℝ) ℓ ^ 2) *
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(2 : ℝ) - 1) * cuboidPsi 0 2 t 1 := by
  have hpos := interactionSummand_two_shiftTwo_pos
  rw [interactionSummand_two_eq_pi_mul_unprefactored] at hpos
  exact pos_of_mul_pos_right hpos Real.pi_pos.le

/-- At $d = 1$, $c = (1)$, $m = (0)$, $r = (2)$, and $\nu = 2$, the true cuboid summand
$S^{(0)}(2)$ is strictly unequal to the unprefactored Mellin-Gaussian integral because the
prefactor $\pi^{\nu/2}/\Gamma(\nu/2) = \pi \ne 1$ cannot be omitted for $\nu \ne 1$. -/
theorem interactionSummand_two_ne_unprefactored :
    interactionSummand 2 ![0] (closedCuboid (![1] : Fin 1 → ℝ))
      (WithLp.toLp 2 (![2] : Fin 1 → ℝ)) ≠
      2 * (∏ ℓ : Fin 1, (![1] : Fin 1 → ℝ) ℓ ^ 2) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-(2 : ℝ) - 1) * cuboidPsi 0 2 t 1 := by
  have hpos := unprefactoredCuboidMellin_two_pos
  have hpi_gt : 1 < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  rw [interactionSummand_two_eq_pi_mul_unprefactored]
  intro heq; nlinarith

end Papers.arxiv_2509_26274
