module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley J. M. Ridgway, Mohit P. Dalwadi,
   Philip Pearce, S. Jonathan Chapman, "A Weakly Nonlinear Theory for Pattern Formation in
   Structured Models with Localized Solutions", arXiv:2510.20781,
   https://arxiv.org/abs/2510.20781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20781.LinearStability

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Concrete Quorum-Sensing Motility Law and Michaelis–Menten Kinetics

This module formalizes the concrete quorum-sensing motility law $\mathcal{D}(u)$ and
Michaelis–Menten positive-feedback reaction kinetics $g(c)$ from Section 5 of Ridgway, Dalwadi,
Pearce, and Chapman (`arXiv:2510.20781v1`) under standard Lean axioms. It proves global smoothness
and positivity of $\mathcal{D}(u)$, evaluates its Taylor jet at $u = u^*$, establishes derivative
signs for $g(c)$, proves existence and uniqueness of the positive spatially homogeneous steady
state $(c^*, u^*)$, and deduces unconditional uniform ($k = 0$) linear stability.

## Main declarations

- `Papers.arxiv_2510_20781.concreteDiffusivity`,
  `Papers.arxiv_2510_20781.concreteDiffusivityJet`,
  `Papers.arxiv_2510_20781.concreteDiffusivity_self`,
  `Papers.arxiv_2510_20781.contDiff_concreteDiffusivity`,
  `Papers.arxiv_2510_20781.concreteDiffusivity_pos`,
  `Papers.arxiv_2510_20781.concreteDiffusivity_jet_eq`:
  hyperbolic-tangent motility $\mathcal{D}(u)$, global positivity, smoothness, and exact Taylor jet
  at $u = u^*$.
- `Papers.arxiv_2510_20781.mmKinetics`,
  `Papers.arxiv_2510_20781.contDiffOn_mmKinetics`,
  `Papers.arxiv_2510_20781.mmKinetics_bounds`,
  `Papers.arxiv_2510_20781.mmKinetics_derivs`,
  `Papers.arxiv_2510_20781.mmKinetics_deriv_signs`,
  `Papers.arxiv_2510_20781.exists_pos_steadyState_mmKinetics`,
  `Papers.arxiv_2510_20781.mmKinetics_steadyState_unique`,
  `Papers.arxiv_2510_20781.mmKinetics_uniform_stable`:
  Michaelis–Menten production kinetics $g(c) = a + V c / (K + c)$, derivative signs, unique
  positive steady state $(c^*, u^*)$, and unconditional uniform ($k = 0$) linear stability.

## Source correspondence

- Section 5 (`main.tex`, lines 641–650):
  Eq. (5.1a), and assumption Eq. (4.3)
  (line 649).

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set

namespace Papers.arxiv_2510_20781

/-! ### Part 1: Concrete Hyperbolic-Tangent Motility $\mathcal{D}(u)$ -/

/-- Concrete hyperbolic-tangent cell motility:
$\mathcal{D}(u) = \mathcal{D}_* - (\mathcal{D}_* - \mathcal{D}_\infty)
\tanh\!\left(-\frac{\mathcal{D}_*'}{\mathcal{D}_* - \mathcal{D}_\infty}(u - u^*)\right)$. -/
def concreteDiffusivity (DStar DInf DStar' uStar u : ℝ) : ℝ :=
  DStar - (DStar - DInf) * Real.tanh (-(DStar' / (DStar - DInf)) * (u - uStar))

/-- Defining formula for `concreteDiffusivity`. -/
theorem concreteDiffusivity_def (DStar DInf DStar' uStar u : ℝ) :
    concreteDiffusivity DStar DInf DStar' uStar u =
      DStar - (DStar - DInf) * Real.tanh (-(DStar' / (DStar - DInf)) * (u - uStar)) := by rfl

@[simp, grind =]
theorem concreteDiffusivity_apply (DStar DInf DStar' uStar u : ℝ) :
    concreteDiffusivity DStar DInf DStar' uStar u =
      DStar - (DStar - DInf) * Real.tanh (-(DStar' / (DStar - DInf)) * (u - uStar)) := by rfl

/-- Exact Taylor jet $\mathcal{D}_0^{(m)}(u^*)$ ($m \le 3$) of `concreteDiffusivity` at
$u = u^*$: $(\mathcal{D}_*, \mathcal{D}_*', 0,
-2 (\mathcal{D}_*')^3 / (\mathcal{D}_* - \mathcal{D}_\infty)^2)$. -/
def concreteDiffusivityJet (DStar DInf DStar' : ℝ) : ℕ → ℝ
  | 0 => DStar
  | 1 => DStar'
  | 2 => 0
  | 3 => -2 * DStar' ^ 3 / (DStar - DInf) ^ 2
  | _ + 4 => 0

@[simp, grind =]
theorem concreteDiffusivityJet_zero (DStar DInf DStar' : ℝ) :
    concreteDiffusivityJet DStar DInf DStar' 0 = DStar := by rfl

@[simp, grind =]
theorem concreteDiffusivityJet_one (DStar DInf DStar' : ℝ) :
    concreteDiffusivityJet DStar DInf DStar' 1 = DStar' := by rfl

@[simp, grind =]
theorem concreteDiffusivityJet_two (DStar DInf DStar' : ℝ) :
    concreteDiffusivityJet DStar DInf DStar' 2 = 0 := by rfl

@[simp, grind =]
theorem concreteDiffusivityJet_three (DStar DInf DStar' : ℝ) :
    concreteDiffusivityJet DStar DInf DStar' 3 = -2 * DStar' ^ 3 / (DStar - DInf) ^ 2 := by rfl

/-- Value of `concreteDiffusivity` at $u = u^*$, verifying $d(u^*) = 0$. -/
theorem concreteDiffusivity_self (DStar DInf DStar' uStar : ℝ) :
    concreteDiffusivity DStar DInf DStar' uStar uStar = DStar := by
  simp

/-- Smoothness (`ContDiff ℝ ⊤`) of `concreteDiffusivity` on $\mathbb{R}$. -/
theorem contDiff_concreteDiffusivity (DStar DInf DStar' uStar : ℝ) :
    ContDiff ℝ ⊤ (concreteDiffusivity DStar DInf DStar' uStar) := by
  rw [show concreteDiffusivity DStar DInf DStar' uStar = fun u ↦
      DStar - (DStar - DInf) * Real.tanh (-(DStar' / (DStar - DInf)) * (u - uStar)) from rfl]
  exact contDiff_const.sub (contDiff_const.mul
    (Real.contDiff_tanh.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

/-- Strict positivity and global bounds $\mathcal{D}_\infty < \mathcal{D}(u) <
2 \mathcal{D}_* - \mathcal{D}_\infty$ for $0 < \mathcal{D}_\infty < \mathcal{D}_*$. -/
theorem concreteDiffusivity_pos {DStar DInf : ℝ} (DStar' uStar u : ℝ)
    (hDInf : 0 < DInf) (hlt : DInf < DStar) :
    0 < concreteDiffusivity DStar DInf DStar' uStar u ∧
      DInf < concreteDiffusivity DStar DInf DStar' uStar u ∧
      concreteDiffusivity DStar DInf DStar' uStar u < 2 * DStar - DInf := by
  let w : ℝ := -(DStar' / (DStar - DInf)) * (u - uStar)
  have hsq := Real.one_sub_tanh_sq w
  have hc : 0 < 1 / Real.cosh w ^ 2 := by positivity
  have h1 : Real.tanh w < 1 := by nlinarith
  have h2 : -1 < Real.tanh w := by nlinarith
  have hdiff : 0 < DStar - DInf := sub_pos.mpr hlt
  rw [concreteDiffusivity_apply]
  change 0 < DStar - (DStar - DInf) * Real.tanh w ∧
    DInf < DStar - (DStar - DInf) * Real.tanh w ∧
    DStar - (DStar - DInf) * Real.tanh w < 2 * DStar - DInf
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Exact first, second, and third derivatives of `concreteDiffusivity` at $u = u^*$ when
$\mathcal{D}_* \neq \mathcal{D}_\infty$, matching `concreteDiffusivityJet`. -/
theorem concreteDiffusivity_jet_eq {DStar DInf : ℝ} (DStar' uStar : ℝ) (hdiff : DStar ≠ DInf) :
    deriv (concreteDiffusivity DStar DInf DStar' uStar) uStar =
        concreteDiffusivityJet DStar DInf DStar' 1 ∧
      iteratedDeriv 2 (concreteDiffusivity DStar DInf DStar' uStar) uStar =
        concreteDiffusivityJet DStar DInf DStar' 2 ∧
      iteratedDeriv 3 (concreteDiffusivity DStar DInf DStar' uStar) uStar =
        concreteDiffusivityJet DStar DInf DStar' 3 := by
  let κ : ℝ := -(DStar' / (DStar - DInf))
  let w : ℝ → ℝ := fun u ↦ κ * (u - uStar)
  have hw : ∀ u : ℝ, HasDerivAt w κ u := fun u ↦ by
    simpa using ((hasDerivAt_id' u).sub_const uStar).const_mul κ
  have htanh : ∀ u : ℝ, HasDerivAt (fun y ↦ Real.tanh (w y)) ((1 - Real.tanh (w u) ^ 2) * κ) u :=
    fun u ↦ ((Real.hasDerivAt_tanh (w u)).comp u (hw u)).congr_deriv
      (by rw [← Real.one_sub_tanh_sq])
  have h1 : ∀ u : ℝ, HasDerivAt (concreteDiffusivity DStar DInf DStar' uStar)
      (-(DStar - DInf) * κ * (1 - Real.tanh (w u) ^ 2)) u := fun u ↦
    ((hasDerivAt_const u DStar).fun_sub ((htanh u).const_mul (DStar - DInf))).congr_deriv
      (by ring)
  have hd1_fn : deriv (concreteDiffusivity DStar DInf DStar' uStar) =
      fun u ↦ -(DStar - DInf) * κ * (1 - Real.tanh (w u) ^ 2) := funext fun u ↦ (h1 u).deriv
  have h1m : ∀ u : ℝ, HasDerivAt (fun y ↦ 1 - Real.tanh (w y) ^ 2)
      (-2 * Real.tanh (w u) * (1 - Real.tanh (w u) ^ 2) * κ) u := fun u ↦ by
    have hp := (htanh u).pow 2
    exact ((hasDerivAt_const u (1 : ℝ)).fun_sub hp).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have h2 : ∀ u : ℝ, HasDerivAt (deriv (concreteDiffusivity DStar DInf DStar' uStar))
      (2 * (DStar - DInf) * κ ^ 2 * Real.tanh (w u) * (1 - Real.tanh (w u) ^ 2)) u := fun u ↦ by
    rw [hd1_fn]; exact ((h1m u).const_mul (-(DStar - DInf) * κ)).congr_deriv (by ring)
  have hd2_fn : iteratedDeriv 2 (concreteDiffusivity DStar DInf DStar' uStar) =
      fun u ↦ 2 * (DStar - DInf) * κ ^ 2 * Real.tanh (w u) * (1 - Real.tanh (w u) ^ 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact funext fun u ↦ (h2 u).deriv
  have h3_uStar : HasDerivAt (iteratedDeriv 2 (concreteDiffusivity DStar DInf DStar' uStar))
      (2 * (DStar - DInf) * κ ^ 3) uStar := by
    rw [hd2_fn]
    have hm := ((htanh uStar).const_mul (2 * (DStar - DInf) * κ ^ 2)).fun_mul (h1m uStar)
    refine hm.congr_deriv ?_
    simp only [w, sub_self, mul_zero, Real.tanh_zero]
    ring
  have hκ_ne : DStar - DInf ≠ 0 := sub_ne_zero.mpr hdiff
  refine ⟨?_, ?_, ?_⟩
  · rw [hd1_fn, concreteDiffusivityJet_one]
    simp only [w, sub_self, mul_zero, Real.tanh_zero, κ]
    field_simp [hκ_ne]; ring
  · rw [hd2_fn, concreteDiffusivityJet_two]
    simp only [w, sub_self, mul_zero, Real.tanh_zero]; ring
  · rw [iteratedDeriv_succ, h3_uStar.deriv, concreteDiffusivityJet_three]
    dsimp only [κ]; field_simp [hκ_ne]

/-! ### Part 2: Michaelis–Menten Kinetics $g(c)$, Steady-State Uniqueness, and Stability -/

/-- Michaelis–Menten positive-feedback autoinducer production kinetics:
$g(c) = a + \frac{V c}{K + c}$. -/
def mmKinetics (a V K c : ℝ) : ℝ := a + V * c / (K + c)

/-- Defining formula for `mmKinetics`. -/
theorem mmKinetics_def (a V K c : ℝ) : mmKinetics a V K c = a + V * c / (K + c) := by rfl

@[simp, grind =]
theorem mmKinetics_apply (a V K c : ℝ) : mmKinetics a V K c = a + V * c / (K + c) := by rfl

/-- Value of `mmKinetics` at $c = 0$: $g(0) = a$. -/
theorem mmKinetics_zero (a V K : ℝ) : mmKinetics a V K 0 = a := by simp

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `mmKinetics` on $[0, \infty)$ for $K > 0$. -/
theorem contDiffOn_mmKinetics (a V : ℝ) {K : ℝ} (hK : 0 < K) :
    ContDiffOn ℝ ⊤ (mmKinetics a V K) (Ici (0 : ℝ)) := by
  rw [show mmKinetics a V K = fun c ↦ a + V * c / (K + c) from rfl]
  refine contDiffOn_const.add ((contDiffOn_const.mul contDiffOn_id).div
    (contDiffOn_const.add contDiffOn_id) fun c (hc : 0 ≤ c) ↦ ?_)
  linarith

/-- Nonnegativity and global upper bound $a \le g(c) \le a + V$ on $[0, \infty)$ for
$a, V, K > 0$. -/
theorem mmKinetics_bounds {a V K c : ℝ} (ha : 0 < a) (hV : 0 < V) (hK : 0 < K) (hc : 0 ≤ c) :
    a ≤ mmKinetics a V K c ∧ mmKinetics a V K c ≤ a + V ∧ 0 < mmKinetics a V K c := by
  have hKc : 0 < K + c := by linarith
  have h1 : 0 ≤ V * c / (K + c) := div_nonneg (mul_nonneg hV.le hc) hKc.le
  have h2 : V * c / (K + c) ≤ V := (div_le_iff₀ hKc).mpr (by nlinarith)
  rw [mmKinetics_apply]; refine ⟨by linarith, by linarith, by linarith⟩

/-- Exact first, second, and third derivatives of `mmKinetics` for $K + c > 0$. -/
theorem mmKinetics_derivs (a V : ℝ) {K c : ℝ} (hKc : 0 < K + c) :
    deriv (mmKinetics a V K) c = V * K / (K + c) ^ 2 ∧
      iteratedDeriv 2 (mmKinetics a V K) c = -2 * V * K / (K + c) ^ 3 ∧
      iteratedDeriv 3 (mmKinetics a V K) c = 6 * V * K / (K + c) ^ 4 := by
  have hopen : IsOpen (Ioi (-K)) := isOpen_Ioi
  have hmem : c ∈ Ioi (-K) := by simp only [mem_Ioi]; linarith
  have heq : EqOn (mmKinetics a V K) (fun y ↦ a + V - V * K * (K + y)⁻¹) (Ioi (-K)) :=
    fun y (hy : -K < y) ↦ by
      have hKy : K + y ≠ 0 := by linarith
      rw [mmKinetics_apply]; field_simp [hKy]; ring
  have hinv : ∀ y ∈ Ioi (-K), HasDerivAt (fun z ↦ (K + z)⁻¹) (-(1 / (K + y) ^ 2)) y :=
    fun y (hy : -K < y) ↦ by
      have hKy : K + y ≠ 0 := by linarith
      have hc1 : HasDerivAt (fun z : ℝ ↦ K + z) 1 y := by
        simpa using (hasDerivAt_id' y).const_add K
      exact (hc1.inv hKy).congr_deriv (by ring)
  have hd1_on : ∀ y ∈ Ioi (-K), HasDerivAt (mmKinetics a V K) (V * K / (K + y) ^ 2) y :=
    fun y hy ↦ by
      have h : HasDerivAt (fun z ↦ a + V - V * K * (K + z)⁻¹) (V * K / (K + y) ^ 2) y :=
        ((hasDerivAt_const y (a + V)).fun_sub ((hinv y hy).const_mul (V * K))).congr_deriv
          (by ring)
      exact h.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (hopen.mem_nhds hy))
  have hd1_eq : EqOn (deriv (mmKinetics a V K)) (fun y ↦ V * K * (K + y)⁻¹ ^ 2) (Ioi (-K)) :=
    fun y hy ↦ by rw [(hd1_on y hy).deriv, div_eq_mul_inv, ← inv_pow]
  have hd2_on : ∀ y ∈ Ioi (-K),
      HasDerivAt (deriv (mmKinetics a V K)) (-2 * V * K / (K + y) ^ 3) y := fun y hy ↦ by
    have hp := (hinv y hy).pow 2
    have h : HasDerivAt (fun z ↦ V * K * (K + z)⁻¹ ^ 2) (-2 * V * K / (K + y) ^ 3) y :=
      (hp.const_mul (V * K)).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, one_div, ← inv_pow]
        rw [show V * K * (2 * (K + y)⁻¹ * -(K + y)⁻¹ ^ 2) = -2 * V * K * (K + y)⁻¹ ^ 3 by ring,
          inv_pow, ← div_eq_mul_inv])
    exact h.congr_of_eventuallyEq (hd1_eq.eventuallyEq_of_mem (hopen.mem_nhds hy))
  have hd2_eq : EqOn (iteratedDeriv 2 (mmKinetics a V K))
      (fun y ↦ -2 * V * K * (K + y)⁻¹ ^ 3) (Ioi (-K)) := fun y hy ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hd2_on y hy).deriv, div_eq_mul_inv, ← inv_pow]
  have hd3_c : HasDerivAt (iteratedDeriv 2 (mmKinetics a V K)) (6 * V * K / (K + c) ^ 4) c := by
    have hp := (hinv c hmem).pow 3
    have h : HasDerivAt (fun z ↦ -2 * V * K * (K + z)⁻¹ ^ 3) (6 * V * K / (K + c) ^ 4) c :=
      (hp.const_mul (-2 * V * K)).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.reduceSub, one_div, ← inv_pow]
        rw [show -2 * V * K * (3 * (K + c)⁻¹ ^ 2 * -(K + c)⁻¹ ^ 2) =
            6 * V * K * (K + c)⁻¹ ^ 4 by ring,
          inv_pow, ← div_eq_mul_inv])
    exact h.congr_of_eventuallyEq (hd2_eq.eventuallyEq_of_mem (hopen.mem_nhds hmem))
  exact ⟨(hd1_on c hmem).deriv,
    by rw [iteratedDeriv_succ, iteratedDeriv_one, (hd2_on c hmem).deriv],
    by rw [iteratedDeriv_succ, hd3_c.deriv]⟩

/-- Strict derivative sign properties $g'(c) > 0$, $g''(c) < 0$, and $g'''(c) > 0$ for
$V, K > 0$ and $c \ge 0$. -/
theorem mmKinetics_deriv_signs (a : ℝ) {V K c : ℝ} (hV : 0 < V) (hK : 0 < K) (hc : 0 ≤ c) :
    0 < deriv (mmKinetics a V K) c ∧
      iteratedDeriv 2 (mmKinetics a V K) c < 0 ∧
      0 < iteratedDeriv 3 (mmKinetics a V K) c := by
  have hKc : 0 < K + c := by linarith
  obtain ⟨hd1, hd2, hd3⟩ := mmKinetics_derivs a V hKc
  rw [hd1, hd2, hd3]
  refine ⟨by positivity, div_neg_of_neg_of_pos (by nlinarith) (by positivity), by positivity⟩

/-- Existence of a positive spatially homogeneous steady state $(c^*, u^*)$ for `mmKinetics`. -/
theorem exists_pos_steadyState_mmKinetics {a V K lam beta alpha0 rhoStar : ℝ}
    (ha : 0 < a) (hV : 0 < V) (hK : 0 < K) (hlam : 0 < lam) (hbeta : 0 < beta)
    (halpha0 : 0 < alpha0) (hrhoStar : 0 < rhoStar) :
    ∃ cStar > 0, ∃ uStar > 0,
      mmKinetics a V K cStar - lam * uStar = 0 ∧ beta * cStar = alpha0 * uStar * rhoStar := by
  obtain ⟨cStar, hc, uStar, hu, hu_eq, hg_eq⟩ := exists_pos_steadyState_on_Ici
    (contDiffOn_mmKinetics a V hK).continuousOn (by simp [ha])
    ⟨a + V, fun c hc0 ↦ (mmKinetics_bounds ha hV hK hc0).2.1⟩ hlam hbeta halpha0 hrhoStar
  exact ⟨cStar, hc, uStar, hu,
    (steadyState_algebraic_iff hlam.ne' halpha0.ne' hrhoStar.ne').mpr ⟨hu_eq, hg_eq⟩⟩

/-- Uniqueness of the positive steady autoinducer concentration $c^* > 0$ solving
$g(c^*) = (\lambda \beta / (\alpha_0 \rho^*)) c^*$ for `mmKinetics`. -/
theorem mmKinetics_steadyState_unique {a V K lam beta alpha0 rhoStar c1 c2 : ℝ}
    (ha : 0 < a) (hK : 0 < K) (hlam : 0 < lam) (hbeta : 0 < beta)
    (halpha0 : 0 < alpha0) (hrhoStar : 0 < rhoStar) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (heq1 : mmKinetics a V K c1 = (lam * beta / (alpha0 * rhoStar)) * c1)
    (heq2 : mmKinetics a V K c2 = (lam * beta / (alpha0 * rhoStar)) * c2) :
    c1 = c2 := by
  let κ : ℝ := lam * beta / (alpha0 * rhoStar)
  have hκ : 0 < κ := by positivity
  have hKc1 : K + c1 ≠ 0 := by linarith
  have hKc2 : K + c2 ≠ 0 := by linarith
  have hq1 : a * (K + c1) + V * c1 = κ * c1 * (K + c1) := by
    rw [mmKinetics_apply] at heq1
    have h1 : V * c1 / (K + c1) = κ * c1 - a := by linarith
    have h2 : V * c1 = (κ * c1 - a) * (K + c1) := (div_eq_iff hKc1).mp h1
    rw [h2]; ring
  have hq2 : a * (K + c2) + V * c2 = κ * c2 * (K + c2) := by
    rw [mmKinetics_apply] at heq2
    have h1 : V * c2 / (K + c2) = κ * c2 - a := by linarith
    have h2 : V * c2 = (κ * c2 - a) * (K + c2) := (div_eq_iff hKc2).mp h1
    rw [h2]; ring
  by_contra hne
  have hsub : (a + V - κ * (K + c1 + c2)) * (c1 - c2) = 0 := by linear_combination hq1 - hq2
  have hlin : a + V = κ * (K + c1 + c2) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hne))
  have himp : a * K + κ * c1 * c2 = 0 := by
    linear_combination hq1 - c1 * hlin
  nlinarith [mul_pos ha hK, mul_pos (mul_pos hκ hc1) hc2]

/-- Automatic uniform ($k = 0$) linear stability of any positive steady state of `mmKinetics`:
$g'(c^*) < \lambda \beta / (\alpha_0 \rho^*)$ and all $k = 0$ eigenvalues have
$\mathrm{Re}(z) < 0$. -/
theorem mmKinetics_uniform_stable {a V K lam beta alpha0 rhoStar cStar : ℝ}
    (ha : 0 < a) (hV : 0 < V) (hK : 0 < K) (hlam : 0 < lam) (hbeta : 0 < beta)
    (halpha0 : 0 < alpha0) (hrhoStar : 0 < rhoStar) (hc : 0 < cStar)
    (heq : mmKinetics a V K cStar = (lam * beta / (alpha0 * rhoStar)) * cStar) :
    deriv (mmKinetics a V K) cStar < lam * beta / (alpha0 * rhoStar) ∧
      (∀ z : ℂ, (z + (beta : ℂ)) * (z + (lam : ℂ)) -
        (alpha0 * deriv (mmKinetics a V K) cStar * rhoStar : ℂ) = 0 → z.re < 0) := by
  let κ : ℝ := lam * beta / (alpha0 * rhoStar)
  have hKc : 0 < K + cStar := by linarith
  have hq : a * (K + cStar) + V * cStar = κ * cStar * (K + cStar) := by
    rw [mmKinetics_apply] at heq
    have h1 : V * cStar / (K + cStar) = κ * cStar - a := by linarith
    have h2 : V * cStar = (κ * cStar - a) * (K + cStar) := (div_eq_iff hKc.ne').mp h1
    rw [h2]; ring
  have hnum : 0 < cStar * (κ * (K + cStar) ^ 2 - V * K) := by
    have hid : cStar * (κ * (K + cStar) ^ 2 - V * K) =
        a * (K + cStar) ^ 2 + V * cStar ^ 2 := by linear_combination -(K + cStar) * hq
    rw [hid]; positivity
  have hsub : 0 < κ * (K + cStar) ^ 2 - V * K := pos_of_mul_pos_right hnum hc.le
  have hgp : deriv (mmKinetics a V K) cStar < κ := by
    rw [(mmKinetics_derivs a V hKc).1, div_lt_iff₀ (by positivity)]
    linarith
  exact ⟨hgp, (uniformStability_iff hbeta hlam halpha0 hrhoStar).mpr hgp⟩

end Papers.arxiv_2510_20781
