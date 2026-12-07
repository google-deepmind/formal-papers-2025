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

public import Papers.arxiv_2510_20781.ConcreteModel
public import Papers.arxiv_2510_20781.SecondHarmonicSignal
public import Papers.arxiv_2510_20781.SecondOrderHarmonic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Source-Errata Counterexamples for `arXiv:2510.20781v1`

This module formalizes under standard Lean axioms compiling standing-assumption counterexamples
refuting the three literal un-repaired equations in `main.tex`
(`arXiv:2510.20781v1`):
1. Eq. (4.35) (`main.tex` line 509): omission of $(u - u^*)$ in the last
   inhomogeneous forcing term of the second-harmonic WKBJ ODE;
2. Eq. (4.39) (`main.tex` lines 535–538): omitted $\lambda$ factor in
   $\updown{s}{0}{\ell}$, omitted $-\frac{1}{2} g_*' \updown{q}{j - 1}{1}$ in $\updown{s}{j}{0}$,
   and index/jet misprints $\updown{s}{j - 1}{\ell}$ and $\mathcal{D}_{0*}$ in
   $\updown{s}{j}{\ell}$;
3. Eq. (4.40) (`main.tex` line 547): omission of the state-space
   derivative $\mathrm{d}/\mathrm{d}u$ on $\tilde{W}$, instantiated on a concrete positive
   Michaelis–Menten steady state and constant-motility limit.

## Main declarations

- `Papers.arxiv_2510_20781.exists_unrepaired_s_ode_counterexample`:
  concrete standing-assumption counterexample refuting literal Eq. (4.35).
- `Papers.arxiv_2510_20781.sCoeffUnrepaired`,
  `Papers.arxiv_2510_20781.exists_unrepaired_sCoeff_counterexample`:
  literal un-repaired recurrence Eq. (4.39) and counterexamples at indices
  $(0, 2)$, $(1, 0)$ (also breaking $\updown{s}{0}{2}/\lambda + \updown{s}{1}{0} = 0$), and
  $(1, 1)$.
- `Papers.arxiv_2510_20781.exists_concrete_secondHarmonic_unprimed_counterexample`:
  concrete Michaelis–Menten counterexample refuting literal Eq. (4.40).

## Source correspondence

- Section 4.2 (`main.tex`, lines 509, 534–540, 545–549).

## Formalization Notes

- Refutes literal Eq. (4.35) (`main.tex` line 509, `arXiv:2510.20781v1`).
- Refutes literal Eq. (4.39) (`main.tex` lines 535–538, `arXiv:2510.20781v1`).
- Refutes literal Eq. (4.40) (`main.tex` line 547, `arXiv:2510.20781v1`).
-/

public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2510_20781

private lemma isPolyBoundedOnIoi_congr {f g : ℝ → ℝ} {uStar : ℝ}
    (hf : IsPolyBoundedOnIoi f uStar) (hfg : ∀ u > 0, f u = g u) :
    IsPolyBoundedOnIoi g uStar := by
  rw [isPolyBoundedOnIoi_iff] at hf ⊢
  rcases hf with ⟨C, hC, N, hN⟩; exact ⟨C, hC, N, fun u hu ↦ hfg u hu ▸ hN u hu⟩

/-- Concrete standing-assumption counterexample refuting literal Eq. (4.35)
(`main.tex`, line 509, `arXiv:2510.20781v1`), which omits $(u - u^*)$ in the last inhomogeneous
term: in the constant-motility specialization $\mathcal{D}_0 \equiv D_{0*}$
($\mathcal{D}_0'(u^*) = 0$, outside the Section 4 bifurcation condition Eq. (3.8); compare
`wkbjEta22_ode_unrepaired_ne` for general $\mathcal{D}_0$), an explicit polynomial WKBJ pair
$(q, s)$ solving both WKBJ ODEs on $\mathbb{R}$ and satisfying all positivity, uniform-stability
($0 < g_*' < \lambda\beta/(\alpha_0\rho^*)$), smoothness, polynomial-boundedness, and state-space
no-flux boundary conditions violates literal Eq. (4.35) at every $u \neq u^* + 1$. -/
theorem exists_unrepaired_s_ode_counterexample :
    ∃ (D0Star Dc beta lam uStar k alpha0 rhoStar gp gpp c22 : ℝ)
      (q : ℝ → ℝ) (s : ℝ → ℝ → ℝ),
      0 < D0Star ∧ 0 < Dc ∧ 0 < beta ∧ 0 < lam ∧ 0 < uStar ∧ k ≠ 0 ∧
      0 < alpha0 ∧ 0 < rhoStar ∧ 0 < gp ∧ gp < lam * beta / (alpha0 * rhoStar) ∧
      (∃ a₁ : ℝ, ∀ u : ℝ, q u = a₁ * (u - uStar)) ∧
      (∃ b₀ b₁ b₂ : ℝ, ∀ ε u : ℝ,
        s ε u = b₂ * (u - uStar) ^ 2 + ε * (b₀ + b₁ * (u - uStar))) ∧
      ContDiff ℝ ⊤ q ∧ (∀ ε : ℝ, ContDiff ℝ ⊤ (s ε)) ∧
      IsPolyBoundedOnIoi q uStar ∧ IsPolyBoundedOnIoi (deriv q) uStar ∧
      (∀ ε > 0, IsPolyBoundedOnIoi (s ε) uStar ∧ IsPolyBoundedOnIoi (deriv (s ε)) uStar) ∧
      (∀ ε > 0, Tendsto (fun u ↦ ε * deriv (wkbjEta lam uStar ε q) u +
        lam * (u - uStar) * wkbjEta lam uStar ε q u) atTop (𝓝 0)) ∧
      IsExpSmall (fun ε ↦ ε * deriv (wkbjEta lam uStar ε q) 0 +
        lam * (0 - uStar) * wkbjEta lam uStar ε q 0) ∧
      (∀ ε > 0, Tendsto (fun u ↦ ε * deriv (wkbjEta22 lam uStar ε (s ε)) u +
        lam * (u - uStar) * wkbjEta22 lam uStar ε (s ε) u) atTop (𝓝 0)) ∧
      IsExpSmall (fun ε ↦ ε * deriv (wkbjEta22 lam uStar ε (s ε)) 0 +
        lam * (0 - uStar) * wkbjEta22 lam uStar ε (s ε) 0) ∧
      (∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 (wkbjEta lam uStar ε q) u +
        deriv (fun u' ↦ lam * (u' - uStar) * wkbjEta lam uStar ε q u') u -
        D0Star * k ^ 2 * wkbjEta lam uStar ε q u =
        gp * deriv (steadyDensityLead rhoStar lam uStar ε) u) ∧
      (∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 (wkbjEta22 lam uStar ε (s ε)) u +
        deriv (fun u' ↦ lam * (u' - uStar) * wkbjEta22 lam uStar ε (s ε) u') u -
        c22 * gp * deriv (steadyDensityLead rhoStar lam uStar ε) u -
        4 * D0Star * k ^ 2 * wkbjEta22 lam uStar ε (s ε) u =
        (1 / 2) * ((gpp / 2) * deriv (steadyDensityLead rhoStar lam uStar ε) u +
          gp * deriv (wkbjEta lam uStar ε q) u)) ∧
      (∀ ε > 0, ∀ u : ℝ, u - uStar ≠ 1 →
        ε * iteratedDeriv 2 (s ε) u - lam * (u - uStar) * deriv (s ε) u -
          4 * D0Star * k ^ 2 * s ε u ≠
        (gp / 2) * (ε * deriv q u - lam * (u - uStar) * q u) -
          ε * rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4)) := by
  let a1 : ℝ := Real.sqrt (1 ^ 3 / (2 * Real.pi)) / 2
  let b2 : ℝ := (1 / 2 : ℝ) * a1 / 6
  let b0 : ℝ := (2 * b2 - (1 / 2 : ℝ) * a1) / 4
  let b1 : ℝ := Real.sqrt (1 ^ 3 / (2 * Real.pi)) / 5
  let q : ℝ → ℝ := fun u ↦ a1 * (u - 2)
  let s : ℝ → ℝ → ℝ := fun ε u ↦ b2 * (u - 2) ^ 2 + ε * (b0 + b1 * (u - 2))
  have hq_cd : ContDiff ℝ ⊤ q := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hs_cd : ∀ ε : ℝ, ContDiff ℝ ⊤ (s ε) := fun ε ↦
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).add
      (contDiff_const.mul
        (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hq_d1 : ∀ u : ℝ, deriv q u = a1 := fun u ↦
    ((((hasDerivAt_id' u).sub_const (2 : ℝ)).const_mul a1).deriv).trans (mul_one a1)
  have hq_d2 : ∀ u : ℝ, iteratedDeriv 2 q u = 0 := fun u ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hq_d1, deriv_const]
  have hs_d1 : ∀ ε u : ℝ, deriv (s ε) u = 2 * b2 * (u - 2) + ε * b1 := fun ε u ↦
    (((((hasDerivAt_id' u).sub_const (2 : ℝ)).pow 2).const_mul b2).fun_add
      (((hasDerivAt_const u b0).fun_add
        (((hasDerivAt_id' u).sub_const (2 : ℝ)).const_mul b1)).const_mul ε)).deriv.trans (by ring)
  have hs_d2 : ∀ ε u : ℝ, iteratedDeriv 2 (s ε) u = 2 * b2 := fun ε u ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext (hs_d1 ε)]
    exact ((((hasDerivAt_id' u).sub_const (2 : ℝ)).const_mul (2 * b2)).fun_add
      (hasDerivAt_const u (ε * b1))).deriv.trans (by ring)
  have hsub1 := IsPolyBoundedOnIoi.sub_pow 1 (2 : ℝ)
  have hq_poly : IsPolyBoundedOnIoi q 2 ∧ IsPolyBoundedOnIoi (deriv q) 2 :=
    ⟨isPolyBoundedOnIoi_congr (hsub1.const_mul a1) fun u _ ↦ by dsimp only [q]; ring,
     by rw [funext hq_d1]; exact IsPolyBoundedOnIoi.const a1 2⟩
  have hs_poly : ∀ ε : ℝ,
      IsPolyBoundedOnIoi (s ε) 2 ∧ IsPolyBoundedOnIoi (deriv (s ε)) 2 := fun ε ↦
    ⟨isPolyBoundedOnIoi_congr (((IsPolyBoundedOnIoi.sub_pow 2 (2 : ℝ)).const_mul b2).add
       (((IsPolyBoundedOnIoi.const b0 2).add (hsub1.const_mul b1)).const_mul ε))
       fun u _ ↦ by dsimp only [s]; ring,
     by rw [funext (hs_d1 ε)]; exact isPolyBoundedOnIoi_congr ((hsub1.const_mul (2 * b2)).add
          (IsPolyBoundedOnIoi.const (ε * b1) 2)) fun u _ ↦ by ring⟩
  have hs_bigO : (fun ε ↦ deriv (s ε) 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (|2 * b2 * (0 - 2)| + |b1|) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      ε (hε : 0 < ε) (h1 : ε < 1)
    rw [hs_d1 ε 0, Real.norm_eq_abs, Real.norm_eq_abs, rpow_zero, abs_one, mul_one]
    have habs : |2 * b2 * (0 - 2) + ε * b1| ≤ |2 * b2 * (0 - 2)| + |ε| * |b1| :=
      (abs_add_le _ _).trans (by rw [abs_mul ε b1])
    rw [abs_of_pos hε] at habs; nlinarith [abs_nonneg b1]
  have hq_ode : ∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 (wkbjEta 1 2 ε q) u +
      deriv (fun u' ↦ 1 * (u' - 2) * wkbjEta 1 2 ε q u') u -
      1 * 1 ^ 2 * wkbjEta 1 2 ε q u =
      1 * deriv (steadyDensityLead 1 1 2 ε) u := fun ε hε u ↦ by
    rw [wkbjEta_eq_deriv_steadyDensityLead_iff (D0 := fun _ ↦ 1) zero_lt_one hε
      (hq_cd.contDiffAt.of_le le_top), hq_d2 u, hq_d1 u]
    dsimp only [q, a1]; ring
  have hs_ode : ∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 (wkbjEta22 1 2 ε (s ε)) u +
      deriv (fun u' ↦ 1 * (u' - 2) * wkbjEta22 1 2 ε (s ε) u') u -
      0 * 1 * deriv (steadyDensityLead 1 1 2 ε) u -
      4 * 1 * 1 ^ 2 * wkbjEta22 1 2 ε (s ε) u =
      (1 / 2) * ((4 / 2) * deriv (steadyDensityLead 1 1 2 ε) u +
        1 * deriv (wkbjEta 1 2 ε q) u) := fun ε hε u ↦ by
    rw [wkbjEta22_ode_iff (D0 := fun _ ↦ 1) zero_lt_one hε
      ((hs_cd ε).contDiffAt.of_le le_top) (hq_cd.contDiffAt.differentiableAt (by simp)),
      hs_d2 ε u, hs_d1 ε u, hq_d1 u]
    dsimp only [s, q, a1, b0, b1, b2]; ring
  refine ⟨1, 1, 2, 1, 2, 1, 1, 1, 1, 4, 0, q, s,
    zero_lt_one, zero_lt_one, zero_lt_two, zero_lt_one, zero_lt_two, one_ne_zero, zero_lt_one,
    zero_lt_one, zero_lt_one, by norm_num, ⟨a1, fun _ ↦ rfl⟩, ⟨b0, b1, b2, fun _ _ ↦ rfl⟩,
    hq_cd, hs_cd, hq_poly.1, hq_poly.2, fun ε _ ↦ hs_poly ε,
    fun ε hε ↦ tendsto_wkbjEta_stateFlux_atTop zero_lt_one hε
      (fun u _ ↦ (hq_cd.differentiable (by simp)).differentiableAt) hq_poly.2,
    isExpSmall_wkbjEta_stateFlux_zero zero_lt_one zero_lt_two
      ((hq_cd.differentiable (by simp)).differentiableAt),
    fun ε hε ↦ tendsto_wkbjEta22_stateFlux_atTop zero_lt_one hε
      (fun u _ ↦ ((hs_cd ε).differentiable (by simp)).differentiableAt) (hs_poly ε).2,
    isExpSmall_wkbjEta22_stateFlux_zero_family zero_lt_one zero_lt_two
      (Eventually.of_forall fun ε ↦ ((hs_cd ε).differentiable (by simp)).differentiableAt) hs_bigO,
    hq_ode, hs_ode, fun ε hε u hu ↦ ?_⟩
  exact wkbjEta22_ode_unrepaired_ne (D0 := fun _ ↦ 1) zero_lt_one hε
    ((hs_cd ε).contDiffAt.of_le le_top) (hq_cd.contDiffAt.differentiableAt (by simp))
    one_ne_zero (by norm_num) hu (hs_ode ε hε u)

/-- Literal un-repaired recurrence Eq. (4.39) (`main.tex` lines 535–538,
`arXiv:2510.20781v1`), which omits $\lambda$ in $\updown{s}{0}{\ell}$, omits
$-\frac{1}{2} g_*' \updown{q}{j - 1}{1}$ in $\updown{s}{j}{0}$, and writes $\updown{s}{j - 1}{\ell}$
for $\updown{s}{j - 1}{\ell + 2}$ and $\mathcal{D}_{0*}$ for $\mathcal{D}_{0*}^{(m)}$ in
$\updown{s}{j}{\ell}$. -/
def sCoeffUnrepaired (D0Jet : ℕ → ℝ) (k lam rhoStar gp gpp c22 : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, ℓ + 2 =>
    ((1 / 2 : ℝ) * gp * qCoeff D0Jet k lam rhoStar gp 0 (ℓ + 1) -
      4 * k ^ 2 * ∑ m ∈ Finset.Icc 1 (ℓ + 2),
        if 1 ≤ m then
          (D0Jet m / (m.factorial : ℝ)) *
            sCoeffUnrepaired D0Jet k lam rhoStar gp gpp c22 0 (ℓ + 2 - m)
        else 0) /
      (4 * D0Jet 0 * k ^ 2 + ((ℓ + 2 : ℕ) : ℝ) * lam)
  | j + 1, 0 =>
    2 * sCoeffUnrepaired D0Jet k lam rhoStar gp gpp c22 j 2 / (4 * D0Jet 0 * k ^ 2)
  | j + 1, ℓ + 1 =>
    ((((ℓ + 2 : ℕ) : ℝ) * ((ℓ + 3 : ℕ) : ℝ) *
        sCoeffUnrepaired D0Jet k lam rhoStar gp gpp c22 j (ℓ + 1)) -
      4 * k ^ 2 * (∑ m ∈ Finset.Icc 1 (ℓ + 1),
        if 1 ≤ m ∧ m ≤ ℓ + 1 then
          (D0Jet 0 / (m.factorial : ℝ)) *
            sCoeffUnrepaired D0Jet k lam rhoStar gp gpp c22 (j + 1) (ℓ + 1 - m)
        else 0) -
      (gp / 2) * (((ℓ + 2 : ℕ) : ℝ) * qCoeff D0Jet k lam rhoStar gp j (ℓ + 2) -
        lam * qCoeff D0Jet k lam rhoStar gp (j + 1) ℓ) +
      (if j + 1 = 1 ∧ ℓ + 1 = 1 then
        rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4)
      else 0)) /
      (4 * D0Jet 0 * k ^ 2 + ((ℓ + 1 : ℕ) : ℝ) * lam)
termination_by j ℓ => (j, ℓ)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self j)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self j)
  · exact Prod.Lex.right _ (by omega)

private lemma sCoeffUnrepaired_zero_two (D0Jet : ℕ → ℝ) (k lam rhoStar gp gpp c22 : ℝ) :
    sCoeffUnrepaired D0Jet k lam rhoStar gp gpp c22 0 2 =
      (1 / 2 : ℝ) * gp * qCoeff D0Jet k lam rhoStar gp 0 1 /
        (4 * D0Jet 0 * k ^ 2 + 2 * lam) := by
  rw [sCoeffUnrepaired.eq_3, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  simp [sCoeffUnrepaired.eq_2, sCoeffUnrepaired.eq_1]

/-- Concrete standing-assumption counterexample refuting literal Eq. (4.39)
(`main.tex`, lines 535–538, `arXiv:2510.20781v1`) using a single uniform-stability and
bifurcation-consistent diffusivity jet (`D0Jet 1 = critDiffusivitySlope < 0`,
`0 < gp < lam * beta / (alpha0 * rhoStar)`) across all three affected index families $(0, 2)$,
$(1, 0)$ (also breaking the leading-order cancellation
$\updown{s}{0}{2} / \lambda + \updown{s}{1}{0} = 0$), and $(1, 1)$. -/
theorem exists_unrepaired_sCoeff_counterexample :
    let D0Jet : ℕ → ℝ := fun m ↦ if m = 0 then 1 else -1
    0 < (1 : ℝ) ∧ (1 : ℝ) < 2 * 1 / (1 * 1) ∧
    D0Jet 1 = critDiffusivitySlope 1 1 1 1 1 (D0Jet 0) 5 2 1 ∧ D0Jet 1 < 0 ∧
    sCoeffUnrepaired D0Jet 1 2 1 1 0 0 0 2 ≠ sCoeff D0Jet 1 2 1 1 0 0 0 2 ∧
    sCoeffUnrepaired D0Jet 1 2 1 1 0 0 1 0 ≠ sCoeff D0Jet 1 2 1 1 0 0 1 0 ∧
    sCoeffUnrepaired D0Jet 1 2 1 1 0 0 0 2 / 2 +
      sCoeffUnrepaired D0Jet 1 2 1 1 0 0 1 0 ≠ 0 ∧
    sCoeffUnrepaired D0Jet 1 2 1 1 0 0 1 1 ≠ sCoeff D0Jet 1 2 1 1 0 0 1 1 := by
  intro D0Jet
  let S : ℝ := Real.sqrt (2 ^ 3 / (2 * Real.pi))
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hq01 : qCoeff D0Jet 1 2 1 1 0 1 = S / 3 := by
    rw [qCoeff_zero_one]; dsimp only [D0Jet, S]; norm_num
  have hq02 : qCoeff D0Jet 1 2 1 1 0 2 = S / 15 := by
    rw [qCoeff_zero_two, hq01]; dsimp only [D0Jet]; norm_num; ring
  have hq03 : qCoeff D0Jet 1 2 1 1 0 3 = S / 30 := by
    rw [qCoeff_zero_succ D0Jet 1 2 1 1 2,
      show Finset.Icc 1 3 = insert 1 {2, 3} by decide,
      Finset.sum_insert (by simp), Finset.sum_pair (by norm_num)]
    simp only [Nat.reduceSubDiff, qCoeff_zero_zero, mul_zero, add_zero, hq02, hq01]
    dsimp only [D0Jet]; norm_num; ring
  have hq10 : qCoeff D0Jet 1 2 1 1 1 0 = 2 * S / 15 := by
    rw [qCoeff_one_zero, hq02]; dsimp only [D0Jet]; norm_num; ring
  have hs02 : sCoeff D0Jet 1 2 1 1 0 0 0 2 = S / 24 := by
    rw [sCoeff_zero_two, hq01]; dsimp only [D0Jet]; norm_num; ring
  have hs03 : sCoeff D0Jet 1 2 1 1 0 0 0 3 = 7 * S / 300 := by
    rw [sCoeff_zero_add_two D0Jet 1 2 1 1 0 0 1,
      show Finset.Icc 1 3 = insert 1 {2, 3} by decide,
      Finset.sum_insert (by simp), Finset.sum_pair (by norm_num)]
    simp only [Nat.reduceSubDiff, sCoeff_zero_one, sCoeff_zero_zero, mul_zero, add_zero,
      hq02, hs02]
    dsimp only [D0Jet]; norm_num; ring
  have hs10 : sCoeff D0Jet 1 2 1 1 0 0 1 0 = -S / 48 := by
    rw [sCoeff_succ_zero, hs02, hq01]; dsimp only [D0Jet]; norm_num; ring
  have hs11 : sCoeff D0Jet 1 2 1 1 0 0 1 1 = 37 * S / 1800 := by
    rw [sCoeff_succ_succ D0Jet 1 2 1 1 0 0 0 0,
      show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
    simp only [Nat.reduceAdd, Nat.sub_self, hs03, hs10, hq02, hq10, and_self, ↓reduceIte,
      show Real.sqrt (2 ^ 3 / (2 * Real.pi)) = S from rfl]
    dsimp only [D0Jet]; norm_num; ring
  have hu02 : sCoeffUnrepaired D0Jet 1 2 1 1 0 0 0 2 = S / 48 := by
    rw [sCoeffUnrepaired_zero_two, hq01]; dsimp only [D0Jet]; norm_num; ring
  have hu10 : sCoeffUnrepaired D0Jet 1 2 1 1 0 0 1 0 = S / 96 := by
    rw [sCoeffUnrepaired.eq_4, hu02]; dsimp only [D0Jet]; norm_num; ring
  have hu11 : sCoeffUnrepaired D0Jet 1 2 1 1 0 0 1 1 = S / 240 := by
    rw [sCoeffUnrepaired.eq_5, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
    simp only [Nat.reduceAdd, Nat.sub_self, le_refl, and_self, ↓reduceIte,
      sCoeffUnrepaired.eq_2, hu10, hq02, hq10,
      show Real.sqrt (2 ^ 3 / (2 * Real.pi)) = S from rfl]
    dsimp only [D0Jet]; norm_num; ring
  refine ⟨zero_lt_one, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [critDiffusivitySlope_def]; dsimp only [D0Jet]; norm_num
  · dsimp only [D0Jet]; norm_num
  · rw [hu02, hs02]; intro heq; exact hS.ne' (by linarith)
  · rw [hu10, hs10]; intro heq; exact hS.ne' (by linarith)
  · rw [hu02, hu10]; intro heq; exact hS.ne' (by linarith)
  · rw [hu11, hs11]; intro heq; exact hS.ne' (by linarith)

/-- Concrete standing-assumption counterexample refuting literal Eq. (4.40)
(`main.tex`, line 547, `arXiv:2510.20781v1`) on a positive Michaelis–Menten steady state
(`mmKinetics 1 1 1`, $c^* = 1$, $u^* = 3/2$) and constant-motility limit (`concreteDiffusivity 1 1 0
(3 / 2)`): smooth polynomially bounded WKBJ profiles satisfying state-space no-flux boundary
conditions and integrability on $(0, \infty)$ solve the exact $\varepsilon$-dependent ODEs on
$\mathbb{R}$, yet the unprimed integral converges to a distinct $\varepsilon \to 0^+$ limit from
$\alpha_0 \int_0^\infty u \eta_{22}\,\mathrm{d}u$. -/
theorem exists_concrete_secondHarmonic_unprimed_counterexample :
    ∃ (a V K D0Star Dc beta lam uStar cStar k alpha0 rhoStar c22 : ℝ)
      (q Wtilde : ℝ → ℝ) (s : ℝ → ℝ → ℝ),
      0 < a ∧ 0 < V ∧ 0 < K ∧ 0 < D0Star ∧ 0 < Dc ∧ 0 < beta ∧ 0 < lam ∧
      0 < uStar ∧ 0 < cStar ∧ k ≠ 0 ∧ 0 < alpha0 ∧ 0 < rhoStar ∧
      mmKinetics a V K cStar - lam * uStar = 0 ∧
      beta * cStar = alpha0 * uStar * rhoStar ∧
      0 < deriv (mmKinetics a V K) cStar ∧
      deriv (mmKinetics a V K) cStar < lam * beta / (alpha0 * rhoStar) ∧
      (∀ u : ℝ, concreteDiffusivity D0Star D0Star 0 uStar u = D0Star) ∧
      (∀ u : ℝ, Wtilde u = alpha0 * uStar / (4 * D0Star * k ^ 2) +
        (alpha0 / (4 * D0Star * k ^ 2 + lam)) * (u - uStar)) ∧
      ContDiff ℝ ⊤ q ∧ ContDiff ℝ ⊤ Wtilde ∧ (∀ ε : ℝ, ContDiff ℝ ⊤ (s ε)) ∧
      IsPolyBoundedOnIoi q uStar ∧ IsPolyBoundedOnIoi (deriv q) uStar ∧
      IsPolyBoundedOnIoi Wtilde uStar ∧ IsPolyBoundedOnIoi (deriv Wtilde) uStar ∧
      (∀ ε > 0, IsPolyBoundedOnIoi (s ε) uStar ∧ IsPolyBoundedOnIoi (deriv (s ε)) uStar) ∧
      (∀ ε > 0, Tendsto (fun u ↦ ε * deriv (wkbjEta lam uStar ε q) u +
        lam * (u - uStar) * wkbjEta lam uStar ε q u) atTop (𝓝 0)) ∧
      IsExpSmall (fun ε ↦ ε * deriv (wkbjEta lam uStar ε q) 0 +
        lam * (0 - uStar) * wkbjEta lam uStar ε q 0) ∧
      (∀ ε > 0, Tendsto (fun u ↦ ε * deriv (wkbjEta22 lam uStar ε (s ε)) u +
        lam * (u - uStar) * wkbjEta22 lam uStar ε (s ε) u) atTop (𝓝 0)) ∧
      IsExpSmall (fun ε ↦ ε * deriv (wkbjEta22 lam uStar ε (s ε)) 0 +
        lam * (0 - uStar) * wkbjEta22 lam uStar ε (s ε) 0) ∧
      (∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 (wkbjEta lam uStar ε q) u +
        deriv (fun u' ↦ lam * (u' - uStar) * wkbjEta lam uStar ε q u') u -
        D0Star * k ^ 2 * wkbjEta lam uStar ε q u =
        deriv (mmKinetics a V K) cStar * deriv (steadyDensityLead rhoStar lam uStar ε) u) ∧
      (∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 Wtilde u -
        lam * (u - uStar) * deriv Wtilde u - 4 * D0Star * k ^ 2 * Wtilde u = -alpha0 * u) ∧
      (∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 (wkbjEta22 lam uStar ε (s ε)) u +
        deriv (fun u' ↦ lam * (u' - uStar) * wkbjEta22 lam uStar ε (s ε) u') u -
        c22 * deriv (mmKinetics a V K) cStar * deriv (steadyDensityLead rhoStar lam uStar ε) u -
        4 * D0Star * k ^ 2 * wkbjEta22 lam uStar ε (s ε) u =
        (1 / 2) * ((iteratedDeriv 2 (mmKinetics a V K) cStar / 2) *
          deriv (steadyDensityLead rhoStar lam uStar ε) u +
          deriv (mmKinetics a V K) cStar * deriv (wkbjEta lam uStar ε q) u)) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        IntegrableOn (fun u ↦ u * wkbjEta22 lam uStar ε (s ε) u) (Ioi (0 : ℝ)) ∧
        IntegrableOn (fun u ↦ ((c22 * deriv (mmKinetics a V K) cStar +
          iteratedDeriv 2 (mmKinetics a V K) cStar / 4) *
          steadyDensityLead rhoStar lam uStar ε u +
          (deriv (mmKinetics a V K) cStar / 2) * wkbjEta lam uStar ε q u) * Wtilde u)
          (Ioi (0 : ℝ))) ∧
      (c22 * deriv (mmKinetics a V K) cStar + iteratedDeriv 2 (mmKinetics a V K) cStar / 4) *
          rhoStar * (alpha0 / (4 * D0Star * k ^ 2 + lam)) ≠
        (c22 * deriv (mmKinetics a V K) cStar + iteratedDeriv 2 (mmKinetics a V K) cStar / 4) *
            rhoStar * (alpha0 * uStar / (4 * D0Star * k ^ 2)) +
          rhoStar * (deriv (mmKinetics a V K) cStar) ^ 2 * alpha0 /
            (2 * (D0Star * k ^ 2 + lam) * (4 * D0Star * k ^ 2 + lam)) ∧
      Tendsto (fun ε ↦ alpha0 * ∫ u in Ioi (0 : ℝ), u * wkbjEta22 lam uStar ε (s ε) u)
        (𝓝[>] 0) (𝓝 ((c22 * deriv (mmKinetics a V K) cStar +
          iteratedDeriv 2 (mmKinetics a V K) cStar / 4) *
          rhoStar * (alpha0 / (4 * D0Star * k ^ 2 + lam)))) ∧
      Tendsto (fun ε ↦ ∫ u in Ioi (0 : ℝ),
          ((c22 * deriv (mmKinetics a V K) cStar +
            iteratedDeriv 2 (mmKinetics a V K) cStar / 4) *
            steadyDensityLead rhoStar lam uStar ε u +
            (deriv (mmKinetics a V K) cStar / 2) * wkbjEta lam uStar ε q u) * Wtilde u)
        (𝓝[>] 0)
        (𝓝 ((c22 * deriv (mmKinetics a V K) cStar +
            iteratedDeriv 2 (mmKinetics a V K) cStar / 4) *
            rhoStar * (alpha0 * uStar / (4 * D0Star * k ^ 2)) +
          rhoStar * (deriv (mmKinetics a V K) cStar) ^ 2 * alpha0 /
            (2 * (D0Star * k ^ 2 + lam) * (4 * D0Star * k ^ 2 + lam)))) ∧
      (∀ᶠ ε in 𝓝[>] 0, alpha0 * (∫ u in Ioi (0 : ℝ), u * wkbjEta22 lam uStar ε (s ε) u) ≠
        ∫ u in Ioi (0 : ℝ), ((c22 * deriv (mmKinetics a V K) cStar +
          iteratedDeriv 2 (mmKinetics a V K) cStar / 4) *
          steadyDensityLead rhoStar lam uStar ε u +
          (deriv (mmKinetics a V K) cStar / 2) * wkbjEta lam uStar ε q u) * Wtilde u) := by
  have hKc : (0 : ℝ) < 1 + 1 := by norm_num
  obtain ⟨hd1, hd2, _⟩ := mmKinetics_derivs 1 1 hKc
  have hgp : deriv (mmKinetics 1 1 1) 1 = 1 / 4 := by rw [hd1]; norm_num
  have hgpp : iteratedDeriv 2 (mmKinetics 1 1 1) 1 = -1 / 4 := by rw [hd2]; norm_num
  have hne0 : ((0 : ℝ) * deriv (mmKinetics 1 1 1) 1 +
        iteratedDeriv 2 (mmKinetics 1 1 1) 1 / 4) * 1 * (1 / (4 * 1 * 1 ^ 2 + 1)) ≠
      ((0 : ℝ) * deriv (mmKinetics 1 1 1) 1 + iteratedDeriv 2 (mmKinetics 1 1 1) 1 / 4) *
          1 * (1 * (3 / 2) / (4 * 1 * 1 ^ 2)) +
        1 * (deriv (mmKinetics 1 1 1) 1) ^ 2 * 1 /
          (2 * (1 * 1 ^ 2 + 1) * (4 * 1 * 1 ^ 2 + 1)) := by
    rw [hgp, hgpp]; norm_num
  obtain ⟨q, Wtilde, s, hW_eq, hq_cd, hW_cd, hs_cd, hq_p, hq_p', hW_p, hW_p', hs_p,
      hfqt, hfq0, hfst, hfs0, hq, hW, hs, hint, ht1, ht2, hne⟩ :=
    secondHarmonic_unprimed_integral_ne
      (D0Star := 1) (lam := 1) (uStar := 3 / 2) (k := 1) (alpha0 := 1) (rhoStar := 1)
      (gp := deriv (mmKinetics 1 1 1) 1) (gpp := iteratedDeriv 2 (mmKinetics 1 1 1) 1) (c22 := 0)
      zero_lt_one zero_lt_one (by norm_num) one_ne_zero hne0
  exact ⟨1, 1, 1, 1, 1, 3 / 2, 1, 3 / 2, 1, 1, 1, 1, 0, q, Wtilde, s,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one,
    by norm_num, zero_lt_one, one_ne_zero, zero_lt_one, zero_lt_one,
    by norm_num [mmKinetics_def], by norm_num, by rw [hgp]; norm_num, by rw [hgp]; norm_num,
    fun u ↦ by simp [concreteDiffusivity_apply], hW_eq, hq_cd, hW_cd, hs_cd, hq_p, hq_p', hW_p,
    hW_p', hs_p, hfqt, hfq0, hfst, hfs0, hq, hW, hs, hint, hne0, ht1, ht2, hne⟩

end Papers.arxiv_2510_20781
