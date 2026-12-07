module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Orabona, Ryan D'Orazio, "New
   Perspectives on the Polyak Stepsize: Surrogate Functions and Negative Results",
   arXiv:2505.20219 (v2), https://arxiv.org/abs/2505.20219v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20219.CurvatureAndEquivalence
public import Papers.arxiv_2505_20219.SPSPlusUncapped
public import Papers.arxiv_2505_20219.StochasticPolyak

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.InfinitePi

/-!
# `(L_ν, ν)`-Hölder-Self-Bounded Functions and Theorem 4 (`thm:holder`)

Formalizes the `(L_ν, ν)`-Hölder-self-bounded definition, structural bridges, and Theorem 4
(`thm:holder`, `main.tex:1292-1375`) in Appendix D of Orabona and D'Orazio (`arXiv:2505.20219v2`):
* Specializations of `IsHolderSelfBounded` at `ν = 0` (`G`-Lipschitz) and `ν = 1`
  (`IsSelfBounded` and `L`-smoothness, `main.tex:1293-1300`).
* Continuity and convexity of the auxiliary function
  `B(x) = x ^ (2 / (1 + ν)) / (x ^ ((1 - ν) / (1 + ν)) + c)` on `[0, ∞)` (`main.tex:1344`).
* Pathwise and stochastic convergence guarantee (`thm:holder`, `main.tex:1303-1374`):
  `(1 / T) * ∑_{t < T} E[H(x_t)] ≤ holderRateQ L_ν ν γ (‖x₀ - xStar‖ ^ 2 / (T * γ) + 2 * H(xStar))`
  uniformly across all `ν ∈ [0, 1]`.

## Main declarations

* `Papers.arxiv_2505_20219.isHolderSelfBounded_zero_iff`,
  `Papers.arxiv_2505_20219.isHolderSelfBounded_of_lipschitz`,
  `Papers.arxiv_2505_20219.isHolderSelfBounded_one_iff`,
  `Papers.arxiv_2505_20219.isHolderSelfBounded_of_hasLipschitzGrad`:
  Hölder-self-boundedness bridges (`main.tex:1293-1300`).
* `Papers.arxiv_2505_20219.holderConstK`, `Papers.arxiv_2505_20219.holderAuxB`,
  `Papers.arxiv_2505_20219.holderRateQ`, `Papers.arxiv_2505_20219.convexOn_holderAuxB`:
  auxiliary functions and convexity (`main.tex:1313, 1337, 1344`).
* `Papers.arxiv_2505_20219.genPolyak_pathwise_holder_avg`,
  `Papers.arxiv_2505_20219.genPolyak_stoch_holder_avg`,
  `Papers.arxiv_2505_20219.spsPlus_and_holder_nonvacuity`:
  Theorem 4 (`thm:holder`, `main.tex:1303-1374`) and joint non-vacuity witness.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_20219

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

private lemma integrable_sum_range_h {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {T : ℕ} (hf : ∀ t < T, Integrable (f t) μ) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range T, f t ω) μ := by
  induction T with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)).add (hf k (Nat.lt_succ_self k))

private lemma integral_sum_range_h {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {T : ℕ} (hf : ∀ t < T, Integrable (f t) μ) :
    ∫ ω, (∑ t ∈ Finset.range T, f t ω) ∂μ = ∑ t ∈ Finset.range T, ∫ ω, f t ω ∂μ := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hsum : Integrable (fun ω ↦ ∑ t ∈ Finset.range k, f t ω) μ :=
      integrable_sum_range_h fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)
    simp_rw [Finset.sum_range_succ]
    rw [integral_add hsum (hf k (Nat.lt_succ_self k)),
      ih (fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)), ← Finset.sum_range_succ]

section HolderSelfBounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **`ν = 0` specialization of `IsHolderSelfBounded` (`main.tex:1296-1300`):**
`IsHolderSelfBounded f G 0` is equivalent to `0 ≤ G`, `BddBelow (range f)`, and `‖g‖ ^ 2 ≤ G ^ 2`
for every `g ∈ ∂f(x)`. -/
theorem isHolderSelfBounded_zero_iff {f : H → ℝ} {G : ℝ} :
    IsHolderSelfBounded f G 0 ↔
      0 ≤ G ∧ BddBelow (range f) ∧
        ∀ x g : H, g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x →
          ‖g‖ ^ 2 ≤ G ^ 2 := by
  rw [isHolderSelfBounded_iff]
  simp only [mem_Icc, le_refl, zero_le_one, and_self, mul_zero, add_zero,
    Real.rpow_zero, one_mul, mul_one, div_one, Real.rpow_two, true_and]

/-- Every `G`-Lipschitz function bounded from below is `(G, 0)`-Hölder-self-bounded
(`main.tex:1300`). -/
theorem isHolderSelfBounded_of_lipschitz {f : H → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hbdd : BddBelow (range f)) (hlip : ∀ x y : H, |f x - f y| ≤ G * ‖x - y‖) :
    IsHolderSelfBounded f G 0 := by
  rw [isHolderSelfBounded_zero_iff]
  refine ⟨hG, hbdd, fun _ g hg ↦ ?_⟩
  exact pow_le_pow_left₀ (norm_nonneg g) (norm_le_of_lipschitz_of_mem_subdifferential hG hlip hg) 2

/-- **`ν = 1` specialization of `IsHolderSelfBounded` (`main.tex:1300`):**
`IsHolderSelfBounded f L 1` is equivalent to `IsSelfBounded f L`. -/
theorem isHolderSelfBounded_one_iff {f : H → ℝ} {L : ℝ} :
    IsHolderSelfBounded f L 1 ↔ IsSelfBounded f L := by
  rw [isHolderSelfBounded_iff, isSelfBounded_iff]
  have hexp : (2 * (1 : ℝ) / (1 + 1)) = 1 := by norm_num
  have hexp2 : ((2 : ℝ) / (1 + 1)) = 1 := by norm_num
  have hbase : (1 + 1 / (1 : ℝ)) = 2 := by norm_num
  simp only [mem_Icc, zero_le_one, le_refl, and_self, hexp, hexp2, hbase, Real.rpow_one, true_and]

/-- Every `L`-smooth function (`TauCeti.HasLipschitzGrad L f G`) bounded from below satisfies
`(L, 1)`-Hölder-self-boundedness (`main.tex:1300`). -/
theorem isHolderSelfBounded_of_hasLipschitzGrad {f : H → ℝ} {G : H → H} {L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f G) (hbdd : BddBelow (range f)) :
    IsHolderSelfBounded f L 1 :=
  isHolderSelfBounded_one_iff.mpr (isSelfBounded_of_hasLipschitzGrad hsmooth hbdd)

/-- Constant `K_ν = (1 + 1 / ν) ^ (2 * ν / (1 + ν)) * L_ν ^ (2 / (1 + ν))` from the proof of
Theorem 4 (`main.tex:1337`). -/
noncomputable def holderConstK (Lν ν : ℝ) : ℝ :=
  (1 + 1 / ν) ^ (2 * ν / (1 + ν)) * Lν ^ (2 / (1 + ν))

/-- Defining formula for `holderConstK`. -/
theorem holderConstK_def (Lν ν : ℝ) :
    holderConstK Lν ν = (1 + 1 / ν) ^ (2 * ν / (1 + ν)) * Lν ^ (2 / (1 + ν)) := by
  rfl

/-- Auxiliary convex function `B(x) = x ^ (2 / (1 + ν)) / (x ^ ((1 - ν) / (1 + ν)) + c)` from the
proof of Theorem 4 (`main.tex:1344`). -/
noncomputable def holderAuxB (ν c x : ℝ) : ℝ :=
  x ^ (2 / (1 + ν)) / (x ^ ((1 - ν) / (1 + ν)) + c)

/-- Defining formula for `holderAuxB`. -/
theorem holderAuxB_def (ν c x : ℝ) :
    holderAuxB ν c x = x ^ (2 / (1 + ν)) / (x ^ ((1 - ν) / (1 + ν)) + c) := by
  rfl

/-- Rate function `Q(y) = 2 * y + L_ν * (2 * γ * y) ^ ((1 + ν) / 2) * (1 + 1 / ν) ^ ν` in Theorem 4
(`thm:holder`, `main.tex:1313`). -/
noncomputable def holderRateQ (Lν ν γ y : ℝ) : ℝ :=
  2 * y + Lν * (2 * γ * y) ^ ((1 + ν) / 2) * (1 + 1 / ν) ^ ν

/-- Defining formula for `holderRateQ`. -/
theorem holderRateQ_def (Lν ν γ y : ℝ) :
    holderRateQ Lν ν γ y = 2 * y + Lν * (2 * γ * y) ^ ((1 + ν) / 2) * (1 + 1 / ν) ^ ν := by
  rfl

private lemma one_add_inv_nonneg_of_mem_Icc {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    0 ≤ 1 + 1 / ν := by
  rcases hν.1.eq_or_lt with rfl | hpos
  · norm_num
  · positivity

private lemma holderConstK_nonneg {Lν ν : ℝ} (hL : 0 ≤ Lν) (hν : ν ∈ Icc (0 : ℝ) 1) :
    0 ≤ holderConstK Lν ν := by
  rw [holderConstK_def]
  exact mul_nonneg (Real.rpow_nonneg (one_add_inv_nonneg_of_mem_Icc hν) _) (Real.rpow_nonneg hL _)

private lemma holderConstK_pos {Lν ν : ℝ} (hL : 0 < Lν) (hν : ν ∈ Icc (0 : ℝ) 1) :
    0 < holderConstK Lν ν := by
  rw [holderConstK_def]
  have hbase : 0 < 1 + 1 / ν := by
    rcases hν.1.eq_or_lt with rfl | hpos
    · norm_num
    · positivity
  exact mul_pos (Real.rpow_pos_of_pos hbase _) (Real.rpow_pos_of_pos hL _)

/-- `holderAuxB ν c` is continuous and convex on `[0, ∞)` for every `ν ∈ [0, 1]` and `0 < c`
(`main.tex:1344`). -/
theorem convexOn_holderAuxB {ν c : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) (hc : 0 < c) :
    ContinuousOn (holderAuxB ν c) (Ici 0) ∧ ConvexOn ℝ (Ici 0) (holderAuxB ν c) := by
  set α : ℝ := (1 - ν) / (1 + ν)
  have h1ν_pos : 0 < 1 + ν := by linarith [hν.1]
  have hα0 : 0 ≤ α := div_nonneg (by linarith [hν.2]) h1ν_pos.le
  have hα1 : α ≤ 1 := (div_le_one h1ν_pos).mpr (by linarith [hν.1])
  have hexp_eq : 2 / (1 + ν) = 1 + α := by
    dsimp only [α]; field_simp [h1ν_pos.ne']; ring
  have hcont_num : Continuous (fun x : ℝ ↦ x ^ (2 / (1 + ν))) :=
    Real.continuous_rpow_const (by positivity)
  have hcont_den : Continuous (fun x : ℝ ↦ x ^ α + c) :=
    (Real.continuous_rpow_const hα0).add continuous_const
  have hden_ne : ∀ x ∈ Ici (0 : ℝ), x ^ α + c ≠ 0 := fun x hx ↦
    (add_pos_of_nonneg_of_pos (Real.rpow_nonneg hx _) hc).ne'
  have hcont : ContinuousOn (holderAuxB ν c) (Ici 0) :=
    hcont_num.continuousOn.div hcont_den.continuousOn hden_ne
  refine ⟨hcont, ?_⟩
  let f₁ : ℝ → ℝ := fun x ↦ 1 - c * (((1 - α) * x ^ α + c) / (x ^ α + c) ^ 2)
  let f₂ : ℝ → ℝ := fun x ↦
    c * α * x ^ (α - 1) * ((1 - α) * x ^ α + (1 + α) * c) / (x ^ α + c) ^ 3
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) hcont (f' := f₁) (f'' := f₂) ?_ ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    have hev : holderAuxB ν c =ᶠ[𝓝 x] fun y : ℝ ↦ y - c * (y / (y ^ α + c)) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy
      have hy_pos : 0 < y := hy
      have hd_pos : 0 < y ^ α + c := add_pos (Real.rpow_pos_of_pos hy_pos _) hc
      rw [holderAuxB_def, hexp_eq, Real.rpow_add hy_pos, Real.rpow_one]
      field_simp [hd_pos.ne']
      ring
    have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ α) (α * x ^ (α - 1)) x :=
      (Real.hasStrictDerivAt_rpow_const_of_ne hx_pos.ne' α).hasDerivAt
    have hd_den_pos : 0 < x ^ α + c := add_pos (Real.rpow_pos_of_pos hx_pos _) hc
    have hd_quot : HasDerivAt (fun y : ℝ ↦ y / (y ^ α + c))
        (((1 - α) * x ^ α + c) / (x ^ α + c) ^ 2) x := by
      have hd := (hasDerivAt_id x).div (hd_pow.add_const c) hd_den_pos.ne'
      refine hd.congr_deriv ?_
      have hx_mul : x * (α * x ^ (α - 1)) = α * x ^ α := by
        calc x * (α * x ^ (α - 1)) = α * (x ^ (1 : ℝ) * x ^ (α - 1)) := by
              rw [Real.rpow_one]; ring
          _ = α * x ^ α := by rw [← Real.rpow_add hx_pos]; ring_nf
      rw [one_mul, id_eq, hx_mul]
      ring
    have hd_rhs : HasDerivAt (fun y : ℝ ↦ y - c * (y / (y ^ α + c))) (f₁ x) x :=
      (hasDerivAt_id x).sub (hd_quot.const_mul c)
    exact (hd_rhs.congr_of_eventuallyEq hev).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ α) (α * x ^ (α - 1)) x :=
      (Real.hasStrictDerivAt_rpow_const_of_ne hx_pos.ne' α).hasDerivAt
    have hd_den_pos : 0 < x ^ α + c := add_pos (Real.rpow_pos_of_pos hx_pos _) hc
    have hd_num : HasDerivAt (fun y : ℝ ↦ (1 - α) * y ^ α + c)
        ((1 - α) * (α * x ^ (α - 1))) x :=
      (hd_pow.const_mul (1 - α)).add_const c
    have hd_den : HasDerivAt (fun y : ℝ ↦ (y ^ α + c) ^ 2)
        (2 * (x ^ α + c) ^ (2 - 1) * (α * x ^ (α - 1))) x :=
      (hd_pow.add_const c).pow 2
    have hd_q : HasDerivAt (fun y : ℝ ↦ ((1 - α) * y ^ α + c) / (y ^ α + c) ^ 2)
        ((((1 - α) * (α * x ^ (α - 1))) * (x ^ α + c) ^ 2 -
          ((1 - α) * x ^ α + c) * (2 * (x ^ α + c) ^ (2 - 1) * (α * x ^ (α - 1)))) /
          ((x ^ α + c) ^ 2) ^ 2) x :=
      hd_num.div hd_den (pow_ne_zero 2 hd_den_pos.ne')
    have hd_f1 : HasDerivAt f₁ (f₂ x) x := by
      have hd := (hasDerivAt_const x (1 : ℝ)).sub (hd_q.const_mul c)
      refine hd.congr_deriv ?_
      dsimp only [f₂]
      field_simp [hd_den_pos.ne']
      ring
    exact hd_f1.hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    dsimp only [f₂]
    have h1 : 0 ≤ x ^ (α - 1) := Real.rpow_nonneg hx_pos.le _
    have h2 : 0 ≤ x ^ α := Real.rpow_nonneg hx_pos.le _
    have h3 : 0 ≤ 1 - α := by linarith
    have h4 : 0 ≤ 1 + α := by linarith
    positivity

private lemma le_holderRateQ_of_holderAuxB_le {Lν ν γ x y : ℝ} (hL : 0 < Lν)
    (hν : ν ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hle : holderAuxB ν (γ * holderConstK Lν ν) x ≤ y) :
    x ≤ holderRateQ Lν ν γ y := by
  have h1ν_pos : 0 < 1 + ν := by linarith [hν.1]
  have hterm2_nn : 0 ≤ Lν * (2 * γ * y) ^ ((1 + ν) / 2) * (1 + 1 / ν) ^ ν :=
    mul_nonneg (mul_nonneg hL.le (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (one_add_inv_nonneg_of_mem_Icc hν) _)
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [holderRateQ_def]; positivity
  · set c : ℝ := γ * holderConstK Lν ν
    have hc_pos : 0 < c := mul_pos hγ (holderConstK_pos hL hν)
    set α : ℝ := (1 - ν) / (1 + ν)
    have hexp_eq : 2 / (1 + ν) = 1 + α := by
      dsimp only [α]; field_simp [h1ν_pos.ne']; ring
    by_cases hcase : c < x ^ α
    · have hden_lt : x ^ α + c < 2 * x ^ α := by linarith
      have hden_pos : 0 < x ^ α + c := add_pos (Real.rpow_pos_of_pos hx_pos _) hc_pos
      have hx_half : x / 2 ≤ holderAuxB ν c x := by
        rw [holderAuxB_def, hexp_eq, Real.rpow_add hx_pos, Real.rpow_one,
          div_le_div_iff₀ zero_lt_two hden_pos]
        nlinarith
      have hx_2y : x ≤ 2 * y := by linarith
      rw [holderRateQ_def]; linarith
    · push Not at hcase
      have hden_le : x ^ α + c ≤ 2 * c := by linarith
      have hden_pos : 0 < x ^ α + c := add_pos (Real.rpow_pos_of_pos hx_pos _) hc_pos
      have hpow_le : x ^ (2 / (1 + ν)) ≤ 2 * c * y := by
        have h1 : x ^ (2 / (1 + ν)) / (2 * c) ≤ holderAuxB ν c x :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le _) hden_pos hden_le
        have h2 := h1.trans hle
        linarith [(div_le_iff₀ (by positivity : 0 < 2 * c)).mp h2]
      have hp_nn : 0 ≤ (1 + ν) / 2 := by positivity
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) hpow_le hp_nn
      have hlhs : (x ^ (2 / (1 + ν))) ^ ((1 + ν) / 2) = x := by
        rw [← Real.rpow_mul hx_pos.le,
          show (2 / (1 + ν)) * ((1 + ν) / 2) = 1 by field_simp [h1ν_pos.ne'], Real.rpow_one]
      have hrhs : (2 * c * y) ^ ((1 + ν) / 2) =
          Lν * (2 * γ * y) ^ ((1 + ν) / 2) * (1 + 1 / ν) ^ ν := by
        have hrew : 2 * c * y =
            (2 * γ * y) * ((1 + 1 / ν) ^ (2 * ν / (1 + ν)) * Lν ^ (2 / (1 + ν))) := by
          dsimp only [c]; rw [holderConstK_def]; ring
        have hb1 : 0 ≤ 1 + 1 / ν := one_add_inv_nonneg_of_mem_Icc hν
        rw [hrew, Real.mul_rpow (by positivity)
            (mul_nonneg (Real.rpow_nonneg hb1 _) (Real.rpow_nonneg hL.le _)),
          Real.mul_rpow (Real.rpow_nonneg hb1 _) (Real.rpow_nonneg hL.le _),
          ← Real.rpow_mul hb1, ← Real.rpow_mul hL.le,
          show (2 * ν / (1 + ν)) * ((1 + ν) / 2) = ν by field_simp [h1ν_pos.ne'],
          show (2 / (1 + ν)) * ((1 + ν) / 2) = 1 by field_simp [h1ν_pos.ne'],
          Real.rpow_one]
        ring
      rw [hlhs, hrhs] at hrpow
      rw [holderRateQ_def]; linarith

/-- **Theorem 4 pathwise inequality (`thm:holder`, `main.tex:1319-1372`):** for any sequence of
nonnegative `(L_ν, ν)`-Hölder-self-bounded losses `h_t` (`0 ≤ L_ν`, `ν ∈ [0, 1]`, `0 < γ`, `0 < T`),
Algorithm 1 satisfies
`(1 / T) * ∑_{t < T} h_t(x_t) ≤ holderRateQ L_ν ν γ (‖x_0 - xStar‖ ^ 2 / (T * γ) +
  (2 / T) * ∑_{t < T} h_t(xStar))`. -/
theorem genPolyak_pathwise_holder_avg {Lν ν γ : ℝ} {T : ℕ} {x g : ℕ → H} {h : ℕ → H → ℝ}
    {xStar : H} (hL : 0 ≤ Lν) (hν : ν ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ) (hT : 0 < T)
    (hnonneg : ∀ t < T, ∀ y : H, 0 ≤ h t y)
    (hholder : ∀ t < T, IsHolderSelfBounded (h t) Lν ν)
    (hsub : ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h t y : EReal)) (x t))
    (hstep : ∀ t < T, x (t + 1) = genPolyakStep γ (h t) (g t) (x t)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t (x t) ≤
      holderRateQ Lν ν γ
        (‖x 0 - xStar‖ ^ 2 / ((T : ℝ) * γ) +
          (2 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t xStar) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set Y : ℝ := ‖x 0 - xStar‖ ^ 2 / ((T : ℝ) * γ) +
    (2 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t xStar
  have hY_nn : 0 ≤ Y := add_nonneg (by positivity)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht ↦
      hnonneg t (Finset.mem_range.mp ht) xStar))
  rcases hL.eq_or_lt with rfl | hL_pos
  · have hht_le : ∀ t < T, h t (x t) ≤ h t xStar := fun t ht ↦ by
      have hh := (isHolderSelfBounded_iff.mp (hholder t ht)).2.2.2 (x t) (g t) (hsub t ht)
      have h1ν_pos : 0 < 1 + ν := by linarith [hν.1]
      rw [Real.zero_rpow (by positivity : (2 : ℝ) / (1 + ν) ≠ 0), mul_zero, zero_mul] at hh
      have hg0 : g t = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (g t)])
      have h0_sub := apply_add_inner_le_of_mem_subdifferential (hsub t ht) xStar
      rw [hg0, inner_zero_left, add_zero] at h0_sub
      exact h0_sub
    have hsum_le : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t (x t) ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t xStar :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦
        hht_le t (Finset.mem_range.mp ht)) (by positivity)
    rw [holderRateQ_def, zero_mul, zero_mul, add_zero]
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, h t xStar :=
      Finset.sum_nonneg fun t ht ↦ hnonneg t (Finset.mem_range.mp ht) xStar
    have h1 : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t xStar ≤ 2 * Y := by
      dsimp only [Y]
      have hsq_nn : 0 ≤ ‖x 0 - xStar‖ ^ 2 / ((T : ℝ) * γ) := by positivity
      have hsc_nn : 0 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t xStar := by positivity
      linarith [show (2 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t xStar =
        2 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t xStar) by ring]
    exact hsum_le.trans h1
  · set Kν : ℝ := holderConstK Lν ν
    have hKν_pos : 0 < Kν := holderConstK_pos hL_pos hν
    set c : ℝ := γ * Kν
    have hc_pos : 0 < c := mul_pos hγ hKν_pos
    have h1ν_pos : 0 < 1 + ν := by linarith [hν.1]
    set α : ℝ := (1 - ν) / (1 + ν)
    have hstep_B : ∀ t < T,
        holderAuxB ν c (h t (x t)) ≤
          (‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2) / γ + 2 * h t xStar := fun t ht ↦ by
      set u : ℝ := h t (x t)
      have hu_nn : 0 ≤ u := hnonneg t ht (x t)
      have hstar_nn : 0 ≤ h t xStar := hnonneg t ht xStar
      by_cases hg0 : g t = 0
      · have hx_eq : x (t + 1) = x t := by rw [hstep t ht, hg0, genPolyakStep_zero_grad]
        have hu_le_star : u ≤ h t xStar := by
          have h0_sub := apply_add_inner_le_of_mem_subdifferential (hsub t ht) xStar
          rw [hg0, inner_zero_left, add_zero] at h0_sub
          exact h0_sub
        have hB_le_u : holderAuxB ν c u ≤ u := by
          rcases hu_nn.eq_or_lt with hu0 | hu_pos
          · rw [← hu0, holderAuxB_def, Real.zero_rpow (by positivity : (2 : ℝ) / (1 + ν) ≠ 0),
              zero_div]
          · rw [holderAuxB_def, show 2 / (1 + ν) = 1 + α by
              dsimp only [α]; field_simp [h1ν_pos.ne']; ring,
              Real.rpow_add hu_pos, Real.rpow_one]
            have hd_pos : 0 < u ^ α + c :=
              add_pos (Real.rpow_pos_of_pos hu_pos _) hc_pos
            rw [div_le_iff₀ hd_pos]
            nlinarith
        rw [hx_eq, sub_self, zero_div, zero_add]
        linarith
      · have hsq_step := genPolyak_pathwise_step_sq_le (xStar := xStar) hγ.le hu_nn hstar_nn
          (hsub t ht)
        rw [← hstep t ht] at hsq_step
        have hcancel_γ : 2 * γ * h t xStar / γ = 2 * h t xStar := by
          rw [mul_right_comm, mul_div_cancel_right₀ _ hγ.ne']
        rcases hu_nn.eq_or_lt with hu_eq0 | hu_pos
        · rw [← hu_eq0, holderAuxB_def, Real.zero_rpow (by positivity : (2 : ℝ) / (1 + ν) ≠ 0),
            zero_div]
          have heta_nn : 0 ≤ genPolyakStepsize γ (h t) (g t) (x t) * u ^ 2 :=
            mul_nonneg (genPolyakStepsize_nonneg _ hγ.le hu_nn) (sq_nonneg _)
          have hnum : 0 ≤ ‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2 + 2 * γ * h t xStar := by
            linarith
          have hdiv := div_nonneg hnum hγ.le
          rwa [add_div, hcancel_γ] at hdiv
        · have hinf_nn : 0 ≤ sInf (range (h t)) :=
            le_csInf (range_nonempty _) fun _ ⟨z, hz⟩ ↦ hz ▸ hnonneg t ht z
          have hgn_le : ‖g t‖ ^ 2 ≤ Kν * u ^ (2 * ν / (1 + ν)) := by
            have hh := (isHolderSelfBounded_iff.mp (hholder t ht)).2.2.2 (x t) (g t) (hsub t ht)
            have hle_u : h t (x t) - sInf (range (h t)) ≤ u := by dsimp only [u]; linarith
            have hexp_nn : 0 ≤ 2 * ν / (1 + ν) := div_nonneg (by linarith [hν.1]) h1ν_pos.le
            have hsub_nn : 0 ≤ h t (x t) - sInf (range (h t)) :=
              sub_nonneg.mpr (csInf_le (isHolderSelfBounded_iff.mp (hholder t ht)).2.2.1
                (mem_range_self _))
            exact hh.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hsub_nn hle_u hexp_nn) (holderConstK_nonneg hL_pos.le hν))
          have hgn_pos : 0 < ‖g t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
          have hfrac_le : u ^ α / Kν ≤ u / ‖g t‖ ^ 2 := by
            have hpow_pos : 0 < u ^ (2 * ν / (1 + ν)) := Real.rpow_pos_of_pos hu_pos _
            have h1 : u / (Kν * u ^ (2 * ν / (1 + ν))) ≤ u / ‖g t‖ ^ 2 :=
              div_le_div_of_nonneg_left hu_pos.le hgn_pos hgn_le
            have h2 : u ^ α / Kν = u / (Kν * u ^ (2 * ν / (1 + ν))) := by
              have hu_split : u ^ α * u ^ (2 * ν / (1 + ν)) = u := by
                rw [← Real.rpow_add hu_pos,
                  show α + 2 * ν / (1 + ν) = 1 by dsimp only [α]; field_simp [h1ν_pos.ne']; ring,
                  Real.rpow_one]
              rw [div_eq_div_iff hKν_pos.ne' (mul_ne_zero hKν_pos.ne' hpow_pos.ne')]
              calc u ^ α * (Kν * u ^ (2 * ν / (1 + ν)))
                  = Kν * (u ^ α * u ^ (2 * ν / (1 + ν))) := by ring
                _ = u * Kν := by rw [hu_split, mul_comm]
            exact h2.trans_le h1
          have hmin_le : min (u ^ α / Kν) γ * u ≤
              genPolyakStepsize γ (h t) (g t) (x t) * u ^ 2 := by
            rw [genPolyakStepsize_of_ne_zero γ (h t) (x t) hg0]
            have hrew : min (1 / ‖g t‖ ^ 2) (γ / u) * u ^ 2 = min (u / ‖g t‖ ^ 2) γ * u := by
              rw [pow_two u, ← mul_assoc, min_mul_of_nonneg _ _ hu_pos.le, one_div_mul_eq_div,
                div_mul_cancel₀ _ hu_pos.ne']
            rw [hrew]
            exact mul_le_mul_of_nonneg_right (min_le_min_right γ hfrac_le) hu_pos.le
          have hB_le_min : γ * holderAuxB ν c u ≤ min (u ^ α / Kν) γ * u := by
            rw [holderAuxB_def, show 2 / (1 + ν) = 1 + α by
              dsimp only [α]; field_simp [h1ν_pos.ne']; ring,
              Real.rpow_add hu_pos, Real.rpow_one, min_mul_of_nonneg _ _ hu_pos.le, le_min_iff]
            have hd_pos : 0 < u ^ α + c :=
              add_pos (Real.rpow_pos_of_pos hu_pos _) hc_pos
            have huα_pos : 0 < u ^ α := Real.rpow_pos_of_pos hu_pos _
            constructor
            · rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ hd_pos hKν_pos]
              have hc_def : c = γ * Kν := rfl
              nlinarith [mul_pos hu_pos huα_pos]
            · refine mul_le_mul_of_nonneg_left ?_ hγ.le
              rw [div_le_iff₀ hd_pos]
              nlinarith
          have hmul_step : γ * holderAuxB ν c u ≤
              ‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2 + 2 * γ * h t xStar := by
            linarith [hB_le_min.trans hmin_le]
          have hdiv := (le_div_iff₀' hγ).mpr hmul_step
          rwa [add_div, hcancel_γ] at hdiv
    have htel : ∑ t ∈ Finset.range T,
        ((‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2) / γ + 2 * h t xStar) ≤
        ‖x 0 - xStar‖ ^ 2 / γ + 2 * ∑ t ∈ Finset.range T, h t xStar := by
      have hdiff_sum : ∀ K : ℕ,
          ∑ t ∈ Finset.range K, (‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2) =
            ‖x 0 - xStar‖ ^ 2 - ‖x K - xStar‖ ^ 2 := fun K ↦ by
        induction K with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [Finset.sum_add_distrib, ← Finset.sum_div, hdiff_sum T, ← Finset.mul_sum]
      have hnn : 0 ≤ ‖x T - xStar‖ ^ 2 / γ := by positivity
      linarith [show (‖x 0 - xStar‖ ^ 2 - ‖x T - xStar‖ ^ 2) / γ =
        ‖x 0 - xStar‖ ^ 2 / γ - ‖x T - xStar‖ ^ 2 / γ by ring]
    have hsum_B : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, holderAuxB ν c (h t (x t)) ≤ Y := by
      have h1 := Finset.sum_le_sum fun t ht ↦ hstep_B t (Finset.mem_range.mp ht)
      have hm := mul_le_mul_of_nonneg_left (h1.trans htel) (by positivity : 0 ≤ 1 / (T : ℝ))
      refine hm.trans_eq ?_
      dsimp only [Y]
      field_simp [hT_pos.ne', hγ.ne']
    have hconv_B := (convexOn_holderAuxB hν hc_pos).2
    have hjensen := hconv_B.map_sum_le (t := Finset.range T) (w := fun _ ↦ 1 / (T : ℝ))
      (p := fun t ↦ h t (x t)) (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hT_pos.ne'])
      (fun t ht ↦ hnonneg t (Finset.mem_range.mp ht) (x t))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    have havg_nn : 0 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t (x t) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht ↦
        hnonneg t (Finset.mem_range.mp ht) (x t))
    exact le_holderRateQ_of_holderAuxB_le hL_pos hν hγ havg_nn hY_nn (hjensen.trans hsum_B)

private lemma rpow_le_self_add_one {u q : ℝ} (hu : 0 ≤ u) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    u ^ q ≤ u + 1 := by
  by_cases hu1 : u ≤ 1
  · exact (Real.rpow_le_one hu hu1 hq0).trans (by linarith)
  · push Not at hu1
    exact ((Real.rpow_le_rpow_of_exponent_le hu1.le hq1).trans_eq (Real.rpow_one u)).trans
      (by linarith)

/-- **Theorem 4 (`thm:holder`, `main.tex:1303-1374`):** for nonnegative
`(L_ν, ν)`-Hölder-self-bounded stochastic losses `h(·, ξ)` (`0 ≤ L_ν`, `ν ∈ [0, 1]`, `0 < γ`,
`0 < T`), Algorithm 1 (`genPolyakIter`) achieves
`(1 / T) * ∑_{t < T} E[H(x_t)] ≤ holderRateQ L_ν ν γ (‖x₀ - xStar‖ ^ 2 / (T * γ) + 2 * H(xStar))`,
recovering both the `G`-Lipschitz (`ν = 0`) and `L`-self-bounded / `L`-smooth (`ν = 1`) rates up to
constant factors. -/
theorem genPolyak_stoch_holder_avg {S Ω : Type*} [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure S} [IsProbabilityMeasure D]
    {Lν ν γ : ℝ} {h : H → S → ℝ} {G : H → S → H} {ξ : ℕ → Ω → S} {x₀ xStar : H} {T : ℕ}
    (hL : 0 ≤ Lν) (hν : ν ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ) (hT : 0 < T)
    (hh_meas : Measurable (Function.uncurry h)) (hG_meas : Measurable (Function.uncurry G))
    (hnonneg : ∀ (y : H) (s : S), 0 ≤ h y s)
    (hholder : ∀ s : S, IsHolderSelfBounded (fun y ↦ h y s) Lν ν)
    (hG_sub : ∀ (y : H) (s : S),
      G y s ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z s : EReal)) y)
    (hξ_meas : ∀ k : ℕ, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hlaw : ∀ k : ℕ, HasLaw (ξ k) D P) (hint_star : Integrable (fun s ↦ h xStar s) D) :
    let x := fun t ω ↦ genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, expectedObj h D (x t ω) ∂P ≤
      holderRateQ Lν ν γ
        (‖x₀ - xStar‖ ^ 2 / ((T : ℝ) * γ) + 2 * expectedObj h D xStar) := by
  intro x
  set Kν : ℝ := holderConstK Lν ν
  have hKν_nn : 0 ≤ Kν := holderConstK_nonneg hL hν
  set Mc : ℝ := Kν + 1
  have hMc_pos : 0 < Mc := by dsimp only [Mc]; positivity
  have h1ν_pos : 0 < 1 + ν := by linarith [hν.1]
  have hdom : ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (y : H) (s : S), h y s ≤ A * h xStar s + B * ‖y - xStar‖ ^ 2 + C := by
    refine ⟨2, 2 * Mc, 1, zero_le_two, by positivity, zero_le_one, fun y s ↦ ?_⟩
    set g : H := G y s
    have hg_sub := hG_sub y s
    have h1 := apply_add_inner_le_of_mem_subdifferential hg_sub xStar
    rw [show xStar - y = -(y - xStar) by abel, inner_neg_right] at h1
    have hdiff_le : h y s - h xStar s ≤ ‖g‖ * ‖y - xStar‖ :=
      (by linarith : h y s - h xStar s ≤ ⟪g, y - xStar⟫).trans (real_inner_le_norm _ _)
    have hinf_nn : 0 ≤ sInf (range fun z ↦ h z s) :=
      le_csInf (range_nonempty _) fun _ ⟨z, hz⟩ ↦ hz ▸ hnonneg z s
    have hsub_nn : 0 ≤ h y s - sInf (range fun z ↦ h z s) :=
      sub_nonneg.mpr (csInf_le (isHolderSelfBounded_iff.mp (hholder s)).2.2.1 (mem_range_self y))
    have hsub_le_u : h y s - sInf (range fun z ↦ h z s) ≤ h y s := by linarith
    have hq0 : 0 ≤ 2 * ν / (1 + ν) := div_nonneg (by linarith [hν.1]) h1ν_pos.le
    have hq1 : 2 * ν / (1 + ν) ≤ 1 := (div_le_one h1ν_pos).mpr (by linarith [hν.2])
    have hgn_le : ‖g‖ ^ 2 ≤ Mc * (h y s + 1) := by
      have hh := (isHolderSelfBounded_iff.mp (hholder s)).2.2.2 y g hg_sub
      have hr1 := Real.rpow_le_rpow hsub_nn hsub_le_u hq0
      have hr2 := rpow_le_self_add_one (hnonneg y s) hq0 hq1
      calc ‖g‖ ^ 2 ≤ Kν * (h y s - sInf (range fun z ↦ h z s)) ^ (2 * ν / (1 + ν)) := hh
        _ ≤ Kν * (h y s + 1) := mul_le_mul_of_nonneg_left (hr1.trans hr2) hKν_nn
        _ ≤ Mc * (h y s + 1) := mul_le_mul_of_nonneg_right (by dsimp only [Mc]; linarith)
            (by linarith [hnonneg y s])
    have hmul4 : 4 * Mc * (h y s - h xStar s) ≤ Mc * (h y s + 1 + 4 * Mc * ‖y - xStar‖ ^ 2) := by
      calc 4 * Mc * (h y s - h xStar s)
          ≤ 4 * Mc * (‖g‖ * ‖y - xStar‖) := mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        _ ≤ ‖g‖ ^ 2 + 4 * Mc ^ 2 * ‖y - xStar‖ ^ 2 := by
            nlinarith [sq_nonneg (‖g‖ - 2 * Mc * ‖y - xStar‖)]
        _ ≤ Mc * (h y s + 1) + 4 * Mc ^ 2 * ‖y - xStar‖ ^ 2 := by linarith
        _ = Mc * (h y s + 1 + 4 * Mc * ‖y - xStar‖ ^ 2) := by ring
    have h4 : 4 * (h y s - h xStar s) ≤ h y s + 1 + 4 * Mc * ‖y - xStar‖ ^ 2 := by
      have hm : Mc * (4 * (h y s - h xStar s)) ≤ Mc * (h y s + 1 + 4 * Mc * ‖y - xStar‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left hm hMc_pos
    nlinarith [hnonneg xStar s, mul_nonneg hMc_pos.le (sq_nonneg ‖y - xStar‖)]
  obtain ⟨_, _, hint_sample, _, hexp_eq⟩ :=
    genPolyakIter_expectation_eq_of_quad_domination (x₀ := x₀) hγ.le hh_meas hG_meas hnonneg hG_sub
      hξ_meas hindep hlaw hint_star hdom
  have hint_star_ξ : ∀ t : ℕ, Integrable (fun ω ↦ h xStar (ξ t ω)) P := fun t ↦
    (hlaw t).integrable_comp hint_star
  have hexp_star : ∀ t : ℕ, ∫ ω, h xStar (ξ t ω) ∂P = expectedObj h D xStar := fun t ↦ by
    rw [expectedObj_def]
    exact (hlaw t).integral_comp
      (hh_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
  set Y : Ω → ℝ := fun ω ↦ ‖x₀ - xStar‖ ^ 2 / ((T : ℝ) * γ) +
    (2 / (T : ℝ)) * ∑ t ∈ Finset.range T, h xStar (ξ t ω)
  have hY_nn : ∀ ω : Ω, 0 ≤ Y ω := fun ω ↦ add_nonneg (by positivity)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ hnonneg xStar (ξ t ω)))
  have hY_int : Integrable Y P :=
    (integrable_const _).add ((integrable_sum_range_h fun t _ ↦ hint_star_ξ t).const_mul _)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hY_exp : ∫ ω, Y ω ∂P =
      ‖x₀ - xStar‖ ^ 2 / ((T : ℝ) * γ) + 2 * expectedObj h D xStar := by
    dsimp only [Y]
    rw [integral_add (integrable_const _)
      ((integrable_sum_range_h fun t _ ↦ hint_star_ξ t).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_sum_range_h (fun t _ ↦ hint_star_ξ t),
      Finset.sum_congr rfl fun t _ ↦ hexp_star t, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp [hT_pos.ne']
  set p : ℝ := (1 + ν) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by dsimp only [p]; linarith [hν.2]
  have hrpow_int : Integrable (fun ω ↦ (2 * γ * Y ω) ^ p) P := by
    have hm : AEStronglyMeasurable (fun ω ↦ (2 * γ * Y ω) ^ p) P :=
      Continuous.comp_aestronglyMeasurable (Real.continuous_rpow_const hp0)
        (hY_int.const_mul (2 * γ)).aestronglyMeasurable
    refine Integrable.mono' ((hY_int.const_mul (2 * γ)).add (integrable_const 1)) hm
      (Eventually.of_forall fun ω ↦ ?_)
    have hu : 0 ≤ 2 * γ * Y ω := mul_nonneg (by positivity) (hY_nn ω)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hu p)]
    exact rpow_le_self_add_one hu hp0 hp1
  have hjensen_rpow : ∫ ω, (2 * γ * Y ω) ^ p ∂P ≤
      (2 * γ * (‖x₀ - xStar‖ ^ 2 / ((T : ℝ) * γ) + 2 * expectedObj h D xStar)) ^ p := by
    have hj := (Real.concaveOn_rpow hp0 hp1).le_map_integral
      (Real.continuous_rpow_const hp0).continuousOn isClosed_Ici
      (Eventually.of_forall fun ω ↦ mul_nonneg (by positivity) (hY_nn ω))
      (hY_int.const_mul (2 * γ)) hrpow_int
    rw [integral_const_mul, hY_exp] at hj
    exact hj
  set coeff : ℝ := Lν * (1 + 1 / ν) ^ ν
  have hcoeff_nn : 0 ≤ coeff :=
    mul_nonneg hL (Real.rpow_nonneg (one_add_inv_nonneg_of_mem_Icc hν) _)
  have hpath : ∀ ω : Ω,
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, h (x t ω) (ξ t ω) ≤
        2 * Y ω + coeff * (2 * γ * Y ω) ^ p := fun ω ↦ by
    have hp_ineq := genPolyak_pathwise_holder_avg (Lν := Lν) (ν := ν) (γ := γ) (T := T)
      (x := fun t ↦ x t ω) (g := fun t ↦ G (x t ω) (ξ t ω)) (h := fun t y ↦ h y (ξ t ω))
      (xStar := xStar) hL hν hγ hT (fun t _ y ↦ hnonneg y (ξ t ω))
      (fun t _ ↦ hholder (ξ t ω)) (fun t _ ↦ hG_sub (x t ω) (ξ t ω))
      (fun t _ ↦ genPolyakIter_succ γ h G (fun k ↦ ξ k ω) x₀ t)
    have hx0 : x 0 ω = x₀ := genPolyakIter_zero γ h G (fun k ↦ ξ k ω) x₀
    rw [hx0, holderRateQ_def] at hp_ineq
    dsimp only [Y, coeff, p]
    linarith
  have hint_lhs : Integrable
      (fun ω ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, h (x t ω) (ξ t ω)) P :=
    (integrable_sum_range_h fun t _ ↦ hint_sample t).const_mul _
  have hint_rhs : Integrable (fun ω ↦ 2 * Y ω + coeff * (2 * γ * Y ω) ^ p) P :=
    (hY_int.const_mul 2).add (hrpow_int.const_mul coeff)
  have hineq := integral_mono hint_lhs hint_rhs hpath
  rw [integral_const_mul, integral_sum_range_h (fun t _ ↦ hint_sample t),
    Finset.sum_congr rfl fun t _ ↦ hexp_eq t,
    integral_add (hY_int.const_mul 2) (hrpow_int.const_mul coeff),
    integral_const_mul, integral_const_mul, hY_exp] at hineq
  have hmul_j := mul_le_mul_of_nonneg_left hjensen_rpow hcoeff_nn
  rw [holderRateQ_def]
  dsimp only [coeff, p] at hineq hmul_j
  linarith

/-- Non-vacuity witness for Corollary 1 and Theorem 4: the convex `1`-smooth quadratic objective
`f(x, _) = x ^ 2 / 2` on `ℝ` (`D = P = Measure.dirac ()`) simultaneously satisfies all hypotheses
of `spsPlus_uncapped_convergence` and `genPolyak_stoch_holder_avg` (`L = 1`, `ν = 1`,
`xStar = 0`). -/
theorem spsPlus_and_holder_nonvacuity :
    let f : ℝ → Unit → ℝ := fun x _ ↦ x ^ 2 / 2
    let G : ℝ → Unit → ℝ := fun x _ ↦ x
    let D : Measure Unit := Measure.dirac ()
    let P : Measure Unit := Measure.dirac ()
    let ξ : ℕ → Unit → Unit := fun _ _ ↦ ()
    (∀ s : Unit, ConvexOn ℝ univ (fun x ↦ f x s)) ∧
    (∀ s : Unit, IsSelfBounded (fun x ↦ f x s) 1) ∧
    (∀ s : Unit, IsHolderSelfBounded (fun x ↦ f x s) 1 1) ∧
    IsMinOn (expectedObj f D) univ (0 : ℝ) ∧
    (∀ (x₀ : ℝ) (T : ℕ), 0 < T →
      let x := fun t (ω : Unit) ↦
        uncappedGenPolyakIter (spsPlusTransform f 0) G (fun k ↦ ξ k ω) x₀ t
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          (∫ ω, expectedObj f D (x t ω) ∂P - expectedObj f D 0) ≤
        2 * 1 * ‖x₀ - (0 : ℝ)‖ ^ 2 / T) := by
  intro f G D P ξ
  have hsmooth : ∀ s : Unit, TauCeti.HasLipschitzGrad 1 (fun x ↦ f x s) (fun x ↦ G x s) :=
    fun _ ↦ by
      rw [TauCeti.hasLipschitzGrad_iff]
      refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by dsimp only [G]; simp⟩
      have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) x x := by
        simpa [show 2 * x / 2 = x by ring] using (((hasDerivAt_id x).pow 2).div_const 2)
      refine hd.hasFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp [G, innerSL_apply_apply, mul_comm]
  have hconv : ∀ s : Unit, ConvexOn ℝ univ (fun x ↦ f x s) := fun _ ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [f]; simp only [smul_eq_mul]
    have hid : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
        a * b * (x - y) ^ 2 / 2 := by rw [show b = 1 - a by linarith]; ring
    linarith [show 0 ≤ a * b * (x - y) ^ 2 / 2 by positivity]
  have hbdd : ∀ s : Unit, BddBelow (range fun x ↦ f x s) := fun _ ↦
    ⟨0, fun _ ⟨x, hx⟩ ↦ by subst hx; dsimp only [f]; positivity⟩
  have hsb : ∀ s : Unit, IsSelfBounded (fun x ↦ f x s) 1 := fun s ↦
    isSelfBounded_of_hasLipschitzGrad (hsmooth s) (hbdd s)
  have hholder : ∀ s : Unit, IsHolderSelfBounded (fun x ↦ f x s) 1 1 := fun s ↦
    isHolderSelfBounded_one_iff.mpr (hsb s)
  have hF_eq : ∀ x : ℝ, expectedObj f D x = x ^ 2 / 2 := fun x ↦ by
    rw [expectedObj_def]; simp [D, f]
  have hmin : IsMinOn (expectedObj f D) univ (0 : ℝ) := fun x _ ↦
    show expectedObj f D 0 ≤ expectedObj f D x by rw [hF_eq 0, hF_eq x]; norm_num; positivity
  refine ⟨hconv, hsb, hholder, hmin, fun x₀ T hT ↦ ?_⟩
  have hh_eq : spsPlusTransform f 0 = f := by
    ext x s; rw [spsPlusTransform_def]; dsimp only [f]
    simp only [zero_pow two_ne_zero, zero_div, sub_zero, max_eq_left_iff]; positivity
  have hG_sub : ∀ (y : ℝ) (s : Unit),
      G y s ∈ TauCeti.subdifferential (innerₗ ℝ)
        (fun z ↦ (spsPlusTransform f 0 z s : EReal)) y := fun y s ↦ by
    rw [hh_eq, TauCeti.mem_subdifferential_coe_iff]; intro z
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real]; dsimp only [f, G]; nlinarith [sq_nonneg (z - y)]
  have hsub_ne : ∀ (y : ℝ) (s : Unit),
      (TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (f z s : EReal)) y).Nonempty := fun y s ↦
    ⟨G y s, by rw [← hh_eq]; exact hG_sub y s⟩
  have hf_meas : Measurable (Function.uncurry f) :=
    ((measurable_fst.pow_const 2).div_const 2)
  have hG_meas : Measurable (Function.uncurry G) := measurable_fst
  have hindep : iIndepFun ξ P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hmem : ∀ i ∈ S, () ∈ sets i
    · have hinter : (⋂ i ∈ S, ξ i ⁻¹' sets i) = univ := by
        ext u; cases u; simpa [ξ] using hmem
      rw [hinter, show P univ = 1 by simp [P]]
      symm; refine Finset.prod_eq_one fun i hi ↦ ?_
      have hp : ξ i ⁻¹' sets i = univ := by ext u; cases u; simpa [ξ] using hmem i hi
      simp [hp, P]
    · push Not at hmem; obtain ⟨i₀, hi₀, hnot⟩ := hmem
      have hinter : (⋂ i ∈ S, ξ i ⁻¹' sets i) = ∅ := by
        ext u; cases u; simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false,
          not_forall]; exact ⟨i₀, hi₀, hnot⟩
      rw [hinter, measure_empty]; symm
      refine Finset.prod_eq_zero hi₀ ?_
      have hp : ξ i₀ ⁻¹' sets i₀ = ∅ := by ext u; cases u; simpa [ξ] using hnot
      simp [hp]
  have hlaw : ∀ k : ℕ, HasLaw (ξ k) D P := fun _ ↦
    ⟨measurable_const.aemeasurable, by simp [P, D, ξ]⟩
  have hcor := (spsPlus_uncapped_convergence (P := P) (D := D) (L := 1) (f := f) (G_h := G)
    (ξ := ξ) (x₀ := x₀) (xStar := 0) (T := T) one_pos hT hf_meas hG_meas hconv hsb hsub_ne hmin
    hG_sub (fun _ ↦ measurable_const) hindep hlaw Integrable.of_finite Integrable.of_finite).1
  have hinf0 : sInf (range fun y : ℝ ↦ f y ()) = 0 :=
    le_antisymm (csInf_le (hbdd ()) (mem_range_self (0 : ℝ)) |>.trans_eq (by simp [f]))
      (le_csInf (range_nonempty _) fun _ ⟨y, hy⟩ ↦ by subst hy; dsimp only [f]; positivity)
  have hσ0 : expectedObj f D 0 - ∫ s, sInf (range fun y ↦ f y s) ∂D = 0 := by
    rw [hF_eq 0]; simp [D, hinf0]
  rwa [hσ0, mul_zero, Real.sqrt_zero, zero_mul, zero_div, add_zero] at hcor

end HolderSelfBounded

end Papers.arxiv_2505_20219

end
