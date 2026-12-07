module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "On Approximate
   Representation of Fractional Brownian Motion", arXiv:2503.04575,
   https://arxiv.org/abs/2503.04575, DOI: https://doi.org/10.1007/s11009-025-10219-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Pfaff
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Papers.arxiv_2503_04575.PowerLegendre

import PaperLib.Analysis.RadonTransform.AbelFunkInversion
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Decreusefond–Üstünel Kernel, Riemann–Liouville Factorization, and Kernel Norms

Formalization under standard Lean axioms of the fractional Brownian motion integral kernel `k_H`,
normalizing constant `a_H`, Riemann–Liouville fractional integral and derivative operators,
four-operator factorization of `𝒦_H`, covariance kernel representation, squared `L²([0, T]²)` norm,
and kernel decay bound from Konstantin A. Rybakov, *On Approximate Representation of Fractional
Brownian Motion* (`arXiv:2503.04575v3`, `Rybakov_arXiv_v3.tex`).

## Main declarations

- **Normalizing constant & kernel**: `fbmKernelConst`, `fbmKernelConst_half`,
  `fbmKernelConst_pos`, `fbmKernelConst_eq_reflection`, `fbmKernel`, `fbmKernelLiteral`,
  `fbmKernel_half`, `fbmKernel_scale`, `fbmKernel_nonneg`, `abs_fbmKernel_le`.
- **Fractional operators**: `mulPowerOp`, `rlFracIntegral`, `rlFracDeriv`, `rlFracOp`,
  `rlFracIntegral_rpow`, `rlFracOp_rpow_of_neg_one_lt`.
- **Integral operator & factorizations**: `fbmKernelOp`, `fbmFactoredOp`, `fbmFactoredOp_pow`,
  `fbmFactoredOp_unified_left`, `fbmFactoredOp_unified_right`, `fbmKernelOp_eq_fbmFactoredOp`.
- **Covariance identity & `L²([0, T]²)` norm**: `integral_fbmKernel_mul_eq_fbmCov`,
  `integral_sq_fbmKernel_Icc_prod`, `integral_sq_fbmKernelLiteral_ne`.

## Source correspondence

Read against `Rybakov_arXiv_v3.tex` (`arXiv:2503.04575v3`):
Section 2 (unlabelled displays for `k_H` and `a_H`, lines 105–112; covariance and `L²([0, T]²)`
norm Eq. (4), lines 123–134); Section 3
(Eqs. (6)–(7), lines 149–168); Section 4 (Eq. (20),
line 289; Remark 2 and Eq. (23), lines 392–418); Section 5,
Remark 3 (line 629).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04575

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Nat NNReal Topology

/-! ### 1. Normalizing Constant `a_H` and Decreusefond–Üstünel Kernel `k_H` -/

section KernelDefs

/-- Normalizing constant
`a_H = √(2 H Γ(H + 1 / 2) Γ(3 / 2 - H) / Γ(2 - 2 H))` for Hurst parameter `H`. -/
def fbmKernelConst (H : ℝ) : ℝ :=
  Real.sqrt (2 * H * Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H) / Real.Gamma (2 - 2 * H))

/-- Definitional formula for `fbmKernelConst`. -/
theorem fbmKernelConst_def (H : ℝ) :
    fbmKernelConst H = Real.sqrt
      (2 * H * Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H) / Real.Gamma (2 - 2 * H)) := by
  rfl

/-- At `H = 1 / 2`, the normalizing constant satisfies `a_{1/2} = 1`. -/
theorem fbmKernelConst_half : fbmKernelConst (1 / 2) = 1 := by
  rw [fbmKernelConst_def]
  norm_num [Real.Gamma_one]

/-- For every `H ∈ (0, 1)`, `0 < fbmKernelConst H`. -/
theorem fbmKernelConst_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) : 0 < fbmKernelConst H := by
  rw [fbmKernelConst_def]
  have h1 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (3 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (2 - 2 * H) := Real.Gamma_pos_of_pos (by linarith)
  exact Real.sqrt_pos.mpr (by positivity)

/-- Euler reflection identity for `a_H` when `H ∈ (0, 1)` and `H ≠ 1 / 2`:
`a_H = √(π H (1 - 2 H) / (Γ(2 - 2 H) cos(π H)))`. -/
theorem fbmKernelConst_eq_reflection {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hH_half : H ≠ 1 / 2) :
    fbmKernelConst H = Real.sqrt
      (Real.pi * H * (1 - 2 * H) / (Real.Gamma (2 - 2 * H) * Real.cos (Real.pi * H))) := by
  rw [fbmKernelConst_def]
  congr 1
  have hne_half : 1 / 2 - H ≠ 0 := sub_ne_zero.mpr hH_half.symm
  have hG32 : Real.Gamma (3 / 2 - H) = (1 / 2 - H) * Real.Gamma (1 / 2 - H) := by
    rw [show (3 / 2 - H : ℝ) = (1 / 2 - H) + 1 by ring, Real.Gamma_add_one hne_half]
  have hrefl : Real.Gamma (1 / 2 - H) * Real.Gamma (H + 1 / 2) =
      Real.pi / Real.cos (Real.pi * H) := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 2 - H)
    rw [show 1 - (1 / 2 - H) = H + 1 / 2 by ring,
      show Real.pi * (1 / 2 - H) = Real.pi / 2 - Real.pi * H by ring,
      Real.sin_pi_div_two_sub] at h
    exact h
  have hcos_ne : Real.cos (Real.pi * H) ≠ 0 := by
    intro hc
    have hpos1 : 0 < Real.pi * H := mul_pos Real.pi_pos hH0
    have hlt1 : Real.pi * H < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hH1
    rcases lt_or_gt_of_ne hH_half with hlt | hgt
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by nlinarith [Real.pi_pos]⟩).ne' hc
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])).ne hc
  rw [hG32]
  have hnum : 2 * H * Real.Gamma (H + 1 / 2) * ((1 / 2 - H) * Real.Gamma (1 / 2 - H)) =
      Real.pi * H * (1 - 2 * H) / Real.cos (Real.pi * H) := by
    calc 2 * H * Real.Gamma (H + 1 / 2) * ((1 / 2 - H) * Real.Gamma (1 / 2 - H))
        = 2 * H * (1 / 2 - H) * (Real.Gamma (1 / 2 - H) * Real.Gamma (H + 1 / 2)) := by ring
      _ = 2 * H * (1 / 2 - H) * (Real.pi / Real.cos (Real.pi * H)) := by rw [hrefl]
      _ = _ := by field_simp [hcos_ne]
  rw [hnum, div_div, mul_comm (Real.cos (Real.pi * H))]

/-- Decreusefond–Üstünel Volterra kernel `k_H(t, τ)` with restored `1 / Γ(H + 1 / 2)`
normalization so that `∫_0^t k_H(t, τ) g(τ) dτ = (𝒦_H g)(t)` and `‖k_H‖² = T^{2H+1}/(2H+1)`. -/
def fbmKernel (H t τ : ℝ) : ℝ :=
  if 0 < τ ∧ τ < t then
    (fbmKernelConst H / Real.Gamma (H + 1 / 2)) * (t - τ) ^ (H - 1 / 2) *
      Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ)
  else 0

/-- Definitional formula for `fbmKernel`. -/
theorem fbmKernel_def (H t τ : ℝ) :
    fbmKernel H t τ =
      if 0 < τ ∧ τ < t then
        (fbmKernelConst H / Real.Gamma (H + 1 / 2)) * (t - τ) ^ (H - 1 / 2) *
          Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ)
      else 0 := by
  rfl

/-- Unnormalized kernel formula written in Section 2 (line 106) of `Rybakov_arXiv_v3.tex`,
omitting the `1 / Γ(H + 1 / 2)` denominator factor. -/
def fbmKernelLiteral (H t τ : ℝ) : ℝ :=
  if 0 < τ ∧ τ < t then
    fbmKernelConst H * (t - τ) ^ (H - 1 / 2) *
      Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ)
  else 0

/-- Exact ratio `fbmKernelLiteral H t τ = Γ(H + 1 / 2) * fbmKernel H t τ` for `0 < H`. -/
theorem fbmKernelLiteral_eq_gamma_mul {H : ℝ} (hH : 0 < H) (t τ : ℝ) :
    fbmKernelLiteral H t τ = Real.Gamma (H + 1 / 2) * fbmKernel H t τ := by
  have hG : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  simp only [fbmKernelLiteral, fbmKernel_def]
  split_ifs with h
  · field_simp [hG]
  · ring

/-- At `H = 1 / 2`, `fbmKernel (1 / 2) t τ` reduces to the indicator `1_{(0, t)}(τ)`. -/
theorem fbmKernel_half (t τ : ℝ) :
    fbmKernel (1 / 2) t τ = if 0 < τ ∧ τ < t then 1 else 0 := by
  simp only [fbmKernel_def, fbmKernelConst_half]
  split_ifs with h
  · norm_num [Real.Gamma_one, Real.gaussHypergeometric_zero_left]
  · rfl

/-- Scaling identity `k_H(a t, a τ) = a ^ (H - 1 / 2) * k_H(t, τ)` for `0 < a`. -/
theorem fbmKernel_scale {H a : ℝ} (ha : 0 < a) (t τ : ℝ) :
    fbmKernel H (a * t) (a * τ) = a ^ (H - 1 / 2) * fbmKernel H t τ := by
  simp only [fbmKernel_def]
  split_ifs with h1 h2 h2
  · rw [← mul_sub, Real.mul_rpow ha.le (sub_nonneg.mpr h2.2.le), mul_div_mul_left _ _ ha.ne']
    ring
  · exfalso; exact h2 ⟨pos_of_mul_pos_right h1.1 ha.le, (mul_lt_mul_iff_of_pos_left ha).mp h1.2⟩
  · exfalso; exact h1 ⟨mul_pos ha h2.1, (mul_lt_mul_iff_of_pos_left ha).mpr h2.2⟩
  · ring

/-- Measurability of `fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2` for `0 < H`. -/
theorem measurable_fbmKernel {H : ℝ} (hH : 0 < H) :
    Measurable (fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hopen : IsOpen S :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      (fbmKernelConst H / Real.Gamma (H + 1 / 2)) * (p.1 - p.2) ^ (H - 1 / 2) *
        Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - p.1 / p.2)) S := by
    refine (continuousOn_const.mul ((continuous_fst.sub continuous_snd).continuousOn.rpow_const
      fun p (hp : 0 < p.2 ∧ p.2 < p.1) ↦ Or.inl (sub_ne_zero.mpr hp.2.ne'))).mul ?_
    refine (Real.contDiffOn_gaussHypergeometric (1 / 2 - H) (H - 1 / 2)
      (fun m ↦ by positivity) (n := 0)).continuousOn.comp ?_ ?_
    · exact continuousOn_const.sub (continuous_fst.continuousOn.div continuous_snd.continuousOn
        fun p (hp : 0 < p.2 ∧ p.2 < p.1) ↦ hp.1.ne')
    · intro p (hp : 0 < p.2 ∧ p.2 < p.1)
      have hlt : 1 - p.1 / p.2 < 1 := by
        rw [sub_lt_self_iff]; exact div_pos (hp.1.trans hp.2) hp.1
      exact hlt
  have hfun : (fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2) =
      S.piecewise (fun p : ℝ × ℝ ↦
        (fbmKernelConst H / Real.Gamma (H + 1 / 2)) * (p.1 - p.2) ^ (H - 1 / 2) *
          Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - p.1 / p.2))
        (fun _ : ℝ × ℝ ↦ (0 : ℝ)) := by
    ext p; simp [fbmKernel_def, S, Set.piecewise]
  rw [hfun]
  exact hcont.measurable_piecewise continuousOn_const hopen.measurableSet

end KernelDefs

/-! ### 2. Multiplication and Riemann–Liouville Fractional Operators -/

section FractionalOperators

/-- Power-weight multiplication operator `(𝒜_{f_α} g)(t) = t ^ α * g(t)`. -/
def mulPowerOp (α : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := t ^ α * g t

/-- Definitional formula for `mulPowerOp`. -/
theorem mulPowerOp_def (α : ℝ) (g : ℝ → ℝ) (t : ℝ) : mulPowerOp α g t = t ^ α * g t := by rfl

/-- Left-sided Riemann–Liouville fractional integral `(𝒥_{0+}^β g)(t)` anchored at `0`. -/
def rlFracIntegral (β : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  MeasureTheory.riemannLiouvilleIntegral β 0 g t

/-- Definitional formula for `rlFracIntegral`. -/
theorem rlFracIntegral_def (β : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    rlFracIntegral β g t = MeasureTheory.riemannLiouvilleIntegral β 0 g t := by rfl

/-- Left-sided Riemann–Liouville fractional derivative `(𝒟_{0+}^β g)(t)` anchored at `0`
for `β > 0`, with `n = ⌊β⌋ + 1` (Remark 2 of `Rybakov_arXiv_v3.tex`). -/
def rlFracDeriv (β : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  let n : ℕ := Nat.floor β + 1
  iteratedDeriv n (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - β) 0 g) t

/-- Definitional formula for `rlFracDeriv`. -/
theorem rlFracDeriv_def (β : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    rlFracDeriv β g t =
      let n : ℕ := Nat.floor β + 1
      iteratedDeriv n (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - β) 0 g) t := by
  rfl

/-- Extended Riemann–Liouville fractional operator `𝒥_{0+}^β` for arbitrary real order
`β ∈ ℝ`: `𝒥_{0+}^β` for `β > 0`, `id` for `β = 0`, and `𝒟_{0+}^{-β}` for `β < 0`. -/
def rlFracOp (β : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < β then rlFracIntegral β g t
  else if β = 0 then g t
  else rlFracDeriv (-β) g t

/-- For `0 < β`, `rlFracOp β` agrees with `rlFracIntegral β`. -/
@[simp, grind =]
theorem rlFracOp_of_pos {β : ℝ} (hβ : 0 < β) (g : ℝ → ℝ) (t : ℝ) :
    rlFracOp β g t = rlFracIntegral β g t := by
  simp [rlFracOp, hβ]

/-- At `β = 0`, `rlFracOp 0` is the identity operator. -/
@[simp, grind =]
theorem rlFracOp_zero (g : ℝ → ℝ) (t : ℝ) : rlFracOp 0 g t = g t := by
  simp [rlFracOp]

/-- For `β < 0`, `rlFracOp β` agrees with `rlFracDeriv (-β)`. -/
theorem rlFracOp_of_neg {β : ℝ} (hβ : β < 0) (g : ℝ → ℝ) (t : ℝ) :
    rlFracOp β g t = rlFracDeriv (-β) g t := by
  simp [rlFracOp, hβ.not_gt, hβ.ne]

/-- Action of `𝒥_{0+}^β` on power functions `τ ^ α` for `-1 < α`, `0 < β`, and `0 < t`:
`𝒥_{0+}^β(τ ^ α)(t) = (Γ(α + 1) / Γ(α + β + 1)) * t ^ (α + β)`. -/
theorem rlFracIntegral_rpow {α β t : ℝ} (hα : -1 < α) (hβ : 0 < β) (ht : 0 < t) :
    rlFracIntegral β (fun τ : ℝ ↦ τ ^ α) t =
      (Real.Gamma (α + 1) / Real.Gamma (α + β + 1)) * t ^ (α + β) := by
  rw [rlFracIntegral_def]
  have h := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (α := β) (β := α) (a := 0) (x := t)
    hβ hα ht
  simpa [sub_zero, add_comm β α] using h

/-- Extension of `𝒥_{0+}^β(τ ^ α)(t) = (Γ(α + 1) / Γ(α + β + 1)) * t ^ (α + β)` to negative
orders `β ∈ (-1, 0)` when `-1 < α` and `-1 < α + β` (Remark 2 of `Rybakov_arXiv_v3.tex`). -/
theorem rlFracOp_rpow_of_neg_one_lt {α β t : ℝ} (hα : -1 < α) (hβ_lo : -1 < β) (hβ_hi : β < 0)
    (hαβ : -1 < α + β) (ht : 0 < t) :
    rlFracOp β (fun τ : ℝ ↦ τ ^ α) t =
      (Real.Gamma (α + 1) / Real.Gamma (α + β + 1)) * t ^ (α + β) := by
  rw [rlFracOp_of_neg hβ_hi, rlFracDeriv_def]
  have hfl : Nat.floor (-β) = 0 := Nat.floor_eq_zero.mpr (by linarith)
  simp only [hfl, zero_add, Nat.cast_one, sub_neg_eq_add, iteratedDeriv_one]
  have h1β : 0 < 1 + β := by linarith
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 + β) 0 (fun τ : ℝ ↦ τ ^ α) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (Real.Gamma (α + 1) / Real.Gamma (α + 1 + β + 1)) * s ^ (α + 1 + β) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have h := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (α := 1 + β) (β := α) (a := 0)
      (x := s) h1β hα hs
    simpa [sub_zero, add_assoc, add_left_comm, add_comm] using h
  rw [Filter.EventuallyEq.deriv_eq hev]
  have hd : HasDerivAt
      (fun s : ℝ ↦ (Real.Gamma (α + 1) / Real.Gamma (α + 1 + β + 1)) * s ^ (α + 1 + β))
      ((Real.Gamma (α + 1) / Real.Gamma (α + β + 1)) * t ^ (α + β)) t := by
    have hp := (Real.hasDerivAt_rpow_const (p := α + 1 + β) (Or.inl ht.ne')).const_mul
      (Real.Gamma (α + 1) / Real.Gamma (α + 1 + β + 1))
    have hG : Real.Gamma (α + 1 + β + 1) = (α + β + 1) * Real.Gamma (α + β + 1) := by
      rw [show α + 1 + β + 1 = (α + β + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
    refine hp.congr_deriv ?_
    rw [hG, show α + 1 + β - 1 = α + β by ring]
    have hne1 : α + β + 1 ≠ 0 := by linarith
    have hne2 : Real.Gamma (α + β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hlin : α + 1 + β = α + β + 1 := by ring
    rw [hlin]; field_simp [hne1, hne2]
  exact hd.deriv

end FractionalOperators

/-! ### 3. Integral Operator `𝒦_H` and Four-Operator Factorizations -/

section KernelOperator

private lemma gamma_nat_add_one_eq (k : ℕ) : Real.Gamma ((k : ℝ) + 1) = (k ! : ℝ) := by
  induction k with
  | zero => simp [Real.Gamma_one]
  | succ k ih =>
    rw [Nat.cast_add_one, Real.Gamma_add_one (by positivity), ih]
    push_cast [Nat.factorial_succ]; ring

private lemma mulPowerOp_pow_eqOn_Ioo {γ : ℝ} (k : ℕ) {t : ℝ} :
    Set.EqOn (mulPowerOp γ (fun τ : ℝ ↦ τ ^ k)) (fun τ : ℝ ↦ τ ^ (γ + (k : ℝ))) (Set.Ioo 0 t) := by
  intro τ hτ
  simp only [mulPowerOp_def, ← Real.rpow_natCast τ k, ← Real.rpow_add hτ.1]

/-- Integral operator `(𝒦_H g)(t) = ∫_{(0, t)} k_H(t, τ) g(τ) dτ`. -/
def fbmKernelOp (H : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Set.Ioo 0 t, fbmKernel H t τ * g τ

/-- Definitional formula for `fbmKernelOp`. -/
theorem fbmKernelOp_def (H : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    fbmKernelOp H g t = ∫ τ in Set.Ioo 0 t, fbmKernel H t τ * g τ := by rfl

/-- Four-operator Riemann–Liouville factorization of `𝒦_H` (Eq. (7)). -/
def fbmFactoredOp (H : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if H < 1 / 2 then
    fbmKernelConst H *
      (rlFracIntegral (2 * H) (mulPowerOp (1 / 2 - H)
        (rlFracIntegral (1 / 2 - H) (mulPowerOp (H - 1 / 2) g)))) t
  else if 1 / 2 < H then
    fbmKernelConst H *
      (rlFracIntegral 1 (mulPowerOp (H - 1 / 2)
        (rlFracIntegral (H - 1 / 2) (mulPowerOp (1 / 2 - H) g)))) t
  else
    rlFracIntegral 1 g t

private lemma rlFracIntegral_mulPowerOp_of_eqOn {α β c t : ℝ} {g : ℝ → ℝ} (k : ℕ)
    (hg : ∀ s : ℝ, 0 < s → g s = c * s ^ (k : ℝ)) :
    rlFracIntegral α (mulPowerOp β g) t =
      c * rlFracIntegral α (fun s : ℝ ↦ s ^ (β + (k : ℝ))) t := by
  rw [rlFracIntegral_def, rlFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
    MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  simp only [mulPowerOp_def, hg s hs.1, smul_eq_mul]
  rw [Real.rpow_add hs.1]; ring

/-- Action of `fbmFactoredOp H` on monomials `τ ^ k` for `H ∈ (0, 1)` and `0 < t`:
`(𝒦_H (· ^ k))(t) = (a_H Γ(3 / 2 - H + k) / ((H + 1 / 2 + k) k!)) t ^ (H + 1 / 2 + k)`. -/
theorem fbmFactoredOp_pow {H t : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (ht : 0 < t) (k : ℕ) :
    fbmFactoredOp H (fun τ : ℝ ↦ τ ^ k) t =
      (fbmKernelConst H * Real.Gamma (3 / 2 - H + (k : ℝ)) /
        ((H + 1 / 2 + (k : ℝ)) * (k ! : ℝ))) * t ^ (H + 1 / 2 + (k : ℝ)) := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hGk1 : Real.Gamma ((k : ℝ) + 1) = (k ! : ℝ) := gamma_nat_add_one_eq k
  simp only [fbmFactoredOp]
  split_ifs with hlt hgt
  · have hstep1 : ∀ s : ℝ, 0 < s →
        rlFracIntegral (1 / 2 - H) (mulPowerOp (H - 1 / 2) (fun τ : ℝ ↦ τ ^ k)) s =
          (Real.Gamma (H + 1 / 2 + (k : ℝ)) / (k ! : ℝ)) * s ^ (k : ℝ) := by
      intro s hs
      have hcongr1 : rlFracIntegral (1 / 2 - H) (mulPowerOp (H - 1 / 2) (fun τ : ℝ ↦ τ ^ k)) s =
          rlFracIntegral (1 / 2 - H) (fun τ : ℝ ↦ τ ^ (H - 1 / 2 + (k : ℝ))) s := by
        rw [rlFracIntegral_def, rlFracIntegral_def]
        exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          rw [mulPowerOp_pow_eqOn_Ioo k hτ]
      rw [hcongr1, rlFracIntegral_rpow (by linarith) (by linarith) hs]
      have hG1 : H - 1 / 2 + (k : ℝ) + 1 = H + 1 / 2 + (k : ℝ) := by ring
      have hG2 : H - 1 / 2 + (k : ℝ) + (1 / 2 - H) + 1 = (k : ℝ) + 1 := by ring
      have hG3 : H - 1 / 2 + (k : ℝ) + (1 / 2 - H) = (k : ℝ) := by ring
      rw [hG1, hG2, hG3, hGk1]
    rw [rlFracIntegral_mulPowerOp_of_eqOn k hstep1,
      rlFracIntegral_rpow (by linarith) (by linarith) ht]
    have hE1 : 1 / 2 - H + (k : ℝ) + 1 = 3 / 2 - H + (k : ℝ) := by ring
    have hE2 : 1 / 2 - H + (k : ℝ) + 2 * H + 1 = (H + 1 / 2 + (k : ℝ)) + 1 := by ring
    have hE3 : 1 / 2 - H + (k : ℝ) + 2 * H = H + 1 / 2 + (k : ℝ) := by ring
    rw [hE1, hE2, hE3, Real.Gamma_add_one (by linarith)]
    have hGne1 : Real.Gamma (H + 1 / 2 + (k : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGne2 : H + 1 / 2 + (k : ℝ) ≠ 0 := by linarith
    field_simp [hfac_ne, hGne1, hGne2]
  · have hstep1 : ∀ s : ℝ, 0 < s →
        rlFracIntegral (H - 1 / 2) (mulPowerOp (1 / 2 - H) (fun τ : ℝ ↦ τ ^ k)) s =
          (Real.Gamma (3 / 2 - H + (k : ℝ)) / (k ! : ℝ)) * s ^ (k : ℝ) := by
      intro s hs
      have hcongr1 : rlFracIntegral (H - 1 / 2) (mulPowerOp (1 / 2 - H) (fun τ : ℝ ↦ τ ^ k)) s =
          rlFracIntegral (H - 1 / 2) (fun τ : ℝ ↦ τ ^ (1 / 2 - H + (k : ℝ))) s := by
        rw [rlFracIntegral_def, rlFracIntegral_def]
        exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          rw [mulPowerOp_pow_eqOn_Ioo k hτ]
      rw [hcongr1, rlFracIntegral_rpow (by linarith) (by linarith) hs]
      have hG1 : 1 / 2 - H + (k : ℝ) + 1 = 3 / 2 - H + (k : ℝ) := by ring
      have hG2 : 1 / 2 - H + (k : ℝ) + (H - 1 / 2) + 1 = (k : ℝ) + 1 := by ring
      have hG3 : 1 / 2 - H + (k : ℝ) + (H - 1 / 2) = (k : ℝ) := by ring
      rw [hG1, hG2, hG3, hGk1]
    rw [rlFracIntegral_mulPowerOp_of_eqOn k hstep1,
      rlFracIntegral_rpow (by linarith) zero_lt_one ht]
    have hE1 : H - 1 / 2 + (k : ℝ) + 1 = H + 1 / 2 + (k : ℝ) := by ring
    have hE2 : H - 1 / 2 + (k : ℝ) + 1 + 1 = (H + 1 / 2 + (k : ℝ)) + 1 := by ring
    rw [hE2, hE1, Real.Gamma_add_one (by linarith)]
    have hGne1 : Real.Gamma (H + 1 / 2 + (k : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGne2 : H + 1 / 2 + (k : ℝ) ≠ 0 := by linarith
    field_simp [hfac_ne, hGne1, hGne2]
  · have hH : H = 1 / 2 := by linarith
    subst hH
    have hfun : (fun τ : ℝ ↦ τ ^ k) = fun τ : ℝ ↦ τ ^ ((k : ℝ)) := by
      ext τ; rw [Real.rpow_natCast]
    rw [hfun, rlFracIntegral_rpow (by linarith) zero_lt_one ht, fbmKernelConst_half]
    have hG1 : (k : ℝ) + 1 + 1 = ((k : ℝ) + 1) + 1 := by ring
    have hG2 : (k : ℝ) + 1 = 1 / 2 + 1 / 2 + (k : ℝ) := by ring
    have hG3 : 3 / 2 - (1 / 2 : ℝ) + (k : ℝ) = (k : ℝ) + 1 := by ring
    have hne : (k : ℝ) + 1 ≠ 0 := by linarith
    rw [hG1, Real.Gamma_add_one hne, hG3, hGk1, ← hG2]
    field_simp [hfac_ne, hne]

/-- Unified left four-operator factorization (Eq. (23), Remark 2):
for every `H ∈ (0, 1)`, `0 < t`, and `k : ℕ`,
`a_H (𝒥_{0+}^{2H} ∘ 𝒜_{f_{1/2-H}} ∘ 𝒥_{0+}^{1/2-H} ∘ 𝒜_{f_{H-1/2}})(· ^ k)(t)
  = (𝒦_H (· ^ k))(t)`. -/
theorem fbmFactoredOp_unified_left {H t : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (ht : 0 < t) (k : ℕ) :
    fbmKernelConst H *
      (rlFracOp (2 * H) (mulPowerOp (1 / 2 - H)
        (rlFracOp (1 / 2 - H) (mulPowerOp (H - 1 / 2) (fun τ : ℝ ↦ τ ^ k))))) t =
      fbmFactoredOp H (fun τ : ℝ ↦ τ ^ k) t := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hGk1 : Real.Gamma ((k : ℝ) + 1) = (k ! : ℝ) := gamma_nat_add_one_eq k
  rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
  · have hrl : rlFracOp (1 / 2 - H) = rlFracIntegral (1 / 2 - H) :=
      funext₂ (rlFracOp_of_pos (by linarith))
    simp only [fbmFactoredOp, hlt, ↓reduceIte, rlFracOp_of_pos (show 0 < 2 * H by linarith), hrl]
  · have hrl0 : rlFracOp 0 = fun g t ↦ g t := funext₂ rlFracOp_zero
    simp only [fbmFactoredOp, fbmKernelConst_half, one_mul,
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, show 1 / 2 - (1 / 2 : ℝ) = 0 by norm_num,
      rlFracOp_of_pos zero_lt_one, hrl0, lt_irrefl, ↓reduceIte,
      rlFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp [mulPowerOp_def, Real.rpow_zero]
  · rw [fbmFactoredOp_pow hH0 hH1 ht k, rlFracOp_of_pos (show 0 < 2 * H by linarith)]
    have hstep1 : ∀ s : ℝ, 0 < s →
        rlFracOp (1 / 2 - H) (mulPowerOp (H - 1 / 2) (fun τ : ℝ ↦ τ ^ k)) s =
          (Real.Gamma (H + 1 / 2 + (k : ℝ)) / (k ! : ℝ)) * s ^ (k : ℝ) := by
      intro s hs
      have hcongr1 : rlFracOp (1 / 2 - H) (mulPowerOp (H - 1 / 2) (fun τ : ℝ ↦ τ ^ k)) s =
          rlFracOp (1 / 2 - H) (fun τ : ℝ ↦ τ ^ (H - 1 / 2 + (k : ℝ))) s := by
        rw [rlFracOp_of_neg (by linarith), rlFracOp_of_neg (by linarith),
          rlFracDeriv_def, rlFracDeriv_def]
        dsimp only; congr 1; funext x
        exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          rw [mulPowerOp_pow_eqOn_Ioo k hτ]
      rw [hcongr1, rlFracOp_rpow_of_neg_one_lt (by linarith) (by linarith) (by linarith)
        (by linarith) hs]
      have hG1 : H - 1 / 2 + (k : ℝ) + 1 = H + 1 / 2 + (k : ℝ) := by ring
      have hG2 : H - 1 / 2 + (k : ℝ) + (1 / 2 - H) + 1 = (k : ℝ) + 1 := by ring
      have hG3 : H - 1 / 2 + (k : ℝ) + (1 / 2 - H) = (k : ℝ) := by ring
      rw [hG1, hG2, hG3, hGk1]
    rw [rlFracIntegral_mulPowerOp_of_eqOn k hstep1,
      rlFracIntegral_rpow (by linarith) (by linarith) ht]
    have hE1 : 1 / 2 - H + (k : ℝ) + 1 = 3 / 2 - H + (k : ℝ) := by ring
    have hE2 : 1 / 2 - H + (k : ℝ) + 2 * H + 1 = (H + 1 / 2 + (k : ℝ)) + 1 := by ring
    have hE3 : 1 / 2 - H + (k : ℝ) + 2 * H = H + 1 / 2 + (k : ℝ) := by ring
    rw [hE1, hE2, hE3, Real.Gamma_add_one (by linarith)]
    have hGne1 : Real.Gamma (H + 1 / 2 + (k : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGne2 : H + 1 / 2 + (k : ℝ) ≠ 0 := by linarith
    field_simp [hfac_ne, hGne1, hGne2]

/-- Unified right four-operator factorization (Eq. (23), Remark 2):
for every `H ∈ (0, 1)`, `0 < t`, and `k : ℕ`,
`a_H (𝒥_{0+}^1 ∘ 𝒜_{f_{H-1/2}} ∘ 𝒥_{0+}^{H-1/2} ∘ 𝒜_{f_{1/2-H}})(· ^ k)(t) = (𝒦_H (· ^ k))(t)`. -/
theorem fbmFactoredOp_unified_right {H t : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (ht : 0 < t) (k : ℕ) :
    fbmKernelConst H *
      (rlFracOp 1 (mulPowerOp (H - 1 / 2)
        (rlFracOp (H - 1 / 2) (mulPowerOp (1 / 2 - H) (fun τ : ℝ ↦ τ ^ k))))) t =
      fbmFactoredOp H (fun τ : ℝ ↦ τ ^ k) t := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hGk1 : Real.Gamma ((k : ℝ) + 1) = (k ! : ℝ) := gamma_nat_add_one_eq k
  rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
  · rw [fbmFactoredOp_pow hH0 hH1 ht k, rlFracOp_of_pos zero_lt_one]
    have hstep1 : ∀ s : ℝ, 0 < s →
        rlFracOp (H - 1 / 2) (mulPowerOp (1 / 2 - H) (fun τ : ℝ ↦ τ ^ k)) s =
          (Real.Gamma (3 / 2 - H + (k : ℝ)) / (k ! : ℝ)) * s ^ (k : ℝ) := by
      intro s hs
      have hcongr1 : rlFracOp (H - 1 / 2) (mulPowerOp (1 / 2 - H) (fun τ : ℝ ↦ τ ^ k)) s =
          rlFracOp (H - 1 / 2) (fun τ : ℝ ↦ τ ^ (1 / 2 - H + (k : ℝ))) s := by
        rw [rlFracOp_of_neg (by linarith), rlFracOp_of_neg (by linarith),
          rlFracDeriv_def, rlFracDeriv_def]
        dsimp only; congr 1; funext x
        exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          rw [mulPowerOp_pow_eqOn_Ioo k hτ]
      rw [hcongr1, rlFracOp_rpow_of_neg_one_lt (by linarith) (by linarith) (by linarith)
        (by linarith) hs]
      have hG1 : 1 / 2 - H + (k : ℝ) + 1 = 3 / 2 - H + (k : ℝ) := by ring
      have hG2 : 1 / 2 - H + (k : ℝ) + (H - 1 / 2) + 1 = (k : ℝ) + 1 := by ring
      have hG3 : 1 / 2 - H + (k : ℝ) + (H - 1 / 2) = (k : ℝ) := by ring
      rw [hG1, hG2, hG3, hGk1]
    rw [rlFracIntegral_mulPowerOp_of_eqOn k hstep1,
      rlFracIntegral_rpow (by linarith) zero_lt_one ht]
    have hE1 : H - 1 / 2 + (k : ℝ) + 1 = H + 1 / 2 + (k : ℝ) := by ring
    have hE2 : H - 1 / 2 + (k : ℝ) + 1 + 1 = (H + 1 / 2 + (k : ℝ)) + 1 := by ring
    rw [hE2, hE1, Real.Gamma_add_one (by linarith)]
    have hGne1 : Real.Gamma (H + 1 / 2 + (k : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGne2 : H + 1 / 2 + (k : ℝ) ≠ 0 := by linarith
    field_simp [hfac_ne, hGne1, hGne2]
  · have hrl0 : rlFracOp 0 = fun g t ↦ g t := funext₂ rlFracOp_zero
    simp only [fbmFactoredOp, fbmKernelConst_half, one_mul,
      show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
      rlFracOp_of_pos zero_lt_one, hrl0, lt_irrefl, ↓reduceIte,
      rlFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp [mulPowerOp_def, Real.rpow_zero]
  · have hrl : rlFracOp (H - 1 / 2) = rlFracIntegral (H - 1 / 2) :=
      funext₂ (rlFracOp_of_pos (by linarith))
    simp only [fbmFactoredOp, hgt, not_lt_of_gt hgt, ↓reduceIte, rlFracOp_of_pos zero_lt_one, hrl]

private lemma integral_Ioo_comp_mul_add {a b c d : ℝ} (hc : 0 < c) (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in Set.Ioo a b, f (c * x + d) = c⁻¹ * ∫ y in Set.Ioo (c * a + d) (c * b + d), f y := by
  have hle : c * a + d ≤ c * b + d := by nlinarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_mul_add f hc.ne' d, smul_eq_mul,
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]

private lemma beta_kernel_lt_half {H t τ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hτ0 : 0 < τ) (hτt : τ < t) :
    ∫ s in Set.Ioo τ t, (t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H) =
      (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H) / Real.Gamma (H + 1 / 2)) *
        (t - τ) ^ (H - 1 / 2) * τ ^ (1 / 2 - H) *
        Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) := by
  have hdt : 0 < t - τ := sub_pos.mpr hτt
  have hchg := integral_Ioo_comp_mul_add (a := 0) (b := 1) (c := t - τ) (d := τ) hdt zero_le_one
    (fun s : ℝ ↦ (t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H))
  rw [mul_zero, zero_add, mul_one, sub_add_cancel] at hchg
  have hmul : ∫ s in Set.Ioo τ t,
        (t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H) =
      (t - τ) * ∫ u in Set.Ioo (0 : ℝ) 1,
        (t - ((t - τ) * u + τ)) ^ (2 * H - 1) *
          (((t - τ) * u + τ) - τ) ^ (1 / 2 - H - 1) * ((t - τ) * u + τ) ^ (1 / 2 - H) := by
    rw [hchg, ← mul_assoc, mul_inv_cancel₀ hdt.ne', one_mul]
  rw [hmul]
  have heul := Real.gaussHypergeometric_eq_euler_integral_left (b := H - 1 / 2)
    (a := 1 / 2 - H) (c := H + 1 / 2) (x := 1 - t / τ) (by linarith) (by linarith)
    (by rw [sub_lt_self_iff]; exact div_pos (hτ0.trans hτt) hτ0)
  rw [show H + 1 / 2 - (1 / 2 - H) = 2 * H by ring, neg_sub] at heul
  have hG1 : Real.Gamma (1 / 2 - H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (2 * H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have heul_int :
      (∫ u in Set.Ioo (0 : ℝ) 1,
        u ^ (1 / 2 - H - 1) * (1 - u) ^ (2 * H - 1) * (1 - (1 - t / τ) * u) ^ (1 / 2 - H)) =
      (Real.Gamma (1 / 2 - H) * Real.Gamma (2 * H) / Real.Gamma (H + 1 / 2)) *
        Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) := by
    rw [heul, ← mul_assoc, div_mul_div_cancel₀ hG3, div_self (mul_ne_zero hG1 hG2), one_mul]
  have hcongr :
      (∫ u in Set.Ioo (0 : ℝ) 1,
        (t - ((t - τ) * u + τ)) ^ (2 * H - 1) *
          (((t - τ) * u + τ) - τ) ^ (1 / 2 - H - 1) * ((t - τ) * u + τ) ^ (1 / 2 - H)) =
      (t - τ) ^ (2 * H - 1 + (1 / 2 - H - 1)) * τ ^ (1 / 2 - H) *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          u ^ (1 / 2 - H - 1) * (1 - u) ^ (2 * H - 1) * (1 - (1 - t / τ) * u) ^ (1 / 2 - H) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hsub1 : t - ((t - τ) * u + τ) = (t - τ) * (1 - u) := by ring
    have hsub2 : ((t - τ) * u + τ) - τ = (t - τ) * u := by ring
    have hsub3 : (t - τ) * u + τ = τ * (1 - (1 - t / τ) * u) := by
      field_simp [hτ0.ne']; ring
    have hpos3 : 0 < 1 - (1 - t / τ) * u := by
      rw [show 1 - (1 - t / τ) * u = (1 - u) + (t / τ) * u by ring]
      exact add_pos hu1 (mul_pos (div_pos (hτ0.trans hτt) hτ0) hu.1)
    rw [hsub1, hsub2, hsub3, Real.mul_rpow hdt.le hu1.le, Real.mul_rpow hdt.le hu.1.le,
      Real.mul_rpow hτ0.le hpos3.le, Real.rpow_add hdt]
    ring
  rw [hcongr, heul_int]
  have hpow : (t - τ) * ((t - τ) ^ (2 * H - 1 + (1 / 2 - H - 1)) * τ ^ (1 / 2 - H)) =
      (t - τ) ^ (H - 1 / 2) * τ ^ (1 / 2 - H) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (t - τ)]
    rw [← mul_assoc, ← Real.rpow_add hdt]
    congr 2; ring
  calc (t - τ) * ((t - τ) ^ (2 * H - 1 + (1 / 2 - H - 1)) * τ ^ (1 / 2 - H) *
        ((Real.Gamma (1 / 2 - H) * Real.Gamma (2 * H) / Real.Gamma (H + 1 / 2)) *
          Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ)))
      = ((t - τ) * ((t - τ) ^ (2 * H - 1 + (1 / 2 - H - 1)) * τ ^ (1 / 2 - H))) *
          ((Real.Gamma (1 / 2 - H) * Real.Gamma (2 * H) / Real.Gamma (H + 1 / 2)) *
            Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ)) := by ring
    _ = _ := by rw [hpow]; ring

private lemma beta_kernel_gt_half {H t τ : ℝ} (hH0 : 1 / 2 < H) (hH1 : H < 1)
    (hτ0 : 0 < τ) (hτt : τ < t) :
    ∫ s in Set.Ioo τ t, s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) =
      (Real.Gamma (H - 1 / 2) / Real.Gamma (H + 1 / 2)) *
        τ ^ (H - 1 / 2) * (t - τ) ^ (H - 1 / 2) *
        Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) := by
  have hdt : 0 < t - τ := sub_pos.mpr hτt
  have hchg := integral_Ioo_comp_mul_add (a := 0) (b := 1) (c := t - τ) (d := τ) hdt zero_le_one
    (fun s : ℝ ↦ s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1))
  rw [mul_zero, zero_add, mul_one, sub_add_cancel] at hchg
  have hmul : ∫ s in Set.Ioo τ t, s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) =
      (t - τ) * ∫ u in Set.Ioo (0 : ℝ) 1,
        ((t - τ) * u + τ) ^ (H - 1 / 2) * (((t - τ) * u + τ) - τ) ^ (H - 1 / 2 - 1) := by
    rw [hchg, ← mul_assoc, mul_inv_cancel₀ hdt.ne', one_mul]
  rw [hmul]
  have heul := Real.gaussHypergeometric_eq_euler_integral_left (b := 1 / 2 - H)
    (a := H - 1 / 2) (c := H + 1 / 2) (x := 1 - t / τ) (by linarith) (by linarith)
    (by rw [sub_lt_self_iff]; exact div_pos (hτ0.trans hτt) hτ0)
  rw [show H + 1 / 2 - (H - 1 / 2) = 1 by ring, Real.Gamma_one, mul_one, neg_sub] at heul
  rw [Real.gaussHypergeometric_symm (H - 1 / 2) (1 / 2 - H) (fun n ↦ by positivity)
    (by rw [sub_lt_self_iff]; exact div_pos (hτ0.trans hτt) hτ0)] at heul
  have hG1 : Real.Gamma (H - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have heul_int :
      (∫ u in Set.Ioo (0 : ℝ) 1,
        u ^ (H - 1 / 2 - 1) * (1 - (1 - t / τ) * u) ^ (H - 1 / 2)) =
      (Real.Gamma (H - 1 / 2) / Real.Gamma (H + 1 / 2)) *
        Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) := by
    rw [heul, ← mul_assoc, div_mul_div_cancel₀ hG2, div_self hG1, one_mul]
    simp only [sub_self, Real.rpow_zero, mul_one]
  have hcongr :
      (∫ u in Set.Ioo (0 : ℝ) 1,
        ((t - τ) * u + τ) ^ (H - 1 / 2) * (((t - τ) * u + τ) - τ) ^ (H - 1 / 2 - 1)) =
      (t - τ) ^ (H - 1 / 2 - 1) * τ ^ (H - 1 / 2) *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          u ^ (H - 1 / 2 - 1) * (1 - (1 - t / τ) * u) ^ (H - 1 / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hsub2 : ((t - τ) * u + τ) - τ = (t - τ) * u := by ring
    have hsub3 : (t - τ) * u + τ = τ * (1 - (1 - t / τ) * u) := by
      field_simp [hτ0.ne']; ring
    have hpos3 : 0 < 1 - (1 - t / τ) * u := by
      rw [show 1 - (1 - t / τ) * u = (1 - u) + (t / τ) * u by ring]
      exact add_pos hu1 (mul_pos (div_pos (hτ0.trans hτt) hτ0) hu.1)
    rw [hsub2, hsub3, Real.mul_rpow hdt.le hu.1.le, Real.mul_rpow hτ0.le hpos3.le]
    ring
  rw [hcongr, heul_int]
  have hpow : (t - τ) * ((t - τ) ^ (H - 1 / 2 - 1) * τ ^ (H - 1 / 2)) =
      τ ^ (H - 1 / 2) * (t - τ) ^ (H - 1 / 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (t - τ)]
    rw [← mul_assoc, ← Real.rpow_add hdt, mul_comm]
    congr 2; ring
  calc (t - τ) * ((t - τ) ^ (H - 1 / 2 - 1) * τ ^ (H - 1 / 2) *
        ((Real.Gamma (H - 1 / 2) / Real.Gamma (H + 1 / 2)) *
          Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ)))
      = ((t - τ) * ((t - τ) ^ (H - 1 / 2 - 1) * τ ^ (H - 1 / 2))) *
          ((Real.Gamma (H - 1 / 2) / Real.Gamma (H + 1 / 2)) *
            Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ)) := by ring
    _ = _ := by rw [hpow]; ring

private lemma integrableOn_rpow_sub_mul_rpow_Ioo {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < s) :
    IntegrableOn (fun τ : ℝ ↦ (s - τ) ^ (a - 1) * τ ^ (b - 1)) (Set.Ioo 0 s) :=
  (MeasureTheory.integrableOn_Ioo_sub_rpow_mul_sub_rpow ha hb hs).congr_fun
    (fun _ _ ↦ by dsimp only; rw [sub_zero]) measurableSet_Ioo

private lemma integral_rpow_sub_mul_rpow_Ioo {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    ∫ τ in Set.Ioo 0 s, (s - τ) ^ (a - 1) * τ ^ (b - 1) =
      (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) * s ^ (a + b - 1) := by
  have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (α := a) (β := b - 1) (a := 0)
    (x := s) ha (by linarith) hs
  rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hcongr : (∫ τ in Set.Ioo 0 s, ((s - τ) ^ (a - 1) / Real.Gamma a) • (τ - 0) ^ (b - 1)) =
      (Real.Gamma a)⁻¹ * ∫ τ in Set.Ioo 0 s, (s - τ) ^ (a - 1) * τ ^ (b - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    simp only [sub_zero, smul_eq_mul]; ring
  rw [hcongr, sub_zero, sub_add_cancel] at hrl
  rw [show a + (b - 1) + 1 = a + b by ring, show a + (b - 1) = a + b - 1 by ring] at hrl
  calc ∫ τ in Set.Ioo 0 s, (s - τ) ^ (a - 1) * τ ^ (b - 1)
      = Real.Gamma a *
          ((Real.Gamma a)⁻¹ * ∫ τ in Set.Ioo 0 s, (s - τ) ^ (a - 1) * τ ^ (b - 1)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hG, one_mul]
    _ = Real.Gamma a * (Real.Gamma b / Real.Gamma (a + b) * s ^ (a + b - 1)) := by rw [hrl]
    _ = _ := by ring

private lemma integral_rpow_sub_mul_rpow_Ioo_shift {a b τ t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτt : τ < t) :
    ∫ s in Set.Ioo τ t, (t - s) ^ (a - 1) * (s - τ) ^ (b - 1) =
      (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) * (t - τ) ^ (a + b - 1) := by
  have hdt : 0 < t - τ := sub_pos.mpr hτt
  have hchg := integral_Ioo_comp_mul_add (a := 0) (b := t - τ) (c := 1) (d := τ) zero_lt_one
    hdt.le (fun s : ℝ ↦ (t - s) ^ (a - 1) * (s - τ) ^ (b - 1))
  simp only [one_mul, zero_add, inv_one, sub_add_cancel] at hchg
  have hcongr : ∫ x in Set.Ioo 0 (t - τ), (t - (x + τ)) ^ (a - 1) * (x + τ - τ) ^ (b - 1) =
      ∫ x in Set.Ioo 0 (t - τ), ((t - τ) - x) ^ (a - 1) * x ^ (b - 1) :=
    setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
      rw [show t - (x + τ) = (t - τ) - x by ring, add_sub_cancel_right]
  rw [← hchg, hcongr, integral_rpow_sub_mul_rpow_Ioo ha hb hdt]

/-- Nonnegativity of the Decreusefond–Üstünel kernel `k_H(t, τ) ≥ 0` for `H ∈ (0, 1)`. -/
theorem fbmKernel_nonneg {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t τ : ℝ) :
    0 ≤ fbmKernel H t τ := by
  rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
  · simp only [fbmKernel_def]
    split_ifs with h
    · have hbeta := beta_kernel_lt_half hH0 hlt h.1 h.2
      have hG1 : 0 < Real.Gamma (2 * H) := Real.Gamma_pos_of_pos (by linarith)
      have hG2 : 0 < Real.Gamma (1 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
      have hG3 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hint_nonneg : 0 ≤ ∫ s in Set.Ioo τ t,
          (t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H) :=
        setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
            (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _))
            (Real.rpow_nonneg (h.1.trans hs.1).le _)
      have hhyp_nonneg : 0 ≤
          Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) := by
        have hpos_coeff : 0 <
            (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H) / Real.Gamma (H + 1 / 2)) *
              (t - τ) ^ (H - 1 / 2) * τ ^ (1 / 2 - H) := by
          have : 0 < t - τ := sub_pos.mpr h.2
          have : 0 < τ := h.1
          positivity
        nlinarith
      have ha : 0 ≤ fbmKernelConst H := (fbmKernelConst_pos hH0 hH1).le
      have hdt_pow : 0 ≤ (t - τ) ^ (H - 1 / 2) := Real.rpow_nonneg (sub_nonneg.mpr h.2.le) _
      positivity
    · exact le_rfl
  · rw [fbmKernel_half]; split_ifs <;> norm_num
  · simp only [fbmKernel_def]
    split_ifs with h
    · have hbeta := beta_kernel_gt_half hgt hH1 h.1 h.2
      have hG1 : 0 < Real.Gamma (H - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hG2 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hint_nonneg : 0 ≤ ∫ s in Set.Ioo τ t, s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) :=
        setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (h.1.trans hs.1).le _)
            (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _)
      have hhyp_nonneg : 0 ≤
          Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) := by
        have hpos_coeff : 0 < (Real.Gamma (H - 1 / 2) / Real.Gamma (H + 1 / 2)) *
            τ ^ (H - 1 / 2) * (t - τ) ^ (H - 1 / 2) := by
          have : 0 < t - τ := sub_pos.mpr h.2
          have : 0 < τ := h.1
          positivity
        nlinarith
      have ha : 0 ≤ fbmKernelConst H := (fbmKernelConst_pos hH0 hH1).le
      have hdt_pow : 0 ≤ (t - τ) ^ (H - 1 / 2) := Real.rpow_nonneg (sub_nonneg.mpr h.2.le) _
      positivity
    · exact le_rfl

/-- Kernel pointwise upper bound on `[0, T]²` (Remark 3, line 629 of `Rybakov_arXiv_v3.tex`):
`|k_H(t, τ)| ≤ C_H τ^{-|H - 1/2|} (t - τ)^{-max(1/2 - H, 0)} 1_{(0, t)}(τ)` for `t ≤ T`. -/
theorem abs_fbmKernel_le {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) :
    ∃ C > 0, ∀ t τ : ℝ, t ≤ T →
      |fbmKernel H t τ| ≤ C * τ ^ (-|H - 1 / 2|) * (t - τ) ^ (-max (1 / 2 - H) 0) *
        (if 0 < τ ∧ τ < t then 1 else 0) := by
  let C : ℝ := max (fbmKernelConst H * T ^ (1 / 2 - H) / Real.Gamma (H + 1 / 2))
    (max (fbmKernelConst H * T ^ (2 * H - 1) / Real.Gamma (H + 1 / 2)) 1)
  have hC : 0 < C := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun t τ htT ↦ ?_⟩
  rw [abs_of_nonneg (fbmKernel_nonneg hH0 hH1 t τ)]
  by_cases h : 0 < τ ∧ τ < t
  · simp only [h, and_self, ↓reduceIte, mul_one]
    have hdt : 0 < t - τ := sub_pos.mpr h.2
    rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
    · have habs : -|H - 1 / 2| = H - 1 / 2 := by
        rw [abs_of_neg (by linarith)]; ring
      have hmax : -max (1 / 2 - H) 0 = H - 1 / 2 := by
        rw [max_eq_left (by linarith)]; ring
      rw [habs, hmax]
      have hbeta := beta_kernel_lt_half hH0 hlt h.1 h.2
      have hG1_pos : 0 < Real.Gamma (2 * H) := Real.Gamma_pos_of_pos (by linarith)
      have hG2_pos : 0 < Real.Gamma (1 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
      have hG3_pos : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hG1 : Real.Gamma (2 * H) ≠ 0 := hG1_pos.ne'
      have hG2 : Real.Gamma (1 / 2 - H) ≠ 0 := hG2_pos.ne'
      have hG3 : Real.Gamma (H + 1 / 2) ≠ 0 := hG3_pos.ne'
      have ha_pos : 0 < fbmKernelConst H := fbmKernelConst_pos hH0 hH1
      have hkern : fbmKernel H t τ =
          (fbmKernelConst H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))) *
            τ ^ (H - 1 / 2) *
            ∫ s in Set.Ioo τ t,
              (t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H) := by
        simp only [fbmKernel_def, h, and_self, ↓reduceIte, hbeta]
        have hτ_inv : τ ^ (1 / 2 - H) * τ ^ (H - 1 / 2) = 1 := by
          rw [← Real.rpow_add h.1, show 1 / 2 - H + (H - 1 / 2) = 0 by ring, Real.rpow_zero]
        have h1 : (fbmKernelConst H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))) *
            (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H) / Real.Gamma (H + 1 / 2)) =
            fbmKernelConst H / Real.Gamma (H + 1 / 2) :=
          div_mul_div_cancel₀ (mul_ne_zero hG1 hG2)
        calc (fbmKernelConst H / Real.Gamma (H + 1 / 2)) * (t - τ) ^ (H - 1 / 2) *
              Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ)
            = (fbmKernelConst H / Real.Gamma (H + 1 / 2)) * (t - τ) ^ (H - 1 / 2) *
                (τ ^ (1 / 2 - H) * τ ^ (H - 1 / 2)) *
                Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) := by
              rw [hτ_inv, mul_one]
          _ = _ := by rw [← h1]; ring
      have hint_le : (∫ s in Set.Ioo τ t,
          (t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H)) ≤
          T ^ (1 / 2 - H) *
            ∫ s in Set.Ioo τ t, (t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1) := by
        rw [← integral_const_mul]
        have hint_dom : IntegrableOn
            (fun s : ℝ ↦ T ^ (1 / 2 - H) * ((t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1)))
            (Set.Ioo τ t) :=
          (MeasureTheory.integrableOn_Ioo_sub_rpow_mul_sub_rpow (by linarith) (by linarith)
            h.2).const_mul _
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioo fun s hs ↦ ?_
        · refine hint_dom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
          have hsτ_nn : 0 ≤ s - τ := sub_nonneg.mpr hs.1.le
          have hs_nn : 0 ≤ s := (h.1.trans hs.1).le
          rw [Real.norm_of_nonneg (by positivity)]
          have hsT : s ^ (1 / 2 - H) ≤ T ^ (1 / 2 - H) :=
            Real.rpow_le_rpow hs_nn (hs.2.le.trans htT) (by linarith)
          calc (t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H)
              ≤ (t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1) * T ^ (1 / 2 - H) :=
                mul_le_mul_of_nonneg_left hsT (by positivity)
            _ = _ := by ring
        · have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
          have hsτ_nn : 0 ≤ s - τ := sub_nonneg.mpr hs.1.le
          have hs_nn : 0 ≤ s := (h.1.trans hs.1).le
          have hsT : s ^ (1 / 2 - H) ≤ T ^ (1 / 2 - H) :=
            Real.rpow_le_rpow hs_nn (hs.2.le.trans htT) (by linarith)
          calc (t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H)
              ≤ (t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1) * T ^ (1 / 2 - H) :=
                mul_le_mul_of_nonneg_left hsT (by positivity)
            _ = _ := by ring
      have hshift := integral_rpow_sub_mul_rpow_Ioo_shift (a := 2 * H) (b := 1 / 2 - H)
        (by linarith) (by linarith) h.2
      rw [show 2 * H + (1 / 2 - H) - 1 = H - 1 / 2 by ring,
        show 2 * H + (1 / 2 - H) = H + 1 / 2 by ring] at hshift
      have hG_cancel : (fbmKernelConst H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))) *
          (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H) / Real.Gamma (H + 1 / 2)) =
          fbmKernelConst H / Real.Gamma (H + 1 / 2) :=
        div_mul_div_cancel₀ (mul_ne_zero hG1 hG2)
      have hτ_pos : 0 < τ := h.1
      have hbound1 : fbmKernel H t τ ≤
          (fbmKernelConst H * T ^ (1 / 2 - H) / Real.Gamma (H + 1 / 2)) *
            τ ^ (H - 1 / 2) * (t - τ) ^ (H - 1 / 2) := by
        rw [hkern]
        calc (fbmKernelConst H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))) *
              τ ^ (H - 1 / 2) *
              ∫ s in Set.Ioo τ t,
                (t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H)
            ≤ (fbmKernelConst H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))) *
                τ ^ (H - 1 / 2) *
                (T ^ (1 / 2 - H) *
                  ((Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H) / Real.Gamma (H + 1 / 2)) *
                    (t - τ) ^ (H - 1 / 2))) := by
              rw [← hshift]
              exact mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ = ((fbmKernelConst H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))) *
                (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H) / Real.Gamma (H + 1 / 2))) *
                τ ^ (H - 1 / 2) * T ^ (1 / 2 - H) * (t - τ) ^ (H - 1 / 2) := by ring
          _ = (fbmKernelConst H / Real.Gamma (H + 1 / 2)) *
                τ ^ (H - 1 / 2) * T ^ (1 / 2 - H) * (t - τ) ^ (H - 1 / 2) := by rw [hG_cancel]
          _ = _ := by ring
      exact hbound1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h.1.le _))
        (Real.rpow_nonneg hdt.le _))
    · simp only [fbmKernel_half, h, and_self, ↓reduceIte]
      norm_num
      exact le_max_of_le_right (le_max_right _ _)
    · have habs : -|H - 1 / 2| = 1 / 2 - H := by
        rw [abs_of_pos (by linarith)]; ring
      have hmax : -max (1 / 2 - H) 0 = 0 := by
        rw [max_eq_right (by linarith), neg_zero]
      rw [habs, hmax, Real.rpow_zero, mul_one]
      have hbeta := beta_kernel_gt_half hgt hH1 h.1 h.2
      have hG1_pos : 0 < Real.Gamma (H - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hG2_pos : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hG1 : Real.Gamma (H - 1 / 2) ≠ 0 := hG1_pos.ne'
      have hG2 : Real.Gamma (H + 1 / 2) ≠ 0 := hG2_pos.ne'
      have ha_pos : 0 < fbmKernelConst H := fbmKernelConst_pos hH0 hH1
      have hτ_pos : 0 < τ := h.1
      have hγ_pos : 0 < H - 1 / 2 := sub_pos.mpr hgt
      have hkern : fbmKernel H t τ =
          (fbmKernelConst H / Real.Gamma (H - 1 / 2)) * τ ^ (1 / 2 - H) *
            ∫ s in Set.Ioo τ t, s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) := by
        simp only [fbmKernel_def, h, and_self, ↓reduceIte, hbeta]
        have hτ_inv : τ ^ (H - 1 / 2) * τ ^ (1 / 2 - H) = 1 := by
          rw [← Real.rpow_add h.1, show H - 1 / 2 + (1 / 2 - H) = 0 by ring, Real.rpow_zero]
        have h1 : (fbmKernelConst H / Real.Gamma (H - 1 / 2)) *
            (Real.Gamma (H - 1 / 2) / Real.Gamma (H + 1 / 2)) =
            fbmKernelConst H / Real.Gamma (H + 1 / 2) :=
          div_mul_div_cancel₀ hG1
        calc (fbmKernelConst H / Real.Gamma (H + 1 / 2)) * (t - τ) ^ (H - 1 / 2) *
              Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ)
            = (fbmKernelConst H / Real.Gamma (H + 1 / 2)) * (t - τ) ^ (H - 1 / 2) *
                (τ ^ (H - 1 / 2) * τ ^ (1 / 2 - H)) *
                Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) := by
              rw [hτ_inv, mul_one]
          _ = _ := by rw [← h1]; ring
      have hint_le : (∫ s in Set.Ioo τ t, s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1)) ≤
          T ^ (H - 1 / 2) * ∫ s in Set.Ioo τ t, (s - τ) ^ (H - 1 / 2 - 1) := by
        rw [← integral_const_mul]
        have hint_dom : IntegrableOn (fun s : ℝ ↦ T ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1))
            (Set.Ioo τ t) :=
          ((MeasureTheory.integrableOn_Ioo_sub_rpow_mul_sub_rpow zero_lt_one hγ_pos
            h.2).congr_fun (fun _ _ ↦ by rw [sub_self, Real.rpow_zero, one_mul])
            measurableSet_Ioo).const_mul _
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioo fun s hs ↦ ?_
        · refine hint_dom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hsτ_nn : 0 ≤ s - τ := sub_nonneg.mpr hs.1.le
          have hs_nn : 0 ≤ s := (h.1.trans hs.1).le
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hs_nn (hs.2.le.trans htT) (by linarith)) (by positivity)
        · have hsτ_nn : 0 ≤ s - τ := sub_nonneg.mpr hs.1.le
          have hs_nn : 0 ≤ s := (h.1.trans hs.1).le
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hs_nn (hs.2.le.trans htT) (by linarith)) (by positivity)
      have hint_val : (∫ s in Set.Ioo τ t, (s - τ) ^ (H - 1 / 2 - 1)) =
          (t - τ) ^ (H - 1 / 2) / (H - 1 / 2) := by
        have hshift := integral_rpow_sub_mul_rpow_Ioo_shift (a := 1) (b := H - 1 / 2)
          zero_lt_one hγ_pos h.2
        rw [show 1 + (H - 1 / 2) - 1 = H - 1 / 2 by ring,
          show 1 + (H - 1 / 2) = H + 1 / 2 by ring, Real.Gamma_one, one_mul] at hshift
        have hGH : Real.Gamma (H + 1 / 2) = (H - 1 / 2) * Real.Gamma (H - 1 / 2) := by
          rw [show H + 1 / 2 = (H - 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
        rw [hGH] at hshift
        have hcongr : (∫ s in Set.Ioo τ t, (t - s) ^ (1 - 1 : ℝ) * (s - τ) ^ (H - 1 / 2 - 1)) =
            ∫ s in Set.Ioo τ t, (s - τ) ^ (H - 1 / 2 - 1) :=
          setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
            rw [sub_self, Real.rpow_zero, one_mul]
        rw [← hcongr, hshift, div_mul_cancel_right₀ hG1, inv_mul_eq_div]
      have hGH : Real.Gamma (H + 1 / 2) = (H - 1 / 2) * Real.Gamma (H - 1 / 2) := by
        rw [show H + 1 / 2 = (H - 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
      have hdtT : (t - τ) ^ (H - 1 / 2) ≤ T ^ (H - 1 / 2) :=
        Real.rpow_le_rpow hdt.le (by linarith) (by linarith)
      have hbound2 : fbmKernel H t τ ≤
          (fbmKernelConst H * T ^ (2 * H - 1) / Real.Gamma (H + 1 / 2)) * τ ^ (1 / 2 - H) := by
        rw [hkern]
        calc (fbmKernelConst H / Real.Gamma (H - 1 / 2)) * τ ^ (1 / 2 - H) *
              ∫ s in Set.Ioo τ t, s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1)
            ≤ (fbmKernelConst H / Real.Gamma (H - 1 / 2)) * τ ^ (1 / 2 - H) *
                (T ^ (H - 1 / 2) * (T ^ (H - 1 / 2) / (H - 1 / 2))) := by
              refine mul_le_mul_of_nonneg_left (hint_le.trans ?_) (by positivity)
              rw [hint_val]
              exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hdtT (by linarith)) (by positivity)
          _ = (fbmKernelConst H * T ^ (2 * H - 1) / Real.Gamma (H + 1 / 2)) * τ ^ (1 / 2 - H) := by
              have hT2 : T ^ (H - 1 / 2) * T ^ (H - 1 / 2) = T ^ (2 * H - 1) := by
                rw [← Real.rpow_add hT]; congr 1; ring
              rw [hGH]
              calc (fbmKernelConst H / Real.Gamma (H - 1 / 2)) * τ ^ (1 / 2 - H) *
                    (T ^ (H - 1 / 2) * (T ^ (H - 1 / 2) / (H - 1 / 2)))
                  = ((fbmKernelConst H / Real.Gamma (H - 1 / 2)) *
                      ((T ^ (H - 1 / 2) * T ^ (H - 1 / 2)) / (H - 1 / 2))) *
                      τ ^ (1 / 2 - H) := by ring
                _ = _ := by rw [hT2, div_mul_div_comm, mul_comm (Real.Gamma _) (H - 1 / 2)]
      exact hbound2.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg h.1.le _))
  · simp only [fbmKernel_def, h, ↓reduceIte, mul_zero, le_rfl]

private lemma fbmKernelOp_eq_fbmFactoredOp_lt_half {H t : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hlt : H < 1 / 2) (ht : 0 < t) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 t)) :
    fbmKernelOp H g t = fbmFactoredOp H g t := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hM_bound : ∀ τ ∈ Set.Icc 0 t, |g τ| ≤ M := fun τ hτ ↦
    (Real.norm_eq_abs _ ▸ hM₀ τ hτ).trans (le_max_left _ _)
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 t)
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let gExt : ℝ → ℝ := Set.IccExtend ht.le (fun x : Set.Icc 0 t ↦ g x.1)
  have hgExt_meas : Measurable gExt :=
    (Continuous.IccExtend (hg.domRestrict.comp continuous_snd) continuous_id).measurable
  have hgExt_eq : ∀ τ ∈ Set.Icc 0 t, gExt τ = g τ := fun τ hτ ↦
    Set.IccExtend_of_mem ht.le (fun x : Set.Icc 0 t ↦ g x.1) hτ
  simp only [fbmFactoredOp, hlt, ↓reduceIte, rlFracIntegral_def,
    MeasureTheory.riemannLiouvilleIntegral_def, mulPowerOp_def, smul_eq_mul]
  have hG1 : Real.Gamma (2 * H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (1 / 2 - H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  let F : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < p.1 then
      (t - p.1) ^ (2 * H - 1) * p.1 ^ (1 / 2 - H) *
        (p.1 - p.2) ^ (1 / 2 - H - 1) * p.2 ^ (H - 1 / 2) * gExt p.2
    else 0
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (by fun_prop) measurable_const).aestronglyMeasurable
  have hF_int : Integrable F (μ.prod μ) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hdom := (integrableOn_rpow_sub_mul_rpow_Ioo (a := 1 / 2 - H) (b := H + 1 / 2)
        (s := s) (by linarith) (by linarith) hs.1).const_mul
        (M * ((t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H)))
      have hdom_μ : IntegrableOn
          (fun τ : ℝ ↦ if τ < s then
            M * ((t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H)) *
              ((s - τ) ^ (1 / 2 - H - 1) * τ ^ (H - 1 / 2)) else 0) (Set.Ioo 0 t) :=
        (IntegrableOn.integrable_indicator hdom measurableSet_Ioo).integrableOn.congr_fun
          (fun τ hτ ↦ by
            by_cases hτs : τ < s
            · simp only [Set.indicator_of_mem (s := Set.Ioo 0 s) ⟨hτ.1, hτs⟩, hτs, ↓reduceIte]
              rw [show (H + 1 / 2 : ℝ) - 1 = H - 1 / 2 by ring]
            · simp only [Set.indicator_of_notMem (s := Set.Ioo 0 s) (fun hm ↦ hτs hm.2),
                hτs, ↓reduceIte])
          measurableSet_Ioo
      have hF_s_meas : AEStronglyMeasurable (fun τ : ℝ ↦ F (s, τ)) μ :=
        (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const).aestronglyMeasurable
      refine hdom_μ.mono' hF_s_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      dsimp only [F]
      split_ifs with hτs
      · rw [hgExt_eq τ ⟨hτ.1.le, hτ.2.le⟩, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _))
            (Real.rpow_nonneg (sub_nonneg.mpr hτs.le) _)) (Real.rpow_nonneg hτ.1.le _))]
        calc (t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H) *
              (s - τ) ^ (1 / 2 - H - 1) * τ ^ (H - 1 / 2) * |g τ|
            ≤ (t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H) *
                (s - τ) ^ (1 / 2 - H - 1) * τ ^ (H - 1 / 2) * M :=
              mul_le_mul_of_nonneg_left (hM_bound τ ⟨hτ.1.le, hτ.2.le⟩)
                (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
                  (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hτs.le) _))
                  (Real.rpow_nonneg hτ.1.le _))
          _ = _ := by ring
      · simp
    · have houter : IntegrableOn
          (fun s : ℝ ↦ M * (Real.Gamma (1 / 2 - H) * Real.Gamma (H + 1 / 2)) *
            ((t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H))) (Set.Ioo 0 t) :=
        ((integrableOn_rpow_sub_mul_rpow_Ioo (a := 2 * H) (b := 3 / 2 - H) (s := t)
          (by linarith) (by linarith) ht).congr_fun (fun s _ ↦ by
            rw [show (3 / 2 - H : ℝ) - 1 = 1 / 2 - H by ring]) measurableSet_Ioo).const_mul _
      refine houter.mono' hF_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hinner_val : (∫ τ : ℝ, ‖F (s, τ)‖ ∂μ) ≤
          M * ((t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H)) *
            ∫ τ in Set.Ioo 0 s, (s - τ) ^ (1 / 2 - H - 1) * τ ^ (H - 1 / 2) := by
        have hsub : Set.Ioo 0 s ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_right hs.2.le
        dsimp only [μ]
        rw [← integral_const_mul]
        have hint_eq : (∫ τ in Set.Ioo 0 t, ‖F (s, τ)‖) =
            ∫ τ in Set.Ioo 0 t, (Set.Ioo 0 s).indicator
              (fun τ ↦ (t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H) *
                (s - τ) ^ (1 / 2 - H - 1) * τ ^ (H - 1 / 2) * |g τ|) τ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
          dsimp only [F]
          by_cases hτs : τ < s
          · simp only [hτs, ↓reduceIte]
            rw [hgExt_eq τ ⟨hτ.1.le, hτ.2.le⟩,
              Set.indicator_of_mem (s := Set.Ioo 0 s) ⟨hτ.1, hτs⟩,
              Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
                (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _))
                (Real.rpow_nonneg (sub_nonneg.mpr hτs.le) _)) (Real.rpow_nonneg hτ.1.le _))]
          · simp only [hτs, ↓reduceIte]
            rw [Set.indicator_of_notMem (s := Set.Ioo 0 s) (fun hm ↦ hτs hm.2), norm_zero]
        rw [hint_eq, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
        have hint_dom : IntegrableOn
            (fun τ : ℝ ↦ M * ((t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H)) *
              ((s - τ) ^ (1 / 2 - H - 1) * τ ^ (H - 1 / 2))) (Set.Ioo 0 s) :=
          ((integrableOn_rpow_sub_mul_rpow_Ioo (a := 1 / 2 - H) (b := H + 1 / 2) (s := s)
            (by linarith) (by linarith) hs.1).congr_fun (fun τ _ ↦ by
              rw [show (H + 1 / 2 : ℝ) - 1 = H - 1 / 2 by ring]) measurableSet_Ioo).const_mul
            (M * ((t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H)))
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioo fun τ hτ ↦ ?_
        · have hmeas_abs : AEStronglyMeasurable
              (fun τ : ℝ ↦ (t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H) *
                (s - τ) ^ (1 / 2 - H - 1) * τ ^ (H - 1 / 2) * |gExt τ|)
              (volume.restrict (Set.Ioo 0 s)) :=
            (((by fun_prop : Measurable fun τ : ℝ ↦
              (t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H) *
                (s - τ) ^ (1 / 2 - H - 1) * τ ^ (H - 1 / 2)).mul
              (continuous_abs.measurable.comp hgExt_meas))).aestronglyMeasurable
          have hmeas_g : AEStronglyMeasurable
              (fun τ : ℝ ↦ (t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H) *
                (s - τ) ^ (1 / 2 - H - 1) * τ ^ (H - 1 / 2) * |g τ|)
              (volume.restrict (Set.Ioo 0 s)) := by
            refine hmeas_abs.congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
            rw [hgExt_eq τ ⟨hτ.1.le, (hτ.2.trans hs.2).le⟩]
          refine hint_dom.mono' hmeas_g ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _))
            (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)) (Real.rpow_nonneg hτ.1.le _))
            (abs_nonneg _))]
          calc (t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H) *
                (s - τ) ^ (1 / 2 - H - 1) * τ ^ (H - 1 / 2) * |g τ|
              ≤ (t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H) *
                  (s - τ) ^ (1 / 2 - H - 1) * τ ^ (H - 1 / 2) * M :=
                mul_le_mul_of_nonneg_left (hM_bound τ ⟨hτ.1.le, (hτ.2.trans hs.2).le⟩)
                  (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
                    (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _))
                    (Real.rpow_nonneg hτ.1.le _))
            _ = _ := by ring
        · calc (t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H) *
                (s - τ) ^ (1 / 2 - H - 1) * τ ^ (H - 1 / 2) * |g τ|
              ≤ (t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H) *
                  (s - τ) ^ (1 / 2 - H - 1) * τ ^ (H - 1 / 2) * M :=
                mul_le_mul_of_nonneg_left (hM_bound τ ⟨hτ.1.le, (hτ.2.trans hs.2).le⟩)
                  (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
                    (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _))
                    (Real.rpow_nonneg hτ.1.le _))
            _ = _ := by ring
      have hbeta_s := integral_rpow_sub_mul_rpow_Ioo (a := 1 / 2 - H) (b := H + 1 / 2)
        (s := s) (by linarith) (by linarith) hs.1
      rw [show (H + 1 / 2 : ℝ) - 1 = H - 1 / 2 by ring,
        show 1 / 2 - H + (H + 1 / 2) = 1 by ring, Real.Gamma_one, div_one, sub_self,
        Real.rpow_zero, mul_one] at hbeta_s
      rw [hbeta_s] at hinner_val
      exact hinner_val.trans_eq (by ring)
  have hswap := MeasureTheory.integral_integral_swap (f := fun s τ ↦ F (s, τ)) hF_int
  have hlhs_eq : (∫ s in Set.Ioo 0 t,
      (t - s) ^ (2 * H - 1) / Real.Gamma (2 * H) *
        (s ^ (1 / 2 - H) *
          ∫ τ in Set.Ioo 0 s,
            (s - τ) ^ (1 / 2 - H - 1) / Real.Gamma (1 / 2 - H) * (τ ^ (H - 1 / 2) * g τ))) =
      (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))⁻¹ * ∫ s : ℝ, ∫ τ : ℝ, F (s, τ) ∂μ ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsub : Set.Ioo 0 s ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_right hs.2.le
    have hinner : (∫ τ : ℝ, F (s, τ) ∂μ) =
        (t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H) *
          ∫ τ in Set.Ioo 0 s, (s - τ) ^ (1 / 2 - H - 1) * (τ ^ (H - 1 / 2) * g τ) := by
      dsimp only [μ]
      rw [← integral_const_mul]
      have hint_eq : (∫ τ in Set.Ioo 0 t, F (s, τ)) =
          ∫ τ in Set.Ioo 0 t, (Set.Ioo 0 s).indicator
            (fun τ ↦ (t - s) ^ (2 * H - 1) * s ^ (1 / 2 - H) *
              ((s - τ) ^ (1 / 2 - H - 1) * (τ ^ (H - 1 / 2) * g τ))) τ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        dsimp only [F]
        by_cases hτs : τ < s
        · simp only [hτs, ↓reduceIte]
          rw [hgExt_eq τ ⟨hτ.1.le, hτ.2.le⟩,
            Set.indicator_of_mem (s := Set.Ioo 0 s) ⟨hτ.1, hτs⟩]; ring
        · simp only [hτs, ↓reduceIte]
          rw [Set.indicator_of_notMem (s := Set.Ioo 0 s) (fun hm ↦ hτs hm.2)]
      rw [hint_eq, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
    have hinner2 : (∫ τ in Set.Ioo 0 s,
        (s - τ) ^ (1 / 2 - H - 1) / Real.Gamma (1 / 2 - H) * (τ ^ (H - 1 / 2) * g τ)) =
        (Real.Gamma (1 / 2 - H))⁻¹ *
          ∫ τ in Set.Ioo 0 s, (s - τ) ^ (1 / 2 - H - 1) * (τ ^ (H - 1 / 2) * g τ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    rw [hinner, hinner2, div_eq_mul_inv, mul_inv]
    ring
  have hrhs_eq : (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))⁻¹ *
      (∫ τ : ℝ, ∫ s : ℝ, F (s, τ) ∂μ ∂μ) =
      (fbmKernelConst H)⁻¹ * fbmKernelOp H g t := by
    have ha_ne : fbmKernelConst H ≠ 0 := (fbmKernelConst_pos hH0 hH1).ne'
    rw [fbmKernelOp_def, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hsub : Set.Ioo τ t ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_left hτ.1.le
    have hinner : (∫ s : ℝ, F (s, τ) ∂μ) =
        τ ^ (H - 1 / 2) * g τ *
          ∫ s in Set.Ioo τ t,
            (t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H) := by
      dsimp only [μ]
      rw [← integral_const_mul]
      have hint_eq : (∫ s in Set.Ioo 0 t, F (s, τ)) =
          ∫ s in Set.Ioo 0 t, (Set.Ioo τ t).indicator
            (fun s ↦ τ ^ (H - 1 / 2) * g τ *
              ((t - s) ^ (2 * H - 1) * (s - τ) ^ (1 / 2 - H - 1) * s ^ (1 / 2 - H))) s := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp only [F]
        by_cases hτs : τ < s
        · simp only [hτs, ↓reduceIte]
          rw [hgExt_eq τ ⟨hτ.1.le, hτ.2.le⟩,
            Set.indicator_of_mem (s := Set.Ioo τ t) ⟨hτs, hs.2⟩]; ring
        · simp only [hτs, ↓reduceIte]
          rw [Set.indicator_of_notMem (s := Set.Ioo τ t) (fun hm ↦ hτs hm.1)]
      rw [hint_eq, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
    simp only [hinner, beta_kernel_lt_half hH0 hlt hτ.1 hτ.2, fbmKernel_def, hτ.1, hτ.2, and_self,
      ↓reduceIte]
    have hτ_inv : τ ^ (H - 1 / 2) * τ ^ (1 / 2 - H) = 1 := by
      rw [← Real.rpow_add hτ.1, show H - 1 / 2 + (1 / 2 - H) = 0 by ring, Real.rpow_zero]
    have hG_inv : (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))⁻¹ *
        (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H) / Real.Gamma (H + 1 / 2)) =
        (Real.Gamma (H + 1 / 2))⁻¹ := by
      rw [← mul_div_assoc, inv_mul_cancel₀ (mul_ne_zero hG1 hG2), one_div]
    have ha_inv : (Real.Gamma (H + 1 / 2))⁻¹ =
        (fbmKernelConst H)⁻¹ * (fbmKernelConst H / Real.Gamma (H + 1 / 2)) := by
      rw [← mul_div_assoc, inv_mul_cancel₀ ha_ne]; exact (one_div _).symm
    calc (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))⁻¹ *
          (τ ^ (H - 1 / 2) * g τ *
            ((Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H) / Real.Gamma (H + 1 / 2)) *
              (t - τ) ^ (H - 1 / 2) * τ ^ (1 / 2 - H) *
              Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ)))
        = ((Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))⁻¹ *
            (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H) / Real.Gamma (H + 1 / 2))) *
            (t - τ) ^ (H - 1 / 2) *
            Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) *
            (τ ^ (H - 1 / 2) * τ ^ (1 / 2 - H)) * g τ := by ring
      _ = (Real.Gamma (H + 1 / 2))⁻¹ * (t - τ) ^ (H - 1 / 2) *
            Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) * g τ := by
          rw [hG_inv, hτ_inv, mul_one]
      _ = (fbmKernelConst H)⁻¹ *
            ((fbmKernelConst H / Real.Gamma (H + 1 / 2)) * (t - τ) ^ (H - 1 / 2) *
              Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) * g τ) := by
          rw [ha_inv]; ring
  rw [hlhs_eq, hswap, hrhs_eq]
  have ha_ne : fbmKernelConst H ≠ 0 := (fbmKernelConst_pos hH0 hH1).ne'
  rw [← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]

private lemma fbmKernelOp_eq_fbmFactoredOp_gt_half {H t : ℝ} (hH1 : H < 1)
    (hgt : 1 / 2 < H) (ht : 0 < t) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 t)) :
    fbmKernelOp H g t = fbmFactoredOp H g t := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hM_bound : ∀ τ ∈ Set.Icc 0 t, |g τ| ≤ M := fun τ hτ ↦
    (Real.norm_eq_abs _ ▸ hM₀ τ hτ).trans (le_max_left _ _)
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 t)
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let gExt : ℝ → ℝ := Set.IccExtend ht.le (fun x : Set.Icc 0 t ↦ g x.1)
  have hgExt_meas : Measurable gExt :=
    (Continuous.IccExtend (hg.domRestrict.comp continuous_snd) continuous_id).measurable
  have hgExt_eq : ∀ τ ∈ Set.Icc 0 t, gExt τ = g τ := fun τ hτ ↦
    Set.IccExtend_of_mem ht.le (fun x : Set.Icc 0 t ↦ g x.1) hτ
  simp only [fbmFactoredOp, hgt, not_lt_of_gt hgt, ↓reduceIte, rlFracIntegral_def,
    MeasureTheory.riemannLiouvilleIntegral_def, mulPowerOp_def, smul_eq_mul]
  have hG1 : Real.Gamma (H - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  let F : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < p.1 then
      p.1 ^ (H - 1 / 2) * (p.1 - p.2) ^ (H - 1 / 2 - 1) * p.2 ^ (1 / 2 - H) * gExt p.2
    else 0
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (by fun_prop) measurable_const).aestronglyMeasurable
  have hF_int : Integrable F (μ.prod μ) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hdom := (integrableOn_rpow_sub_mul_rpow_Ioo (a := H - 1 / 2) (b := 3 / 2 - H)
        (s := s) (by linarith) (by linarith) hs.1).const_mul (M * s ^ (H - 1 / 2))
      have hdom_μ : IntegrableOn
          (fun τ : ℝ ↦ if τ < s then
            M * s ^ (H - 1 / 2) * ((s - τ) ^ (H - 1 / 2 - 1) * τ ^ (3 / 2 - H - 1)) else 0)
          (Set.Ioo 0 t) :=
        (IntegrableOn.integrable_indicator hdom measurableSet_Ioo).integrableOn.congr_fun
          (fun τ hτ ↦ by
            by_cases hτs : τ < s
            · simp only [Set.indicator_of_mem (s := Set.Ioo 0 s) ⟨hτ.1, hτs⟩, hτs, ↓reduceIte]
            · simp only [Set.indicator_of_notMem (s := Set.Ioo 0 s) (fun hm ↦ hτs hm.2),
                hτs, ↓reduceIte])
          measurableSet_Ioo
      have hF_s_meas : AEStronglyMeasurable (fun τ : ℝ ↦ F (s, τ)) μ :=
        (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const).aestronglyMeasurable
      refine hdom_μ.mono' hF_s_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      dsimp only [F]
      split_ifs with hτs
      · rw [hgExt_eq τ ⟨hτ.1.le, hτ.2.le⟩, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by
            have : 0 ≤ s - τ := sub_nonneg.mpr hτs.le
            have : 0 ≤ s := hs.1.le
            have : 0 ≤ τ := hτ.1.le
            positivity),
          show (3 / 2 - H : ℝ) - 1 = 1 / 2 - H by ring]
        have hg_le : |g τ| ≤ M := hM_bound τ ⟨hτ.1.le, hτ.2.le⟩
        calc s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) * τ ^ (1 / 2 - H) * |g τ|
            ≤ s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) * τ ^ (1 / 2 - H) * M :=
              mul_le_mul_of_nonneg_left hg_le (by
                have : 0 ≤ s - τ := sub_nonneg.mpr hτs.le
                have : 0 ≤ s := hs.1.le
                have : 0 ≤ τ := hτ.1.le
                positivity)
          _ = _ := by ring
      · simp
    · have houter : IntegrableOn
          (fun s : ℝ ↦ M * (Real.Gamma (H - 1 / 2) * Real.Gamma (3 / 2 - H)) *
            s ^ (H - 1 / 2)) (Set.Ioo 0 t) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
      refine houter.mono' hF_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hsub : Set.Ioo 0 s ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_right hs.2.le
      have hinner_val : (∫ τ : ℝ, ‖F (s, τ)‖ ∂μ) ≤
          M * s ^ (H - 1 / 2) *
            ∫ τ in Set.Ioo 0 s, (s - τ) ^ (H - 1 / 2 - 1) * τ ^ (1 / 2 - H) := by
        dsimp only [μ]
        rw [← integral_const_mul]
        have hint_eq : (∫ τ in Set.Ioo 0 t, ‖F (s, τ)‖) =
            ∫ τ in Set.Ioo 0 t, (Set.Ioo 0 s).indicator
              (fun τ ↦ s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) *
                τ ^ (1 / 2 - H) * |g τ|) τ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
          dsimp only [F]
          by_cases hτs : τ < s
          · simp only [hτs, ↓reduceIte]
            rw [hgExt_eq τ ⟨hτ.1.le, hτ.2.le⟩,
              Set.indicator_of_mem (s := Set.Ioo 0 s) ⟨hτ.1, hτs⟩,
              Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (by
                have : 0 ≤ s - τ := sub_nonneg.mpr hτs.le
                have : 0 ≤ s := hs.1.le
                have : 0 ≤ τ := hτ.1.le
                positivity)]
          · simp only [hτs, ↓reduceIte]
            rw [Set.indicator_of_notMem (s := Set.Ioo 0 s) (fun hm ↦ hτs hm.2), norm_zero]
        rw [hint_eq, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
        have hint_dom := ((integrableOn_rpow_sub_mul_rpow_Ioo (a := H - 1 / 2) (b := 3 / 2 - H)
          (s := s) (by linarith) (by linarith) hs.1).congr_fun (fun τ _ ↦ by
            rw [show (3 / 2 - H : ℝ) - 1 = 1 / 2 - H by ring]) measurableSet_Ioo).const_mul
          (M * s ^ (H - 1 / 2))
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioo fun τ hτ ↦ ?_
        · have hmeas_abs : AEStronglyMeasurable
              (fun τ : ℝ ↦ s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) *
                τ ^ (1 / 2 - H) * |gExt τ|) (volume.restrict (Set.Ioo 0 s)) :=
            (((by fun_prop : Measurable fun τ : ℝ ↦
              s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) * τ ^ (1 / 2 - H)).mul
              (continuous_abs.measurable.comp hgExt_meas))).aestronglyMeasurable
          have hmeas_g : AEStronglyMeasurable
              (fun τ : ℝ ↦ s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) *
                τ ^ (1 / 2 - H) * |g τ|) (volume.restrict (Set.Ioo 0 s)) := by
            refine hmeas_abs.congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
            rw [hgExt_eq τ ⟨hτ.1.le, (hτ.2.trans hs.2).le⟩]
          refine hint_dom.mono' hmeas_g ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _))
            (Real.rpow_nonneg hτ.1.le _)) (abs_nonneg _))]
          calc s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) * τ ^ (1 / 2 - H) * |g τ|
              ≤ s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) * τ ^ (1 / 2 - H) * M :=
                mul_le_mul_of_nonneg_left (hM_bound τ ⟨hτ.1.le, (hτ.2.trans hs.2).le⟩)
                  (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _)
                    (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)) (Real.rpow_nonneg hτ.1.le _))
            _ = _ := by ring
        · calc s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) * τ ^ (1 / 2 - H) * |g τ|
              ≤ s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) * τ ^ (1 / 2 - H) * M :=
                mul_le_mul_of_nonneg_left (hM_bound τ ⟨hτ.1.le, (hτ.2.trans hs.2).le⟩)
                  (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _)
                    (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)) (Real.rpow_nonneg hτ.1.le _))
            _ = _ := by ring
      have hbeta_s := integral_rpow_sub_mul_rpow_Ioo (a := H - 1 / 2) (b := 3 / 2 - H)
        (s := s) (by linarith) (by linarith) hs.1
      rw [show (3 / 2 - H : ℝ) - 1 = 1 / 2 - H by ring,
        show H - 1 / 2 + (3 / 2 - H) = 1 by ring, Real.Gamma_one, div_one, sub_self,
        Real.rpow_zero, mul_one] at hbeta_s
      rw [hbeta_s] at hinner_val
      exact hinner_val.trans_eq (by ring)
  have hswap := MeasureTheory.integral_integral_swap (f := fun s τ ↦ F (s, τ)) hF_int
  have hlhs_eq : (∫ s in Set.Ioo 0 t,
      (t - s) ^ (1 - 1 : ℝ) / Real.Gamma 1 *
        (s ^ (H - 1 / 2) *
          ∫ τ in Set.Ioo 0 s,
            (s - τ) ^ (H - 1 / 2 - 1) / Real.Gamma (H - 1 / 2) * (τ ^ (1 / 2 - H) * g τ))) =
      (Real.Gamma (H - 1 / 2))⁻¹ * ∫ s : ℝ, ∫ τ : ℝ, F (s, τ) ∂μ ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsub : Set.Ioo 0 s ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_right hs.2.le
    have hinner : (∫ τ : ℝ, F (s, τ) ∂μ) =
        s ^ (H - 1 / 2) *
          ∫ τ in Set.Ioo 0 s, (s - τ) ^ (H - 1 / 2 - 1) * (τ ^ (1 / 2 - H) * g τ) := by
      dsimp only [μ]
      rw [← integral_const_mul]
      have hint_eq : (∫ τ in Set.Ioo 0 t, F (s, τ)) =
          ∫ τ in Set.Ioo 0 t, (Set.Ioo 0 s).indicator
            (fun τ ↦ s ^ (H - 1 / 2) *
              ((s - τ) ^ (H - 1 / 2 - 1) * (τ ^ (1 / 2 - H) * g τ))) τ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        dsimp only [F]
        by_cases hτs : τ < s
        · simp only [hτs, ↓reduceIte]
          rw [hgExt_eq τ ⟨hτ.1.le, hτ.2.le⟩,
            Set.indicator_of_mem (s := Set.Ioo 0 s) ⟨hτ.1, hτs⟩]; ring
        · simp only [hτs, ↓reduceIte]
          rw [Set.indicator_of_notMem (s := Set.Ioo 0 s) (fun hm ↦ hτs hm.2)]
      rw [hint_eq, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
    have hinner2 : (∫ τ in Set.Ioo 0 s,
        (s - τ) ^ (H - 1 / 2 - 1) / Real.Gamma (H - 1 / 2) * (τ ^ (1 / 2 - H) * g τ)) =
        (Real.Gamma (H - 1 / 2))⁻¹ *
          ∫ τ in Set.Ioo 0 s, (s - τ) ^ (H - 1 / 2 - 1) * (τ ^ (1 / 2 - H) * g τ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    rw [hinner, hinner2, sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_mul]
    ring
  have hrhs_eq : (Real.Gamma (H - 1 / 2))⁻¹ * (∫ τ : ℝ, ∫ s : ℝ, F (s, τ) ∂μ ∂μ) =
      (fbmKernelConst H)⁻¹ * fbmKernelOp H g t := by
    have ha_ne : fbmKernelConst H ≠ 0 := (fbmKernelConst_pos (by linarith) hH1).ne'
    rw [fbmKernelOp_def, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hsub : Set.Ioo τ t ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_left hτ.1.le
    have hinner : (∫ s : ℝ, F (s, τ) ∂μ) =
        τ ^ (1 / 2 - H) * g τ *
          ∫ s in Set.Ioo τ t, s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1) := by
      dsimp only [μ]
      rw [← integral_const_mul]
      have hint_eq : (∫ s in Set.Ioo 0 t, F (s, τ)) =
          ∫ s in Set.Ioo 0 t, (Set.Ioo τ t).indicator
            (fun s ↦ τ ^ (1 / 2 - H) * g τ *
              (s ^ (H - 1 / 2) * (s - τ) ^ (H - 1 / 2 - 1))) s := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp only [F]
        by_cases hτs : τ < s
        · simp only [hτs, ↓reduceIte]
          rw [hgExt_eq τ ⟨hτ.1.le, hτ.2.le⟩,
            Set.indicator_of_mem (s := Set.Ioo τ t) ⟨hτs, hs.2⟩]; ring
        · simp only [hτs, ↓reduceIte]
          rw [Set.indicator_of_notMem (s := Set.Ioo τ t) (fun hm ↦ hτs hm.1)]
      rw [hint_eq, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
    simp only [hinner, beta_kernel_gt_half hgt hH1 hτ.1 hτ.2, fbmKernel_def, hτ.1, hτ.2, and_self,
      ↓reduceIte]
    have hτ_inv : τ ^ (1 / 2 - H) * τ ^ (H - 1 / 2) = 1 := by
      rw [← Real.rpow_add hτ.1, show 1 / 2 - H + (H - 1 / 2) = 0 by ring, Real.rpow_zero]
    have hG_inv : (Real.Gamma (H - 1 / 2))⁻¹ *
        (Real.Gamma (H - 1 / 2) / Real.Gamma (H + 1 / 2)) = (Real.Gamma (H + 1 / 2))⁻¹ := by
      rw [← mul_div_assoc, inv_mul_cancel₀ hG1, one_div]
    have ha_inv : (Real.Gamma (H + 1 / 2))⁻¹ =
        (fbmKernelConst H)⁻¹ * (fbmKernelConst H / Real.Gamma (H + 1 / 2)) := by
      rw [← mul_div_assoc, inv_mul_cancel₀ ha_ne]; exact (one_div _).symm
    calc (Real.Gamma (H - 1 / 2))⁻¹ *
          (τ ^ (1 / 2 - H) * g τ *
            ((Real.Gamma (H - 1 / 2) / Real.Gamma (H + 1 / 2)) *
              τ ^ (H - 1 / 2) * (t - τ) ^ (H - 1 / 2) *
              Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ)))
        = ((Real.Gamma (H - 1 / 2))⁻¹ *
            (Real.Gamma (H - 1 / 2) / Real.Gamma (H + 1 / 2))) *
            (t - τ) ^ (H - 1 / 2) *
            Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) *
            (τ ^ (1 / 2 - H) * τ ^ (H - 1 / 2)) * g τ := by ring
      _ = (Real.Gamma (H + 1 / 2))⁻¹ * (t - τ) ^ (H - 1 / 2) *
            Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) * g τ := by
          rw [hG_inv, hτ_inv, mul_one]
      _ = (fbmKernelConst H)⁻¹ *
            ((fbmKernelConst H / Real.Gamma (H + 1 / 2)) * (t - τ) ^ (H - 1 / 2) *
              Real.gaussHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) * g τ) := by
          rw [ha_inv]; ring
  rw [hlhs_eq, hswap, hrhs_eq]
  have ha_ne : fbmKernelConst H ≠ 0 := (fbmKernelConst_pos (by linarith) hH1).ne'
  rw [← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]

/-- The integral operator with kernel `k_H` coincides with the factored fractional
integral-derivative composition `\mathcal{K}_H` on continuous functions on `[0, t]`. -/
theorem fbmKernelOp_eq_fbmFactoredOp {H t : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (ht : 0 < t) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 t)) :
    fbmKernelOp H g t = fbmFactoredOp H g t := by
  rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
  · exact fbmKernelOp_eq_fbmFactoredOp_lt_half hH0 hH1 hlt ht hg
  · simp only [fbmFactoredOp, lt_irrefl, ↓reduceIte, rlFracIntegral_def,
      MeasureTheory.riemannLiouvilleIntegral_def, fbmKernelOp_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    simp only [fbmKernel_half, hτ.1, hτ.2, and_self, ↓reduceIte, sub_self, Real.rpow_zero,
      Real.Gamma_one, div_one, smul_eq_mul, one_mul]
  · exact fbmKernelOp_eq_fbmFactoredOp_gt_half hH1 hgt ht hg

end KernelOperator

end Papers.arxiv_2503_04575
