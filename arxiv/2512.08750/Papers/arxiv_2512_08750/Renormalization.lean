module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. D. Farias Junior, A. Smirnov, Herondy
   F. Santana Mota, E. R. Bezerra de Mello, "Vacuum Energy and Topological Mass in Interacting
   Elko and Scalar Field Theories", arXiv:2512.08750 (v3), https://arxiv.org/abs/2512.08750.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexOrder
public import Papers.arxiv_2512_08750.ActionAndGrassmann

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Minkowski Renormalization, Scale Independence, and Finite-Plate Limit

This module formalizes the one-loop renormalization procedure (Sec. 3.2 and Appendix A of
`arXiv:2512.08750v3`), including the Minkowski (`L → ∞`) effective potential, iff
characterizations of all five renormalization constants `C₁, ..., C₅`, cancellation of the
auxiliary scales `α, β` in the renormalized potential, the finite-`L` plate potential and its
`L → ∞` convergence, and counterexamples documenting the printed typos in Eqs. `(rcon)`,
`(re1.1)`, and `(vr01)`.

## Main declarations

- `minkowskiOneLoopElko`, `minkowskiOneLoopScalarGrassmann`, `minkowskiOneLoopScalarGrassmann_eq`,
  `minkowskiEffectivePotential`, `minkowskiPotentialBody`, `minkowskiPotentialBilin`: Minkowski
  limit of the one-loop effective potential and its body / `Ψ̄Ψ` components.
- `renormC1`, `renormC2`, `renormC3`, `renormC4`, `renormC4_eq_appendix`, `renormC5`, and the five
  `*_iff` renormalization condition characterizations.
- `renormMinkowskiPotential`, `minkowskiEffectivePotential_renorm_eq`,
  `renormMinkowskiPotential_satisfies_all_conditions`, `renormFinitePlatePotential`,
  `renormFinitePlatePotential_tendsto_minkowski`: scale-independent renormalized potential and
  convergence from finite plate separation `L → ∞`.
- `erratum_rcon_C4_denom54`, `erratum_rcon_C5_spurious_three_halves`,
  `printedRenormMinkowskiPotential`, `printedRenorm_agrees_at_vacuum_and_mass_derivs`,
  `erratum_vr01_cross_coupling_ne`: counterexamples for the printed renormalization constants and
  cross-coupling coefficient.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_08750

open Filter Set
open scoped Topology ContDiff

/-! ### 1. Even-composition derivative helpers and one-loop radial functions -/

private lemma contDiffAt_add_mul_sq (a b Φ : ℝ) (n : ℕ∞ω) :
    ContDiffAt ℝ n (fun t : ℝ ↦ a + b * t ^ 2) Φ :=
  (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).contDiffAt

private lemma contDiffAt_deriv {f : ℝ → ℝ} {a : ℝ} {m : ℕ∞ω} (hf : ContDiffAt ℝ (m + 1) f a) :
    ContDiffAt ℝ m (deriv f) a := by
  have h : deriv f = fun x ↦ fderiv ℝ f x 1 := rfl
  rw [h]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp a
    (hf.fderiv_right le_rfl)

private lemma contDiffAt_comp_add_mul_sq {f : ℝ → ℝ} {a : ℝ} (b : ℝ) {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f a) :
    ContDiffAt ℝ n (fun Φ : ℝ ↦ f (a + b * Φ ^ 2)) 0 := by
  have h0 : a + b * (0 : ℝ) ^ 2 = a := by ring
  rw [← h0] at hf
  exact hf.comp 0 (contDiffAt_add_mul_sq a b 0 n)

private lemma iteratedDeriv_fun_add {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    iteratedDeriv n (fun t ↦ f t + g t) x = iteratedDeriv n f x + iteratedDeriv n g x :=
  iteratedDeriv_add hf hg

private lemma contDiffAt_poly4 (c₀ c₂ c₄ : ℝ) (n : ℕ∞ω) (x : ℝ) :
    ContDiffAt ℝ n (fun Φ : ℝ ↦ c₀ + c₂ * Φ ^ 2 + c₄ * Φ ^ 4) x :=
  ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).add
    (contDiff_const.mul (contDiff_id.pow 4))).contDiffAt

private lemma iteratedDeriv_two_poly4 (c₀ c₂ c₄ : ℝ) :
    iteratedDeriv 2 (fun Φ : ℝ ↦ c₀ + c₂ * Φ ^ 2 + c₄ * Φ ^ 4) 0 = 2 * c₂ := by
  let p : Polynomial ℝ :=
    Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₄ * Polynomial.X ^ 4
  have hp : (fun Φ : ℝ ↦ c₀ + c₂ * Φ ^ 2 + c₄ * Φ ^ 4) = fun Φ ↦ p.eval Φ := by
    ext Φ; simp [p]
  rw [hp, Polynomial.iteratedDeriv]; simp [p]; ring

private lemma iteratedDeriv_four_poly4 (c₀ c₂ c₄ : ℝ) :
    iteratedDeriv 4 (fun Φ : ℝ ↦ c₀ + c₂ * Φ ^ 2 + c₄ * Φ ^ 4) 0 = 24 * c₄ := by
  let p : Polynomial ℝ :=
    Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₄ * Polynomial.X ^ 4
  have hp : (fun Φ : ℝ ↦ c₀ + c₂ * Φ ^ 2 + c₄ * Φ ^ 4) = fun Φ ↦ p.eval Φ := by
    ext Φ; simp [p]
  rw [hp, Polynomial.iteratedDeriv]
  simp [p, Function.iterate_succ, Function.comp_apply]
  ring

private lemma deriv_comp_add_mul_sq_eventuallyEq {f : ℝ → ℝ} {a : ℝ} (b : ℝ)
    (hf : ContDiffAt ℝ 2 f a) :
    deriv (fun Φ : ℝ ↦ f (a + b * Φ ^ 2)) =ᶠ[𝓝 0]
      fun Φ : ℝ ↦ 2 * b * Φ * deriv f (a + b * Φ ^ 2) := by
  let u : ℝ → ℝ := fun t ↦ a + b * t ^ 2
  have hu_cont : Continuous u := continuous_const.add (continuous_const.mul (continuous_pow 2))
  have hu0 : Tendsto u (𝓝 0) (𝓝 a) := by simpa [u] using hu_cont.tendsto 0
  have hf_nhds : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ 2 f y := hf.eventually (by decide)
  filter_upwards [hu0.eventually hf_nhds] with Φ hΦ
  have hdiff_f : DifferentiableAt ℝ f (u Φ) := hΦ.differentiableAt (by decide)
  have hu_deriv : HasDerivAt u (2 * b * Φ) Φ := by
    simpa [u] using (((hasDerivAt_pow 2 Φ).const_mul b).const_add a).congr_deriv (by ring)
  exact ((hdiff_f.hasDerivAt).comp Φ hu_deriv).deriv.trans (by ring)

private lemma iteratedDeriv_two_comp_add_mul_sq {f : ℝ → ℝ} {a : ℝ} (b : ℝ)
    (hf : ContDiffAt ℝ 2 f a) :
    iteratedDeriv 2 (fun Φ : ℝ ↦ f (a + b * Φ ^ 2)) 0 = 2 * b * deriv f a := by
  have h1 := deriv_comp_add_mul_sq_eventuallyEq b hf
  have hderiv_f : DifferentiableAt ℝ (deriv f) a :=
    (contDiffAt_deriv (m := 1) hf).differentiableAt (by decide)
  have hu_deriv : HasDerivAt (fun Φ : ℝ ↦ a + b * Φ ^ 2) 0 0 := by
    simpa using (((hasDerivAt_pow 2 (0 : ℝ)).const_mul b).const_add a).congr_deriv (by ring)
  have hF : HasDerivAt (fun Φ : ℝ ↦ deriv f (a + b * Φ ^ 2)) (deriv (deriv f) a * 0) 0 :=
    hderiv_f.hasDerivAt.comp_of_eq (0 : ℝ) hu_deriv (by ring)
  have hG : HasDerivAt (fun Φ : ℝ ↦ 2 * b * Φ) (2 * b) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * b)
  have hprod : HasDerivAt (fun Φ : ℝ ↦ 2 * b * Φ * deriv f (a + b * Φ ^ 2))
      (2 * b * deriv f a) 0 := by
    refine (hG.mul hF).congr_deriv ?_
    simp
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq, hprod.deriv]

private lemma iteratedDeriv_two_sq_mul {K : ℝ → ℝ} (hK : ContDiffAt ℝ 2 K 0) :
    iteratedDeriv 2 (fun Φ : ℝ ↦ Φ ^ 2 * K Φ) 0 = 2 * K 0 := by
  have hsq : ContDiffAt ℝ 2 (fun Φ : ℝ ↦ Φ ^ 2) 0 := (contDiff_id.pow 2).contDiffAt
  have hm := iteratedDeriv_mul (n := 2) hsq hK
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
    iteratedDeriv_zero, iteratedDeriv_one] at hm
  have hd0 : deriv (fun Φ : ℝ ↦ Φ ^ 2) 0 = 0 := by simp
  have hd2 : iteratedDeriv 2 (fun Φ : ℝ ↦ Φ ^ 2) 0 = 2 := by
    have h2 : (fun Φ : ℝ ↦ Φ ^ 2) = fun Φ ↦ 0 + 1 * Φ ^ 2 + 0 * Φ ^ 4 := by ext; ring
    rw [h2, iteratedDeriv_two_poly4]; ring
  have hfun : (fun Φ : ℝ ↦ Φ ^ 2) * K = fun Φ ↦ Φ ^ 2 * K Φ := rfl
  rw [← hfun, hm, iteratedDeriv_zero, hd0, hd2]; ring

private lemma iteratedDeriv_four_comp_add_mul_sq {f : ℝ → ℝ} {a : ℝ} (b : ℝ)
    (hf : ContDiffAt ℝ 4 f a) :
    iteratedDeriv 4 (fun Φ : ℝ ↦ f (a + b * Φ ^ 2)) 0 = 12 * b ^ 2 * iteratedDeriv 2 f a := by
  let h : ℝ → ℝ := fun Φ ↦ f (a + b * Φ ^ 2)
  have hf2 : ContDiffAt ℝ 2 f a := hf.of_le (by decide)
  have h1 := deriv_comp_add_mul_sq_eventuallyEq b hf2
  have hdf : ContDiffAt ℝ 3 (deriv f) a := contDiffAt_deriv (m := 3) hf
  have hdf2 : ContDiffAt ℝ 2 (deriv f) a := hdf.of_le (by decide)
  let u : ℝ → ℝ := fun t ↦ a + b * t ^ 2
  have hu_cont : Continuous u := continuous_const.add (continuous_const.mul (continuous_pow 2))
  have hu0 : Tendsto u (𝓝 0) (𝓝 a) := by simpa [u] using hu_cont.tendsto 0
  have hdf_nhds : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ 2 (deriv f) y := hdf2.eventually (by decide)
  have h2 : deriv (deriv h) =ᶠ[𝓝 0] fun Φ : ℝ ↦
      2 * b * deriv f (a + b * Φ ^ 2) +
        4 * b ^ 2 * (Φ ^ 2 * iteratedDeriv 2 f (a + b * Φ ^ 2)) := by
    have h1' : deriv (deriv h) =ᶠ[𝓝 0] deriv (fun Φ : ℝ ↦ 2 * b * Φ * deriv f (a + b * Φ ^ 2)) :=
      h1.deriv
    filter_upwards [h1', hu0.eventually hdf_nhds] with Φ hΦ₁ hΦ₂
    have hu_deriv : HasDerivAt u (2 * b * Φ) Φ := by
      simpa [u] using (((hasDerivAt_pow 2 Φ).const_mul b).const_add a).congr_deriv (by ring)
    have hF : HasDerivAt (fun t : ℝ ↦ deriv f (u t))
        (deriv (deriv f) (u Φ) * (2 * b * Φ)) Φ :=
      (hΦ₂.differentiableAt (by decide)).hasDerivAt.comp Φ hu_deriv
    have hG : HasDerivAt (fun t : ℝ ↦ 2 * b * t) (2 * b) Φ := by
      simpa using (hasDerivAt_id Φ).const_mul (2 * b)
    have hprod : HasDerivAt (fun t : ℝ ↦ 2 * b * t * deriv f (a + b * t ^ 2))
        (2 * b * deriv f (u Φ) + 2 * b * Φ * (deriv (deriv f) (u Φ) * (2 * b * Φ))) Φ :=
      hG.mul hF
    rw [hΦ₁, hprod.deriv, iteratedDeriv_succ, iteratedDeriv_one]; dsimp [u]; ring
  have hcomp_df : ContDiffAt ℝ 2 (fun Φ : ℝ ↦ deriv f (a + b * Φ ^ 2)) 0 :=
    contDiffAt_comp_add_mul_sq b hdf2
  have hd2f : ContDiffAt ℝ 2 (iteratedDeriv 2 f) a := by
    have h1' : ContDiffAt ℝ 2 (deriv (deriv f)) a := contDiffAt_deriv (m := 2) hdf
    have heq : iteratedDeriv 2 f = deriv (deriv f) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [heq]
  have hcomp_d2f : ContDiffAt ℝ 2 (fun Φ : ℝ ↦ iteratedDeriv 2 f (a + b * Φ ^ 2)) 0 :=
    contDiffAt_comp_add_mul_sq b hd2f
  have hterm1 : ContDiffAt ℝ 2 (fun Φ : ℝ ↦ 2 * b * deriv f (a + b * Φ ^ 2)) 0 :=
    contDiffAt_const.mul hcomp_df
  have hterm2_sq : ContDiffAt ℝ 2 (fun Φ : ℝ ↦ Φ ^ 2 * iteratedDeriv 2 f (a + b * Φ ^ 2)) 0 :=
    ((contDiff_id.pow 2).contDiffAt).mul hcomp_d2f
  have hterm2 : ContDiffAt ℝ 2
      (fun Φ : ℝ ↦ 4 * b ^ 2 * (Φ ^ 2 * iteratedDeriv 2 f (a + b * Φ ^ 2))) 0 :=
    contDiffAt_const.mul hterm2_sq
  have hid4 : iteratedDeriv 4 h 0 = iteratedDeriv 2 (deriv (deriv h)) 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
  rw [hid4, h2.iteratedDeriv_eq 2, iteratedDeriv_fun_add hterm1 hterm2,
    iteratedDeriv_const_mul _ hcomp_df, iteratedDeriv_const_mul _ hterm2_sq,
    iteratedDeriv_two_comp_add_mul_sq b hdf2, iteratedDeriv_two_sq_mul hcomp_d2f]
  have h0 : a + b * (0 : ℝ) ^ 2 = a := by ring
  rw [h0, iteratedDeriv_succ, iteratedDeriv_one]
  ring

private def elkoLoopRadial (α u : ℝ) : ℝ :=
  u ^ 2 / (8 * Real.pi ^ 2) * (3 / 2 - Real.log (u / α ^ 2))

private lemma contDiffAt_elkoLoopRadial {α u : ℝ} (hu : u ≠ 0) (hα : α ≠ 0) (n : ℕ∞ω) :
    ContDiffAt ℝ n (elkoLoopRadial α) u := by
  have hdiv : u / α ^ 2 ≠ 0 := div_ne_zero hu (pow_ne_zero 2 hα)
  have hlog : ContDiffAt ℝ n (fun t : ℝ ↦ Real.log (t / α ^ 2)) u :=
    (Real.contDiffAt_log.mpr hdiv).comp u (contDiffAt_id.div_const (α ^ 2))
  exact ((contDiffAt_id.pow 2).div_const (8 * Real.pi ^ 2)).mul (contDiffAt_const.sub hlog)

private lemma hasDerivAt_elkoLoopRadial {α u : ℝ} (hu : u ≠ 0) (hα : α ≠ 0) :
    HasDerivAt (elkoLoopRadial α) (u / (4 * Real.pi ^ 2) * (1 - Real.log (u / α ^ 2))) u := by
  have hdiv : u / α ^ 2 ≠ 0 := div_ne_zero hu (pow_ne_zero 2 hα)
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (8 * Real.pi ^ 2))
      (2 * u / (8 * Real.pi ^ 2)) u := by
    simpa using ((hasDerivAt_pow 2 u).div_const (8 * Real.pi ^ 2))
  have hlog : HasDerivAt (fun t : ℝ ↦ 3 / 2 - Real.log (t / α ^ 2)) (-(u⁻¹)) u := by
    have h1 := ((Real.hasDerivAt_log hdiv).comp u ((hasDerivAt_id u).div_const (α ^ 2)))
    refine ((hasDerivAt_const u (3 / 2 : ℝ)).sub h1).congr_deriv ?_
    field_simp [hu, hα]; ring
  refine (hpow.mul hlog).congr_deriv ?_
  field_simp [hu]; ring

private lemma deriv_elkoLoopRadial {α u : ℝ} (hu : u ≠ 0) (hα : α ≠ 0) :
    deriv (elkoLoopRadial α) u = u / (4 * Real.pi ^ 2) * (1 - Real.log (u / α ^ 2)) :=
  (hasDerivAt_elkoLoopRadial hu hα).deriv

private lemma iteratedDeriv_two_elkoLoopRadial {α u : ℝ} (hu : u ≠ 0) (hα : α ≠ 0) :
    iteratedDeriv 2 (elkoLoopRadial α) u = -(Real.log (u / α ^ 2) / (4 * Real.pi ^ 2)) := by
  have hdiv : u / α ^ 2 ≠ 0 := div_ne_zero hu (pow_ne_zero 2 hα)
  have hev : deriv (elkoLoopRadial α) =ᶠ[𝓝 u]
      fun t : ℝ ↦ t / (4 * Real.pi ^ 2) * (1 - Real.log (t / α ^ 2)) := by
    filter_upwards [eventually_ne_nhds hu] with t ht
    exact deriv_elkoLoopRadial ht hα
  have hlin : HasDerivAt (fun t : ℝ ↦ t / (4 * Real.pi ^ 2)) (1 / (4 * Real.pi ^ 2)) u :=
    ((hasDerivAt_id u).div_const (4 * Real.pi ^ 2)).congr_deriv (by ring)
  have hlog : HasDerivAt (fun t : ℝ ↦ 1 - Real.log (t / α ^ 2)) (-(u⁻¹)) u := by
    have h1 := ((Real.hasDerivAt_log hdiv).comp u ((hasDerivAt_id u).div_const (α ^ 2)))
    refine ((hasDerivAt_const u (1 : ℝ)).sub h1).congr_deriv ?_
    field_simp [hu, hα]; ring
  have hprod : HasDerivAt (fun t : ℝ ↦ t / (4 * Real.pi ^ 2) * (1 - Real.log (t / α ^ 2)))
      (-(Real.log (u / α ^ 2) / (4 * Real.pi ^ 2))) u := by
    refine (hlin.mul hlog).congr_deriv ?_
    field_simp [hu]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hprod.deriv]

private def scalarBodyLoopRadial (β u : ℝ) : ℝ :=
  u ^ 2 / (64 * Real.pi ^ 2) * (Real.log (u / β ^ 2) - 3 / 2)

private lemma scalarBodyLoopRadial_eq (β u : ℝ) :
    scalarBodyLoopRadial β u = -(1 / 8 : ℝ) * elkoLoopRadial β u := by
  simp only [scalarBodyLoopRadial, elkoLoopRadial]; ring

private lemma contDiffAt_scalarBodyLoopRadial {β u : ℝ} (hu : u ≠ 0) (hβ : β ≠ 0) (n : ℕ∞ω) :
    ContDiffAt ℝ n (scalarBodyLoopRadial β) u := by
  have hfun : scalarBodyLoopRadial β = fun t ↦ -(1 / 8 : ℝ) * elkoLoopRadial β t :=
    funext (scalarBodyLoopRadial_eq β)
  rw [hfun]
  exact contDiffAt_const.mul (contDiffAt_elkoLoopRadial hu hβ n)

private lemma deriv_scalarBodyLoopRadial {β u : ℝ} (hu : u ≠ 0) (hβ : β ≠ 0) :
    deriv (scalarBodyLoopRadial β) u = u / (32 * Real.pi ^ 2) * (Real.log (u / β ^ 2) - 1) := by
  have hfun : scalarBodyLoopRadial β = fun t ↦ -(1 / 8 : ℝ) * elkoLoopRadial β t :=
    funext (scalarBodyLoopRadial_eq β)
  rw [hfun, deriv_const_mul _ ((contDiffAt_elkoLoopRadial hu hβ 1).differentiableAt (by decide)),
    deriv_elkoLoopRadial hu hβ]
  ring

private lemma iteratedDeriv_two_scalarBodyLoopRadial {β u : ℝ} (hu : u ≠ 0) (hβ : β ≠ 0) :
    iteratedDeriv 2 (scalarBodyLoopRadial β) u = Real.log (u / β ^ 2) / (32 * Real.pi ^ 2) := by
  have hfun : scalarBodyLoopRadial β = fun t ↦ -(1 / 8 : ℝ) * elkoLoopRadial β t :=
    funext (scalarBodyLoopRadial_eq β)
  rw [hfun, iteratedDeriv_const_mul _ (contDiffAt_elkoLoopRadial hu hβ 2),
    iteratedDeriv_two_elkoLoopRadial hu hβ]
  ring

private def scalarBilinLoopRadial (g β u : ℝ) : ℝ :=
  g * u / (16 * Real.pi ^ 2) * (Real.log (u / β ^ 2) - 1)

private lemma contDiffAt_scalarBilinLoopRadial {β u : ℝ} (g : ℝ) (hu : u ≠ 0) (hβ : β ≠ 0)
    (n : ℕ∞ω) : ContDiffAt ℝ n (scalarBilinLoopRadial g β) u := by
  have hdiv : u / β ^ 2 ≠ 0 := div_ne_zero hu (pow_ne_zero 2 hβ)
  have hlog : ContDiffAt ℝ n (fun t : ℝ ↦ Real.log (t / β ^ 2)) u :=
    (Real.contDiffAt_log.mpr hdiv).comp u (contDiffAt_id.div_const (β ^ 2))
  exact ((contDiffAt_const.mul contDiffAt_id).div_const (16 * Real.pi ^ 2)).mul
    (hlog.sub contDiffAt_const)

private lemma deriv_scalarBilinLoopRadial {β u : ℝ} (g : ℝ) (hu : u ≠ 0) (hβ : β ≠ 0) :
    deriv (scalarBilinLoopRadial g β) u = g / (16 * Real.pi ^ 2) * Real.log (u / β ^ 2) := by
  have hdiv : u / β ^ 2 ≠ 0 := div_ne_zero hu (pow_ne_zero 2 hβ)
  have hlin : HasDerivAt (fun t : ℝ ↦ g * t / (16 * Real.pi ^ 2)) (g / (16 * Real.pi ^ 2)) u :=
    (((hasDerivAt_id u).const_mul g).div_const (16 * Real.pi ^ 2)).congr_deriv (by ring)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t / β ^ 2) - 1) (u⁻¹) u := by
    have h1 := ((Real.hasDerivAt_log hdiv).comp u ((hasDerivAt_id u).div_const (β ^ 2)))
    refine (h1.sub (hasDerivAt_const u (1 : ℝ))).congr_deriv ?_
    field_simp [hu, hβ]; ring
  exact ((hlin.mul hlog).congr_deriv (by field_simp [hu]; ring)).deriv

private lemma exteriorAugmentation_grassmannBilin :
    Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ) grassmannBilin = 0 := by
  rw [grassmannBilin_eq_mul, grassmannBarPsi_def, Superalgebra.grassmannTheta0_def,
    map_mul, Superalgebra.exteriorAugmentation_ι, zero_mul]

private lemma exteriorAugmentation_affine (a b : ℝ) :
    Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
      (algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) a + b • grassmannBilin) = a := by
  rw [map_add, AlgHom.commutes, map_smul, exteriorAugmentation_grassmannBilin,
    smul_zero, add_zero]
  simp

/-! ### 2. Minkowski unrenormalized effective potential -/

/-- Minkowski (`L → ∞`) one-loop Elko effective potential contribution. -/
def minkowskiOneLoopElko (m_E g α Φ : ℝ) : ℝ :=
  (effMassElkoSq m_E g Φ) ^ 2 / (8 * Real.pi ^ 2) *
    (3 / 2 - Real.log (effMassElkoSq m_E g Φ / α ^ 2))

/-- Unapplied unfolding of `minkowskiOneLoopElko`. -/
theorem minkowskiOneLoopElko_def (m_E g α : ℝ) :
    minkowskiOneLoopElko m_E g α =
      fun Φ ↦ (effMassElkoSq m_E g Φ) ^ 2 / (8 * Real.pi ^ 2) *
        (3 / 2 - Real.log (effMassElkoSq m_E g Φ / α ^ 2)) := by ext; rfl

/-- Pointwise evaluation of `minkowskiOneLoopElko`. -/
@[simp] theorem minkowskiOneLoopElko_apply (m_E g α Φ : ℝ) :
    minkowskiOneLoopElko m_E g α Φ =
      (effMassElkoSq m_E g Φ) ^ 2 / (8 * Real.pi ^ 2) *
        (3 / 2 - Real.log (effMassElkoSq m_E g Φ / α ^ 2)) := by rfl

/-- Minkowski (`L → ∞`) one-loop scalar effective potential contribution in Grassmann form. -/
def minkowskiOneLoopScalarGrassmann (m_R lam g β Φ : ℝ) : ExteriorAlgebra ℝ (ℝ × ℝ) :=
  (1 / (64 * Real.pi ^ 2) : ℝ) •
    ((effMassScalarSqGrassmann m_R lam g Φ) ^ 2 *
      (grassmannLog (m_R ^ 2 + (lam / 2) * Φ ^ 2) (2 * g) β -
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (3 / 2)))

/-- Unapplied unfolding of `minkowskiOneLoopScalarGrassmann`. -/
theorem minkowskiOneLoopScalarGrassmann_def (m_R lam g β : ℝ) :
    minkowskiOneLoopScalarGrassmann m_R lam g β =
      fun Φ ↦ (1 / (64 * Real.pi ^ 2) : ℝ) •
        ((effMassScalarSqGrassmann m_R lam g Φ) ^ 2 *
          (grassmannLog (m_R ^ 2 + (lam / 2) * Φ ^ 2) (2 * g) β -
            algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (3 / 2))) := by ext; rfl

/-- Pointwise evaluation of `minkowskiOneLoopScalarGrassmann`. -/
@[simp] theorem minkowskiOneLoopScalarGrassmann_apply (m_R lam g β Φ : ℝ) :
    minkowskiOneLoopScalarGrassmann m_R lam g β Φ =
      (1 / (64 * Real.pi ^ 2) : ℝ) •
        ((effMassScalarSqGrassmann m_R lam g Φ) ^ 2 *
          (grassmannLog (m_R ^ 2 + (lam / 2) * Φ ^ 2) (2 * g) β -
            algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (3 / 2))) := by rfl

/-- Nilpotent Grassmann expansion of `minkowskiOneLoopScalarGrassmann`. -/
theorem minkowskiOneLoopScalarGrassmann_eq (m_R lam g β Φ : ℝ) :
    minkowskiOneLoopScalarGrassmann m_R lam g β Φ =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          ((m_R ^ 2 + (lam / 2) * Φ ^ 2) ^ 2 / (64 * Real.pi ^ 2) *
            (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / β ^ 2) - 3 / 2)) +
        (g * (m_R ^ 2 + (lam / 2) * Φ ^ 2) / (16 * Real.pi ^ 2) *
          (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / β ^ 2) - 1)) • grassmannBilin := by
  set u : ℝ := m_R ^ 2 + (lam / 2) * Φ ^ 2
  have hdiff : grassmannLog u (2 * g) β - algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (3 / 2) =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (Real.log (u / β ^ 2) - 3 / 2) +
        (2 * g / u) • grassmannBilin := by
    rw [grassmannLog_apply, add_sub_right_comm, ← map_sub]
  rw [minkowskiOneLoopScalarGrassmann_apply, effMassScalarSqGrassmann_sq, hdiff,
    grassmannAffine_mul, smul_add, Algebra.smul_def, ← map_mul, smul_smul]
  congr 1
  · congr 1; ring
  · congr 1
    by_cases hu : u = 0
    · have hu' : m_R ^ 2 + (lam / 2) * Φ ^ 2 = 0 := hu
      simp [hu, hu']
    · field_simp [hu]; ring

/-- Minkowski (`L → ∞`) unrenormalized effective potential `V_eff(Ψ̄, Ψ, Φ)` including
counterterms `C₁, ..., C₅`. -/
def minkowskiEffectivePotential (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ : ℝ) :
    ExteriorAlgebra ℝ (ℝ × ℝ) :=
  treeLevelPotentialGrassmann m_E m_R lam g Φ +
    renormCountertermPoly C₁ C₂ C₃ C₄ C₅ Φ +
    algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (minkowskiOneLoopElko m_E g α Φ) +
    minkowskiOneLoopScalarGrassmann m_R lam g β Φ

/-- Unapplied unfolding of `minkowskiEffectivePotential`. -/
theorem minkowskiEffectivePotential_def (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ : ℝ) :
    minkowskiEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ =
      fun Φ ↦ treeLevelPotentialGrassmann m_E m_R lam g Φ +
        renormCountertermPoly C₁ C₂ C₃ C₄ C₅ Φ +
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (minkowskiOneLoopElko m_E g α Φ) +
        minkowskiOneLoopScalarGrassmann m_R lam g β Φ := by ext; rfl

/-- Pointwise evaluation of `minkowskiEffectivePotential`. -/
@[simp] theorem minkowskiEffectivePotential_apply (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ : ℝ) :
    minkowskiEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ =
      treeLevelPotentialGrassmann m_E m_R lam g Φ +
        renormCountertermPoly C₁ C₂ C₃ C₄ C₅ Φ +
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (minkowskiOneLoopElko m_E g α Φ) +
        minkowskiOneLoopScalarGrassmann m_R lam g β Φ := by rfl

/-- Scalar body part of `minkowskiEffectivePotential` via `Superalgebra.exteriorAugmentation`. -/
def minkowskiPotentialBody (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ : ℝ) : ℝ :=
  Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
    (minkowskiEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ)

/-- Unapplied unfolding of `minkowskiPotentialBody`. -/
theorem minkowskiPotentialBody_def (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ : ℝ) :
    minkowskiPotentialBody m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ =
      fun Φ ↦ Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
        (minkowskiEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ) := by ext; rfl

/-- Pointwise evaluation of `minkowskiPotentialBody`. -/
@[simp] theorem minkowskiPotentialBody_apply (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ : ℝ) :
    minkowskiPotentialBody m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ =
      Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
        (minkowskiEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ) := by rfl

/-- Closed-form expression for `minkowskiPotentialBody`. -/
theorem minkowskiPotentialBody_eq (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ : ℝ) :
    minkowskiPotentialBody m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ =
      (1 / 2 : ℝ) * m_R ^ 2 * Φ ^ 2 + (lam / 24) * Φ ^ 4 +
        (C₁ / 24) * Φ ^ 4 + (C₂ / 2) * Φ ^ 2 + C₃ +
        minkowskiOneLoopElko m_E g α Φ +
        (m_R ^ 2 + (lam / 2) * Φ ^ 2) ^ 2 / (64 * Real.pi ^ 2) *
          (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / β ^ 2) - 3 / 2) := by
  rw [minkowskiPotentialBody_apply, minkowskiEffectivePotential_apply,
    treeLevelPotentialGrassmann_apply, renormCountertermPoly_apply,
    minkowskiOneLoopScalarGrassmann_eq, map_add, map_add, map_add,
    exteriorAugmentation_affine, exteriorAugmentation_affine, AlgHom.commutes,
    exteriorAugmentation_affine, show ∀ x : ℝ, algebraMap ℝ ℝ x = x from fun _ ↦ rfl]
  ring

/-- Grassmann bilinear `Ψ̄Ψ` coefficient of `minkowskiEffectivePotential` via `derivPsiBarPsi`. -/
def minkowskiPotentialBilin (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ : ℝ) : ℝ :=
  derivPsiBarPsi (minkowskiEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ)

/-- Unapplied unfolding of `minkowskiPotentialBilin`. -/
theorem minkowskiPotentialBilin_def (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ : ℝ) :
    minkowskiPotentialBilin m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ =
      fun Φ ↦ derivPsiBarPsi
        (minkowskiEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ) := by ext; rfl

/-- Pointwise evaluation of `minkowskiPotentialBilin`. -/
@[simp] theorem minkowskiPotentialBilin_apply (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ : ℝ) :
    minkowskiPotentialBilin m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ =
      derivPsiBarPsi (minkowskiEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ) := by rfl

/-- Closed-form expression for `minkowskiPotentialBilin`. -/
theorem minkowskiPotentialBilin_eq (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ : ℝ) :
    minkowskiPotentialBilin m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ =
      m_E ^ 2 + g * Φ ^ 2 + C₄ + C₅ * Φ ^ 2 +
        g * (m_R ^ 2 + (lam / 2) * Φ ^ 2) / (16 * Real.pi ^ 2) *
          (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / β ^ 2) - 1) := by
  rw [minkowskiPotentialBilin_apply, minkowskiEffectivePotential_apply,
    treeLevelPotentialGrassmann_apply, renormCountertermPoly_apply,
    minkowskiOneLoopScalarGrassmann_eq, derivPsiBarPsi_add, derivPsiBarPsi_add,
    derivPsiBarPsi_add, derivPsiBarPsi_affine, derivPsiBarPsi_affine,
    derivPsiBarPsi_algebraMap, derivPsiBarPsi_affine]
  ring

/-- Canonical body-plus-bilinear decomposition of `minkowskiEffectivePotential`. -/
theorem minkowskiEffectivePotential_eq (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ : ℝ) :
    minkowskiEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          (minkowskiPotentialBody m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ) +
        (minkowskiPotentialBilin m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ Φ) • grassmannBilin := by
  rw [minkowskiPotentialBody_eq, minkowskiPotentialBilin_eq, minkowskiEffectivePotential_apply,
    treeLevelPotentialGrassmann_apply, renormCountertermPoly_apply,
    minkowskiOneLoopScalarGrassmann_eq]
  simp only [map_add, add_smul]
  abel

/-! ### 3. Exact renormalization constants `C₁, ..., C₅` and iff characterizations -/

/-- Exact renormalization constant `C₁`. -/
def renormC1 (m_E m_R lam g α β : ℝ) : ℝ :=
  3 * g ^ 2 / Real.pi ^ 2 * Real.log (m_E ^ 2 / α ^ 2) -
    3 * lam ^ 2 / (32 * Real.pi ^ 2) * Real.log (m_R ^ 2 / β ^ 2)

/-- Unapplied unfolding of `renormC1`. -/
theorem renormC1_def (m_E m_R lam g α : ℝ) :
    renormC1 m_E m_R lam g α =
      fun β ↦ 3 * g ^ 2 / Real.pi ^ 2 * Real.log (m_E ^ 2 / α ^ 2) -
        3 * lam ^ 2 / (32 * Real.pi ^ 2) * Real.log (m_R ^ 2 / β ^ 2) := by ext; rfl

/-- Pointwise evaluation of `renormC1`. -/
@[simp] theorem renormC1_apply (m_E m_R lam g α β : ℝ) :
    renormC1 m_E m_R lam g α β =
      3 * g ^ 2 / Real.pi ^ 2 * Real.log (m_E ^ 2 / α ^ 2) -
        3 * lam ^ 2 / (32 * Real.pi ^ 2) * Real.log (m_R ^ 2 / β ^ 2) := by rfl

/-- Exact renormalization constant `C₂`. -/
def renormC2 (m_E m_R lam g α β : ℝ) : ℝ :=
  lam * m_R ^ 2 / (32 * Real.pi ^ 2) * (1 - Real.log (m_R ^ 2 / β ^ 2)) +
    g * m_E ^ 2 / (2 * Real.pi ^ 2) * (Real.log (m_E ^ 2 / α ^ 2) - 1)

/-- Unapplied unfolding of `renormC2`. -/
theorem renormC2_def (m_E m_R lam g α : ℝ) :
    renormC2 m_E m_R lam g α =
      fun β ↦ lam * m_R ^ 2 / (32 * Real.pi ^ 2) * (1 - Real.log (m_R ^ 2 / β ^ 2)) +
        g * m_E ^ 2 / (2 * Real.pi ^ 2) * (Real.log (m_E ^ 2 / α ^ 2) - 1) := by ext; rfl

/-- Pointwise evaluation of `renormC2`. -/
@[simp] theorem renormC2_apply (m_E m_R lam g α β : ℝ) :
    renormC2 m_E m_R lam g α β =
      lam * m_R ^ 2 / (32 * Real.pi ^ 2) * (1 - Real.log (m_R ^ 2 / β ^ 2)) +
        g * m_E ^ 2 / (2 * Real.pi ^ 2) * (Real.log (m_E ^ 2 / α ^ 2) - 1) := by rfl

/-- Exact renormalization constant `C₃`. -/
def renormC3 (m_E m_R α β : ℝ) : ℝ :=
  -(m_E ^ 4 / (8 * Real.pi ^ 2) * (3 / 2 - Real.log (m_E ^ 2 / α ^ 2))) -
    m_R ^ 4 / (64 * Real.pi ^ 2) * (Real.log (m_R ^ 2 / β ^ 2) - 3 / 2)

/-- Unapplied unfolding of `renormC3`. -/
theorem renormC3_def (m_E m_R α : ℝ) :
    renormC3 m_E m_R α =
      fun β ↦ -(m_E ^ 4 / (8 * Real.pi ^ 2) * (3 / 2 - Real.log (m_E ^ 2 / α ^ 2))) -
        m_R ^ 4 / (64 * Real.pi ^ 2) * (Real.log (m_R ^ 2 / β ^ 2) - 3 / 2) := by ext; rfl

/-- Pointwise evaluation of `renormC3`. -/
@[simp] theorem renormC3_apply (m_E m_R α β : ℝ) :
    renormC3 m_E m_R α β =
      -(m_E ^ 4 / (8 * Real.pi ^ 2) * (3 / 2 - Real.log (m_E ^ 2 / α ^ 2))) -
        m_R ^ 4 / (64 * Real.pi ^ 2) * (Real.log (m_R ^ 2 / β ^ 2) - 3 / 2) := by rfl

/-- Exact renormalization constant `C₄`. -/
def renormC4 (m_R g β : ℝ) : ℝ :=
  -(g * m_R ^ 2 / (16 * Real.pi ^ 2) * (Real.log (m_R ^ 2 / β ^ 2) - 1))

/-- Unapplied unfolding of `renormC4`. -/
theorem renormC4_def (m_R g : ℝ) :
    renormC4 m_R g =
      fun β ↦ -(g * m_R ^ 2 / (16 * Real.pi ^ 2) * (Real.log (m_R ^ 2 / β ^ 2) - 1)) := by
  ext; rfl

/-- Pointwise evaluation of `renormC4`. -/
@[simp] theorem renormC4_apply (m_R g β : ℝ) :
    renormC4 m_R g β =
      -(g * m_R ^ 2 / (16 * Real.pi ^ 2) * (Real.log (m_R ^ 2 / β ^ 2) - 1)) := by rfl

/-- Appendix A representation of `C₄` with denominator `64 π²`. -/
theorem renormC4_eq_appendix (m_R g β : ℝ) :
    renormC4 m_R g β =
      -(g * m_R ^ 2 / (32 * Real.pi ^ 2)) -
        4 * m_R ^ 2 * g / (64 * Real.pi ^ 2) * (Real.log (m_R ^ 2 / β ^ 2) - 3 / 2) := by
  rw [renormC4_apply]; ring

/-- Exact renormalization constant `C₅`. -/
def renormC5 (lam g m_R β : ℝ) : ℝ :=
  -(g * lam / (32 * Real.pi ^ 2) * Real.log (m_R ^ 2 / β ^ 2))

/-- Unapplied unfolding of `renormC5`. -/
theorem renormC5_def (lam g m_R : ℝ) :
    renormC5 lam g m_R =
      fun β ↦ -(g * lam / (32 * Real.pi ^ 2) * Real.log (m_R ^ 2 / β ^ 2)) := by ext; rfl

/-- Pointwise evaluation of `renormC5`. -/
@[simp] theorem renormC5_apply (lam g m_R β : ℝ) :
    renormC5 lam g m_R β =
      -(g * lam / (32 * Real.pi ^ 2) * Real.log (m_R ^ 2 / β ^ 2)) := by rfl

private lemma minkowskiPotentialBody_fun_eq (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ : ℝ) :
    minkowskiPotentialBody m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ =
      fun Φ : ℝ ↦
        (C₃ + ((1 / 2 : ℝ) * m_R ^ 2 + C₂ / 2) * Φ ^ 2 + (lam / 24 + C₁ / 24) * Φ ^ 4) +
          (elkoLoopRadial α (m_E ^ 2 + g * Φ ^ 2) +
            scalarBodyLoopRadial β (m_R ^ 2 + (lam / 2) * Φ ^ 2)) := by
  ext Φ
  rw [minkowskiPotentialBody_eq, minkowskiOneLoopElko_apply, effMassElkoSq_apply]
  simp only [elkoLoopRadial, scalarBodyLoopRadial]
  ring

private lemma iteratedDeriv_two_minkowskiPotentialBody_val
    {m_E m_R α β : ℝ} (hmE : 0 < m_E) (hmR : 0 < m_R) (hα : 0 < α) (hβ : 0 < β)
    (lam g C₁ C₂ C₃ C₄ C₅ : ℝ) :
    iteratedDeriv 2 (minkowskiPotentialBody m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅) 0 =
      m_R ^ 2 + C₂ + g * m_E ^ 2 / (2 * Real.pi ^ 2) * (1 - Real.log (m_E ^ 2 / α ^ 2)) +
        lam * m_R ^ 2 / (32 * Real.pi ^ 2) * (Real.log (m_R ^ 2 / β ^ 2) - 1) := by
  have hmE2 : m_E ^ 2 ≠ 0 := pow_ne_zero 2 hmE.ne'
  have hmR2 : m_R ^ 2 ≠ 0 := pow_ne_zero 2 hmR.ne'
  have hE : ContDiffAt ℝ 2 (elkoLoopRadial α) (m_E ^ 2) :=
    contDiffAt_elkoLoopRadial hmE2 hα.ne' 2
  have hR : ContDiffAt ℝ 2 (scalarBodyLoopRadial β) (m_R ^ 2) :=
    contDiffAt_scalarBodyLoopRadial hmR2 hβ.ne' 2
  have hcE : ContDiffAt ℝ 2 (fun Φ : ℝ ↦ elkoLoopRadial α (m_E ^ 2 + g * Φ ^ 2)) 0 :=
    contDiffAt_comp_add_mul_sq g hE
  have hcR :
      ContDiffAt ℝ 2 (fun Φ : ℝ ↦ scalarBodyLoopRadial β (m_R ^ 2 + (lam / 2) * Φ ^ 2)) 0 :=
    contDiffAt_comp_add_mul_sq (lam / 2) hR
  have hpoly : ContDiffAt ℝ 2
      (fun Φ : ℝ ↦ C₃ + ((1 / 2 : ℝ) * m_R ^ 2 + C₂ / 2) * Φ ^ 2 + (lam / 24 + C₁ / 24) * Φ ^ 4)
      0 :=
    contDiffAt_poly4 C₃ ((1 / 2 : ℝ) * m_R ^ 2 + C₂ / 2) (lam / 24 + C₁ / 24) 2 0
  rw [minkowskiPotentialBody_fun_eq, iteratedDeriv_fun_add hpoly (hcE.add hcR),
    iteratedDeriv_fun_add hcE hcR, iteratedDeriv_two_poly4,
    iteratedDeriv_two_comp_add_mul_sq g hE, iteratedDeriv_two_comp_add_mul_sq (lam / 2) hR,
    deriv_elkoLoopRadial hmE2 hα.ne', deriv_scalarBodyLoopRadial hmR2 hβ.ne']
  ring

private lemma iteratedDeriv_four_minkowskiPotentialBody_val
    {m_E m_R α β : ℝ} (hmE : 0 < m_E) (hmR : 0 < m_R) (hα : 0 < α) (hβ : 0 < β)
    (lam g C₁ C₂ C₃ C₄ C₅ : ℝ) :
    iteratedDeriv 4 (minkowskiPotentialBody m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅) 0 =
      lam + C₁ - 3 * g ^ 2 / Real.pi ^ 2 * Real.log (m_E ^ 2 / α ^ 2) +
        3 * lam ^ 2 / (32 * Real.pi ^ 2) * Real.log (m_R ^ 2 / β ^ 2) := by
  have hmE2 : m_E ^ 2 ≠ 0 := pow_ne_zero 2 hmE.ne'
  have hmR2 : m_R ^ 2 ≠ 0 := pow_ne_zero 2 hmR.ne'
  have hE : ContDiffAt ℝ 4 (elkoLoopRadial α) (m_E ^ 2) :=
    contDiffAt_elkoLoopRadial hmE2 hα.ne' 4
  have hR : ContDiffAt ℝ 4 (scalarBodyLoopRadial β) (m_R ^ 2) :=
    contDiffAt_scalarBodyLoopRadial hmR2 hβ.ne' 4
  have hcE : ContDiffAt ℝ 4 (fun Φ : ℝ ↦ elkoLoopRadial α (m_E ^ 2 + g * Φ ^ 2)) 0 :=
    contDiffAt_comp_add_mul_sq g hE
  have hcR :
      ContDiffAt ℝ 4 (fun Φ : ℝ ↦ scalarBodyLoopRadial β (m_R ^ 2 + (lam / 2) * Φ ^ 2)) 0 :=
    contDiffAt_comp_add_mul_sq (lam / 2) hR
  have hpoly : ContDiffAt ℝ 4
      (fun Φ : ℝ ↦ C₃ + ((1 / 2 : ℝ) * m_R ^ 2 + C₂ / 2) * Φ ^ 2 + (lam / 24 + C₁ / 24) * Φ ^ 4)
      0 :=
    contDiffAt_poly4 C₃ ((1 / 2 : ℝ) * m_R ^ 2 + C₂ / 2) (lam / 24 + C₁ / 24) 4 0
  rw [minkowskiPotentialBody_fun_eq, iteratedDeriv_fun_add hpoly (hcE.add hcR),
    iteratedDeriv_fun_add hcE hcR, iteratedDeriv_four_poly4,
    iteratedDeriv_four_comp_add_mul_sq g hE, iteratedDeriv_four_comp_add_mul_sq (lam / 2) hR,
    iteratedDeriv_two_elkoLoopRadial hmE2 hα.ne',
    iteratedDeriv_two_scalarBodyLoopRadial hmR2 hβ.ne']
  ring

private lemma iteratedDeriv_two_minkowskiPotentialBilin_val
    {m_R β : ℝ} (hmR : 0 < m_R) (hβ : 0 < β) (m_E lam g α C₁ C₂ C₃ C₄ C₅ : ℝ) :
    iteratedDeriv 2 (minkowskiPotentialBilin m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅) 0 =
      2 * g + 2 * C₅ + g * lam / (16 * Real.pi ^ 2) * Real.log (m_R ^ 2 / β ^ 2) := by
  have hmR2 : m_R ^ 2 ≠ 0 := pow_ne_zero 2 hmR.ne'
  have hR : ContDiffAt ℝ 2 (scalarBilinLoopRadial g β) (m_R ^ 2) :=
    contDiffAt_scalarBilinLoopRadial g hmR2 hβ.ne' 2
  have hcR : ContDiffAt ℝ 2
      (fun Φ : ℝ ↦ scalarBilinLoopRadial g β (m_R ^ 2 + (lam / 2) * Φ ^ 2)) 0 :=
    contDiffAt_comp_add_mul_sq (lam / 2) hR
  have hpoly : ContDiffAt ℝ 2 (fun Φ : ℝ ↦ (m_E ^ 2 + C₄) + (g + C₅) * Φ ^ 2 + 0 * Φ ^ 4) 0 :=
    contDiffAt_poly4 (m_E ^ 2 + C₄) (g + C₅) 0 2 0
  have hfun : minkowskiPotentialBilin m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ =
      (fun Φ : ℝ ↦ (m_E ^ 2 + C₄) + (g + C₅) * Φ ^ 2 + 0 * Φ ^ 4) +
        fun Φ : ℝ ↦ scalarBilinLoopRadial g β (m_R ^ 2 + (lam / 2) * Φ ^ 2) := by
    ext Φ
    rw [Pi.add_apply, minkowskiPotentialBilin_eq]
    simp only [scalarBilinLoopRadial]
    ring
  rw [hfun, iteratedDeriv_add hpoly hcR, iteratedDeriv_two_poly4,
    iteratedDeriv_two_comp_add_mul_sq (lam / 2) hR, deriv_scalarBilinLoopRadial g hmR2 hβ.ne']
  ring

/-- Renormalization condition `V_eff|_v = 0` characterizes `C₃ = renormC3 m_E m_R α β`. -/
theorem minkowskiEffectivePotential_zero_eq_zero_iff
    (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ : ℝ) :
    Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
        (minkowskiEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ 0) = 0 ↔
      C₃ = renormC3 m_E m_R α β := by
  rw [← minkowskiPotentialBody_apply, minkowskiPotentialBody_eq, minkowskiOneLoopElko_apply,
    effMassElkoSq_apply, renormC3_apply]
  have hval : (1 / 2 : ℝ) * m_R ^ 2 * 0 ^ 2 + (lam / 24) * 0 ^ 4 +
        (C₁ / 24) * 0 ^ 4 + (C₂ / 2) * 0 ^ 2 + C₃ +
        (m_E ^ 2 + g * 0 ^ 2) ^ 2 / (8 * Real.pi ^ 2) *
          (3 / 2 - Real.log ((m_E ^ 2 + g * 0 ^ 2) / α ^ 2)) +
        (m_R ^ 2 + (lam / 2) * 0 ^ 2) ^ 2 / (64 * Real.pi ^ 2) *
          (Real.log ((m_R ^ 2 + (lam / 2) * 0 ^ 2) / β ^ 2) - 3 / 2) =
      C₃ + m_E ^ 4 / (8 * Real.pi ^ 2) * (3 / 2 - Real.log (m_E ^ 2 / α ^ 2)) +
        m_R ^ 4 / (64 * Real.pi ^ 2) * (Real.log (m_R ^ 2 / β ^ 2) - 3 / 2) := by
    ring
  rw [hval]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by subst h; ring⟩

/-- Renormalization condition `d²V_eff/dΦ²|_v = m_R²` characterizes
`C₂ = renormC2 m_E m_R lam g α β`. -/
theorem iteratedDeriv_two_minkowskiPotentialBody_iff
    {m_E m_R α β : ℝ} (hmE : 0 < m_E) (hmR : 0 < m_R) (hα : 0 < α) (hβ : 0 < β)
    (lam g C₁ C₂ C₃ C₄ C₅ : ℝ) :
    iteratedDeriv 2 (minkowskiPotentialBody m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅) 0 = m_R ^ 2 ↔
      C₂ = renormC2 m_E m_R lam g α β := by
  rw [iteratedDeriv_two_minkowskiPotentialBody_val hmE hmR hα hβ, renormC2_apply]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by subst h; ring⟩

/-- Renormalization condition `d⁴V_eff/dΦ⁴|_v = λ_φ` characterizes
`C₁ = renormC1 m_E m_R lam g α β`. -/
theorem iteratedDeriv_four_minkowskiPotentialBody_iff
    {m_E m_R α β : ℝ} (hmE : 0 < m_E) (hmR : 0 < m_R) (hα : 0 < α) (hβ : 0 < β)
    (lam g C₁ C₂ C₃ C₄ C₅ : ℝ) :
    iteratedDeriv 4 (minkowskiPotentialBody m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅) 0 = lam ↔
      C₁ = renormC1 m_E m_R lam g α β := by
  rw [iteratedDeriv_four_minkowskiPotentialBody_val hmE hmR hα hβ, renormC1_apply]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by subst h; ring⟩

/-- Renormalization condition `d²V_eff/(dΨ dΨ̄)|_v = m_E²` characterizes
`C₄ = renormC4 m_R g β`. -/
theorem derivPsiBarPsi_minkowskiEffectivePotential_zero_iff
    (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ : ℝ) :
    derivPsiBarPsi (minkowskiEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ 0) = m_E ^ 2 ↔
      C₄ = renormC4 m_R g β := by
  rw [← minkowskiPotentialBilin_apply, minkowskiPotentialBilin_eq, renormC4_apply]
  have hval : m_E ^ 2 + g * 0 ^ 2 + C₄ + C₅ * 0 ^ 2 +
        g * (m_R ^ 2 + (lam / 2) * 0 ^ 2) / (16 * Real.pi ^ 2) *
          (Real.log ((m_R ^ 2 + (lam / 2) * 0 ^ 2) / β ^ 2) - 1) =
      m_E ^ 2 + C₄ + g * m_R ^ 2 / (16 * Real.pi ^ 2) * (Real.log (m_R ^ 2 / β ^ 2) - 1) := by
    ring
  rw [hval]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by subst h; ring⟩

/-- Renormalization condition `d⁴V_eff/(dΦ² dΨ dΨ̄)|_v = 2g` characterizes
`C₅ = renormC5 lam g m_R β`. -/
theorem iteratedDeriv_two_minkowskiPotentialBilin_iff
    {m_R β : ℝ} (hmR : 0 < m_R) (hβ : 0 < β) (m_E lam g α C₁ C₂ C₃ C₄ C₅ : ℝ) :
    iteratedDeriv 2 (minkowskiPotentialBilin m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅) 0 = 2 * g ↔
      C₅ = renormC5 lam g m_R β := by
  rw [iteratedDeriv_two_minkowskiPotentialBilin_val hmR hβ, renormC5_apply]
  exact ⟨fun h ↦ by linear_combination h / 2, fun h ↦ by subst h; ring⟩

/-! ### 4. Scale-independent renormalized potential and finite-plate limit -/

/-- Scale-independent Minkowski (`L → ∞`) renormalized effective potential. -/
def renormMinkowskiPotential (m_E m_R lam g Φ : ℝ) : ExteriorAlgebra ℝ (ℝ × ℝ) :=
  algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
      ((1 / 2 : ℝ) * m_R ^ 2 * Φ ^ 2 + (lam / 24) * Φ ^ 4 +
        g ^ 2 * Φ ^ 4 / (8 * Real.pi ^ 2) *
          (3 / 2 - Real.log (effMassElkoSq m_E g Φ / m_E ^ 2)) +
        lam ^ 2 * Φ ^ 4 / (256 * Real.pi ^ 2) *
          (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) - 3 / 2) +
        g * m_E ^ 2 * Φ ^ 2 / (4 * Real.pi ^ 2) *
          (1 / 2 - Real.log (effMassElkoSq m_E g Φ / m_E ^ 2)) +
        lam * m_R ^ 2 * Φ ^ 2 / (64 * Real.pi ^ 2) *
          (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) - 1 / 2) -
        m_E ^ 4 / (8 * Real.pi ^ 2) * Real.log (effMassElkoSq m_E g Φ / m_E ^ 2) +
        m_R ^ 4 / (64 * Real.pi ^ 2) *
          Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2)) +
    (m_E ^ 2 + g * Φ ^ 2 +
      g * m_R ^ 2 / (16 * Real.pi ^ 2) *
        Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) +
      g * lam * Φ ^ 2 / (32 * Real.pi ^ 2) *
        (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) - 1)) • grassmannBilin

/-- Unapplied unfolding of `renormMinkowskiPotential`. -/
theorem renormMinkowskiPotential_def (m_E m_R lam g : ℝ) :
    renormMinkowskiPotential m_E m_R lam g =
      fun Φ ↦ algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          ((1 / 2 : ℝ) * m_R ^ 2 * Φ ^ 2 + (lam / 24) * Φ ^ 4 +
            g ^ 2 * Φ ^ 4 / (8 * Real.pi ^ 2) *
              (3 / 2 - Real.log (effMassElkoSq m_E g Φ / m_E ^ 2)) +
            lam ^ 2 * Φ ^ 4 / (256 * Real.pi ^ 2) *
              (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) - 3 / 2) +
            g * m_E ^ 2 * Φ ^ 2 / (4 * Real.pi ^ 2) *
              (1 / 2 - Real.log (effMassElkoSq m_E g Φ / m_E ^ 2)) +
            lam * m_R ^ 2 * Φ ^ 2 / (64 * Real.pi ^ 2) *
              (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) - 1 / 2) -
            m_E ^ 4 / (8 * Real.pi ^ 2) * Real.log (effMassElkoSq m_E g Φ / m_E ^ 2) +
            m_R ^ 4 / (64 * Real.pi ^ 2) *
              Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2)) +
        (m_E ^ 2 + g * Φ ^ 2 +
          g * m_R ^ 2 / (16 * Real.pi ^ 2) *
            Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) +
          g * lam * Φ ^ 2 / (32 * Real.pi ^ 2) *
            (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) - 1)) • grassmannBilin := by
  ext; rfl

/-- Pointwise evaluation of `renormMinkowskiPotential`. -/
@[simp] theorem renormMinkowskiPotential_apply (m_E m_R lam g Φ : ℝ) :
    renormMinkowskiPotential m_E m_R lam g Φ =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          ((1 / 2 : ℝ) * m_R ^ 2 * Φ ^ 2 + (lam / 24) * Φ ^ 4 +
            g ^ 2 * Φ ^ 4 / (8 * Real.pi ^ 2) *
              (3 / 2 - Real.log (effMassElkoSq m_E g Φ / m_E ^ 2)) +
            lam ^ 2 * Φ ^ 4 / (256 * Real.pi ^ 2) *
              (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) - 3 / 2) +
            g * m_E ^ 2 * Φ ^ 2 / (4 * Real.pi ^ 2) *
              (1 / 2 - Real.log (effMassElkoSq m_E g Φ / m_E ^ 2)) +
            lam * m_R ^ 2 * Φ ^ 2 / (64 * Real.pi ^ 2) *
              (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) - 1 / 2) -
            m_E ^ 4 / (8 * Real.pi ^ 2) * Real.log (effMassElkoSq m_E g Φ / m_E ^ 2) +
            m_R ^ 4 / (64 * Real.pi ^ 2) *
              Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2)) +
        (m_E ^ 2 + g * Φ ^ 2 +
          g * m_R ^ 2 / (16 * Real.pi ^ 2) *
            Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) +
          g * lam * Φ ^ 2 / (32 * Real.pi ^ 2) *
            (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) - 1)) • grassmannBilin := by rfl

/-- Scale-cancellation theorem: substituting `renormC1..renormC5` into
`minkowskiEffectivePotential` eliminates the auxiliary scales `α, β` identically and yields
`renormMinkowskiPotential` whenever both effective squared masses are positive. -/
theorem minkowskiEffectivePotential_renorm_eq {m_E m_R lam g α β Φ : ℝ}
    (hmE : 0 < m_E) (hmR : 0 < m_R) (hα : 0 < α) (hβ : 0 < β)
    (hME : 0 < effMassElkoSq m_E g Φ) (hMR : 0 < m_R ^ 2 + (lam / 2) * Φ ^ 2) :
    minkowskiEffectivePotential m_E m_R lam g α β
        (renormC1 m_E m_R lam g α β) (renormC2 m_E m_R lam g α β)
        (renormC3 m_E m_R α β) (renormC4 m_R g β) (renormC5 lam g m_R β) Φ =
      renormMinkowskiPotential m_E m_R lam g Φ := by
  have hlogE : Real.log (effMassElkoSq m_E g Φ / α ^ 2) =
      Real.log (effMassElkoSq m_E g Φ / m_E ^ 2) + Real.log (m_E ^ 2 / α ^ 2) := by
    rw [show effMassElkoSq m_E g Φ / α ^ 2 = (effMassElkoSq m_E g Φ / m_E ^ 2) * (m_E ^ 2 / α ^ 2)
      by field_simp [hmE.ne']]
    exact Real.log_mul (by positivity) (by positivity)
  have hlogR : Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / β ^ 2) =
      Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) + Real.log (m_R ^ 2 / β ^ 2) := by
    rw [show (m_R ^ 2 + (lam / 2) * Φ ^ 2) / β ^ 2 =
        ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) * (m_R ^ 2 / β ^ 2) by field_simp [hmR.ne']]
    exact Real.log_mul (by positivity) (by positivity)
  rw [minkowskiEffectivePotential_eq, minkowskiPotentialBody_eq, minkowskiPotentialBilin_eq,
    minkowskiOneLoopElko_apply, renormMinkowskiPotential_apply,
    renormC1_apply, renormC2_apply, renormC3_apply, renormC4_apply, renormC5_apply,
    hlogE, hlogR]
  congr 1
  · congr 1; simp only [effMassElkoSq_apply]; ring
  · congr 1; ring

/-- Verification that `renormMinkowskiPotential` satisfies all five renormalization conditions at
`v = (0, 0, 0)`. -/
theorem renormMinkowskiPotential_satisfies_all_conditions
    {m_E m_R : ℝ} (hmE : 0 < m_E) (hmR : 0 < m_R) (lam g : ℝ) :
    Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
        (renormMinkowskiPotential m_E m_R lam g 0) = 0 ∧
      iteratedDeriv 2
          (fun Φ ↦ Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
            (renormMinkowskiPotential m_E m_R lam g Φ)) 0 = m_R ^ 2 ∧
      iteratedDeriv 4
          (fun Φ ↦ Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
            (renormMinkowskiPotential m_E m_R lam g Φ)) 0 = lam ∧
      derivPsiBarPsi (renormMinkowskiPotential m_E m_R lam g 0) = m_E ^ 2 ∧
      iteratedDeriv 2
          (fun Φ ↦ derivPsiBarPsi (renormMinkowskiPotential m_E m_R lam g Φ)) 0 = 2 * g := by
  let V := minkowskiEffectivePotential m_E m_R lam g 1 1
    (renormC1 m_E m_R lam g 1 1) (renormC2 m_E m_R lam g 1 1)
    (renormC3 m_E m_R 1 1) (renormC4 m_R g 1) (renormC5 lam g m_R 1)
  have hcontE : Continuous (fun Φ : ℝ ↦ effMassElkoSq m_E g Φ) := by
    simp_rw [effMassElkoSq_apply]
    exact continuous_const.add (continuous_const.mul (continuous_pow 2))
  have hcontR : Continuous (fun Φ : ℝ ↦ m_R ^ 2 + (lam / 2) * Φ ^ 2) :=
    continuous_const.add (continuous_const.mul (continuous_pow 2))
  have hposE : ∀ᶠ Φ in 𝓝 (0 : ℝ), 0 < effMassElkoSq m_E g Φ :=
    hcontE.continuousAt.eventually (Ioi_mem_nhds (by simp [pow_pos hmE 2]))
  have hposR : ∀ᶠ Φ in 𝓝 (0 : ℝ), 0 < m_R ^ 2 + (lam / 2) * Φ ^ 2 :=
    hcontR.continuousAt.eventually (Ioi_mem_nhds (by simp [pow_pos hmR 2]))
  have hev : renormMinkowskiPotential m_E m_R lam g =ᶠ[𝓝 0] V := by
    filter_upwards [hposE, hposR] with Φ hE hR
    exact (minkowskiEffectivePotential_renorm_eq hmE hmR one_pos one_pos hE hR).symm
  have hev_body :
      (fun Φ ↦ Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
          (renormMinkowskiPotential m_E m_R lam g Φ)) =ᶠ[𝓝 0]
        minkowskiPotentialBody m_E m_R lam g 1 1
          (renormC1 m_E m_R lam g 1 1) (renormC2 m_E m_R lam g 1 1)
          (renormC3 m_E m_R 1 1) (renormC4 m_R g 1) (renormC5 lam g m_R 1) := by
    filter_upwards [hev] with Φ hΦ
    rw [hΦ, minkowskiPotentialBody_apply]
  have hev_bilin :
      (fun Φ ↦ derivPsiBarPsi (renormMinkowskiPotential m_E m_R lam g Φ)) =ᶠ[𝓝 0]
        minkowskiPotentialBilin m_E m_R lam g 1 1
          (renormC1 m_E m_R lam g 1 1) (renormC2 m_E m_R lam g 1 1)
          (renormC3 m_E m_R 1 1) (renormC4 m_R g 1) (renormC5 lam g m_R 1) := by
    filter_upwards [hev] with Φ hΦ
    rw [hΦ, minkowskiPotentialBilin_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hev.eq_of_nhds]
    exact (minkowskiEffectivePotential_zero_eq_zero_iff
      m_E m_R lam g 1 1 _ _ _ _ _).mpr rfl
  · rw [hev_body.iteratedDeriv_eq 2]
    exact (iteratedDeriv_two_minkowskiPotentialBody_iff
      hmE hmR one_pos one_pos lam g _ _ _ _ _).mpr rfl
  · rw [hev_body.iteratedDeriv_eq 4]
    exact (iteratedDeriv_four_minkowskiPotentialBody_iff
      hmE hmR one_pos one_pos lam g _ _ _ _ _).mpr rfl
  · rw [hev.eq_of_nhds]
    exact (derivPsiBarPsi_minkowskiEffectivePotential_zero_iff
      m_E m_R lam g 1 1 _ _ _ _ _).mpr rfl
  · rw [hev_bilin.iteratedDeriv_eq 2]
    exact (iteratedDeriv_two_minkowskiPotentialBilin_iff
      hmR one_pos m_E lam g 1 _ _ _ _ _).mpr rfl

/-- Finite-plate (`0 < L`) renormalized effective potential combining `renormMinkowskiPotential`
with the `L`-dependent Elko and Grassmann scalar Macdonald Bessel series. -/
def renormFinitePlatePotential (m_E m_R lam g L Φ : ℝ) : ExteriorAlgebra ℝ (ℝ × ℝ) :=
  renormMinkowskiPotential m_E m_R lam g Φ +
    algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
      (effMassElkoSq m_E g Φ / (Real.pi ^ 2 * L ^ 2) *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
          Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * Real.sqrt (effMassElkoSq m_E g Φ) * L)) -
    (1 / (8 * Real.pi ^ 2 * L ^ 2) : ℝ) •
      (effMassScalarSqGrassmann m_R lam g Φ *
        ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) •
          grassmannBesselK2 (Real.sqrt (m_R ^ 2 + (lam / 2) * Φ ^ 2)) g L (j + 1))

/-- Unapplied unfolding of `renormFinitePlatePotential`. -/
theorem renormFinitePlatePotential_def (m_E m_R lam g L : ℝ) :
    renormFinitePlatePotential m_E m_R lam g L =
      fun Φ ↦ renormMinkowskiPotential m_E m_R lam g Φ +
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          (effMassElkoSq m_E g Φ / (Real.pi ^ 2 * L ^ 2) *
            ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
              Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * Real.sqrt (effMassElkoSq m_E g Φ) * L)) -
        (1 / (8 * Real.pi ^ 2 * L ^ 2) : ℝ) •
          (effMassScalarSqGrassmann m_R lam g Φ *
            ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) •
              grassmannBesselK2 (Real.sqrt (m_R ^ 2 + (lam / 2) * Φ ^ 2)) g L (j + 1)) := by
  ext; rfl

/-- Pointwise evaluation of `renormFinitePlatePotential`. -/
@[simp] theorem renormFinitePlatePotential_apply (m_E m_R lam g L Φ : ℝ) :
    renormFinitePlatePotential m_E m_R lam g L Φ =
      renormMinkowskiPotential m_E m_R lam g Φ +
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          (effMassElkoSq m_E g Φ / (Real.pi ^ 2 * L ^ 2) *
            ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
              Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * Real.sqrt (effMassElkoSq m_E g Φ) * L)) -
        (1 / (8 * Real.pi ^ 2 * L ^ 2) : ℝ) •
          (effMassScalarSqGrassmann m_R lam g Φ *
            ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) •
              grassmannBesselK2 (Real.sqrt (m_R ^ 2 + (lam / 2) * Φ ^ 2)) g L (j + 1)) := by rfl

private lemma tendsto_tsum_besselK_scaled {M α ν : ℝ} (hM : 0 < M) :
    Tendsto
      (fun L : ℝ ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ α * Real.besselK ν (2 * M * L * (n + 1 : ℕ)))
      atTop (𝓝 0) := by
  have hlin : Tendsto (fun L : ℝ ↦ 2 * M * L) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have heq : (fun L : ℝ ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ α *
      Real.besselK ν (2 * M * L * (n + 1 : ℕ))) =
      (fun x : ℝ ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ α * Real.besselK ν (x * (n + 1 : ℕ))) ∘
        (fun L : ℝ ↦ 2 * M * L) := by
    ext L; rfl
  rw [heq]
  exact (Real.tendsto_tsum_rpow_mul_besselK_atTop α ν).comp hlin

private lemma tendsto_inv_sq_mul_zero (c : ℝ) :
    Tendsto (fun L : ℝ ↦ c / (Real.pi ^ 2 * L ^ 2)) atTop (𝓝 0) := by
  have hden : Tendsto (fun L : ℝ ↦ Real.pi ^ 2 * L ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by positivity)
  exact tendsto_const_nhds.div_atTop hden

/-- Large-plate (`L → ∞`) Minkowski limit of `renormFinitePlatePotential`. -/
theorem renormFinitePlatePotential_tendsto_minkowski
    {m_E m_R lam g Φ : ℝ}
    (hME : 0 < effMassElkoSq m_E g Φ) (hMR : 0 < m_R ^ 2 + (lam / 2) * Φ ^ 2) :
    Tendsto (fun L : ℝ ↦ renormFinitePlatePotential m_E m_R lam g L Φ)
      atTop (𝓝 (renormMinkowskiPotential m_E m_R lam g Φ)) := by
  set ME : ℝ := Real.sqrt (effMassElkoSq m_E g Φ)
  set MPhi : ℝ := Real.sqrt (m_R ^ 2 + (lam / 2) * Φ ^ 2)
  have hME_pos : 0 < ME := Real.sqrt_pos.mpr hME
  have hMPhi_pos : 0 < MPhi := Real.sqrt_pos.mpr hMR
  have hElko : Tendsto
      (fun L : ℝ ↦ effMassElkoSq m_E g Φ / (Real.pi ^ 2 * L ^ 2) *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
          Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * ME * L))
      atTop (𝓝 0) := by
    have hmul : ∀ (L : ℝ) (n : ℕ), 2 * ((n + 1 : ℕ) : ℝ) * ME * L = 2 * ME * L * (n + 1 : ℕ) :=
      fun L n ↦ by ring
    simp_rw [hmul]
    have hsum := tendsto_tsum_besselK_scaled (α := -2) (ν := 2) hME_pos
    simpa using (tendsto_inv_sq_mul_zero (effMassElkoSq m_E g Φ)).mul hsum
  have hScalar : Tendsto
      (fun L : ℝ ↦ (1 / (8 * Real.pi ^ 2 * L ^ 2) : ℝ) •
        (effMassScalarSqGrassmann m_R lam g Φ *
          ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) •
            grassmannBesselK2 MPhi g L (j + 1)))
      atTop (𝓝 0) := by
    have hev : (fun L : ℝ ↦ (1 / (8 * Real.pi ^ 2 * L ^ 2) : ℝ) •
          (effMassScalarSqGrassmann m_R lam g Φ *
            ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) •
              grassmannBesselK2 MPhi g L (j + 1))) =ᶠ[atTop]
        fun L : ℝ ↦
          ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / (8 * Real.pi ^ 2 * L ^ 2) *
            ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
              Real.besselK 2 (2 * MPhi * L * (j + 1 : ℕ))) • (1 : ExteriorAlgebra ℝ (ℝ × ℝ)) +
          (2 * g / (8 * Real.pi ^ 2 * L ^ 2) *
            ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
              Real.besselK 2 (2 * MPhi * L * (j + 1 : ℕ)) -
            (m_R ^ 2 + (lam / 2) * Φ ^ 2) * g / (8 * Real.pi ^ 2 * MPhi * L) *
              (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
                Real.besselK 1 (2 * MPhi * L * (j + 1 : ℕ)) +
              ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
                Real.besselK 3 (2 * MPhi * L * (j + 1 : ℕ)))) • grassmannBilin := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
      have ha : 0 < 2 * MPhi * L := by positivity
      have hs2 : Summable
          (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
            Real.besselK 2 (2 * MPhi * L * (j + 1 : ℕ))) :=
        Real.summable_rpow_mul_besselK (-2) 2 ha
      have hs1 : Summable
          (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
            Real.besselK 1 (2 * MPhi * L * (j + 1 : ℕ))) :=
        Real.summable_rpow_mul_besselK (-1) 1 ha
      have hs3 : Summable
          (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
            Real.besselK 3 (2 * MPhi * L * (j + 1 : ℕ))) :=
        Real.summable_rpow_mul_besselK (-1) 3 ha
      let f₂ : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
        Real.besselK 2 (2 * MPhi * L * (j + 1 : ℕ))
      let f₁₃ : ℕ → ℝ := fun j ↦
        -(g * L / MPhi) * (((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
            Real.besselK 1 (2 * MPhi * L * (j + 1 : ℕ)) +
          ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
            Real.besselK 3 (2 * MPhi * L * (j + 1 : ℕ)))
      have hterm : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) •
            grassmannBesselK2 MPhi g L (j + 1) =
          f₂ j • (1 : ExteriorAlgebra ℝ (ℝ × ℝ)) + f₁₃ j • grassmannBilin := by
        intro j
        rw [grassmannBesselK2_eq g (Nat.succ_pos j) hMPhi_pos hL, smul_add,
          Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul]
        have hx : 0 < 2 * ((j + 1 : ℕ) : ℝ) * MPhi * L := by positivity
        have hrpow : ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * ((j + 1 : ℕ) : ℝ) =
            ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
          have hjpos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
          calc ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * ((j + 1 : ℕ) : ℝ)
              = ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one]
            _ = ((j + 1 : ℕ) : ℝ) ^ ((-2 : ℝ) + 1) := by rw [← Real.rpow_add hjpos]
            _ = ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by norm_num
        rw [Real.deriv_besselK_eq_neg_add_div 2 hx]
        have hj_eq : 2 * ((j + 1 : ℕ) : ℝ) * MPhi * L = 2 * MPhi * L * ((j + 1 : ℕ) : ℝ) := by
          ring
        congr 1
        · congr 1; dsimp only [f₂]; rw [hj_eq]
        · congr 1
          dsimp only [f₁₃]
          rw [hj_eq]
          calc ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
                (2 * ((j + 1 : ℕ) : ℝ) * g * L / MPhi *
                  (-(Real.besselK (2 - 1) (2 * MPhi * L * (j + 1 : ℕ)) +
                    Real.besselK (2 + 1) (2 * MPhi * L * (j + 1 : ℕ))) / 2))
              = -(g * L / MPhi) * (((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * ((j + 1 : ℕ) : ℝ) *
                  (Real.besselK 1 (2 * MPhi * L * (j + 1 : ℕ)) +
                    Real.besselK 3 (2 * MPhi * L * (j + 1 : ℕ)))) := by
                norm_num; ring
            _ = -(g * L / MPhi) * (((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
                  Real.besselK 1 (2 * MPhi * L * (j + 1 : ℕ)) +
                ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
                  Real.besselK 3 (2 * MPhi * L * (j + 1 : ℕ))) := by
                rw [hrpow]; ring
      have hf13 : Summable f₁₃ := (hs1.add hs3).mul_left (-(g * L / MPhi))
      have hsum : (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) •
            grassmannBesselK2 MPhi g L (j + 1)) =
          (∑' j : ℕ, f₂ j) • (1 : ExteriorAlgebra ℝ (ℝ × ℝ)) +
            (∑' j : ℕ, f₁₃ j) • grassmannBilin := by
        simp_rw [hterm]
        rw [Summable.tsum_add (hs2.smul_const 1) (hf13.smul_const grassmannBilin),
          hs2.tsum_smul_const 1, hf13.tsum_smul_const grassmannBilin]
      have hf13_sum : (∑' j : ℕ, f₁₃ j) = -(g * L / MPhi) *
          ((∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
              Real.besselK 1 (2 * MPhi * L * (j + 1 : ℕ))) +
            ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
              Real.besselK 3 (2 * MPhi * L * (j + 1 : ℕ))) := by
        simp only [f₁₃]; rw [tsum_mul_left, Summable.tsum_add hs1 hs3]
      rw [hsum, effMassScalarSqGrassmann_apply, ← Algebra.algebraMap_eq_smul_one,
        ← Algebra.algebraMap_eq_smul_one, grassmannAffine_mul, smul_add,
        Algebra.smul_def, ← map_mul, smul_smul, hf13_sum]
      congr 1
      · congr 1; dsimp [f₂]; ring
      · congr 1; dsimp [f₂]; field_simp [hMPhi_pos.ne', hL.ne']; ring
    refine Tendsto.congr' hev.symm ?_
    have hK2 := tendsto_tsum_besselK_scaled (α := -2) (ν := 2) hMPhi_pos
    have hK1 := tendsto_tsum_besselK_scaled (α := -1) (ν := 1) hMPhi_pos
    have hK3 := tendsto_tsum_besselK_scaled (α := -1) (ν := 3) hMPhi_pos
    have hc1 : Tendsto (fun L : ℝ ↦ (m_R ^ 2 + (lam / 2) * Φ ^ 2) / (8 * Real.pi ^ 2 * L ^ 2))
        atTop (𝓝 0) := by
      have h := tendsto_inv_sq_mul_zero ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / 8)
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
    have hc2 : Tendsto (fun L : ℝ ↦ 2 * g / (8 * Real.pi ^ 2 * L ^ 2)) atTop (𝓝 0) := by
      have h := tendsto_inv_sq_mul_zero (2 * g / 8)
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
    have hc3 :
        Tendsto (fun L : ℝ ↦ (m_R ^ 2 + (lam / 2) * Φ ^ 2) * g / (8 * Real.pi ^ 2 * MPhi * L))
          atTop (𝓝 0) := by
      have hden : Tendsto (fun L : ℝ ↦ 8 * Real.pi ^ 2 * MPhi * L) atTop atTop :=
        tendsto_id.const_mul_atTop (by positivity)
      exact tendsto_const_nhds.div_atTop hden
    have ht1 : Tendsto
        (fun L : ℝ ↦
          ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / (8 * Real.pi ^ 2 * L ^ 2) *
            ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
              Real.besselK 2 (2 * MPhi * L * (j + 1 : ℕ))) • (1 : ExteriorAlgebra ℝ (ℝ × ℝ)))
        atTop (𝓝 0) := by
      simpa using (hc1.mul hK2).smul_const (1 : ExteriorAlgebra ℝ (ℝ × ℝ))
    have ht2 : Tendsto
        (fun L : ℝ ↦
          (2 * g / (8 * Real.pi ^ 2 * L ^ 2) *
            ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
              Real.besselK 2 (2 * MPhi * L * (j + 1 : ℕ)) -
            (m_R ^ 2 + (lam / 2) * Φ ^ 2) * g / (8 * Real.pi ^ 2 * MPhi * L) *
              (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
                Real.besselK 1 (2 * MPhi * L * (j + 1 : ℕ)) +
              ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
                Real.besselK 3 (2 * MPhi * L * (j + 1 : ℕ)))) • grassmannBilin)
        atTop (𝓝 0) := by
      have hcoef := (hc2.mul hK2).sub (hc3.mul (hK1.add hK3))
      simpa using hcoef.smul_const grassmannBilin
    simpa using ht1.add ht2
  have hElko_alg : Tendsto
      (fun L : ℝ ↦ algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
        (effMassElkoSq m_E g Φ / (Real.pi ^ 2 * L ^ 2) *
          ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
            Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * ME * L)))
      atTop (𝓝 0) := by
    simp_rw [Algebra.algebraMap_eq_smul_one]
    simpa using hElko.smul_const (1 : ExteriorAlgebra ℝ (ℝ × ℝ))
  have htot := (tendsto_const_nhds (x := renormMinkowskiPotential m_E m_R lam g Φ)).add hElko_alg
    |>.sub hScalar
  simpa [renormFinitePlatePotential_apply, ME, MPhi] using htot

/-! ### 5. Errata counterexamples for printed `C₄`, `C₅`, and `V_eff^ren` -/

/-- Counterexample for the printed `54 π²` denominator in `C₄` of Eq. `(rcon)`: substituting `54`
for `64` violates `∂²V_eff/(∂Ψ ∂Ψ̄)|_v = m_E²` at `m_R = 1, g = 1, β = 1`. -/
theorem erratum_rcon_C4_denom54 (m_E lam α C₁ C₂ C₃ C₅ : ℝ) :
    derivPsiBarPsi
        (minkowskiEffectivePotential m_E 1 lam 1 α 1 C₁ C₂ C₃
          (-(1 * 1 ^ 2 / (32 * Real.pi ^ 2)) -
            4 * 1 ^ 2 * 1 / (54 * Real.pi ^ 2) * (Real.log (1 ^ 2 / 1 ^ 2) - 3 / 2))
          C₅ 0) ≠ m_E ^ 2 := by
  intro h
  have hiff := (derivPsiBarPsi_minkowskiEffectivePotential_zero_iff
    m_E 1 lam 1 α 1 C₁ C₂ C₃ _ C₅).mp h
  rw [renormC4_apply] at hiff
  simp only [one_pow, div_one, Real.log_one, zero_sub, mul_one] at hiff
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hzero : 5 / (288 * Real.pi ^ 2) = 0 := by linear_combination hiff
  exact (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hpi)) hzero

/-- Counterexample for the spurious `- 3/2` in `C₅` of Eqs. `(rcon)` and `(re1.1)`: whenever
`g ≠ 0` and `lam ≠ 0`, `d⁴V_eff/(dΦ² dΨ dΨ̄)|_v` becomes `2g + 3gλ_φ/(32π²) ≠ 2g`. -/
theorem erratum_rcon_C5_spurious_three_halves
    {m_R β g lam : ℝ} (hmR : 0 < m_R) (hβ : 0 < β) (hg : g ≠ 0) (hlam : lam ≠ 0)
    (m_E α C₁ C₂ C₃ C₄ : ℝ) :
    let C₅' : ℝ := -(g * lam / (32 * Real.pi ^ 2) * (Real.log (m_R ^ 2 / β ^ 2) - 3 / 2))
    iteratedDeriv 2
        (fun Φ ↦ derivPsiBarPsi
          (minkowskiEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅' Φ)) 0 =
        2 * g + 3 * g * lam / (32 * Real.pi ^ 2) ∧
      iteratedDeriv 2
        (fun Φ ↦ derivPsiBarPsi
          (minkowskiEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅' Φ)) 0 ≠ 2 * g := by
  intro C₅'
  have hval : iteratedDeriv 2
      (fun Φ ↦ derivPsiBarPsi
        (minkowskiEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅' Φ)) 0 =
      2 * g + 3 * g * lam / (32 * Real.pi ^ 2) := by
    change iteratedDeriv 2 (minkowskiPotentialBilin m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅') 0 = _
    rw [iteratedDeriv_two_minkowskiPotentialBilin_val hmR hβ]
    dsimp only [C₅']; ring
  refine ⟨hval, ?_⟩
  rw [hval]
  intro heq
  have hzero : 3 * g * lam / (32 * Real.pi ^ 2) = 0 := by linarith
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hg) hlam)
    (mul_ne_zero (by norm_num) hpi)) hzero

/-- Literal Minkowski part of Eq. `(vr01)` / Appendix A as printed, expanded in Grassmann form. -/
def printedRenormMinkowskiPotential (m_E m_R lam g Φ : ℝ) : ExteriorAlgebra ℝ (ℝ × ℝ) :=
  treeLevelPotentialGrassmann m_E m_R lam g Φ +
    algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
      (g ^ 2 * Φ ^ 4 / (8 * Real.pi ^ 2) *
        (3 / 2 - Real.log (effMassElkoSq m_E g Φ / m_E ^ 2))) +
    (lam ^ 2 * Φ ^ 4 / (256 * Real.pi ^ 2) : ℝ) •
      (grassmannLog (m_R ^ 2 + (lam / 2) * Φ ^ 2) (2 * g) m_R -
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (3 / 2)) +
    algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
      (g * m_E ^ 2 * Φ ^ 2 / (4 * Real.pi ^ 2) *
        (1 / 2 - Real.log (effMassElkoSq m_E g Φ / m_E ^ 2))) +
    (lam * m_R ^ 2 * Φ ^ 2 / (64 * Real.pi ^ 2) : ℝ) •
      (grassmannLog (m_R ^ 2 + (lam / 2) * Φ ^ 2) (2 * g) m_R -
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (1 / 2)) -
    algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
      (m_E ^ 4 / (8 * Real.pi ^ 2) * Real.log (effMassElkoSq m_E g Φ / m_E ^ 2)) +
    algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
      (m_R ^ 4 / (64 * Real.pi ^ 2) *
        Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2)) +
    (m_R ^ 4 * g / (32 * Real.pi ^ 2 * (m_R ^ 2 + (lam / 2) * Φ ^ 2)) +
      g * lam * Φ ^ 2 / (32 * Real.pi ^ 2) *
        Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) +
      g * m_R ^ 2 / (16 * Real.pi ^ 2) *
        (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) - 1 / 2)) • grassmannBilin

/-- Unapplied unfolding of `printedRenormMinkowskiPotential`. -/
theorem printedRenormMinkowskiPotential_def (m_E m_R lam g : ℝ) :
    printedRenormMinkowskiPotential m_E m_R lam g =
      fun Φ ↦ treeLevelPotentialGrassmann m_E m_R lam g Φ +
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          (g ^ 2 * Φ ^ 4 / (8 * Real.pi ^ 2) *
            (3 / 2 - Real.log (effMassElkoSq m_E g Φ / m_E ^ 2))) +
        (lam ^ 2 * Φ ^ 4 / (256 * Real.pi ^ 2) : ℝ) •
          (grassmannLog (m_R ^ 2 + (lam / 2) * Φ ^ 2) (2 * g) m_R -
            algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (3 / 2)) +
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          (g * m_E ^ 2 * Φ ^ 2 / (4 * Real.pi ^ 2) *
            (1 / 2 - Real.log (effMassElkoSq m_E g Φ / m_E ^ 2))) +
        (lam * m_R ^ 2 * Φ ^ 2 / (64 * Real.pi ^ 2) : ℝ) •
          (grassmannLog (m_R ^ 2 + (lam / 2) * Φ ^ 2) (2 * g) m_R -
            algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (1 / 2)) -
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          (m_E ^ 4 / (8 * Real.pi ^ 2) * Real.log (effMassElkoSq m_E g Φ / m_E ^ 2)) +
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          (m_R ^ 4 / (64 * Real.pi ^ 2) *
            Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2)) +
        (m_R ^ 4 * g / (32 * Real.pi ^ 2 * (m_R ^ 2 + (lam / 2) * Φ ^ 2)) +
          g * lam * Φ ^ 2 / (32 * Real.pi ^ 2) *
            Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) +
          g * m_R ^ 2 / (16 * Real.pi ^ 2) *
            (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) - 1 / 2)) •
          grassmannBilin := by ext; rfl

/-- Pointwise evaluation of `printedRenormMinkowskiPotential`. -/
@[simp] theorem printedRenormMinkowskiPotential_apply (m_E m_R lam g Φ : ℝ) :
    printedRenormMinkowskiPotential m_E m_R lam g Φ =
      treeLevelPotentialGrassmann m_E m_R lam g Φ +
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          (g ^ 2 * Φ ^ 4 / (8 * Real.pi ^ 2) *
            (3 / 2 - Real.log (effMassElkoSq m_E g Φ / m_E ^ 2))) +
        (lam ^ 2 * Φ ^ 4 / (256 * Real.pi ^ 2) : ℝ) •
          (grassmannLog (m_R ^ 2 + (lam / 2) * Φ ^ 2) (2 * g) m_R -
            algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (3 / 2)) +
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          (g * m_E ^ 2 * Φ ^ 2 / (4 * Real.pi ^ 2) *
            (1 / 2 - Real.log (effMassElkoSq m_E g Φ / m_E ^ 2))) +
        (lam * m_R ^ 2 * Φ ^ 2 / (64 * Real.pi ^ 2) : ℝ) •
          (grassmannLog (m_R ^ 2 + (lam / 2) * Φ ^ 2) (2 * g) m_R -
            algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (1 / 2)) -
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          (m_E ^ 4 / (8 * Real.pi ^ 2) * Real.log (effMassElkoSq m_E g Φ / m_E ^ 2)) +
        algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          (m_R ^ 4 / (64 * Real.pi ^ 2) *
            Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2)) +
        (m_R ^ 4 * g / (32 * Real.pi ^ 2 * (m_R ^ 2 + (lam / 2) * Φ ^ 2)) +
          g * lam * Φ ^ 2 / (32 * Real.pi ^ 2) *
            Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) +
          g * m_R ^ 2 / (16 * Real.pi ^ 2) *
            (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) - 1 / 2)) •
          grassmannBilin := by rfl

private lemma smul_algebraMap_add_smul (c a b : ℝ) :
    c • (algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) a + b • grassmannBilin) =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (c * a) + (c * b) • grassmannBilin := by
  rw [smul_add, Algebra.smul_def, ← map_mul, smul_smul]

private lemma printedRenorm_eq_renorm_add_defect
    {m_E m_R lam g Φ : ℝ} (hu : m_R ^ 2 + (lam / 2) * Φ ^ 2 ≠ 0) :
    printedRenormMinkowskiPotential m_E m_R lam g Φ =
      renormMinkowskiPotential m_E m_R lam g Φ +
        (3 * g * lam / (64 * Real.pi ^ 2) * Φ ^ 2) • grassmannBilin := by
  set u : ℝ := m_R ^ 2 + (lam / 2) * Φ ^ 2
  have h1 : grassmannLog u (2 * g) m_R - algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (3 / 2) =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (Real.log (u / m_R ^ 2) - 3 / 2) +
        (2 * g / u) • grassmannBilin := by
    rw [grassmannLog_apply, add_sub_right_comm, ← map_sub]
  have h2 : grassmannLog u (2 * g) m_R - algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (1 / 2) =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (Real.log (u / m_R ^ 2) - 1 / 2) +
        (2 * g / u) • grassmannBilin := by
    rw [grassmannLog_apply, add_sub_right_comm, ← map_sub]
  have hbilin : (m_E ^ 2 + g * Φ ^ 2) + (lam ^ 2 * Φ ^ 4 / (256 * Real.pi ^ 2)) * (2 * g / u) +
        (lam * m_R ^ 2 * Φ ^ 2 / (64 * Real.pi ^ 2)) * (2 * g / u) +
        (m_R ^ 4 * g / (32 * Real.pi ^ 2 * u) +
          g * lam * Φ ^ 2 / (32 * Real.pi ^ 2) * Real.log (u / m_R ^ 2) +
          g * m_R ^ 2 / (16 * Real.pi ^ 2) * (Real.log (u / m_R ^ 2) - 1 / 2)) =
      (m_E ^ 2 + g * Φ ^ 2 + g * m_R ^ 2 / (16 * Real.pi ^ 2) * Real.log (u / m_R ^ 2) +
          g * lam * Φ ^ 2 / (32 * Real.pi ^ 2) * (Real.log (u / m_R ^ 2) - 1)) +
        3 * g * lam / (64 * Real.pi ^ 2) * Φ ^ 2 := by
    have hu_sq : lam ^ 2 * Φ ^ 4 / 4 + lam * m_R ^ 2 * Φ ^ 2 + m_R ^ 4 = u ^ 2 := by
      dsimp [u]; ring
    field_simp [hu]
    linear_combination (g * 2 * (32 * Real.pi ^ 2)) * hu_sq
  rw [printedRenormMinkowskiPotential_apply, renormMinkowskiPotential_apply,
    treeLevelPotentialGrassmann_apply, h1, h2,
    smul_algebraMap_add_smul, smul_algebraMap_add_smul]
  conv_rhs => rw [add_assoc, ← add_smul, ← hbilin]
  simp only [sub_eq_add_neg, ← map_neg, map_add, add_smul]
  abel

/-- The printed Eq. `(vr01)` agrees with `renormMinkowskiPotential` at vacuum body value `0`,
scalar mass derivative `m_R²`, and Elko mass derivative `m_E²`. -/
theorem printedRenorm_agrees_at_vacuum_and_mass_derivs
    {m_E m_R : ℝ} (hmE : 0 < m_E) (hmR : 0 < m_R) (lam g : ℝ) :
    Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
        (printedRenormMinkowskiPotential m_E m_R lam g 0) = 0 ∧
      iteratedDeriv 2
          (fun Φ ↦ Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
            (printedRenormMinkowskiPotential m_E m_R lam g Φ)) 0 = m_R ^ 2 ∧
      derivPsiBarPsi (printedRenormMinkowskiPotential m_E m_R lam g 0) = m_E ^ 2 := by
  have hall := renormMinkowskiPotential_satisfies_all_conditions hmE hmR lam g
  have hcontR : Continuous (fun Φ : ℝ ↦ m_R ^ 2 + (lam / 2) * Φ ^ 2) :=
    continuous_const.add (continuous_const.mul (continuous_pow 2))
  have hposR : ∀ᶠ Φ in 𝓝 (0 : ℝ), 0 < m_R ^ 2 + (lam / 2) * Φ ^ 2 :=
    hcontR.continuousAt.eventually (Ioi_mem_nhds (by simp [pow_pos hmR 2]))
  have hev_body :
      (fun Φ ↦ Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
          (printedRenormMinkowskiPotential m_E m_R lam g Φ)) =ᶠ[𝓝 0]
        fun Φ ↦ Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
          (renormMinkowskiPotential m_E m_R lam g Φ) := by
    filter_upwards [hposR] with Φ hΦ
    rw [printedRenorm_eq_renorm_add_defect hΦ.ne', map_add, map_smul,
      exteriorAugmentation_grassmannBilin, smul_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hev_body.eq_of_nhds]; exact hall.1
  · rw [hev_body.iteratedDeriv_eq 2]; exact hall.2.1
  · have hu0 : m_R ^ 2 + (lam / 2) * (0 : ℝ) ^ 2 ≠ 0 := by simp [hmR.ne']
    rw [printedRenorm_eq_renorm_add_defect hu0, derivPsiBarPsi_add, hall.2.2.2.1,
      derivPsiBarPsi_smul, derivPsiBarPsi_bilin]
    ring

/-- Counterexample for the printed cross-coupling in Eq. `(vr01)` / Appendix A: whenever `g ≠ 0`
and `lam ≠ 0`, `d⁴V_eff^ren/(dΦ² dΨ dΨ̄)|_v` equals `2g + 3gλ_φ/(32π²) ≠ 2g`. -/
theorem erratum_vr01_cross_coupling_ne
    {m_R g lam : ℝ} (hmR : 0 < m_R) (hg : g ≠ 0) (hlam : lam ≠ 0) (m_E : ℝ) :
    iteratedDeriv 2
        (fun Φ ↦ derivPsiBarPsi (printedRenormMinkowskiPotential m_E m_R lam g Φ)) 0 =
        2 * g + 3 * g * lam / (32 * Real.pi ^ 2) ∧
      iteratedDeriv 2
        (fun Φ ↦ derivPsiBarPsi (printedRenormMinkowskiPotential m_E m_R lam g Φ)) 0 ≠ 2 * g := by
  have hcontR : Continuous (fun Φ : ℝ ↦ m_R ^ 2 + (lam / 2) * Φ ^ 2) :=
    continuous_const.add (continuous_const.mul (continuous_pow 2))
  have hposR : ∀ᶠ Φ in 𝓝 (0 : ℝ), 0 < m_R ^ 2 + (lam / 2) * Φ ^ 2 :=
    hcontR.continuousAt.eventually (Ioi_mem_nhds (by simp [pow_pos hmR 2]))
  have hev :
      (fun Φ ↦ derivPsiBarPsi (printedRenormMinkowskiPotential m_E m_R lam g Φ)) =ᶠ[𝓝 0]
        fun Φ ↦ m_E ^ 2 + g * m_R ^ 2 / (16 * Real.pi ^ 2) +
            (g + 3 * g * lam / (64 * Real.pi ^ 2)) * Φ ^ 2 + 0 * Φ ^ 4 +
          scalarBilinLoopRadial g m_R (m_R ^ 2 + (lam / 2) * Φ ^ 2) := by
    filter_upwards [hposR] with Φ hΦ
    rw [printedRenorm_eq_renorm_add_defect hΦ.ne', derivPsiBarPsi_add,
      renormMinkowskiPotential_apply, derivPsiBarPsi_affine, derivPsiBarPsi_smul,
      derivPsiBarPsi_bilin, mul_one]
    dsimp only [scalarBilinLoopRadial]
    ring
  have hmR2 : m_R ^ 2 ≠ 0 := pow_ne_zero 2 hmR.ne'
  have hR : ContDiffAt ℝ 2 (scalarBilinLoopRadial g m_R) (m_R ^ 2) :=
    contDiffAt_scalarBilinLoopRadial g hmR2 hmR.ne' 2
  have hcR : ContDiffAt ℝ 2
      (fun Φ : ℝ ↦ scalarBilinLoopRadial g m_R (m_R ^ 2 + (lam / 2) * Φ ^ 2)) 0 :=
    contDiffAt_comp_add_mul_sq (lam / 2) hR
  have hpoly : ContDiffAt ℝ 2
      (fun Φ ↦ m_E ^ 2 + g * m_R ^ 2 / (16 * Real.pi ^ 2) +
        (g + 3 * g * lam / (64 * Real.pi ^ 2)) * Φ ^ 2 + 0 * Φ ^ 4) 0 :=
    contDiffAt_poly4 (m_E ^ 2 + g * m_R ^ 2 / (16 * Real.pi ^ 2))
      (g + 3 * g * lam / (64 * Real.pi ^ 2)) 0 2 0
  have hval : iteratedDeriv 2
      (fun Φ ↦ derivPsiBarPsi (printedRenormMinkowskiPotential m_E m_R lam g Φ)) 0 =
      2 * g + 3 * g * lam / (32 * Real.pi ^ 2) := by
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_fun_add hpoly hcR, iteratedDeriv_two_poly4,
      iteratedDeriv_two_comp_add_mul_sq (lam / 2) hR,
      deriv_scalarBilinLoopRadial g hmR2 hmR.ne', div_self hmR2, Real.log_one]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  intro heq
  have hzero : 3 * g * lam / (32 * Real.pi ^ 2) = 0 := by linarith
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hg) hlam)
    (mul_ne_zero (by norm_num) hpi)) hzero

end Papers.arxiv_2512_08750

end
