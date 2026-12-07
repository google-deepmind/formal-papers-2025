module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Werner, Jochen Schmid, Lorenz T.
   Biegler, Michael Bortz, "An equation-based batch distillation simulation to evaluate the
   effect of multiplicities in thermodynamic activity coefficients", arXiv:2506.21483v1,
   https://arxiv.org/abs/2506.21483v1, DOI: https://doi.org/10.1016/j.fluid.2025.114465. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Copyright (c) 2026 The Formal Papers contributors. All rights reserved. Apache-2.0 LICENSE. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2506_21483.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Thermodynamic Submodels for Batch Distillation (`arXiv:2506.21483v1`)

Extended Antoine saturation pressure, multicomponent NRTL activity coefficients, DIPPR 100
liquid heat capacities and molar enthalpies, Clausius-Clapeyron vaporization enthalpies, linear
stage liquid holdup, and `realColumnLaws` instantiating `Papers.arxiv_2506_21483.ColumnLaws`.

## Main declarations

* `Papers.arxiv_2506_21483.AntoineParams`, `Papers.arxiv_2506_21483.psat`,
  `Papers.arxiv_2506_21483.contDiffOn_psat`, `Papers.arxiv_2506_21483.hasDerivAt_log_psat`,
  `Papers.arxiv_2506_21483.deriv_log_psat`: extended Antoine saturation pressure model.
* `Papers.arxiv_2506_21483.defaultAlpha`, `Papers.arxiv_2506_21483.NrtlParams`,
  `Papers.arxiv_2506_21483.nrtlTau`, `Papers.arxiv_2506_21483.nrtlG`,
  `Papers.arxiv_2506_21483.nrtlLogGamma`, `Papers.arxiv_2506_21483.nrtlGamma`,
  `Papers.arxiv_2506_21483.nrtlDomain`, `Papers.arxiv_2506_21483.isOpen_nrtlDomain`,
  `Papers.arxiv_2506_21483.mem_nrtlDomain_of_mem_stdSimplex`,
  `Papers.arxiv_2506_21483.contDiffOn_nrtlGamma`: multicomponent NRTL activity model.
* `Papers.arxiv_2506_21483.Dippr100Params`, `Papers.arxiv_2506_21483.dipprCp`,
  `Papers.arxiv_2506_21483.liquidEnthalpy`, `Papers.arxiv_2506_21483.clausiusClapeyronHvap`,
  `Papers.arxiv_2506_21483.vaporEnthalpy`, `Papers.arxiv_2506_21483.LinearHoldupParams`,
  `Papers.arxiv_2506_21483.cHoldup`, `Papers.arxiv_2506_21483.linearHoldup`: enthalpy and
  stage holdup models.
* `Papers.arxiv_2506_21483.raoultFvle`, `Papers.arxiv_2506_21483.realVleDomain`,
  `Papers.arxiv_2506_21483.realVaporDomain`, `Papers.arxiv_2506_21483.realColumnLaws`,
  `Papers.arxiv_2506_21483.lawsC1On_realColumnLaws`: concrete `ColumnLaws` instantiation and $C^1$
  regularity certificate.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Appendix A.1 (`app:submodels`, `app:vle`,
  `app:molar_liquid_vapor_enthalpies`, `app:holdup`, eqs. `(1089)`–`(1208)`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_21483

open BigOperators

/-! ### 1. Extended Antoine Vapor Pressure and NRTL Activity Coefficients -/

section Antoine

/-- Extended Antoine vapor pressure parameters `(A, B, C, D, E, F, G)` (`app:vle`). -/
@[ext] structure AntoineParams where
  /-- Constant `A`. -/ A : ℝ
  /-- Reciprocal `B`. -/ B : ℝ
  /-- Shift `C` (K). -/ C : ℝ
  /-- Linear `D`. -/ D : ℝ
  /-- Log `E`. -/ E : ℝ
  /-- Power `F`. -/ F : ℝ
  /-- Exponent `G`. -/ G : ℝ

/-- Extended Antoine vapor pressure `P_{sat}(T) = exp(A + B/(C+T) + D T + E ln T + F T^G)`. -/
@[expose] noncomputable def psat (p : AntoineParams) (T : ℝ) : ℝ :=
  Real.exp (p.A + p.B / (p.C + T) + p.D * T + p.E * Real.log T + p.F * T ^ p.G)

lemma psat_def (p : AntoineParams) (T : ℝ) : psat p T =
    Real.exp (p.A + p.B / (p.C + T) + p.D * T + p.E * Real.log T + p.F * T ^ p.G) := rfl

/-- Saturation vapor pressure `psat p T` is strictly positive for all `T`. -/
theorem psat_pos (p : AntoineParams) (T : ℝ) : 0 < psat p T :=
  Real.exp_pos (p.A + p.B / (p.C + T) + p.D * T + p.E * Real.log T + p.F * T ^ p.G)

@[simp] lemma log_psat (p : AntoineParams) (T : ℝ) : Real.log (psat p T) =
    p.A + p.B / (p.C + T) + p.D * T + p.E * Real.log T + p.F * T ^ p.G := by
  rw [psat_def p T, Real.log_exp]

/-- `psat p` is smooth of any order `n` on `{T : ℝ | 0 < T ∧ p.C + T ≠ 0}`. -/
theorem contDiffOn_psat {n : WithTop ℕ∞} (p : AntoineParams) :
    ContDiffOn ℝ n (psat p) {T : ℝ | 0 < T ∧ p.C + T ≠ 0} := by
  let S := {T : ℝ | 0 < T ∧ p.C + T ≠ 0}
  have h1 : ContDiffOn ℝ n (fun T : ℝ ↦ p.A + p.B / (p.C + T)) S := contDiffOn_const.add
    (contDiffOn_const.div (contDiffOn_const.add contDiffOn_id) fun _ (h : _ ∈ S) ↦ h.2)
  have h4 : ContDiffOn ℝ n (fun T : ℝ ↦ p.F * T ^ p.G) S := contDiffOn_const.mul fun T hT ↦
    (Real.contDiffAt_rpow_of_ne (T, p.G) hT.1.ne').comp_contDiffWithinAt T
      (contDiffWithinAt_id.prodMk contDiffWithinAt_const)
  have hexp : ContDiffOn ℝ n (fun T : ℝ ↦ p.A + p.B / (p.C + T) + p.D * T + p.E * Real.log T +
      p.F * T ^ p.G) S := ((h1.add (contDiffOn_const.mul contDiffOn_id)).add
    (contDiffOn_const.mul (contDiffOn_id.log fun _ h ↦ h.1.ne'))).add h4
  exact hexp.exp.congr fun T _ ↦ psat_def p T

/-- Exact derivative of `ln P_{sat}(T)` whenever `T ≠ 0` and `p.C + T ≠ 0`. -/
theorem hasDerivAt_log_psat (p : AntoineParams) {T : ℝ} (hT : T ≠ 0) (hCT : p.C + T ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (psat p t))
      (-p.B / (p.C + T) ^ 2 + p.D + p.E / T + p.F * p.G * T ^ (p.G - 1)) T := by
  rw [show (fun t ↦ Real.log (psat p t)) = _ from funext (log_psat p)]
  have hc : HasDerivAt (fun t : ℝ ↦ p.C + t) 1 T := by
    simpa using (hasDerivAt_id' T).const_add p.C
  have hinv : HasDerivAt (fun t : ℝ ↦ p.B / (p.C + t)) (-p.B / (p.C + T) ^ 2) T := by
    convert (hasDerivAt_const T p.B).fun_div hc hCT using 1; ring
  have hd : HasDerivAt (fun t : ℝ ↦ p.D * t) p.D T := by
    simpa using (hasDerivAt_id' T).const_mul p.D
  have he : HasDerivAt (fun t : ℝ ↦ p.E * Real.log t) (p.E / T) T := by
    convert (Real.hasDerivAt_log hT).const_mul p.E using 1; rw [div_eq_mul_inv]
  have hf : HasDerivAt (fun t : ℝ ↦ p.F * t ^ p.G) (p.F * p.G * T ^ (p.G - 1)) T := by
    convert (Real.hasDerivAt_rpow_const (p := p.G) (Or.inl hT)).const_mul p.F using 1; ring
  exact (((hinv.const_add p.A).fun_add hd).fun_add he).fun_add hf

/-- Derivative formula for `ln P_{sat}(T)` when `T ≠ 0` and `p.C + T ≠ 0`. -/
theorem deriv_log_psat (p : AntoineParams) {T : ℝ} (hT : T ≠ 0) (hCT : p.C + T ≠ 0) :
    deriv (fun t ↦ Real.log (psat p t)) T =
      -p.B / (p.C + T) ^ 2 + p.D + p.E / T + p.F * p.G * T ^ (p.G - 1) :=
  (hasDerivAt_log_psat p hT hCT).deriv

end Antoine

section Nrtl

/-- Default NRTL non-randomness parameter `α = 0.3`. -/
@[expose] noncomputable def defaultAlpha : ℝ := 3 / 10

lemma defaultAlpha_def : defaultAlpha = 3 / 10 := rfl

/-- Binary interaction parameters `(a_{ij}, b_{ij})` for a `C`-component NRTL model. -/
@[ext] structure NrtlParams (C : ℕ) where
  /-- Constant matrix `a_{ij}`. -/ a : Fin C → Fin C → ℝ
  /-- Reciprocal matrix `b_{ij}` (K). -/ b : Fin C → Fin C → ℝ

/-- NRTL parameter `τ_{ij}(T)`, `0` on the diagonal and `a_{ij} + b_{ij}/T` off it. -/
@[expose] noncomputable def nrtlTau {C : ℕ} (p : NrtlParams C) (i j : Fin C) (T : ℝ) : ℝ :=
  if i = j then 0 else p.a i j + p.b i j / T

lemma nrtlTau_def {C : ℕ} (p : NrtlParams C) (i j : Fin C) (T : ℝ) :
    nrtlTau p i j T = if i = j then 0 else p.a i j + p.b i j / T := rfl

@[simp] lemma nrtlTau_self {C : ℕ} (p : NrtlParams C) (i : Fin C) (T : ℝ) :
    nrtlTau p i i T = 0 := by
  rw [nrtlTau_def, ite_eq_left_iff]; intro h; exact False.elim (h rfl)

lemma nrtlTau_of_ne {C : ℕ} (p : NrtlParams C) {i j : Fin C} (hij : i ≠ j) (T : ℝ) :
    nrtlTau p i j T = p.a i j + p.b i j / T := by
  rw [nrtlTau_def, ite_eq_right_iff]; intro h; exact False.elim (hij h)

/-- NRTL exponential factor `G_{ij}(T) = exp(-α_{ij} τ_{ij}(T))`. -/
@[expose] noncomputable def nrtlG {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ)
    (i j : Fin C) (T : ℝ) : ℝ := Real.exp (-alpha i j * nrtlTau p i j T)

lemma nrtlG_def {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ) (i j : Fin C) (T : ℝ) :
    nrtlG p alpha i j T = Real.exp (-alpha i j * nrtlTau p i j T) := rfl

lemma nrtlG_pos {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ) (i j : Fin C) (T : ℝ) :
    0 < nrtlG p alpha i j T := Real.exp_pos _

@[simp] lemma nrtlG_self {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ)
    (i : Fin C) (T : ℝ) : nrtlG p alpha i i T = 1 := by
  rw [nrtlG_def, nrtlTau_self, mul_zero, Real.exp_zero]

/-- NRTL logarithmic activity coefficient `ln γ_i(T, x)`. -/
@[expose] noncomputable def nrtlLogGamma {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ)
    (i : Fin C) (T : ℝ) (x : Fin C → ℝ) : ℝ :=
  (∑ j : Fin C, x j * nrtlTau p j i T * nrtlG p alpha j i T) /
    (∑ k : Fin C, x k * nrtlG p alpha k i T) +
  ∑ j : Fin C, (x j * nrtlG p alpha i j T / (∑ k : Fin C, x k * nrtlG p alpha k j T)) *
    (nrtlTau p i j T - (∑ m : Fin C, x m * nrtlTau p m j T * nrtlG p alpha m j T) /
      (∑ k : Fin C, x k * nrtlG p alpha k j T))

lemma nrtlLogGamma_def {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ)
    (i : Fin C) (T : ℝ) (x : Fin C → ℝ) : nrtlLogGamma p alpha i T x =
      (∑ j : Fin C, x j * nrtlTau p j i T * nrtlG p alpha j i T) /
        (∑ k : Fin C, x k * nrtlG p alpha k i T) +
      ∑ j : Fin C, (x j * nrtlG p alpha i j T / (∑ k : Fin C, x k * nrtlG p alpha k j T)) *
        (nrtlTau p i j T - (∑ m : Fin C, x m * nrtlTau p m j T * nrtlG p alpha m j T) /
          (∑ k : Fin C, x k * nrtlG p alpha k j T)) := rfl

/-- NRTL activity coefficient `γ_i(T, x) = exp(ln γ_i(T, x))`. -/
@[expose] noncomputable def nrtlGamma {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ)
    (i : Fin C) (T : ℝ) (x : Fin C → ℝ) : ℝ := Real.exp (nrtlLogGamma p alpha i T x)

lemma nrtlGamma_def {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ) (i : Fin C) (T : ℝ)
    (x : Fin C → ℝ) : nrtlGamma p alpha i T x = Real.exp (nrtlLogGamma p alpha i T x) := rfl

/-- NRTL activity coefficient `nrtlGamma` is strictly positive everywhere. -/
theorem nrtlGamma_pos {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ)
    (i : Fin C) (T : ℝ) (x : Fin C → ℝ) : 0 < nrtlGamma p alpha i T x := Real.exp_pos _

/-- Logarithmic activity coefficient of pure component `k` at `x = e_k` vanishes. -/
theorem nrtlLogGamma_pure {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ)
    (k : Fin C) (T : ℝ) : nrtlLogGamma p alpha k T (Pi.single k (1 : ℝ)) = 0 := by
  rw [nrtlLogGamma_def]
  have hs1 : ∀ f : Fin C → ℝ, (∑ j : Fin C, (Pi.single k (1 : ℝ) : Fin C → ℝ) j * f j) = f k :=
    fun f ↦ by simp [Pi.single_apply]
  have hs2 : ∀ j : Fin C, (∑ m : Fin C, (Pi.single k (1 : ℝ) : Fin C → ℝ) m * nrtlTau p m j T *
      nrtlG p alpha m j T) = nrtlTau p k j T * nrtlG p alpha k j T :=
    fun j ↦ by simp [Pi.single_apply]
  simp_rw [hs1, hs2]
  rw [Finset.sum_eq_zero fun j _ ↦ by
    by_cases hj : j = k <;> [subst hj; skip] <;> simp [Pi.single_eq_of_ne, *],
    add_zero, nrtlTau_self, zero_mul, zero_div]

/-- Pure-component normalization `γ_k(T, e_k) = 1` (`app:vle`). -/
theorem nrtlGamma_pure {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ)
    (k : Fin C) (T : ℝ) : nrtlGamma p alpha k T (Pi.single k (1 : ℝ)) = 1 := by
  rw [nrtlGamma_def, nrtlLogGamma_pure, Real.exp_zero]

/-- Open domain of `(T, x)` pairs where `0 < T` and NRTL denominators are non-zero. -/
@[expose] def nrtlDomain {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ) :
    Set (ℝ × (Fin C → ℝ)) :=
  {q | 0 < q.1 ∧ ∀ j : Fin C, (∑ k : Fin C, q.2 k * nrtlG p alpha k j q.1) ≠ 0}

lemma nrtlDomain_def {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ) : nrtlDomain p alpha =
    {q | 0 < q.1 ∧ ∀ j : Fin C, (∑ k : Fin C, q.2 k * nrtlG p alpha k j q.1) ≠ 0} := rfl

private lemma contDiffOn_nrtlTau_pair {C : ℕ} {n : WithTop ℕ∞} (p : NrtlParams C) (i j : Fin C)
    {U : Set (ℝ × (Fin C → ℝ))} (hU : ∀ q ∈ U, q.1 ≠ 0) :
    ContDiffOn ℝ n (fun q : ℝ × (Fin C → ℝ) ↦ nrtlTau p i j q.1) U := by
  by_cases hij : i = j
  · exact contDiffOn_const.congr fun q _ ↦ by
      rw [nrtlTau_def, ite_eq_left_iff]; intro hne; exact False.elim (hne hij)
  · rw [show (fun q : ℝ × (Fin C → ℝ) ↦ nrtlTau p i j q.1) = fun q ↦ p.a i j + p.b i j / q.1
      from funext fun q ↦ nrtlTau_of_ne p hij q.1]
    exact contDiffOn_const.add (contDiffOn_const.div contDiffOn_fst hU)

private lemma contDiffOn_nrtlG_pair {C : ℕ} {n : WithTop ℕ∞} (p : NrtlParams C)
    (alpha : Fin C → Fin C → ℝ) (i j : Fin C) {U : Set (ℝ × (Fin C → ℝ))}
    (hU : ∀ q ∈ U, q.1 ≠ 0) :
    ContDiffOn ℝ n (fun q : ℝ × (Fin C → ℝ) ↦ nrtlG p alpha i j q.1) U :=
  ((contDiffOn_const (c := -alpha i j)).mul (contDiffOn_nrtlTau_pair p i j hU)).exp.congr
    fun q _ ↦ nrtlG_def p alpha i j q.1

/-- `nrtlDomain p alpha` is open in `ℝ × (Fin C → ℝ)`. -/
theorem isOpen_nrtlDomain {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ) :
    IsOpen (nrtlDomain p alpha) := by
  let U : Set (ℝ × (Fin C → ℝ)) := {q | 0 < q.1}
  have hT : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hden : ∀ j : Fin C, ContinuousOn
      (fun q : ℝ × (Fin C → ℝ) ↦ ∑ k : Fin C, q.2 k * nrtlG p alpha k j q.1) U := fun j ↦
    (ContDiffOn.sum (t := U) fun k _ ↦ ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin C ↦ ℝ) k).contDiff.contDiffOn.comp contDiffOn_snd
        (Set.mapsTo_univ _ _)).mul (contDiffOn_nrtlG_pair (n := (0 : WithTop ℕ∞)) p alpha k j
          fun _ (hq : _ ∈ U) ↦ hq.ne')).continuousOn
  rw [show nrtlDomain p alpha = U ∩ ⋂ j : Fin C, {q : ℝ × (Fin C → ℝ) |
      q ∈ U ∧ (∑ k : Fin C, q.2 k * nrtlG p alpha k j q.1) ≠ 0} by
    ext q; simp only [U, nrtlDomain_def, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ ⟨h1, h2 j⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ (h2 j).2⟩⟩]
  refine hT.inter (isOpen_iInter_of_finite fun j ↦ ?_); rw [isOpen_iff_mem_nhds]
  exact fun q hq ↦ Filter.inter_mem (hT.mem_nhds hq.1)
    (((hden j).continuousAt (hT.mem_nhds hq.1)).preimage_mem_nhds (isOpen_ne.mem_nhds hq.2))

/-- Every `(T, x)` with `0 < T` and `x ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin C) ↦
(w.weights : Fin C → ℝ))` lies in `nrtlDomain p alpha`. -/
theorem mem_nrtlDomain_of_mem_stdSimplex {C : ℕ} (p : NrtlParams C) (alpha : Fin C → Fin C → ℝ)
    {T : ℝ} {x : Fin C → ℝ} (hT : 0 < T)
    (hx : x ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin C) ↦ (w.weights : Fin C → ℝ))) :
    (T, x) ∈ nrtlDomain p alpha := by
  refine ⟨hT, fun j ↦ ?_⟩
  rcases hx with ⟨w, rfl⟩
  have hnonneg : ∀ k : Fin C, 0 ≤ w.weights k := w.weights_nonneg
  have hsum : ∑ k : Fin C, w.weights k = 1 := w.total_of_fintype
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin C, 0 < w.weights k := by
    by_contra hnone; push Not at hnone
    simp_rw [fun k ↦ le_antisymm (hnone k) (hnonneg k), Finset.sum_const_zero] at hsum; linarith
  exact (Finset.sum_pos' (fun k _ ↦ mul_nonneg (hnonneg k) (nrtlG_pos p alpha k j T).le)
    ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (nrtlG_pos p alpha k₀ j T)⟩).ne'

/-- `nrtlLogGamma` is smooth of any order `n` on `nrtlDomain p alpha`. -/
theorem contDiffOn_nrtlLogGamma {C : ℕ} {n : WithTop ℕ∞} (p : NrtlParams C)
    (alpha : Fin C → Fin C → ℝ) (i : Fin C) :
    ContDiffOn ℝ n (fun q : ℝ × (Fin C → ℝ) ↦ nrtlLogGamma p alpha i q.1 q.2)
      (nrtlDomain p alpha) := by
  let D := nrtlDomain p alpha; have hT : ∀ q ∈ D, q.1 ≠ 0 := fun _ hq ↦ hq.1.ne'
  have hcoord : ∀ k : Fin C, ContDiffOn ℝ n (fun q : ℝ × (Fin C → ℝ) ↦ q.2 k) D := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin C ↦ ℝ) k).contDiff.contDiffOn.comp
      contDiffOn_snd (Set.mapsTo_univ _ _)
  have hden : ∀ j : Fin C, ContDiffOn ℝ n
      (fun q : ℝ × (Fin C → ℝ) ↦ ∑ k : Fin C, q.2 k * nrtlG p alpha k j q.1) D := fun j ↦
    ContDiffOn.sum fun k _ ↦ (hcoord k).mul (contDiffOn_nrtlG_pair p alpha k j hT)
  have hnum : ∀ j : Fin C, ContDiffOn ℝ n (fun q : ℝ × (Fin C → ℝ) ↦
      ∑ m : Fin C, q.2 m * nrtlTau p m j q.1 * nrtlG p alpha m j q.1) D := fun j ↦
    ContDiffOn.sum fun m _ ↦
      ((hcoord m).mul (contDiffOn_nrtlTau_pair p m j hT)).mul (contDiffOn_nrtlG_pair p alpha m j hT)
  have hsecond : ContDiffOn ℝ n (fun q : ℝ × (Fin C → ℝ) ↦ ∑ j : Fin C,
      (q.2 j * nrtlG p alpha i j q.1 / (∑ k : Fin C, q.2 k * nrtlG p alpha k j q.1)) *
        (nrtlTau p i j q.1 - (∑ m : Fin C, q.2 m * nrtlTau p m j q.1 * nrtlG p alpha m j q.1) /
          (∑ k : Fin C, q.2 k * nrtlG p alpha k j q.1))) D := ContDiffOn.sum fun j _ ↦
    (((hcoord j).mul (contDiffOn_nrtlG_pair p alpha i j hT)).div (hden j) fun _ hq ↦ hq.2 j).mul
      ((contDiffOn_nrtlTau_pair p i j hT).sub ((hnum j).div (hden j) fun _ hq ↦ hq.2 j))
  exact (((hnum i).div (hden i) fun _ hq ↦ hq.2 i).add hsecond).congr
    fun q _ ↦ nrtlLogGamma_def p alpha i q.1 q.2

/-- `nrtlGamma` is smooth of any order `n` on `nrtlDomain p alpha`. -/
theorem contDiffOn_nrtlGamma {C : ℕ} {n : WithTop ℕ∞} (p : NrtlParams C)
    (alpha : Fin C → Fin C → ℝ) (i : Fin C) : ContDiffOn ℝ n
      (fun q : ℝ × (Fin C → ℝ) ↦ nrtlGamma p alpha i q.1 q.2) (nrtlDomain p alpha) :=
  (contDiffOn_nrtlLogGamma p alpha i).exp.congr fun q _ ↦ nrtlGamma_def p alpha i q.1 q.2

end Nrtl

/-! ### 2. DIPPR 100 Enthalpies, Linear Holdup, and Concrete Column Laws -/

section EnthalpyAndHoldup

/-- DIPPR 100 fourth-degree polynomial liquid molar heat-capacity parameters (`eq:cli`). -/
@[ext] structure Dippr100Params where
  /-- Constant `C_1`. -/ c1 : ℝ
  /-- Linear `C_2`. -/ c2 : ℝ
  /-- Quadratic `C_3`. -/ c3 : ℝ
  /-- Cubic `C_4`. -/ c4 : ℝ
  /-- Quartic `C_5`. -/ c5 : ℝ

/-- DIPPR 100 pure-component liquid molar heat capacity `c_l(T)` (`eq:cli`). -/
@[expose] def dipprCp (p : Dippr100Params) (T : ℝ) : ℝ :=
  p.c1 + p.c2 * T + p.c3 * T ^ 2 + p.c4 * T ^ 3 + p.c5 * T ^ 4

lemma dipprCp_def (p : Dippr100Params) (T : ℝ) :
    dipprCp p T = p.c1 + p.c2 * T + p.c3 * T ^ 2 + p.c4 * T ^ 3 + p.c5 * T ^ 4 := rfl

/-- `dipprCp p` is globally smooth of any order `n`. -/
theorem contDiff_dipprCp {n : WithTop ℕ∞} (p : Dippr100Params) : ContDiff ℝ n (dipprCp p) := by
  rw [show dipprCp p = _ from funext (dipprCp_def p)]
  exact (((contDiff_const.add (contDiff_const.mul contDiff_id)).add (contDiff_const.mul
    (contDiff_id.pow 2))).add (contDiff_const.mul (contDiff_id.pow 3))).add
    (contDiff_const.mul (contDiff_id.pow 4))

/-- `dipprCp p` is globally continuous. -/
theorem continuous_dipprCp (p : Dippr100Params) : Continuous (dipprCp p) :=
  (contDiff_dipprCp (n := (0 : WithTop ℕ∞)) p).continuous

private noncomputable def dipprAntiDeriv (p : Dippr100Params) (T : ℝ) : ℝ :=
  p.c1 * T + p.c2 / 2 * T ^ 2 + p.c3 / 3 * T ^ 3 + p.c4 / 4 * T ^ 4 + p.c5 / 5 * T ^ 5

private lemma hasDerivAt_div_pow (c : ℝ) (k : ℕ) (hk : k ≠ 0) (T : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c / (k : ℝ) * t ^ k) (c * T ^ (k - 1)) T := by
  convert (hasDerivAt_pow k T).const_mul (c / (k : ℝ)) using 1
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk; field_simp [hk']

private lemma hasDerivAt_dipprAntiDeriv (p : Dippr100Params) (T : ℝ) :
    HasDerivAt (dipprAntiDeriv p) (dipprCp p T) T := by
  have h1 : HasDerivAt (fun t : ℝ ↦ p.c1 * t) p.c1 T := by
    simpa using (hasDerivAt_id' T).const_mul p.c1
  exact (((h1.fun_add (by simpa using hasDerivAt_div_pow p.c2 2 (by decide) T)).fun_add
    (hasDerivAt_div_pow p.c3 3 (by decide) T)).fun_add
    (hasDerivAt_div_pow p.c4 4 (by decide) T)).fun_add (hasDerivAt_div_pow p.c5 5 (by decide) T)

/-- Partial molar liquid enthalpy `h_l(T) = ∫_{T_{ref}}^T c_l(t) dt` (`eq:hli`). -/
@[expose] noncomputable def liquidEnthalpy (p : Dippr100Params) (Tref T : ℝ) : ℝ :=
  ∫ t in Tref..T, dipprCp p t

lemma liquidEnthalpy_def (p : Dippr100Params) (Tref T : ℝ) :
    liquidEnthalpy p Tref T = ∫ t in Tref..T, dipprCp p t := rfl

/-- Exact polynomial closed form for `liquidEnthalpy p Tref T` (`eq:hli`, `eq:cli`). -/
theorem liquidEnthalpy_eq_poly (p : Dippr100Params) (Tref T : ℝ) : liquidEnthalpy p Tref T =
    p.c1 * (T - Tref) + p.c2 / 2 * (T ^ 2 - Tref ^ 2) + p.c3 / 3 * (T ^ 3 - Tref ^ 3) +
      p.c4 / 4 * (T ^ 4 - Tref ^ 4) + p.c5 / 5 * (T ^ 5 - Tref ^ 5) := by
  rw [liquidEnthalpy_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_dipprAntiDeriv p t) ((continuous_dipprCp p).intervalIntegrable Tref T)]
  dsimp only [dipprAntiDeriv]; ring

/-- Derivative of `liquidEnthalpy p Tref` at `T` equals `dipprCp p T`. -/
theorem hasDerivAt_liquidEnthalpy (p : Dippr100Params) (Tref T : ℝ) :
    HasDerivAt (fun t ↦ liquidEnthalpy p Tref t) (dipprCp p T) T := by
  rw [show (fun t ↦ liquidEnthalpy p Tref t) = fun t ↦ dipprAntiDeriv p t - dipprAntiDeriv p Tref
    from funext fun t ↦ by rw [liquidEnthalpy_eq_poly]; dsimp only [dipprAntiDeriv]; ring]
  exact (hasDerivAt_dipprAntiDeriv p T).sub_const _

/-- `liquidEnthalpy p Tref` is globally smooth of any order `n`. -/
theorem contDiff_liquidEnthalpy {n : WithTop ℕ∞} (p : Dippr100Params) (Tref : ℝ) :
    ContDiff ℝ n (liquidEnthalpy p Tref) := by
  rw [show liquidEnthalpy p Tref = _ from funext (liquidEnthalpy_eq_poly p Tref)]
  exact ((((contDiff_const.mul (contDiff_id.sub contDiff_const)).add (contDiff_const.mul
    ((contDiff_id.pow 2).sub contDiff_const))).add (contDiff_const.mul ((contDiff_id.pow 3).sub
    contDiff_const))).add (contDiff_const.mul ((contDiff_id.pow 4).sub contDiff_const))).add
    (contDiff_const.mul ((contDiff_id.pow 5).sub contDiff_const))

/-- Clausius-Clapeyron vaporization enthalpy `h_{vap}(T) = R T^2 d/dT ln P_{sat}(T)`. -/
@[expose] noncomputable def clausiusClapeyronHvap (p : AntoineParams) (Rgas T : ℝ) : ℝ :=
  Rgas * T ^ 2 * deriv (fun t ↦ Real.log (psat p t)) T

lemma clausiusClapeyronHvap_def (p : AntoineParams) (Rgas T : ℝ) :
    clausiusClapeyronHvap p Rgas T = Rgas * T ^ 2 * deriv (fun t ↦ Real.log (psat p t)) T := rfl

/-- Closed-form Clausius-Clapeyron vaporization enthalpy when `T ≠ 0` and `p.C + T ≠ 0`. -/
theorem clausiusClapeyronHvap_eq (p : AntoineParams) (Rgas : ℝ) {T : ℝ}
    (hT : T ≠ 0) (hCT : p.C + T ≠ 0) : clausiusClapeyronHvap p Rgas T =
      Rgas * T ^ 2 * (-p.B / (p.C + T) ^ 2 + p.D + p.E / T + p.F * p.G * T ^ (p.G - 1)) := by
  rw [clausiusClapeyronHvap_def, deriv_log_psat p hT hCT]

/-- `clausiusClapeyronHvap p Rgas` is smooth of any order `n` on `{T : ℝ | 0 < T ∧ p.C + T ≠ 0}`. -/
theorem contDiffOn_clausiusClapeyronHvap {n : WithTop ℕ∞} (p : AntoineParams) (Rgas : ℝ) :
    ContDiffOn ℝ n (clausiusClapeyronHvap p Rgas) {T : ℝ | 0 < T ∧ p.C + T ≠ 0} := by
  let S := {T : ℝ | 0 < T ∧ p.C + T ≠ 0}
  have hinv : ContDiffOn ℝ n (fun T : ℝ ↦ -p.B / (p.C + T) ^ 2) S := contDiffOn_const.div
    ((contDiffOn_const.add contDiffOn_id).pow 2) fun _ (h : _ ∈ S) ↦ pow_ne_zero 2 h.2
  have hf : ContDiffOn ℝ n (fun T : ℝ ↦ p.F * p.G * T ^ (p.G - 1)) S :=
    contDiffOn_const.mul fun T hT ↦ (Real.contDiffAt_rpow_of_ne (T, p.G - 1)
      hT.1.ne').comp_contDiffWithinAt T (contDiffWithinAt_id.prodMk contDiffWithinAt_const)
  have hrhs : ContDiffOn ℝ n (fun T : ℝ ↦ Rgas * T ^ 2 * (-p.B / (p.C + T) ^ 2 + p.D + p.E / T +
      p.F * p.G * T ^ (p.G - 1))) S := (contDiffOn_const.mul (contDiffOn_id.pow 2)).mul
    (((hinv.add contDiffOn_const).add (contDiffOn_const.div contDiffOn_id fun _ h ↦ h.1.ne')).add
      hf)
  exact hrhs.congr fun T hT ↦ clausiusClapeyronHvap_eq p Rgas hT.1.ne' hT.2

/-- Partial molar vapor enthalpy `h_v(T) = h_l(T) + h_{vap}(T)` (`eq:hvi`). -/
@[expose] noncomputable def vaporEnthalpy (ap : AntoineParams) (dp : Dippr100Params)
    (Tref Rgas T : ℝ) : ℝ :=
  liquidEnthalpy dp Tref T + clausiusClapeyronHvap ap Rgas T

lemma vaporEnthalpy_def (ap : AntoineParams) (dp : Dippr100Params) (Tref Rgas T : ℝ) :
    vaporEnthalpy ap dp Tref Rgas T =
      liquidEnthalpy dp Tref T + clausiusClapeyronHvap ap Rgas T := rfl

/-- `vaporEnthalpy` is smooth of any order `n` on `{T : ℝ | 0 < T ∧ ap.C + T ≠ 0}`. -/
theorem contDiffOn_vaporEnthalpy {n : WithTop ℕ∞} (ap : AntoineParams) (dp : Dippr100Params)
    (Tref Rgas : ℝ) : ContDiffOn ℝ n (vaporEnthalpy ap dp Tref Rgas)
      {T : ℝ | 0 < T ∧ ap.C + T ≠ 0} :=
  ((contDiff_liquidEnthalpy dp Tref).contDiffOn.add
    (contDiffOn_clausiusClapeyronHvap ap Rgas)).congr fun T _ ↦ vaporEnthalpy_def ap dp Tref Rgas T

/-- Linear stage liquid holdup parameters `(n_{ref}, B_{ref}, h)` (`app:holdup`). -/
@[ext] structure LinearHoldupParams where
  /-- Volumetric holdup `n_{ref}` (%). -/ nref : ℝ
  /-- Liquid load `B_{ref}` (m/h). -/ Bref : ℝ
  /-- Column height `h` (m). -/ height : ℝ

/-- Holdup proportionality constant `c_{holdup} = (n_{ref}/100) / (B_{ref}/3600)`. -/
@[expose] noncomputable def cHoldup (p : LinearHoldupParams) : ℝ :=
  (p.nref / 100) / (p.Bref / 3600)

lemma cHoldup_def (p : LinearHoldupParams) : cHoldup p = (p.nref / 100) / (p.Bref / 3600) := rfl

/-- Linear stage holdup model `f_{holdup}(L) = c_{holdup} (h / (S - 1)) L` (`eq:fhold`). -/
@[expose] noncomputable def linearHoldup (p : LinearHoldupParams) (S : ℕ) (L : ℝ) : ℝ :=
  cHoldup p * (p.height / ((S : ℝ) - 1)) * L

lemma linearHoldup_def (p : LinearHoldupParams) (S : ℕ) (L : ℝ) :
    linearHoldup p S L = cHoldup p * (p.height / ((S : ℝ) - 1)) * L := rfl

/-- Derivative of `linearHoldup p S` at any `L`. -/
theorem hasDerivAt_linearHoldup (p : LinearHoldupParams) (S : ℕ) (L : ℝ) :
    HasDerivAt (linearHoldup p S) (cHoldup p * (p.height / ((S : ℝ) - 1))) L := by
  rw [show linearHoldup p S = _ from funext (linearHoldup_def p S)]
  simpa using (hasDerivAt_id' L).const_mul (cHoldup p * (p.height / ((S : ℝ) - 1)))

/-- `linearHoldup p S` is globally smooth of any order `n`. -/
theorem contDiff_linearHoldup {n : WithTop ℕ∞} (p : LinearHoldupParams) (S : ℕ) :
    ContDiff ℝ n (linearHoldup p S) := by
  rw [show linearHoldup p S = _ from funext (linearHoldup_def p S)]
  exact contDiff_const.mul contDiff_id

lemma linearHoldup_ne_zero {p : LinearHoldupParams} {S : ℕ} (hS : 2 ≤ S) (hn : 0 < p.nref)
    (hB : 0 < p.Bref) (hh : 0 < p.height) {L : ℝ} (hL : L ≠ 0) : linearHoldup p S L ≠ 0 := by
  rw [linearHoldup_def, cHoldup_def]; have hc : 0 < (p.nref / 100) / (p.Bref / 3600) := by
    positivity
  have hSm : (0 : ℝ) < (S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS; linarith
  exact mul_ne_zero (mul_ne_zero hc.ne' (div_pos hh hSm).ne') hL

/-- Extended Raoult's law `f_{vle,i}(P, T, x) = (P_{sat,i}(T) / P) γ_i(T, x) x_i` (`eq:Raoult`).
-/
@[expose] noncomputable def raoultFvle {C : ℕ} (antoine : Fin C → AntoineParams)
    (nrtl : NrtlParams C) (alpha : Fin C → Fin C → ℝ) (i : Fin C) (P T : ℝ) (x : Fin C → ℝ) :
    ℝ :=
  (psat (antoine i) T / P) * nrtlGamma nrtl alpha i T x * x i

lemma raoultFvle_def {C : ℕ} (antoine : Fin C → AntoineParams) (nrtl : NrtlParams C)
    (alpha : Fin C → Fin C → ℝ) (i : Fin C) (P T : ℝ) (x : Fin C → ℝ) : raoultFvle antoine nrtl
      alpha i P T x = (psat (antoine i) T / P) * nrtlGamma nrtl alpha i T x * x i := rfl

/-- Open domain in `ℝ × ℝ × (Fin C → ℝ)` for `raoultFvle`. -/
@[expose] def realVleDomain {C : ℕ} (antoine : Fin C → AntoineParams) (nrtl : NrtlParams C)
    (alpha : Fin C → Fin C → ℝ) : Set (ℝ × ℝ × (Fin C → ℝ)) :=
  {q | 0 < q.1 ∧ (∀ i : Fin C, (antoine i).C + q.2.1 ≠ 0) ∧
    (q.2.1, q.2.2) ∈ nrtlDomain nrtl alpha}

lemma realVleDomain_def {C : ℕ} (antoine : Fin C → AntoineParams) (nrtl : NrtlParams C)
    (alpha : Fin C → Fin C → ℝ) : realVleDomain antoine nrtl alpha = {q | 0 < q.1 ∧
      (∀ i : Fin C, (antoine i).C + q.2.1 ≠ 0) ∧ (q.2.1, q.2.2) ∈ nrtlDomain nrtl alpha} := rfl

/-- `realVleDomain` is open in `ℝ × ℝ × (Fin C → ℝ)`. -/
theorem isOpen_realVleDomain {C : ℕ} (antoine : Fin C → AntoineParams) (nrtl : NrtlParams C)
    (alpha : Fin C → Fin C → ℝ) : IsOpen (realVleDomain antoine nrtl alpha) := by
  have heq : realVleDomain antoine nrtl alpha = {q : ℝ × ℝ × (Fin C → ℝ) | 0 < q.1} ∩
      (⋂ i : Fin C, {q : ℝ × ℝ × (Fin C → ℝ) | (antoine i).C + q.2.1 ≠ 0}) ∩
      {q : ℝ × ℝ × (Fin C → ℝ) | (q.2.1, q.2.2) ∈ nrtlDomain nrtl alpha} := by
    ext q; simp [realVleDomain_def, and_assoc]
  rw [heq]; exact ((isOpen_lt continuous_const continuous_fst).inter (isOpen_iInter_of_finite
    fun i ↦ isOpen_ne.preimage (continuous_const.add (continuous_fst.comp continuous_snd)))).inter
    ((isOpen_nrtlDomain nrtl alpha).preimage continuous_snd)

/-- Every `(P, T, x)` with `0 < P`, `0 < T`, `(antoine i).C + T ≠ 0`, and
`x ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin C) ↦ (w.weights : Fin C → ℝ))`
lies in `realVleDomain antoine nrtl alpha`. -/
theorem mem_realVleDomain_of_mem_stdSimplex {C : ℕ} (antoine : Fin C → AntoineParams)
    (nrtl : NrtlParams C) (alpha : Fin C → Fin C → ℝ) {P T : ℝ} {x : Fin C → ℝ}
    (hP : 0 < P) (hT : 0 < T) (hC : ∀ i : Fin C, (antoine i).C + T ≠ 0)
    (hx : x ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin C) ↦ (w.weights : Fin C → ℝ))) :
    (P, T, x) ∈ realVleDomain antoine nrtl alpha :=
  ⟨hP, hC, mem_nrtlDomain_of_mem_stdSimplex nrtl alpha hT hx⟩

/-- Open domain in `ℝ × (Fin C → ℝ)` for vapor molar enthalpy. -/
@[expose] def realVaporDomain {C : ℕ} (antoine : Fin C → AntoineParams) : Set (ℝ × (Fin C → ℝ)) :=
  {q | 0 < q.1 ∧ ∀ i : Fin C, (antoine i).C + q.1 ≠ 0}

lemma realVaporDomain_def {C : ℕ} (antoine : Fin C → AntoineParams) :
    realVaporDomain antoine = {q | 0 < q.1 ∧ ∀ i : Fin C, (antoine i).C + q.1 ≠ 0} := rfl

/-- `realVaporDomain` is open in `ℝ × (Fin C → ℝ)`. -/
theorem isOpen_realVaporDomain {C : ℕ} (antoine : Fin C → AntoineParams) :
    IsOpen (realVaporDomain antoine) := by
  have heq : realVaporDomain antoine = {q : ℝ × (Fin C → ℝ) | 0 < q.1} ∩
      ⋂ i : Fin C, {q : ℝ × (Fin C → ℝ) | (antoine i).C + q.1 ≠ 0} := by
    ext q; simp [realVaporDomain_def]
  rw [heq]; exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage (continuous_const.add continuous_fst))

/-- Concrete `ColumnLaws C` instantiated from extended Antoine + NRTL, DIPPR 100,
Clausius-Clapeyron, and linear holdup (`app:submodels`). -/
@[expose] noncomputable def realColumnLaws {C : ℕ} (antoine : Fin C → AntoineParams)
    (nrtl : NrtlParams C) (alpha : Fin C → Fin C → ℝ) (dippr : Fin C → Dippr100Params)
    (Tref Rgas : ℝ) (holdup : LinearHoldupParams) (S : ℕ) : ColumnLaws C where
  fvle := raoultFvle antoine nrtl alpha
  fhl T x := ∑ i : Fin C, x i * liquidEnthalpy (dippr i) Tref T
  fhv T y := ∑ i : Fin C, y i * vaporEnthalpy (antoine i) (dippr i) Tref Rgas T
  fhold := linearHoldup holdup S

section RealColumnLawsRegularity
variable {C : ℕ} (antoine : Fin C → AntoineParams) (nrtl : NrtlParams C)
  (alpha : Fin C → Fin C → ℝ) (dippr : Fin C → Dippr100Params) (Tref Rgas : ℝ)
  (holdup : LinearHoldupParams) (S : ℕ)

@[simp] lemma realColumnLaws_fvle (i : Fin C) (P T : ℝ) (x : Fin C → ℝ) :
    (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S).fvle i P T x =
      raoultFvle antoine nrtl alpha i P T x := rfl

@[simp] lemma realColumnLaws_fhl (T : ℝ) (x : Fin C → ℝ) :
    (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S).fhl T x =
      ∑ i : Fin C, x i * liquidEnthalpy (dippr i) Tref T := rfl

@[simp] lemma realColumnLaws_fhv (T : ℝ) (y : Fin C → ℝ) :
    (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S).fhv T y =
      ∑ i : Fin C, y i * vaporEnthalpy (antoine i) (dippr i) Tref Rgas T := rfl

@[simp] lemma realColumnLaws_fhold (L : ℝ) :
    (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S).fhold L =
      linearHoldup holdup S L := rfl

/-- `realColumnLaws.fvle i` is smooth of any order `n` on `realVleDomain`. -/
theorem contDiffOn_realColumnLaws_fvle {n : WithTop ℕ∞} (i : Fin C) : ContDiffOn ℝ n
    (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup
      S).fvle i q.1 q.2.1 q.2.2) (realVleDomain antoine nrtl alpha) := by
  let D := realVleDomain antoine nrtl alpha
  have hpsat : ContDiffOn ℝ n (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ psat (antoine i) q.2.1) D :=
    (contDiffOn_psat (n := n) (antoine i)).comp (contDiff_fst.comp contDiff_snd).contDiffOn
      fun q (hq : q ∈ D) ↦ ⟨hq.2.2.1, hq.2.1 i⟩
  have hgamma : ContDiffOn ℝ n (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ nrtlGamma nrtl alpha i q.2.1 q.2.2)
      D := (contDiffOn_nrtlGamma (n := n) nrtl alpha i).comp contDiffOn_snd
        fun q (hq : q ∈ D) ↦ hq.2.2
  have hxi : ContDiffOn ℝ n (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ q.2.2 i) D :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin C ↦ ℝ) i).contDiff.contDiffOn.comp
      (contDiff_snd.comp contDiff_snd).contDiffOn (Set.mapsTo_univ _ _)
  exact (((hpsat.div contDiffOn_fst fun q (hq : q ∈ D) ↦ hq.1.ne').mul hgamma).mul hxi).congr
    fun _ _ ↦ rfl

/-- `realColumnLaws.fhl` is smooth of any order `n` on `Set.univ`. -/
theorem contDiffOn_realColumnLaws_fhl {n : WithTop ℕ∞} : ContDiffOn ℝ n (fun q : ℝ ×
    (Fin C → ℝ) ↦ (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S).fhl q.1 q.2)
    Set.univ := by
  have hsum : ContDiffOn ℝ n (fun q : ℝ × (Fin C → ℝ) ↦
      ∑ i : Fin C, q.2 i * liquidEnthalpy (dippr i) Tref q.1) Set.univ :=
    ContDiffOn.sum fun i _ ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin C ↦ ℝ)
      i).contDiff.contDiffOn.comp contDiffOn_snd (Set.mapsTo_univ _ _)).mul
      ((contDiff_liquidEnthalpy (dippr i) Tref).contDiffOn.comp contDiffOn_fst
        (Set.mapsTo_univ _ _))
  exact hsum.congr fun q _ ↦ by rw [realColumnLaws_fhl]

/-- `realColumnLaws.fhv` is smooth of any order `n` on `realVaporDomain`. -/
theorem contDiffOn_realColumnLaws_fhv {n : WithTop ℕ∞} : ContDiffOn ℝ n (fun q : ℝ ×
    (Fin C → ℝ) ↦ (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S).fhv q.1 q.2)
    (realVaporDomain antoine) := by
  have hsum : ContDiffOn ℝ n (fun q : ℝ × (Fin C → ℝ) ↦
      ∑ i : Fin C, q.2 i * vaporEnthalpy (antoine i) (dippr i) Tref Rgas q.1)
      (realVaporDomain antoine) := ContDiffOn.sum fun i _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin C ↦ ℝ) i).contDiff.contDiffOn.comp
      contDiffOn_snd (Set.mapsTo_univ _ _)).mul ((contDiffOn_vaporEnthalpy (antoine i) (dippr i)
      Tref Rgas).comp contDiffOn_fst fun q (hq : q ∈ realVaporDomain antoine) ↦ ⟨hq.1, hq.2 i⟩)
  exact hsum.congr fun q _ ↦ by rw [realColumnLaws_fhv]

/-- `realColumnLaws.fhold` is smooth of any order `n` on `Set.univ`. -/
theorem contDiffOn_realColumnLaws_fhold {n : WithTop ℕ∞} : ContDiffOn ℝ n
    (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S).fhold Set.univ := by
  rw [show (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S).fhold =
      linearHoldup holdup S from funext (realColumnLaws_fhold antoine nrtl alpha dippr Tref Rgas
        holdup S)]
  exact (contDiff_linearHoldup holdup S).contDiffOn

/-- `realColumnLaws.fvle i` is $C^2$ on `realVleDomain`. -/
theorem contDiffOn_two_realColumnLaws_fvle (i : Fin C) : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ×
    (Fin C → ℝ) ↦ (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S).fvle i q.1 q.2.1
    q.2.2) (realVleDomain antoine nrtl alpha) :=
  contDiffOn_realColumnLaws_fvle antoine nrtl alpha dippr Tref Rgas holdup S i

/-- `realColumnLaws.fhl` is $C^2$ on `Set.univ`. -/
theorem contDiffOn_two_realColumnLaws_fhl : ContDiffOn ℝ 2 (fun q : ℝ × (Fin C → ℝ) ↦
    (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S).fhl q.1 q.2) Set.univ :=
  contDiffOn_realColumnLaws_fhl antoine nrtl alpha dippr Tref Rgas holdup S

/-- `realColumnLaws.fhv` is $C^2$ on `realVaporDomain`. -/
theorem contDiffOn_two_realColumnLaws_fhv : ContDiffOn ℝ 2 (fun q : ℝ × (Fin C → ℝ) ↦
    (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S).fhv q.1 q.2)
    (realVaporDomain antoine) :=
  contDiffOn_realColumnLaws_fhv antoine nrtl alpha dippr Tref Rgas holdup S

/-- `realColumnLaws.fhold` is $C^2$ on `Set.univ`. -/
theorem contDiffOn_two_realColumnLaws_fhold : ContDiffOn ℝ 2
    (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S).fhold Set.univ :=
  contDiffOn_realColumnLaws_fhold antoine nrtl alpha dippr Tref Rgas holdup S

/-- `realColumnLaws` satisfies `LawsC1On` on
`(realVleDomain antoine nrtl alpha, Set.univ, realVaporDomain antoine, Set.univ)`. -/
theorem lawsC1On_realColumnLaws :
    LawsC1On (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S)
      (realVleDomain antoine nrtl alpha) Set.univ (realVaporDomain antoine) Set.univ :=
  ⟨isOpen_realVleDomain antoine nrtl alpha, isOpen_univ, isOpen_realVaporDomain antoine,
    isOpen_univ, contDiffOn_realColumnLaws_fvle antoine nrtl alpha dippr Tref Rgas holdup S,
    contDiffOn_realColumnLaws_fhl antoine nrtl alpha dippr Tref Rgas holdup S,
    contDiffOn_realColumnLaws_fhv antoine nrtl alpha dippr Tref Rgas holdup S,
    contDiffOn_realColumnLaws_fhold antoine nrtl alpha dippr Tref Rgas holdup S⟩

end RealColumnLawsRegularity

end EnthalpyAndHoldup

end Papers.arxiv_2506_21483
