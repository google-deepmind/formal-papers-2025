module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04112.KawaharaDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kawahara Approximate Jet Construction and Relative-Energy Convergence

Constructs the five-component symbolic approximate jet `kawaharaApproxJet`, proves exact
satisfaction of the auxiliary relaxation equations `j = 1, 2, 3, 4` and the `τ^0` projection
`(u, ∂_x u, ∂_x^2 u, ∂_x^3 u, ∂_x^4 u - ∂_x^2 u)`, establishes the uniform Dafermos
relative-energy Grönwall bound, and proves sharp `O(τ)` convergence for well-prepared initial data
together with `O(√τ)` convergence for unmodified derivative initial data across Kawahara and
generalized Kawahara equations under standard Lean axioms.

## Source correspondence
* Section 3.2 of `arXiv:2508.04112v2` (lines 1205–1311): Eq. (3.38),
  Theorem 3.3, and Remark 3.4.
* In lines 1228–1239 of `arXiv:2508.04112v2`, exact cancellation of Eq. (3.38) for
  `j = 1, 3, 4` requires `Q_1 = u - τ ∂_t P_3`, `Q_4 = q̄_3 - q̄_1 + τ ∂_t Q_1`, and
  `q̄_0 = Q_1 + τ ∂_t Q_4` (repairing sign/omitted-term typos in the displayed primitives).
* Because `q̄_4 = ∂_x^4 u - ∂_x^2 u + O(τ)` (line 1242) and the conserved relative energy sums over
  `j = 1..4` (repairing the display `∑_{j=1}^3` in line 1261), `O(τ)` convergence holds for
  `kawaharaWellPreparedInit u₀` (`q_4|_{t=0} = ∂_x^4 u₀ - ∂_x^2 u₀`), whereas unmodified initial
  data `kawaharaUnmodifiedInit u₀` (`q_4|_{t=0} = ∂_x^4 u₀`) yields `O(√τ)` convergence
  (`convergence_kawahara_unmodified_sqrt`, shown sharp in `KawaharaCounterexample.lean`).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_04112

open Asymptotics Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal Topology

/-! ### Section 1: Symbolic approximate jet `kawaharaApproxJet` and initial-data tuples -/

private def kawP3 : JetPoly := (JetPoly.single 0 0 1 1).sub ((JetPoly.single 0 0 0 1).tauDt)
private def kawQ3 : JetPoly := kawP3.dx
private def kawQ1 : JetPoly := (JetPoly.single 0 0 0 1).sub kawP3.tauDt
private def kawQ4 : JetPoly := (kawQ3.dx.sub kawQ1.dx).add kawQ1.tauDt

/-- Five-component symbolic approximate jet `(q̄₀, q̄₁, q̄₂, q̄₃, q̄₄)` solving the auxiliary
equations `j = 1, 2, 3, 4` of the hyperbolic Kawahara system identically. -/
def kawaharaApproxJet : Fin 5 → JetPoly :=
  ![kawQ1.add kawQ4.tauDt, kawQ1.dx, JetPoly.single 0 0 2 1, kawQ3.dx, kawQ4.dx]

theorem kawaharaApproxJet_def : kawaharaApproxJet =
    ![(JetPoly.single 0 0 0 1).sub
        (((JetPoly.single 0 0 1 1).sub ((JetPoly.single 0 0 0 1).tauDt)).tauDt) |>.add
      (((((JetPoly.single 0 0 1 1).sub ((JetPoly.single 0 0 0 1).tauDt)).dx.dx).sub
        (((JetPoly.single 0 0 0 1).sub
          (((JetPoly.single 0 0 1 1).sub ((JetPoly.single 0 0 0 1).tauDt)).tauDt)).dx)).add
        (((JetPoly.single 0 0 0 1).sub
          (((JetPoly.single 0 0 1 1).sub ((JetPoly.single 0 0 0 1).tauDt)).tauDt)).tauDt)).tauDt,
      ((JetPoly.single 0 0 0 1).sub
        (((JetPoly.single 0 0 1 1).sub ((JetPoly.single 0 0 0 1).tauDt)).tauDt)).dx,
      JetPoly.single 0 0 2 1,
      ((JetPoly.single 0 0 1 1).sub ((JetPoly.single 0 0 0 1).tauDt)).dx.dx,
      (((((JetPoly.single 0 0 1 1).sub ((JetPoly.single 0 0 0 1).tauDt)).dx.dx).sub
        (((JetPoly.single 0 0 0 1).sub
          (((JetPoly.single 0 0 1 1).sub ((JetPoly.single 0 0 0 1).tauDt)).tauDt)).dx)).add
        (((JetPoly.single 0 0 0 1).sub
          (((JetPoly.single 0 0 1 1).sub ((JetPoly.single 0 0 0 1).tauDt)).tauDt)).tauDt)).dx] :=
  by rfl

/-- Every component of `kawaharaApproxJet` has total derivative order at most `4`. -/
theorem maxOrder_kawaharaApproxJet (j : Fin 5) : JetPoly.MaxOrder 4 (kawaharaApproxJet j) := by
  have hP3 : JetPoly.MaxOrder 1 kawP3 := (JetPoly.maxOrder_single 1 (by omega)).sub
    ((JetPoly.maxOrder_single (k := 0) 1 (by omega)).tauDt)
  have hQ3 : JetPoly.MaxOrder 2 kawQ3 := hP3.dx
  have hQ1 : JetPoly.MaxOrder 2 kawQ1 := (JetPoly.maxOrder_single 1 (by omega)).sub hP3.tauDt
  have hQ4 : JetPoly.MaxOrder 3 kawQ4 := (hQ3.dx.sub hQ1.dx).add hQ1.tauDt
  fin_cases j
  · exact (hQ1.mono (by omega)).add hQ4.tauDt
  · exact hQ1.dx.mono (by omega)
  · exact JetPoly.maxOrder_single 1 (by omega)
  · exact hQ3.dx.mono (by omega)
  · exact hQ4.dx

/-- For `j < 4`, the `τ^0` part of `kawaharaApproxJet j` is `∂_x^j u`. -/
theorem tauZeroPart_kawaharaApproxJet_lt_four {j : Fin 5} (hj : j.val < 4) :
    (kawaharaApproxJet j).tauZeroPart = JetPoly.single 0 0 j.val 1 := by
  fin_cases j <;> simp_all [kawaharaApproxJet, kawP3, kawQ3, kawQ1, kawQ4, JetPoly.tauZeroPart_def,
    JetPoly.single_def, JetPoly.add_def, JetPoly.sub_def, JetPoly.neg_def, JetPoly.scale_def,
    JetPoly.dx_def, JetPoly.tauDt_def]

/-- At `j = 4`, the `τ^0` part of `kawaharaApproxJet 4` is `∂_x^4 u - ∂_x^2 u`. -/
theorem tauZeroPart_kawaharaApproxJet_four :
    (kawaharaApproxJet 4).tauZeroPart =
      (JetPoly.single 0 0 4 1).sub (JetPoly.single 0 0 2 1) := by
  simp [kawaharaApproxJet, kawP3, kawQ3, kawQ1, kawQ4, JetPoly.tauZeroPart_def, JetPoly.single_def,
    JetPoly.add_def, JetPoly.sub_def, JetPoly.neg_def, JetPoly.scale_def, JetPoly.dx_def,
    JetPoly.tauDt_def]

private lemma jet_dx_add (P Q : JetPoly) : (P.add Q).dx = P.dx.add Q.dx := by
  simp [JetPoly.dx_def, JetPoly.add_def]
private lemma jet_dx_sub (P Q : JetPoly) : (P.sub Q).dx = P.dx.sub Q.dx := by
  simp [JetPoly.dx_def, JetPoly.sub_def, JetPoly.neg_def, JetPoly.scale_def,
    List.map_map, Function.comp_def]
private lemma jet_dx_tauDt (P : JetPoly) : P.tauDt.dx = P.dx.tauDt := by
  simp [JetPoly.dx_def, JetPoly.tauDt_def, List.map_map, Function.comp_def]
private lemma jet_tauZeroPart_dt (P : JetPoly) : P.dt.tauZeroPart = P.tauZeroPart.dt := by
  simp [JetPoly.dt_def, JetPoly.tauZeroPart_def, List.filter_map, Function.comp_def]
private lemma jet_tauZeroPart_dx (P : JetPoly) : P.dx.tauZeroPart = P.tauZeroPart.dx := by
  simp [JetPoly.dx_def, JetPoly.tauZeroPart_def, List.filter_map, Function.comp_def]

/-- Exact satisfaction of `τ ∂_t q̄₁ - ∂_x q̄₁ + ∂_x q̄₃ = q̄₄` by `kawaharaApproxJet`. -/
theorem evalJetPoly_kawaharaApproxJet_eq_one (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ)
    (τ t : ℝ) (x : AddCircle L) :
    τ * evalJetPoly L T 5 u τ (kawaharaApproxJet 1).dt t x -
      evalJetPoly L T 5 u τ (kawaharaApproxJet 1).dx t x +
      evalJetPoly L T 5 u τ (kawaharaApproxJet 3).dx t x =
      evalJetPoly L T 5 u τ (kawaharaApproxJet 4) t x := by
  have h4 : kawaharaApproxJet 4 = ((kawaharaApproxJet 3).dx.sub (kawaharaApproxJet 1).dx).add
      (kawaharaApproxJet 1).tauDt := by
    change kawQ4.dx = _; simp only [kawQ4, jet_dx_add, jet_dx_sub, jet_dx_tauDt]; rfl
  have hev := congrFun (congrFun
    (evalJetPoly_add L T 5 u τ ((kawaharaApproxJet 3).dx.sub (kawaharaApproxJet 1).dx)
      (kawaharaApproxJet 1).tauDt) t) x
  rw [← h4, evalJetPoly_sub, evalJetPoly_tauDt] at hev
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hev; linarith

/-- Exact satisfaction of `τ ∂_t q̄₂ - ∂_x q̄₂ = -q̄₃` by `kawaharaApproxJet`. -/
theorem evalJetPoly_kawaharaApproxJet_eq_two (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ)
    (τ t : ℝ) (x : AddCircle L) :
    τ * evalJetPoly L T 5 u τ (kawaharaApproxJet 2).dt t x -
      evalJetPoly L T 5 u τ (kawaharaApproxJet 2).dx t x =
      -evalJetPoly L T 5 u τ (kawaharaApproxJet 3) t x := by
  have h2 : kawaharaApproxJet 2 = JetPoly.single 0 0 2 1 := rfl
  have h3 : kawaharaApproxJet 3 =
      (JetPoly.single 0 0 3 1).sub ((JetPoly.single 0 0 2 1).tauDt) := by
    simp [kawaharaApproxJet, kawQ3, kawP3, JetPoly.dx_def, JetPoly.sub_def, JetPoly.neg_def,
      JetPoly.scale_def, JetPoly.tauDt_def, JetPoly.single_def]
  have hev := congrFun (congrFun (evalJetPoly_sub L T 5 u τ (JetPoly.single 0 0 3 1)
    ((JetPoly.single 0 0 2 1).tauDt)) t) x
  rw [← h3, evalJetPoly_tauDt] at hev; rw [h2]
  simp only [JetPoly.single_def, JetPoly.dt_cons, JetPoly.dt_nil, JetPoly.dx_cons, JetPoly.dx_nil,
    evalJetPoly_cons, evalJetPoly_nil, add_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    pow_zero, mul_one, one_mul] at hev ⊢
  linarith

/-- Exact satisfaction of `τ ∂_t q̄₃ + ∂_x q̄₁ = q̄₂` by `kawaharaApproxJet`. -/
theorem evalJetPoly_kawaharaApproxJet_eq_three (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ)
    (τ t : ℝ) (x : AddCircle L) :
    τ * evalJetPoly L T 5 u τ (kawaharaApproxJet 3).dt t x +
      evalJetPoly L T 5 u τ (kawaharaApproxJet 1).dx t x =
      evalJetPoly L T 5 u τ (kawaharaApproxJet 2) t x := by
  have h1 : (kawaharaApproxJet 1).dx =
      (kawaharaApproxJet 2).sub (kawaharaApproxJet 3).tauDt := by
    simp [kawaharaApproxJet, kawQ1, kawQ3, kawP3, JetPoly.dx_def, JetPoly.sub_def,
      JetPoly.neg_def, JetPoly.scale_def, JetPoly.tauDt_def, JetPoly.single_def]
  have hev := congrFun (congrFun (evalJetPoly_sub L T 5 u τ (kawaharaApproxJet 2)
    (kawaharaApproxJet 3).tauDt) t) x
  rw [← h1, evalJetPoly_tauDt] at hev
  dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hev; linarith

/-- Exact satisfaction of `τ ∂_t q̄₄ - ∂_x q̄₀ = -q̄₁` by `kawaharaApproxJet`. -/
theorem evalJetPoly_kawaharaApproxJet_eq_four (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ)
    (τ t : ℝ) (x : AddCircle L) :
    τ * evalJetPoly L T 5 u τ (kawaharaApproxJet 4).dt t x -
      evalJetPoly L T 5 u τ (kawaharaApproxJet 0).dx t x =
      -evalJetPoly L T 5 u τ (kawaharaApproxJet 1) t x := by
  have h0 : (kawaharaApproxJet 0).dx =
      (kawaharaApproxJet 1).add (kawaharaApproxJet 4).tauDt := by
    change (kawQ1.add kawQ4.tauDt).dx = _; simp only [jet_dx_add, jet_dx_tauDt]; rfl
  have hev := congrFun (congrFun (evalJetPoly_add L T 5 u τ (kawaharaApproxJet 1)
    (kawaharaApproxJet 4).tauDt) t) x
  rw [← h0, evalJetPoly_tauDt] at hev
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hev; linarith

/-- Well-prepared initial data `(u₀, ∂_x u₀, ∂_x^2 u₀, ∂_x^3 u₀, ∂_x^4 u₀ - ∂_x^2 u₀)` matching
the `τ = 0` limit of `kawaharaApproxJet`. -/
def kawaharaWellPreparedInit {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ) :
    Fin 5 → AddCircle L → ℝ :=
  ![u₀, spaceWeakDeriv 1 u₀, spaceWeakDeriv 2 u₀, spaceWeakDeriv 3 u₀,
    fun x ↦ spaceWeakDeriv 4 u₀ x - spaceWeakDeriv 2 u₀ x]

theorem kawaharaWellPreparedInit_def {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ) :
    kawaharaWellPreparedInit u₀ = ![u₀, spaceWeakDeriv 1 u₀, spaceWeakDeriv 2 u₀,
      spaceWeakDeriv 3 u₀, fun x ↦ spaceWeakDeriv 4 u₀ x - spaceWeakDeriv 2 u₀ x] := by rfl
@[simp] theorem kawaharaWellPreparedInit_zero {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ) :
    kawaharaWellPreparedInit u₀ 0 = u₀ := by rfl
@[simp] theorem kawaharaWellPreparedInit_one {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ) :
    kawaharaWellPreparedInit u₀ 1 = spaceWeakDeriv 1 u₀ := by rfl
@[simp] theorem kawaharaWellPreparedInit_two {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ) :
    kawaharaWellPreparedInit u₀ 2 = spaceWeakDeriv 2 u₀ := by rfl
@[simp] theorem kawaharaWellPreparedInit_three {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ) :
    kawaharaWellPreparedInit u₀ 3 = spaceWeakDeriv 3 u₀ := by rfl
@[simp] theorem kawaharaWellPreparedInit_four {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ)
    (x : AddCircle L) :
    kawaharaWellPreparedInit u₀ 4 x = spaceWeakDeriv 4 u₀ x - spaceWeakDeriv 2 u₀ x := by rfl

/-- Unmodified derivative initial data `(u₀, ∂_x u₀, ∂_x^2 u₀, ∂_x^3 u₀, ∂_x^4 u₀)`. -/
def kawaharaUnmodifiedInit {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ) :
    Fin 5 → AddCircle L → ℝ :=
  ![u₀, spaceWeakDeriv 1 u₀, spaceWeakDeriv 2 u₀, spaceWeakDeriv 3 u₀, spaceWeakDeriv 4 u₀]

theorem kawaharaUnmodifiedInit_def {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ) :
    kawaharaUnmodifiedInit u₀ = ![u₀, spaceWeakDeriv 1 u₀, spaceWeakDeriv 2 u₀,
      spaceWeakDeriv 3 u₀, spaceWeakDeriv 4 u₀] := by rfl
@[simp] theorem kawaharaUnmodifiedInit_zero {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ) :
    kawaharaUnmodifiedInit u₀ 0 = u₀ := by rfl
@[simp] theorem kawaharaUnmodifiedInit_one {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ) :
    kawaharaUnmodifiedInit u₀ 1 = spaceWeakDeriv 1 u₀ := by rfl
@[simp] theorem kawaharaUnmodifiedInit_two {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ) :
    kawaharaUnmodifiedInit u₀ 2 = spaceWeakDeriv 2 u₀ := by rfl
@[simp] theorem kawaharaUnmodifiedInit_three {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ) :
    kawaharaUnmodifiedInit u₀ 3 = spaceWeakDeriv 3 u₀ := by rfl
@[simp] theorem kawaharaUnmodifiedInit_four {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ) :
    kawaharaUnmodifiedInit u₀ 4 = spaceWeakDeriv 4 u₀ := by rfl

private lemma kawaharaWeights_le_one {τ : ℝ} (hτ : τ ≤ 1) (j : Fin 5) :
    kawaharaWeights τ j ≤ 1 := by
  fin_cases j <;> simp [hτ]

private lemma kawaharaWeights_succ (τ : ℝ) (j : Fin 3) :
    kawaharaWeights τ ⟨j.val + 1, by omega⟩ = τ := by
  fin_cases j <;> simp

private lemma kawaharaWellPreparedInit_eq_evalJetInit_tauZeroPart (L T : ℝ) [Fact (0 < L)]
    (u : ℝ → AddCircle L → ℝ) (u₀ : AddCircle L → ℝ) (τ : ℝ) (j : Fin 5) :
    kawaharaWellPreparedInit u₀ j = evalJetInit L T 5 u u₀ τ (kawaharaApproxJet j).tauZeroPart := by
  rcases lt_or_ge j.val 4 with hj4 | hj4
  · rw [tauZeroPart_kawaharaApproxJet_lt_four hj4, evalJetInit_single_zero_zero, one_smul]
    fin_cases j <;> simp_all
  · have hj_eq : j = 4 := by ext; have := j.isLt; omega
    subst hj_eq; ext x; rw [tauZeroPart_kawaharaApproxJet_four, kawaharaWellPreparedInit_four]
    simp [JetPoly.single_def, JetPoly.sub_def, JetPoly.neg_def, JetPoly.scale_def]; ring

private lemma kawaharaUnmodifiedInit_eq_evalJetInit_tauZeroPart_of_lt_four (L T : ℝ) [Fact (0 < L)]
    (u : ℝ → AddCircle L → ℝ) (u₀ : AddCircle L → ℝ) (τ : ℝ) {j : Fin 5} (hj : j.val < 4) :
    kawaharaUnmodifiedInit u₀ j = evalJetInit L T 5 u u₀ τ (kawaharaApproxJet j).tauZeroPart := by
  rw [tauZeroPart_kawaharaApproxJet_lt_four hj, evalJetInit_single_zero_zero, one_smul]
  fin_cases j <;> simp_all

/-! ### Section 2: Uniform Dafermos relative-energy Grönwall bound -/

private theorem integrable_cutoff_mul_slab_kaw {L T : ℝ} [Fact (0 < L)] {θ : ℝ → ℝ}
    (hθ : IsNonnegTimeCutoff T θ) {g : ℝ × AddCircle L → ℝ}
    (hg : Integrable g ((volume.restrict (Ioo 0 T)).prod volume)) :
    Integrable (fun z : ℝ × AddCircle L ↦ θ z.1 * g z)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
    hθ.contDiff.continuous.continuousOn
  exact hg.bdd_mul (hθ.contDiff.continuous.comp continuous_fst).aestronglyMeasurable
    ((Measure.quasiMeasurePreserving_fst.ae (self_mem_ae_restrict measurableSet_Ioo)).mono
      fun z hz ↦ hM z.1 (Ioo_subset_Icc_self hz))

private theorem integrable_cutoff_top_mul_slab_kaw {L T : ℝ} [Fact (0 < L)] {θ : ℝ → ℝ}
    (hθ : IsNonnegTimeCutoff T θ) {v : ℝ → AddCircle L → ℝ}
    (hv : MemLp (Function.uncurry v) ⊤ ((volume.restrict (Ioo 0 T)).prod volume))
    {g : ℝ × AddCircle L → ℝ} (hg : Integrable g ((volume.restrict (Ioo 0 T)).prod volume)) :
    Integrable (fun z : ℝ × AddCircle L ↦ (θ z.1 * v z.1 z.2) * g z)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  let μP : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T)).prod volume
  have hne : eLpNormEssSup (Function.uncurry v) μP ≠ ⊤ := by
    have h := hv.eLpNorm_ne_top; rwa [eLpNorm_exponent_top hv.aestronglyMeasurable] at h
  have hae : ∀ᵐ z : ℝ × AddCircle L ∂μP,
      ‖Function.uncurry v z‖ ≤ (eLpNormEssSup (Function.uncurry v) μP).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := Function.uncurry v) (μ := μP)] with z hz
    rw [Real.norm_eq_abs, ← ENNReal.toReal_ofReal (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
    exact ENNReal.toReal_mono hne hz
  exact ((integrable_cutoff_mul_slab_kaw hθ hg).bdd_mul hv.aestronglyMeasurable hae).congr
    (.of_forall fun _ ↦ by dsimp [Function.uncurry]; ring)

private lemma abs_add_sub_kaw (a b c d : ℝ) : |a + b + c - d| ≤ |a| + |b| + |c| + |d| := by
  rw [sub_eq_add_neg]
  linarith [abs_add_le (a + b + c) (-d), abs_add_le (a + b) c, abs_add_le a b, abs_neg d]

private lemma kaw_Res0_bound {L T : ℝ} [Fact (0 < L)] {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ} (hu : MemPeriodicWkp L T ⊤ 5 u)
    (hlim : IsGenKawaharaLimitSolution L T f u₀ u) {L_lip : ℝ} (hL_lip : 0 ≤ L_lip)
    (hlip : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z : ℝ × AddCircle L
      ∂((volume.restrict (Ioo 0 T)).prod volume),
        |deriv f (evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2) - deriv f (u z.1 z.2)| ≤
        L_lip * |evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2 - u z.1 z.2|) :
    ∃ B_bx ≥ 0, ∃ C_R ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) 1,
      (∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |evalJetPoly L T 5 u τ (kawaharaApproxJet 0).dx z.1 z.2| ≤ B_bx) ∧
      (∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |evalJetPoly L T 5 u τ (kawaharaApproxJet 0).dt z.1 z.2 +
          deriv f (evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2) *
            evalJetPoly L T 5 u τ (kawaharaApproxJet 0).dx z.1 z.2 -
          evalJetPoly L T 5 u τ (kawaharaApproxJet 4).dx z.1 z.2| ≤ C_R * τ) := by
  have hpde_ae := (isGenKawaharaLimitSolution_iff.1 hlim).2
  have hP_max := maxOrder_kawaharaApproxJet
  obtain ⟨B_bx, hB_bx_nn, hB_bx⟩ := exists_uniform_bound_evalJetPoly hu (hP_max 0).dx
  obtain ⟨B_r0, _, hB_r0⟩ :=
    exists_uniform_bound_evalJetPoly hu ((hP_max 0).tauRemPart.mono (by omega))
  obtain ⟨B_rt, _, hB_rt⟩ := exists_uniform_bound_evalJetPoly hu (hP_max 0).dt.tauRemPart
  obtain ⟨B_rx, _, hB_rx⟩ := exists_uniform_bound_evalJetPoly hu (hP_max 0).dx.tauRemPart
  obtain ⟨B_r4, _, hB_r4⟩ := exists_uniform_bound_evalJetPoly hu (hP_max 4).dx.tauRemPart
  obtain ⟨B_u, _, hB_u⟩ := exists_uniform_bound_evalJetPoly hu
    (JetPoly.maxOrder_single (d := 0) (α := 0) (β := 0) 1 (Nat.zero_le 5))
  obtain ⟨M_df, hM_df⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-B_u) B_u)
    (hf1.continuous_deriv le_rfl).continuousOn
  set B_df : ℝ := max M_df 0; have hB_df_nn : 0 ≤ B_df := le_max_right _ _
  set C_R : ℝ := B_rt + L_lip * B_r0 * B_bx + B_df * B_rx + B_r4
  refine ⟨B_bx, hB_bx_nn, C_R, by positivity, fun τ hτ ↦ ⟨(hB_bx τ hτ).1, ?_⟩⟩
  have hτ_pos : 0 < τ := hτ.1; let ej := evalJetPoly L T 5 u τ
  have ht0 : (kawaharaApproxJet 0).tauZeroPart = JetPoly.single 0 0 0 1 :=
    tauZeroPart_kawaharaApproxJet_lt_four (j := 0) (by decide)
  filter_upwards [hpde_ae, (hB_bx τ hτ).1, (hB_r0 τ hτ).1, (hB_rt τ hτ).1, (hB_rx τ hτ).1,
    (hB_r4 τ hτ).1, (hB_u τ hτ).1, hlip τ hτ] with ⟨t, x⟩ hpde hbx hr0 hrt hrx hr4 hu_bd hlip_z
  have hu_abs : |u t x| ≤ B_u := by simpa [JetPoly.single_def] using hu_bd
  have hdf_u : |deriv f (u t x)| ≤ B_df :=
    (Real.norm_eq_abs _ ▸ hM_df (u t x) (abs_le.1 hu_abs)).trans (le_max_left _ _)
  have hd_q0 : ej (kawaharaApproxJet 0) t x - u t x =
      τ * ej (kawaharaApproxJet 0).tauRemPart t x := by
    have hd := congrFun (congrFun (evalJetPoly_decomp_tauZero L T 5 u τ (kawaharaApproxJet 0)) t) x
    rw [ht0] at hd; simp [JetPoly.single_def] at hd; linarith
  have hd_q0t : ej (kawaharaApproxJet 0).dt t x = weakPartial L T ⊤ 5 1 0 u t x +
      τ * ej ((kawaharaApproxJet 0).dt).tauRemPart t x := by
    simpa [jet_tauZeroPart_dt, ht0, JetPoly.single_def] using
      congrFun (congrFun (evalJetPoly_decomp_tauZero L T 5 u τ (kawaharaApproxJet 0).dt) t) x
  have hd_q0x : ej (kawaharaApproxJet 0).dx t x = weakPartial L T ⊤ 5 0 1 u t x +
      τ * ej ((kawaharaApproxJet 0).dx).tauRemPart t x := by
    simpa [jet_tauZeroPart_dx, ht0, JetPoly.single_def] using
      congrFun (congrFun (evalJetPoly_decomp_tauZero L T 5 u τ (kawaharaApproxJet 0).dx) t) x
  have hd_q4x : ej (kawaharaApproxJet 4).dx t x =
      (weakPartial L T ⊤ 5 0 5 u t x - weakPartial L T ⊤ 5 0 3 u t x) +
        τ * ej ((kawaharaApproxJet 4).dx).tauRemPart t x := by
    have hd := congrFun (congrFun
      (evalJetPoly_decomp_tauZero L T 5 u τ (kawaharaApproxJet 4).dx) t) x
    rw [jet_tauZeroPart_dx, tauZeroPart_kawaharaApproxJet_four, jet_dx_sub] at hd
    simp only [JetPoly.single_def, JetPoly.dx_cons, JetPoly.dx_nil, evalJetPoly_sub,
      evalJetPoly_cons, evalJetPoly_nil, add_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, pow_zero, mul_one, one_mul] at hd
    exact hd
  have hRes_eq : ej (kawaharaApproxJet 0).dt t x + deriv f (ej (kawaharaApproxJet 0) t x) *
      ej (kawaharaApproxJet 0).dx t x - ej (kawaharaApproxJet 4).dx t x =
      τ * ej ((kawaharaApproxJet 0).dt).tauRemPart t x +
      (deriv f (ej (kawaharaApproxJet 0) t x) - deriv f (u t x)) * ej (kawaharaApproxJet 0).dx t x +
      τ * (deriv f (u t x) * ej ((kawaharaApproxJet 0).dx).tauRemPart t x) -
      τ * ej ((kawaharaApproxJet 4).dx).tauRemPart t x := by
    rw [show deriv f (ej (kawaharaApproxJet 0) t x) * ej (kawaharaApproxJet 0).dx t x =
      (deriv f (ej (kawaharaApproxJet 0) t x) - deriv f (u t x)) * ej (kawaharaApproxJet 0).dx t x +
        deriv f (u t x) * ej (kawaharaApproxJet 0).dx t x by ring, hd_q0t, hd_q0x, hd_q4x]
    linarith
  have hlip_tau : |deriv f (ej (kawaharaApproxJet 0) t x) - deriv f (u t x)| ≤
      L_lip * B_r0 * τ := hlip_z.trans <| by
    rw [hd_q0, abs_mul, abs_of_pos hτ_pos]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr0 hτ_pos.le) hL_lip]
  have h1 : |τ * ej ((kawaharaApproxJet 0).dt).tauRemPart t x| ≤ B_rt * τ := by
    rw [abs_mul, abs_of_pos hτ_pos, mul_comm]; exact mul_le_mul_of_nonneg_right hrt hτ_pos.le
  have h2 : |(deriv f (ej (kawaharaApproxJet 0) t x) - deriv f (u t x)) *
      ej (kawaharaApproxJet 0).dx t x| ≤ L_lip * B_r0 * B_bx * τ := by
    rw [abs_mul]; exact (mul_le_mul hlip_tau hbx (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h3 : |τ * (deriv f (u t x) * ej ((kawaharaApproxJet 0).dx).tauRemPart t x)| ≤
      B_df * B_rx * τ := by
    rw [abs_mul, abs_mul, abs_of_pos hτ_pos]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hdf_u hrx (abs_nonneg _) hB_df_nn)
      hτ_pos.le).trans_eq (by ring)
  have h4 : |τ * ej ((kawaharaApproxJet 4).dx).tauRemPart t x| ≤ B_r4 * τ := by
    rw [abs_mul, abs_of_pos hτ_pos, mul_comm]; exact mul_le_mul_of_nonneg_right hr4 hτ_pos.le
  dsimp only; rw [hRes_eq]; dsimp only [C_R]; linarith [abs_add_sub_kaw
    (τ * ej ((kawaharaApproxJet 0).dt).tauRemPart t x)
    ((deriv f (ej (kawaharaApproxJet 0) t x) - deriv f (u t x)) * ej (kawaharaApproxJet 0).dx t x)
    (τ * (deriv f (u t x) * ej ((kawaharaApproxJet 0).dx).tauRemPart t x))
    (τ * ej ((kawaharaApproxJet 4).dx).tauRemPart t x)]

/-- Uniform Dafermos relative-energy Grönwall bound for `IsGenKawaharaEntropySolution` against
`kawaharaApproxJet` under quadratic Taylor and local Lipschitz-derivative bounds on `f`. -/
theorem kawahara_relEntropy_bound {L T : ℝ} [hL : Fact (0 < L)] {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hT : 0 < T) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ 5 u) (hu₀ : MemPeriodicSpaceWkp L ⊤ 5 u₀)
    (hlim : IsGenKawaharaLimitSolution L T f u₀ u)
    {qInit : ℝ → Fin 5 → AddCircle L → ℝ} {q : ℝ → Fin 5 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ ∈ Ioc (0 : ℝ) 1, IsGenKawaharaEntropySolution L T f τ (qInit τ) (q τ))
    {M_tay L_lip : ℝ} (hM_tay : 0 ≤ M_tay) (hL_lip : 0 ≤ L_lip)
    (htaylor : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z : ℝ × AddCircle L
      ∂((volume.restrict (Ioo 0 T)).prod volume),
        |f (q τ 0 z.1 z.2) - f (evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2) -
          deriv f (evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2) *
            (q τ 0 z.1 z.2 - evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2)| ≤
        M_tay * (q τ 0 z.1 z.2 - evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2) ^ 2)
    (hlip : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z : ℝ × AddCircle L
      ∂((volume.restrict (Ioo 0 T)).prod volume),
        |deriv f (evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2) - deriv f (u z.1 z.2)| ≤
        L_lip * |evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2 - u z.1 z.2|) :
    ∃ C_res ≥ 0, ∃ K ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      weightedRelEntropySpatial (kawaharaWeights τ) (q τ)
        (fun j ↦ evalJetPoly L T 5 u τ (kawaharaApproxJet j)) t ≤
      (weightedRelEntropyInit (kawaharaWeights τ) (qInit τ)
        (fun j ↦ evalJetInit L T 5 u u₀ τ (kawaharaApproxJet j)) + C_res * τ ^ 2) *
        Real.exp (K * T) := by
  have hL_pos : 0 < L := hL.out; have := isFiniteMeasure_prod_slab L T
  let μP : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T)).prod volume
  have htr := (isGenKawaharaLimitSolution_iff.1 hlim).1; have hP_max := maxOrder_kawaharaApproxJet
  obtain ⟨B_bx, hB_bx_nn, C_R, hC_R_nn, hB_res⟩ := kaw_Res0_bound hf1 hu hlim hL_lip hlip
  set C_res : ℝ := T * ((L / 2) * C_R ^ 2); set K : ℝ := 2 * M_tay * B_bx + 1
  refine ⟨C_res, by positivity, K, by positivity, fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := hτ.1; let w := kawaharaWeights τ
  have hw_nn := kawaharaWeights_nonneg hτ_pos.le
  let qBar := fun j : Fin 5 ↦ evalJetPoly L T 5 u τ (kawaharaApproxJet j)
  let qBart := fun j : Fin 5 ↦ evalJetPoly L T 5 u τ (kawaharaApproxJet j).dt
  let qBarx := fun j : Fin 5 ↦ evalJetPoly L T 5 u τ (kawaharaApproxJet j).dx
  have hqBar_bst (j : Fin 5) := isBoundedSmoothApproxTestField_evalJetPoly hT (by omega) hu hu₀
    htr τ (hP_max j)
  have hqτ := isGenKawaharaEntropySolution_iff.1 (hq τ hτ)
  let Res0 : ℝ → AddCircle L → ℝ := fun t x ↦
    qBart 0 t x + deriv f (qBar 0 t x) * qBarx 0 t x - qBarx 4 t x
  obtain ⟨hbx_ae, hRes0_ae⟩ := hB_res τ hτ
  let g_const : ℝ := (L / 2) * (C_R * τ) ^ 2
  have hfq0_int : Integrable (fun z : ℝ × AddCircle L ↦ f (q τ 0 z.1 z.2)) μP :=
    ((hqτ.integrable_flux 0).add (hqτ.memLinfL2 4).integrable_prod).congr
      (.of_forall fun _ ↦ by simp)
  have hflux_diss : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      (∫ t in Ioo 0 T, θ t * ∫ _ : AddCircle L, (0 : ℝ)) -
      (∑ j : Fin 5, w j * ∫ t in Ioo 0 T, ∫ x,
        ((θ t * qBart j t x) * q τ j t x +
          (θ t * qBarx j t x) * kawaharaFlux f τ j (fun i ↦ q τ i t x) +
          (θ t * qBar j t x) * kawaharaSource τ j (fun i ↦ q τ i t x))) +
      (∑ j : Fin 5, w j * ∫ t in Ioo 0 T, θ t * ∫ x, qBar j t x * qBart j t x) ≤
        ∫ t in Ioo 0 T, θ t * (K * weightedRelEntropySpatial w (q τ) qBar t + g_const) := by
    intro θ hθ
    have icut {g : ℝ × AddCircle L → ℝ} (hg : Integrable g μP) :=
      integrable_cutoff_mul_slab_kaw hθ hg
    have itop {v : ℝ → AddCircle L → ℝ} {g : ℝ × AddCircle L → ℝ}
        (hv : MemLp (Function.uncurry v) ⊤ μP) (hg : Integrable g μP) :=
      integrable_cutoff_top_mul_slab_kaw hθ hv hg
    let mTerm (j : Fin 5) (z : ℝ × AddCircle L) : ℝ :=
      (θ z.1 * qBart j z.1 z.2) * q τ j z.1 z.2 +
        (θ z.1 * qBarx j z.1 z.2) * kawaharaFlux f τ j (fun i ↦ q τ i z.1 z.2) +
        (θ z.1 * qBar j z.1 z.2) * kawaharaSource τ j (fun i ↦ q τ i z.1 z.2)
    have hi_mid (j : Fin 5) : Integrable (mTerm j) μP :=
      (((itop (hqBar_bst j).memLp_top_timeDeriv (hqτ.memLinfL2 j).integrable_prod).add
        (itop (hqBar_bst j).memLp_top_spaceDeriv (hqτ.integrable_flux j))).add
        (itop (hqBar_bst j).memLp_top_val (hqτ.integrable_source j))).congr (.of_forall fun _ ↦ rfl)
    have hi_bar (j : Fin 5) : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (qBar j z.1 z.2 * qBart j z.1 z.2)) μP :=
      (itop (hqBar_bst j).memLp_top_val
        ((hqBar_bst j).toIsSmoothApproxTestField.memLp_timeDeriv.integrable one_le_two)).congr
        (.of_forall fun _ ↦ by dsimp [Function.uncurry]; ring)
    have hi_mid_sum := integrable_finsetSum Finset.univ fun j _ ↦ (hi_mid j).const_mul (w j)
    have hi_neg : Integrable (fun z : ℝ × AddCircle L ↦ -(∑ j, w j * mTerm j z)) μP :=
      hi_mid_sum.neg
    have hi_bar_sum := integrable_finsetSum Finset.univ fun j _ ↦ (hi_bar j).const_mul (w j)
    have heq_D : (∫ t in Ioo 0 T, θ t * ∫ _ : AddCircle L, (0 : ℝ)) = 0 := by simp
    have heq_mid : (∑ j : Fin 5, w j * ∫ t in Ioo 0 T, ∫ x, mTerm j (t, x)) =
        ∫ z, (∑ j : Fin 5, w j * mTerm j z) ∂μP := by
      rw [integral_finsetSum _ fun j _ ↦ (hi_mid j).const_mul (w j)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul, (integral_prod _ (hi_mid j)).symm]
    have heq_bar : (∑ j : Fin 5, w j * ∫ t in Ioo 0 T, θ t * ∫ x, qBar j t x * qBart j t x) =
        ∫ z, (∑ j : Fin 5, w j * (θ z.1 * (qBar j z.1 z.2 * qBart j z.1 z.2))) ∂μP := by
      rw [integral_finsetSum _ fun j _ ↦ (hi_bar j).const_mul (w j)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul]; congr 1
        simp_rw [← integral_const_mul]; exact (integral_prod _ (hi_bar j)).symm
    change (∫ t in Ioo 0 T, θ t * ∫ _ : AddCircle L, (0 : ℝ)) -
        (∑ j : Fin 5, w j * ∫ t in Ioo 0 T, ∫ x, mTerm j (t, x)) +
        (∑ j : Fin 5, w j * ∫ t in Ioo 0 T, θ t * ∫ x, qBar j t x * qBart j t x) ≤ _
    rw [heq_D, zero_sub, heq_mid, heq_bar, ← integral_neg, ← integral_add hi_neg hi_bar_sum]
    let f_s1 := fun z : ℝ × AddCircle L ↦
      ((θ z.1 * (deriv f (qBar 0 z.1 z.2) * qBarx 0 z.1 z.2)) * q τ 0 z.1 z.2 -
        (θ z.1 * qBarx 0 z.1 z.2) * f (q τ 0 z.1 z.2)) -
      θ z.1 * (qBar 0 z.1 z.2 * (deriv f (qBar 0 z.1 z.2) * qBarx 0 z.1 z.2))
    let f_ibp04 := fun z : ℝ × AddCircle L ↦
      θ z.1 * (qBar 0 z.1 z.2 * qBarx 4 z.1 z.2 + qBarx 0 z.1 z.2 * qBar 4 z.1 z.2)
    let f_ibp13 := fun z : ℝ × AddCircle L ↦
      -θ z.1 * (qBar 1 z.1 z.2 * qBarx 3 z.1 z.2 + qBarx 1 z.1 z.2 * qBar 3 z.1 z.2)
    let f_ibp12 := fun z : ℝ × AddCircle L ↦
      θ z.1 * (qBar 1 z.1 z.2 * qBarx 1 z.1 z.2) + θ z.1 * (qBar 2 z.1 z.2 * qBarx 2 z.1 z.2)
    let f_rem := fun z : ℝ × AddCircle L ↦
      -θ z.1 * (Res0 z.1 z.2 * (q τ 0 z.1 z.2 - qBar 0 z.1 z.2))
    have hdf_top : MemLp (Function.uncurry fun t x ↦ deriv f (qBar 0 t x) * qBarx 0 t x) ⊤ μP := by
      have : ENNReal.HolderTriple (⊤ : ℝ≥0∞) ⊤ ⊤ := ⟨by simp⟩
      obtain ⟨R0, _, hae0⟩ := exists_uniform_bound_evalJetPoly hu ((hP_max 0).mono (by omega))
      obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R0) R0)
        (hf1.continuous_deriv le_rfl).continuousOn
      exact ((memLp_top_of_bound ((hf1.continuous_deriv le_rfl).comp_aestronglyMeasurable
          (hqBar_bst 0).memLp_top_val.aestronglyMeasurable) M0
          ((hae0 τ hτ).1.mono fun z hz ↦ hM0 _ (abs_le.1 hz))).mul
        (hqBar_bst 0).memLp_top_spaceDeriv).ae_eq (.of_forall fun _ ↦ rfl)
    have hi_s1a := itop hdf_top (hqτ.memLinfL2 0).integrable_prod
    have hi_s1b := itop (hqBar_bst 0).memLp_top_spaceDeriv hfq0_int
    have hi_s1c : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (qBar 0 z.1 z.2 * (deriv f (qBar 0 z.1 z.2) * qBarx 0 z.1 z.2))) μP :=
      (itop hdf_top ((hqBar_bst 0).toIsSmoothApproxTestField.memLp_val.integrable one_le_two)).congr
        (.of_forall fun _ ↦ by dsimp [qBar, Function.uncurry]; ring)
    have hi_s1 : Integrable f_s1 μP := (hi_s1a.sub hi_s1b).sub hi_s1c
    have hi_ibp04 : Integrable f_ibp04 μP :=
      (((itop (hqBar_bst 0).memLp_top_val
          ((hqBar_bst 4).toIsSmoothApproxTestField.memLp_spaceDeriv.integrable one_le_two)).add
        (itop (hqBar_bst 0).memLp_top_spaceDeriv
          ((hqBar_bst 4).toIsSmoothApproxTestField.memLp_val.integrable one_le_two))).congr
        (.of_forall fun _ ↦ by dsimp [f_ibp04, qBar, qBarx, Function.uncurry]; ring))
    have hi_ibp13 : Integrable f_ibp13 μP :=
      ((((itop (hqBar_bst 1).memLp_top_val
          ((hqBar_bst 3).toIsSmoothApproxTestField.memLp_spaceDeriv.integrable one_le_two)).add
        (itop (hqBar_bst 1).memLp_top_spaceDeriv
          ((hqBar_bst 3).toIsSmoothApproxTestField.memLp_val.integrable one_le_two))).neg).congr
        (.of_forall fun _ ↦ by dsimp [f_ibp13, qBar, qBarx, Function.uncurry]; ring))
    have hi_ibp11 : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (qBar 1 z.1 z.2 * qBarx 1 z.1 z.2)) μP :=
      (itop (hqBar_bst 1).memLp_top_val
        ((hqBar_bst 1).toIsSmoothApproxTestField.memLp_spaceDeriv.integrable one_le_two)).congr
        (.of_forall fun _ ↦ by dsimp [qBar, qBarx, Function.uncurry]; ring)
    have hi_ibp22 : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (qBar 2 z.1 z.2 * qBarx 2 z.1 z.2)) μP :=
      (itop (hqBar_bst 2).memLp_top_val
        ((hqBar_bst 2).toIsSmoothApproxTestField.memLp_spaceDeriv.integrable one_le_two)).congr
        (.of_forall fun _ ↦ by dsimp [qBar, qBarx, Function.uncurry]; ring)
    have hi_ibp12 : Integrable f_ibp12 μP := hi_ibp11.add hi_ibp22
    have hi_ibp : Integrable (f_ibp04 + (f_ibp13 + f_ibp12)) μP :=
      hi_ibp04.add (hi_ibp13.add hi_ibp12)
    have hpt_decomp (z : ℝ × AddCircle L) :
        -(∑ j : Fin 5, w j * mTerm j z) +
          (∑ j : Fin 5, w j * (θ z.1 * (qBar j z.1 z.2 * qBart j z.1 z.2))) =
        (f_s1 + (f_ibp04 + (f_ibp13 + f_ibp12))) z + f_rem z := by
      rcases z with ⟨t, x⟩; have hτ_ne : τ ≠ 0 := hτ_pos.ne'
      have hb1 : τ * qBart 1 t x = qBarx 1 t x - qBarx 3 t x + qBar 4 t x := by
        linarith [evalJetPoly_kawaharaApproxJet_eq_one L T u τ t x]
      have hb2 : τ * qBart 2 t x = qBarx 2 t x - qBar 3 t x := by
        linarith [evalJetPoly_kawaharaApproxJet_eq_two L T u τ t x]
      have hb3 : τ * qBart 3 t x = -qBarx 1 t x + qBar 2 t x := by
        linarith [evalJetPoly_kawaharaApproxJet_eq_three L T u τ t x]
      have hb4 : τ * qBart 4 t x = qBarx 0 t x - qBar 1 t x := by
        linarith [evalJetPoly_kawaharaApproxJet_eq_four L T u τ t x]
      have hb0 : qBart 0 t x =
          -deriv f (qBar 0 t x) * qBarx 0 t x + qBarx 4 t x + Res0 t x := by
        dsimp [Res0]; ring
      simp only [Pi.add_apply, Fin.sum_univ_five, mTerm, w, kawaharaWeights_zero,
        kawaharaWeights_one, kawaharaWeights_two, kawaharaWeights_three, kawaharaWeights_four,
        kawaharaFlux_zero, kawaharaFlux_one, kawaharaFlux_two, kawaharaFlux_three,
        kawaharaFlux_four, kawaharaSource_zero, kawaharaSource_one, kawaharaSource_two,
        kawaharaSource_three, kawaharaSource_four, f_s1, f_ibp04, f_ibp13, f_ibp12, f_rem]
      have hFp (a b : ℝ) : τ * (θ t * a * (τ⁻¹ * b)) = θ t * a * b := by field_simp
      have hFn (a b : ℝ) : τ * (θ t * a * (-τ⁻¹ * b)) = -θ t * a * b := by field_simp
      have hF1 (a b c : ℝ) : τ * (θ t * a * (-τ⁻¹ * b + τ⁻¹ * c)) = θ t * a * (-b + c) := by
        field_simp
      linear_combination -(θ t * (q τ 0 t x - qBar 0 t x)) * hb0 -
        (θ t * (q τ 1 t x - qBar 1 t x)) * hb1 - (θ t * (q τ 2 t x - qBar 2 t x)) * hb2 -
        (θ t * (q τ 3 t x - qBar 3 t x)) * hb3 - (θ t * (q τ 4 t x - qBar 4 t x)) * hb4 -
        hF1 (qBarx 1 t x) (q τ 1 t x) (q τ 3 t x) - hFp (qBar 1 t x) (q τ 4 t x) -
        hFn (qBarx 2 t x) (q τ 2 t x) - hFn (qBar 2 t x) (q τ 3 t x) -
        hFp (qBarx 3 t x) (q τ 1 t x) - hFp (qBar 3 t x) (q τ 2 t x) -
        hFn (qBarx 4 t x) (q τ 0 t x) - hFn (qBar 4 t x) (q τ 1 t x)
    have hi_rem : Integrable f_rem μP :=
      ((hi_neg.add hi_bar_sum).congr (.of_forall hpt_decomp)).sub
        (hi_s1.add hi_ibp) |>.congr (.of_forall fun _ ↦ by dsimp; ring)
    rw [integral_congr_ae (.of_forall hpt_decomp), integral_add (hi_s1.add hi_ibp) hi_rem,
      show (f_s1 + (f_ibp04 + (f_ibp13 + f_ibp12))) =
        fun a ↦ f_s1 a + (f_ibp04 + (f_ibp13 + f_ibp12)) a from rfl,
      integral_add hi_s1 hi_ibp]
    have hibp_eq : ∫ z, (f_ibp04 + (f_ibp13 + f_ibp12)) z ∂μP = 0 := by
      have h04 : ∫ z, f_ibp04 z ∂μP = 0 := by
        rw [integral_prod _ hi_ibp04]; simp_rw [f_ibp04, integral_const_mul]
        exact (hqBar_bst 0).toIsSmoothApproxTestField.time_cutoff_space_ibp hT
          (hqBar_bst 4).toIsSmoothApproxTestField hθ
      have h13 : ∫ z, f_ibp13 z ∂μP = 0 := by
        have h := (hqBar_bst 1).toIsSmoothApproxTestField.time_cutoff_space_ibp hT
          (hqBar_bst 3).toIsSmoothApproxTestField hθ
        have hi_pos : Integrable (fun z : ℝ × AddCircle L ↦
            θ z.1 * (qBar 1 z.1 z.2 * qBarx 3 z.1 z.2 + qBarx 1 z.1 z.2 * qBar 3 z.1 z.2)) μP :=
          hi_ibp13.neg.congr (.of_forall fun _ ↦ by dsimp [f_ibp13]; ring)
        rw [show f_ibp13 = fun z ↦ -(θ z.1 * (qBar 1 z.1 z.2 * qBarx 3 z.1 z.2 +
            qBarx 1 z.1 z.2 * qBar 3 z.1 z.2)) by ext; dsimp [f_ibp13]; ring,
          integral_neg, integral_prod _ hi_pos]; simp_rw [integral_const_mul]; rw [h, neg_zero]
      have h11 : ∫ z, θ z.1 * (qBar 1 z.1 z.2 * qBarx 1 z.1 z.2) ∂μP = 0 := by
        rw [integral_prod _ hi_ibp11]; simp_rw [integral_const_mul]
        exact (hqBar_bst 1).toIsSmoothApproxTestField.time_cutoff_space_self_ibp hT hθ
      have h22 : ∫ z, θ z.1 * (qBar 2 z.1 z.2 * qBarx 2 z.1 z.2) ∂μP = 0 := by
        rw [integral_prod _ hi_ibp22]; simp_rw [integral_const_mul]
        exact (hqBar_bst 2).toIsSmoothApproxTestField.time_cutoff_space_self_ibp hT hθ
      rw [show (f_ibp04 + (f_ibp13 + f_ibp12)) =
          fun a ↦ f_ibp04 a + (f_ibp13 + f_ibp12) a from rfl,
        integral_add hi_ibp04 (hi_ibp13.add hi_ibp12),
        show (f_ibp13 + f_ibp12) = fun a ↦ f_ibp13 a + f_ibp12 a from rfl,
        integral_add hi_ibp13 hi_ibp12, integral_add hi_ibp11 hi_ibp22, h04, h13, h11, h22]
      ring
    rw [hibp_eq, add_zero]
    have hi_q0_sq := ((hqτ.memLinfL2 0).memLp_two_prod.sub
      (hqBar_bst 0).toIsSmoothApproxTestField.memLp_val).integrable_sq
    have hi_r1 : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (M_tay * B_bx * (q τ 0 z.1 z.2 - qBar 0 z.1 z.2) ^ 2)) μP :=
      (icut (hi_q0_sq.const_mul (M_tay * B_bx))).congr (.of_forall fun _ ↦ rfl)
    have hi_r2 : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * ((1 / 2 : ℝ) * (q τ 0 z.1 z.2 - qBar 0 z.1 z.2) ^ 2 +
          (1 / 2 : ℝ) * (C_R * τ) ^ 2)) μP :=
      (icut ((hi_q0_sq.const_mul (1 / 2 : ℝ)).add
        (integrable_const ((1 / 2 : ℝ) * (C_R * τ) ^ 2)))).congr (.of_forall fun _ ↦ rfl)
    have hs1_le : ∫ z, f_s1 z ∂μP ≤ ∫ z, θ z.1 *
        (M_tay * B_bx * (q τ 0 z.1 z.2 - qBar 0 z.1 z.2) ^ 2) ∂μP := by
      have h := time_cutoff_relative_scalar_flux_le hT hM_tay hB_bx_nn hf1
        (hqτ.memLinfL2 0).memLp_two_prod hfq0_int (hqBar_bst 0) hbx_ae (htaylor τ hτ) hθ
      have hi_s1ab : Integrable (fun z : ℝ × AddCircle L ↦
          (θ z.1 * (deriv f (qBar 0 z.1 z.2) * qBarx 0 z.1 z.2)) * q τ 0 z.1 z.2 -
            (θ z.1 * qBarx 0 z.1 z.2) * f (q τ 0 z.1 z.2)) μP :=
        (hi_s1a.sub hi_s1b).congr (.of_forall fun _ ↦ rfl)
      rw [show f_s1 = fun z ↦
          ((θ z.1 * (deriv f (qBar 0 z.1 z.2) * qBarx 0 z.1 z.2)) * q τ 0 z.1 z.2 -
            (θ z.1 * qBarx 0 z.1 z.2) * f (q τ 0 z.1 z.2)) -
          θ z.1 * (qBar 0 z.1 z.2 * (deriv f (qBar 0 z.1 z.2) * qBarx 0 z.1 z.2)) from rfl,
        integral_sub hi_s1ab hi_s1c, integral_prod _ hi_s1ab, integral_prod _ hi_s1c,
        integral_prod _ hi_r1]
      dsimp only [qBar, qBarx] at *; simp_rw [integral_const_mul] at h ⊢; exact h
    have hrem_le : ∫ z, f_rem z ∂μP ≤ ∫ z, θ z.1 *
        ((1 / 2 : ℝ) * (q τ 0 z.1 z.2 - qBar 0 z.1 z.2) ^ 2 +
          (1 / 2 : ℝ) * (C_R * τ) ^ 2) ∂μP := by
      refine integral_mono_ae hi_rem hi_r2 (hRes0_ae.mono fun ⟨t, x⟩ hR ↦ ?_)
      dsimp only [f_rem]
      have h_in : -(Res0 t x * (q τ 0 t x - qBar 0 t x)) ≤
          (1 / 2 : ℝ) * (q τ 0 t x - qBar 0 t x) ^ 2 + (1 / 2 : ℝ) * (C_R * τ) ^ 2 := by
        nlinarith [abs_le.1 hR, mul_nonneg hC_R_nn hτ_pos.le,
          sq_nonneg (Res0 t x + (q τ 0 t x - qBar 0 t x))]
      linarith [mul_le_mul_of_nonneg_left h_in (hθ.nonneg t)]
    have hi_rel1 : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (K * weightedRelEntropyDensity w (fun i ↦ q τ i z.1 z.2)
          (fun i ↦ qBar i z.1 z.2))) μP :=
      (icut ((integrable_finsetSum Finset.univ fun j _ ↦
        (((hqτ.memLinfL2 j).memLp_two_prod.sub
          (hqBar_bst j).toIsSmoothApproxTestField.memLp_val).integrable_sq).const_mul
          (w j / 2)).const_mul K)).congr
        (.of_forall fun _ ↦ by simp [weightedRelEntropyDensity_apply, qBar, Function.uncurry])
    have hi_rel2 : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * ((1 / 2 : ℝ) * (C_R * τ) ^ 2)) μP :=
      (icut (integrable_const ((1 / 2 : ℝ) * (C_R * τ) ^ 2))).congr (.of_forall fun _ ↦ rfl)
    have hrhs_eq : ∫ z, (θ z.1 * (K * weightedRelEntropyDensity w (fun i ↦ q τ i z.1 z.2)
          (fun i ↦ qBar i z.1 z.2)) + θ z.1 * ((1 / 2 : ℝ) * (C_R * τ) ^ 2)) ∂μP =
        ∫ t in Ioo 0 T, θ t * (K * weightedRelEntropySpatial w (q τ) qBar t + g_const) := by
      have h_int_vol : (∫ _ : AddCircle L, (1 / 2 : ℝ) * (C_R * τ) ^ 2) = g_const := by
        simp [g_const, Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal hL_pos.le]; ring
      have hi_t1 : Integrable (fun t : ℝ ↦ θ t * (K * weightedRelEntropySpatial w (q τ) qBar t))
          (volume.restrict (Ioo 0 T)) :=
        hi_rel1.integral_prod_left.congr (.of_forall fun t ↦ by
          dsimp only; simp_rw [integral_const_mul, weightedRelEntropySpatial_def])
      have hi_t2 : Integrable (fun t : ℝ ↦ θ t * g_const) (volume.restrict (Ioo 0 T)) :=
        hi_rel2.integral_prod_left.congr (.of_forall fun t ↦ by
          dsimp only; rw [integral_const_mul, h_int_vol])
      rw [integral_add hi_rel1 hi_rel2, integral_prod _ hi_rel1, integral_prod _ hi_rel2]
      simp_rw [mul_add]; rw [integral_add hi_t1 hi_t2]
      congr 1
      · exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          simp_rw [integral_const_mul, weightedRelEntropySpatial_def]
      · exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          rw [integral_const_mul, h_int_vol]
    rw [← hrhs_eq]
    refine (add_le_add hs1_le hrem_le).trans ?_
    rw [← integral_add hi_r1 hi_r2]
    refine integral_mono (hi_r1.add hi_r2) (hi_rel1.add hi_rel2) fun ⟨t, x⟩ ↦ ?_
    dsimp only [Pi.add_apply]; rw [← mul_add (θ t), ← mul_add (θ t)]
    refine mul_le_mul_of_nonneg_left ?_ (hθ.nonneg t)
    have hw0 : (1 / 2 : ℝ) * (q τ 0 t x - qBar 0 t x) ^ 2 ≤
        weightedRelEntropyDensity w (fun i ↦ q τ i t x) (fun i ↦ qBar i t x) := by
      simpa [w, weightedRelEntropyDensity_apply] using Finset.single_le_sum
        (f := fun i : Fin 5 ↦ (w i / 2) * (q τ i t x - qBar i t x) ^ 2)
        (fun i _ ↦ mul_nonneg (div_nonneg (hw_nn i) zero_le_two) (sq_nonneg _))
        (Finset.mem_univ (0 : Fin 5))
    dsimp only [K]; nlinarith [mul_nonneg hM_tay hB_bx_nn]
  have hgron := weightedRelEntropy_gronwall_of_bounded hT (by positivity) w hw_nn hqτ hqBar_bst
    (integrable_const g_const) (fun _ _ ↦ by positivity) hflux_diss
  rwa [show ∫ _ in Ioo 0 T, g_const = C_res * τ ^ 2 by
    simp [g_const, C_res, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hT.le]; ring]
    at hgron

/-! ### Section 3: Sharp `O(τ)` well-prepared and `O(√τ)` unmodified convergence theorems -/

/-- Core `O(τ)` convergence theorem for `IsGenKawaharaEntropySolution` initialized at
`kawaharaWellPreparedInit u₀` across all five components under Taylor and Lipschitz bounds. -/
theorem convergence_gen_kawahara_wellPrepared_of_taylor_bound {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ 5 u) (hu₀ : MemPeriodicSpaceWkp L ⊤ 5 u₀)
    (hlim : IsGenKawaharaLimitSolution L T f u₀ u) {q : ℝ → Fin 5 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsGenKawaharaEntropySolution L T f τ (kawaharaWellPreparedInit u₀) (q τ))
    {M_tay L_lip : ℝ} (hM_tay : 0 ≤ M_tay) (hL_lip : 0 ≤ L_lip)
    (htaylor : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z : ℝ × AddCircle L
      ∂((volume.restrict (Ioo 0 T)).prod volume),
        |f (q τ 0 z.1 z.2) - f (evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2) -
          deriv f (evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2) *
            (q τ 0 z.1 z.2 - evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2)| ≤
        M_tay * (q τ 0 z.1 z.2 - evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2) ^ 2)
    (hlip : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z : ℝ × AddCircle L
      ∂((volume.restrict (Ioo 0 T)).prod volume),
        |deriv f (evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2) - deriv f (u z.1 z.2)| ≤
        L_lip * |evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2 - u z.1 z.2|) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        (∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
          weakPartial L T ⊤ 5 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x)) +
        Real.sqrt τ * linfL2Norm T (fun t x ↦
          (weakPartial L T ⊤ 5 0 4 u t x - weakPartial L T ⊤ 5 0 2 u t x) - q τ 4 t x)) id := by
  have htr := (isGenKawaharaLimitSolution_iff.1 hlim).1
  obtain ⟨C_res, hC_res_nn, K, hK_nn, hrel⟩ := kawahara_relEntropy_bound hf1 hT hu hu₀ hlim
    (qInit := fun _ ↦ kawaharaWellPreparedInit u₀) (fun τ hτ ↦ hq τ hτ.1) hM_tay hL_lip htaylor hlip
  choose Cj hCj_nn hCj_bd using fun j : Fin 5 ↦
    exists_tau_error_bound_evalJetPoly hT (by omega) hu hu₀ (maxOrder_kawaharaApproxJet j)
  set C_init : ℝ := ∑ j : Fin 5, (1 / 2 : ℝ) * (Cj j) ^ 2
  set C_E : ℝ := (C_init + C_res) * Real.exp (K * T); have hC_E_nn : 0 ≤ C_E := by positivity
  set C_tot : ℝ := (∑ j : Fin 5, Cj j) + 5 * Real.sqrt (2 * C_E)
  have hC_tot_nn : 0 ≤ C_tot := add_nonneg (Finset.sum_nonneg fun j _ ↦ hCj_nn j) (by positivity)
  refine isBigO_id_nhdsWithin_Ioi_of_le ⟨C_tot, hC_tot_nn, 1, one_pos, fun τ ⟨hτ_pos, hτ1⟩ ↦ ?_⟩
  have hτ : τ ∈ Ioc (0 : ℝ) 1 := ⟨hτ_pos, hτ1.le⟩
  have hqτ := isGenKawaharaEntropySolution_iff.1 (hq τ hτ_pos); let eji := evalJetInit L T 5 u u₀ τ
  refine ⟨add_nonneg (add_nonneg (linfL2Norm_nonneg _ _)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (linfL2Norm_nonneg _ _)))
    (mul_nonneg (Real.sqrt_nonneg _) (linfL2Norm_nonneg _ _)), ?_⟩
  have hqInit_eq (j : Fin 5) : kawaharaWellPreparedInit u₀ j =
      eji (kawaharaApproxJet j).tauZeroPart :=
    kawaharaWellPreparedInit_eq_evalJetInit_tauZeroPart L T u u₀ τ j
  have hi_init (j : Fin 5) : Integrable (fun x : AddCircle L ↦
      kawaharaWeights τ j / 2 * (kawaharaWellPreparedInit u₀ j x - eji (kawaharaApproxJet j) x) ^ 2)
      volume :=
    ((((hqτ.memLp_init j).sub (hasInitialL2Trace_iff.1 (hasInitialL2Trace_evalJetPoly hT (by omega)
      hu hu₀ htr τ (maxOrder_kawaharaApproxJet j))).1).integrable_sq).const_mul
      (kawaharaWeights τ j / 2)).congr (.of_forall fun _ ↦ rfl)
  have hinit_le : weightedRelEntropyInit (kawaharaWeights τ) (kawaharaWellPreparedInit u₀)
      (fun j ↦ eji (kawaharaApproxJet j)) ≤ C_init * τ ^ 2 := by
    rw [weightedRelEntropyInit_def]; simp_rw [weightedRelEntropyDensity_apply]
    rw [integral_finsetSum _ fun j _ ↦ hi_init j]; dsimp only [C_init]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [integral_const_mul, hqInit_eq j]; have hjb := (hCj_bd j τ hτ).2
    rw [show ∫ x : AddCircle L,
          (eji (kawaharaApproxJet j).tauZeroPart x - eji (kawaharaApproxJet j) x) ^ 2 =
        ∫ x : AddCircle L,
          (eji (kawaharaApproxJet j) x - eji (kawaharaApproxJet j).tauZeroPart x) ^ 2 from
      integral_congr_ae (.of_forall fun _ ↦ by ring)]
    have hw_le : kawaharaWeights τ j ≤ 1 := kawaharaWeights_le_one hτ.2 j
    dsimp only [eji]
    nlinarith [kawaharaWeights_nonneg hτ_pos.le j, integral_nonneg (μ := volume)
      (fun x : AddCircle L ↦ sq_nonneg (evalJetInit L T 5 u u₀ τ (kawaharaApproxJet j) x -
        evalJetInit L T 5 u u₀ τ (kawaharaApproxJet j).tauZeroPart x))]
  have hE_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), weightedRelEntropySpatial (kawaharaWeights τ)
      (q τ) (fun j ↦ evalJetPoly L T 5 u τ (kawaharaApproxJet j)) t ≤ C_E * τ ^ 2 :=
    (hrel τ hτ).mono fun t ht ↦ ht.trans (by
      dsimp only [C_E]; nlinarith [hinit_le, (Real.exp_pos (K * T)).le])
  have hqBar_linf (j : Fin 5) : MemLinfL2 T (evalJetPoly L T 5 u τ (kawaharaApproxJet j)) :=
    memLinfL2_evalJetPoly hu τ ((maxOrder_kawaharaApproxJet j).mono (by omega))
  have hcomp (j : Fin 5) : linfL2Norm T (fun t x ↦
      evalJetPoly L T 5 u τ (kawaharaApproxJet j).tauZeroPart t x - q τ j t x) ≤
      Cj j * τ + Real.sqrt (2 * (C_E * τ ^ 2) / kawaharaWeights τ j) := by
    have htri := linfL2Norm_sub_triangle
      (memLinfL2_sub (memLinfL2_evalJetPoly hu τ
        ((maxOrder_kawaharaApproxJet j).tauZeroPart.mono (by omega))) (hqBar_linf j))
      (memLinfL2_sub (hqBar_linf j) (hqτ.memLinfL2 j))
    have h1 := (hCj_bd j τ hτ).1; rw [linfL2Norm_sub_comm] at h1
    have h2 := (linfL2Norm_sub_le_sqrt_of_ae_weightedRelEntropy_le
      (kawaharaWeights_nonneg hτ_pos.le) (by positivity) (fun i ↦ hqτ.memLinfL2 i) hqBar_linf hE_ae
      (kawaharaWeights_pos hτ_pos j)).2
    rw [linfL2Norm_sub_comm] at h2; linarith
  have hsqrt_E : Real.sqrt (2 * (C_E * τ ^ 2)) = Real.sqrt (2 * C_E) * τ := by
    rw [show 2 * (C_E * τ ^ 2) = (2 * C_E) * τ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hτ_pos.le]
  have h0_le : linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) ≤ (Cj 0 + Real.sqrt (2 * C_E)) * τ := by
    have h := hcomp 0; rw [tauZeroPart_kawaharaApproxJet_lt_four (j := 0) (by decide)] at h
    simp only [Fin.val_zero, evalJetPoly_single, pow_zero, mul_one, one_smul,
      weakPartial_zero_zero, kawaharaWeights_zero, div_one, hsqrt_E] at h; linarith
  have hsqrt_le1 : Real.sqrt τ ≤ 1 := by simpa using Real.sqrt_le_sqrt hτ.2
  have hj_le (j : Fin 3) : Real.sqrt τ * linfL2Norm T (fun t x ↦
      weakPartial L T ⊤ 5 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x) ≤
      (Cj ⟨j.val + 1, by omega⟩ + Real.sqrt (2 * C_E)) * τ := by
    let idx : Fin 5 := ⟨j.val + 1, by omega⟩
    have hw_idx : kawaharaWeights τ idx = τ := kawaharaWeights_succ τ j
    have hc := mul_le_mul_of_nonneg_left (hcomp idx) (Real.sqrt_nonneg τ)
    rw [tauZeroPart_kawaharaApproxJet_lt_four (j := idx) (by dsimp [idx]; omega)] at hc
    simp only [idx, evalJetPoly_single, pow_zero, mul_one, one_smul] at hc
    have hsq_div : Real.sqrt τ * Real.sqrt (2 * (C_E * τ ^ 2) / kawaharaWeights τ idx) =
        Real.sqrt (2 * C_E) * τ := by
      rw [hw_idx, ← Real.sqrt_mul hτ_pos.le, mul_div_cancel₀ _ hτ_pos.ne', hsqrt_E]
    nlinarith [hCj_nn idx, mul_le_of_le_one_left (mul_nonneg (hCj_nn idx) hτ_pos.le) hsqrt_le1]
  have h4_le : Real.sqrt τ * linfL2Norm T (fun t x ↦
      (weakPartial L T ⊤ 5 0 4 u t x - weakPartial L T ⊤ 5 0 2 u t x) - q τ 4 t x) ≤
      (Cj 4 + Real.sqrt (2 * C_E)) * τ := by
    have hc := mul_le_mul_of_nonneg_left (hcomp 4) (Real.sqrt_nonneg τ)
    rw [tauZeroPart_kawaharaApproxJet_four, evalJetPoly_sub] at hc
    simp only [evalJetPoly_single, pow_zero, mul_one, one_smul, Pi.sub_apply] at hc
    have hsq_div : Real.sqrt τ * Real.sqrt (2 * (C_E * τ ^ 2) / kawaharaWeights τ 4) =
        Real.sqrt (2 * C_E) * τ := by
      rw [kawaharaWeights_four, ← Real.sqrt_mul hτ_pos.le, mul_div_cancel₀ _ hτ_pos.ne', hsqrt_E]
    nlinarith [hCj_nn 4, mul_le_of_le_one_left (mul_nonneg (hCj_nn 4) hτ_pos.le) hsqrt_le1]
  rw [Fin.sum_univ_three]
  exact (add_le_add (add_le_add h0_le (add_le_add (add_le_add (hj_le 0) (hj_le 1)) (hj_le 2)))
    h4_le).trans_eq (by dsimp [C_tot]; rw [Fin.sum_univ_five]; ring)

/-- Core `O(√τ)` convergence theorem for `IsGenKawaharaEntropySolution` initialized at the
unmodified derivative tuple `kawaharaUnmodifiedInit u₀`. -/
theorem convergence_gen_kawahara_unmodified_sqrt_of_taylor_bound {L T : ℝ} [Fact (0 < L)]
    (hT : 0 < T) {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {u : ℝ → AddCircle L → ℝ}
    {u₀ : AddCircle L → ℝ} (hu : MemPeriodicWkp L T ⊤ 5 u) (hu₀ : MemPeriodicSpaceWkp L ⊤ 5 u₀)
    (hlim : IsGenKawaharaLimitSolution L T f u₀ u) {q : ℝ → Fin 5 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsGenKawaharaEntropySolution L T f τ (kawaharaUnmodifiedInit u₀) (q τ))
    {M_tay L_lip : ℝ} (hM_tay : 0 ≤ M_tay) (hL_lip : 0 ≤ L_lip)
    (htaylor : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z : ℝ × AddCircle L
      ∂((volume.restrict (Ioo 0 T)).prod volume),
        |f (q τ 0 z.1 z.2) - f (evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2) -
          deriv f (evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2) *
            (q τ 0 z.1 z.2 - evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2)| ≤
        M_tay * (q τ 0 z.1 z.2 - evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2) ^ 2)
    (hlip : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z : ℝ × AddCircle L
      ∂((volume.restrict (Ioo 0 T)).prod volume),
        |deriv f (evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2) - deriv f (u z.1 z.2)| ≤
        L_lip * |evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2 - u z.1 z.2|) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        ∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
          weakPartial L T ⊤ 5 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x)) Real.sqrt := by
  have htr := (isGenKawaharaLimitSolution_iff.1 hlim).1
  obtain ⟨C_res, hC_res_nn, K, hK_nn, hrel⟩ := kawahara_relEntropy_bound hf1 hT hu hu₀ hlim
    (qInit := fun _ ↦ kawaharaUnmodifiedInit u₀) (fun τ hτ ↦ hq τ hτ.1) hM_tay hL_lip htaylor hlip
  choose Cj hCj_nn hCj_bd using fun j : Fin 5 ↦
    exists_tau_error_bound_evalJetPoly hT (by omega) hu hu₀ (maxOrder_kawaharaApproxJet j)
  have h_u02_lp : MemLp (spaceWeakDeriv 2 u₀) 2 volume := by
    simpa [kawaharaApproxJet] using (hasInitialL2Trace_iff.1 (hasInitialL2Trace_evalJetPoly hT
      (by omega) hu hu₀ htr 1 (maxOrder_kawaharaApproxJet 2))).1
  have hi_u02_sq : Integrable (fun x : AddCircle L ↦ (spaceWeakDeriv 2 u₀ x) ^ 2) volume :=
    h_u02_lp.integrable_sq
  set I₂ : ℝ := ∫ x : AddCircle L, (spaceWeakDeriv 2 u₀ x) ^ 2
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg (μ := volume) fun _ ↦ sq_nonneg _
  set C_init : ℝ := (1 / 2 : ℝ) * ((Cj 0) ^ 2 + (Cj 1) ^ 2 + (Cj 2) ^ 2 + (Cj 3) ^ 2) +
    (I₂ + (Cj 4) ^ 2)
  set C_E : ℝ := (C_init + C_res) * Real.exp (K * T); have hC_E_nn : 0 ≤ C_E := by positivity
  set C_tot : ℝ := Cj 0 + Cj 1 + Cj 2 + Cj 3 + 4 * Real.sqrt (2 * C_E)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_tot, Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds one_pos))
    fun τ ⟨hτ_ioi, hτ1⟩ ↦ ?_⟩
  have hτ_pos : 0 < τ := hτ_ioi
  have hτ : τ ∈ Ioc (0 : ℝ) 1 := ⟨hτ_pos, le_of_lt hτ1⟩
  have hqτ := isGenKawaharaEntropySolution_iff.1 (hq τ hτ_pos); let eji := evalJetInit L T 5 u u₀ τ
  have hF_nn : 0 ≤ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
      ∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
        weakPartial L T ⊤ 5 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x) :=
    add_nonneg (linfL2Norm_nonneg _ _)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (linfL2Norm_nonneg _ _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hF_nn, abs_of_nonneg (Real.sqrt_nonneg τ)]
  have hi_init (j : Fin 5) : Integrable (fun x : AddCircle L ↦
      kawaharaWeights τ j / 2 * (kawaharaUnmodifiedInit u₀ j x - eji (kawaharaApproxJet j) x) ^ 2)
      volume :=
    ((((hqτ.memLp_init j).sub (hasInitialL2Trace_iff.1 (hasInitialL2Trace_evalJetPoly hT (by omega)
      hu hu₀ htr τ (maxOrder_kawaharaApproxJet j))).1).integrable_sq).const_mul
      (kawaharaWeights τ j / 2)).congr (.of_forall fun _ ↦ rfl)
  have h_sq_le_tau : τ ^ 2 ≤ τ := by nlinarith [hτ.1, hτ.2]
  have hinit_lt4 (j : Fin 5) (hj : j.val < 4) : ∫ x : AddCircle L, kawaharaWeights τ j / 2 *
      (kawaharaUnmodifiedInit u₀ j x - eji (kawaharaApproxJet j) x) ^ 2 ≤
      (1 / 2 : ℝ) * (Cj j) ^ 2 * τ := by
    have hqi : kawaharaUnmodifiedInit u₀ j = eji (kawaharaApproxJet j).tauZeroPart :=
      kawaharaUnmodifiedInit_eq_evalJetInit_tauZeroPart_of_lt_four L T u u₀ τ hj
    rw [integral_const_mul, hqi, show ∫ x : AddCircle L,
          (eji (kawaharaApproxJet j).tauZeroPart x - eji (kawaharaApproxJet j) x) ^ 2 =
        ∫ x : AddCircle L,
          (eji (kawaharaApproxJet j) x - eji (kawaharaApproxJet j).tauZeroPart x) ^ 2 from
      integral_congr_ae (.of_forall fun _ ↦ by ring)]
    have hjb := (hCj_bd j τ hτ).2
    have hw_le : kawaharaWeights τ j ≤ 1 := kawaharaWeights_le_one hτ.2 j
    dsimp only [eji]
    nlinarith [kawaharaWeights_nonneg hτ_pos.le j, h_sq_le_tau, sq_nonneg (Cj j),
      integral_nonneg (μ := volume) (fun x : AddCircle L ↦
        sq_nonneg (evalJetInit L T 5 u u₀ τ (kawaharaApproxJet j) x -
          evalJetInit L T 5 u u₀ τ (kawaharaApproxJet j).tauZeroPart x))]
  have hinit_4 : ∫ x : AddCircle L, kawaharaWeights τ 4 / 2 *
      (kawaharaUnmodifiedInit u₀ 4 x - eji (kawaharaApproxJet 4) x) ^ 2 ≤
      (I₂ + (Cj 4) ^ 2) * τ := by
    have hi_err4 : Integrable (fun x : AddCircle L ↦
        (eji (kawaharaApproxJet 4) x - eji (kawaharaApproxJet 4).tauZeroPart x) ^ 2) volume := by
      have hp1 := (hasInitialL2Trace_iff.1 (hasInitialL2Trace_evalJetPoly hT (by omega) hu hu₀ htr τ
        (maxOrder_kawaharaApproxJet 4))).1
      have hp0 := (hasInitialL2Trace_iff.1 (hasInitialL2Trace_evalJetPoly hT (by omega) hu hu₀ htr τ
        (maxOrder_kawaharaApproxJet 4).tauZeroPart)).1
      exact (hp1.sub hp0).integrable_sq
    have hpt4 (x : AddCircle L) :
        (kawaharaUnmodifiedInit u₀ 4 x - eji (kawaharaApproxJet 4) x) ^ 2 ≤
          2 * (spaceWeakDeriv 2 u₀ x) ^ 2 +
            2 * (eji (kawaharaApproxJet 4) x - eji (kawaharaApproxJet 4).tauZeroPart x) ^ 2 := by
      have htz : eji (kawaharaApproxJet 4).tauZeroPart x =
          spaceWeakDeriv 4 u₀ x - spaceWeakDeriv 2 u₀ x := by
        dsimp only [eji]; rw [tauZeroPart_kawaharaApproxJet_four]
        simp [JetPoly.single_def, JetPoly.sub_def, JetPoly.neg_def, JetPoly.scale_def]; ring
      rw [kawaharaUnmodifiedInit_four]
      have hdiff : spaceWeakDeriv 4 u₀ x - eji (kawaharaApproxJet 4) x =
          spaceWeakDeriv 2 u₀ x -
            (eji (kawaharaApproxJet 4) x - eji (kawaharaApproxJet 4).tauZeroPart x) := by linarith
      rw [hdiff]; nlinarith [sq_nonneg (spaceWeakDeriv 2 u₀ x +
        (eji (kawaharaApproxJet 4) x - eji (kawaharaApproxJet 4).tauZeroPart x))]
    have hint_le : ∫ x : AddCircle L,
        (kawaharaUnmodifiedInit u₀ 4 x - eji (kawaharaApproxJet 4) x) ^ 2 ≤
        ∫ x : AddCircle L, (2 * (spaceWeakDeriv 2 u₀ x) ^ 2 +
          2 * (eji (kawaharaApproxJet 4) x - eji (kawaharaApproxJet 4).tauZeroPart x) ^ 2) :=
      integral_mono ((hqτ.memLp_init 4).sub (hasInitialL2Trace_iff.1
        (hasInitialL2Trace_evalJetPoly hT (by omega) hu hu₀ htr τ
          (maxOrder_kawaharaApproxJet 4))).1).integrable_sq
        ((hi_u02_sq.const_mul 2).add (hi_err4.const_mul 2)) hpt4
    rw [integral_add (hi_u02_sq.const_mul 2) (hi_err4.const_mul 2), integral_const_mul,
      integral_const_mul] at hint_le
    rw [integral_const_mul, kawaharaWeights_four]
    have hjb4 := (hCj_bd 4 τ hτ).2; dsimp only [eji] at hint_le ⊢
    have hτ2_le1 : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
    nlinarith [sq_nonneg (Cj 4), mul_le_of_le_one_right (sq_nonneg (Cj 4)) hτ2_le1]
  have hinit_le : weightedRelEntropyInit (kawaharaWeights τ) (kawaharaUnmodifiedInit u₀)
      (fun j ↦ evalJetInit L T 5 u u₀ τ (kawaharaApproxJet j)) ≤ C_init * τ := by
    rw [weightedRelEntropyInit_def]; simp_rw [weightedRelEntropyDensity_apply]
    change (∫ x : AddCircle L, ∑ i : Fin 5, kawaharaWeights τ i / 2 *
      (kawaharaUnmodifiedInit u₀ i x - eji (kawaharaApproxJet i) x) ^ 2) ≤ C_init * τ
    rw [integral_finsetSum _ fun j _ ↦ hi_init j, Fin.sum_univ_five]
    dsimp only [C_init]
    linarith [hinit_lt4 0 (by decide), hinit_lt4 1 (by decide), hinit_lt4 2 (by decide),
      hinit_lt4 3 (by decide), hinit_4]
  have hE_rhs : (weightedRelEntropyInit (kawaharaWeights τ) (kawaharaUnmodifiedInit u₀)
      (fun j ↦ evalJetInit L T 5 u u₀ τ (kawaharaApproxJet j)) + C_res * τ ^ 2) *
      Real.exp (K * T) ≤ C_E * τ := by
    have hsum : weightedRelEntropyInit (kawaharaWeights τ) (kawaharaUnmodifiedInit u₀)
        (fun j ↦ evalJetInit L T 5 u u₀ τ (kawaharaApproxJet j)) + C_res * τ ^ 2 ≤
        (C_init + C_res) * τ := by
      linarith [hinit_le, mul_le_mul_of_nonneg_left h_sq_le_tau hC_res_nn]
    calc _ ≤ ((C_init + C_res) * τ) * Real.exp (K * T) :=
          mul_le_mul_of_nonneg_right hsum (Real.exp_pos (K * T)).le
      _ = C_E * τ := by dsimp [C_E]; ring
  have hE_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), weightedRelEntropySpatial (kawaharaWeights τ)
      (q τ) (fun j ↦ evalJetPoly L T 5 u τ (kawaharaApproxJet j)) t ≤ C_E * τ :=
    (hrel τ hτ).mono fun _ ht ↦ ht.trans hE_rhs
  have hqBar_linf (j : Fin 5) : MemLinfL2 T (evalJetPoly L T 5 u τ (kawaharaApproxJet j)) :=
    memLinfL2_evalJetPoly hu τ ((maxOrder_kawaharaApproxJet j).mono (by omega))
  have hcomp (j : Fin 4) : linfL2Norm T (fun t x ↦
      weakPartial L T ⊤ 5 0 j.val u t x - q τ ⟨j.val, by omega⟩ t x) ≤
      Cj ⟨j.val, by omega⟩ * τ +
        Real.sqrt (2 * (C_E * τ) / kawaharaWeights τ ⟨j.val, by omega⟩) := by
    let idx : Fin 5 := ⟨j.val, by omega⟩
    have hz_eq : evalJetPoly L T 5 u τ (kawaharaApproxJet idx).tauZeroPart =
        weakPartial L T ⊤ 5 0 j.val u := by
      rw [tauZeroPart_kawaharaApproxJet_lt_four (j := idx) (by dsimp [idx]; omega)]
      ext t x; simp [idx]
    have htri := linfL2Norm_sub_triangle
      (memLinfL2_sub (hz_eq ▸ memLinfL2_evalJetPoly hu τ
        ((maxOrder_kawaharaApproxJet idx).tauZeroPart.mono (by omega))) (hqBar_linf idx))
      (memLinfL2_sub (hqBar_linf idx) (hqτ.memLinfL2 idx))
    have h1 : linfL2Norm T (fun t x ↦ weakPartial L T ⊤ 5 0 j.val u t x -
        evalJetPoly L T 5 u τ (kawaharaApproxJet idx) t x) ≤ Cj idx * τ := by
      rw [← hz_eq, linfL2Norm_sub_comm]; exact (hCj_bd idx τ hτ).1
    have h2 := (linfL2Norm_sub_le_sqrt_of_ae_weightedRelEntropy_le
      (kawaharaWeights_nonneg hτ_pos.le) (by positivity) (fun i ↦ hqτ.memLinfL2 i) hqBar_linf hE_ae
      (kawaharaWeights_pos hτ_pos idx)).2
    rw [linfL2Norm_sub_comm] at h2; linarith
  have hsqrt_le1 : Real.sqrt τ ≤ 1 := by simpa using Real.sqrt_le_sqrt hτ.2
  have htau_le_sqrt : τ ≤ Real.sqrt τ := by
    conv_lhs => rw [← Real.mul_self_sqrt hτ_pos.le]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg τ) hsqrt_le1
  have h0_le : linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) ≤
      (Cj 0 + Real.sqrt (2 * C_E)) * Real.sqrt τ := by
    have h := hcomp 0
    simp only [Fin.val_zero, weakPartial_zero_zero, Fin.zero_eta, kawaharaWeights_zero,
      div_one] at h
    rw [show 2 * (C_E * τ) = (2 * C_E) * τ by ring, Real.sqrt_mul (by positivity)] at h
    nlinarith [hCj_nn 0, htau_le_sqrt]
  have hj_le (j : Fin 3) : Real.sqrt τ * linfL2Norm T (fun t x ↦
      weakPartial L T ⊤ 5 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x) ≤
      (Cj ⟨j.val + 1, by omega⟩ + Real.sqrt (2 * C_E)) * Real.sqrt τ := by
    let j4 : Fin 4 := ⟨j.val + 1, by omega⟩
    let idx : Fin 5 := ⟨j.val + 1, by omega⟩
    have hw_idx : kawaharaWeights τ idx = τ := by fin_cases j <;> simp [idx]
    have hc := mul_le_mul_of_nonneg_left (hcomp j4) (Real.sqrt_nonneg τ)
    dsimp only [j4] at hc
    rw [show (⟨j.val + 1, _⟩ : Fin 5) = idx from rfl, hw_idx,
      show 2 * (C_E * τ) / τ = 2 * C_E by field_simp [hτ_pos.ne']] at hc
    nlinarith [hCj_nn idx, Real.sqrt_nonneg τ,
      mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg τ) (hCj_nn idx)) hτ.2]
  rw [Fin.sum_univ_three]
  exact (add_le_add h0_le (add_le_add (add_le_add (hj_le 0) (hj_le 1)) (hj_le 2))).trans_eq
    (by dsimp [C_tot]; ring)

/-- Rate-`O(τ)` convergence of periodic weak entropy solutions of the hyperbolic Kawahara system
with well-prepared initial data `kawaharaWellPreparedInit u₀` across all five components. -/
theorem convergence_kawahara_wellPrepared {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ 5 u) (hu₀ : MemPeriodicSpaceWkp L ⊤ 5 u₀)
    (hlim : IsKawaharaLimitSolution L T u₀ u) {q : ℝ → Fin 5 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsKawaharaEntropySolution L T τ (kawaharaWellPreparedInit u₀) (q τ)) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        (∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
          weakPartial L T ⊤ 5 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x)) +
        Real.sqrt τ * linfL2Norm T (fun t x ↦
          (weakPartial L T ⊤ 5 0 4 u t x - weakPartial L T ⊤ 5 0 2 u t x) - q τ 4 t x)) id := by
  obtain ⟨M, hM, htay, hlip⟩ :=
    memW2InftyLoc_burgersFlux.exists_taylor_sq_and_lipschitz_deriv
      hasBoundedSecondWeakDeriv_burgersFlux
  exact convergence_gen_kawahara_wellPrepared_of_taylor_bound hT contDiff_burgersFlux hu hu₀
    (isKawaharaLimitSolution_iff.1 hlim) (fun τ hτ ↦ isKawaharaEntropySolution_iff.1 (hq τ hτ)) hM
    (by positivity) (fun _ _ ↦ .of_forall fun _ ↦ htay _ _) (fun _ _ ↦ .of_forall fun _ ↦ hlip _ _)

/-- Rate-`O(√τ)` convergence of periodic weak entropy solutions of the hyperbolic Kawahara system
initialized at the unmodified derivative tuple `kawaharaUnmodifiedInit u₀`. -/
theorem convergence_kawahara_unmodified_sqrt {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ 5 u) (hu₀ : MemPeriodicSpaceWkp L ⊤ 5 u₀)
    (hlim : IsKawaharaLimitSolution L T u₀ u) {q : ℝ → Fin 5 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsKawaharaEntropySolution L T τ (kawaharaUnmodifiedInit u₀) (q τ)) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        ∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
          weakPartial L T ⊤ 5 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x)) Real.sqrt := by
  obtain ⟨M, hM, htay, hlip⟩ :=
    memW2InftyLoc_burgersFlux.exists_taylor_sq_and_lipschitz_deriv
      hasBoundedSecondWeakDeriv_burgersFlux
  exact convergence_gen_kawahara_unmodified_sqrt_of_taylor_bound hT contDiff_burgersFlux hu hu₀
    (isKawaharaLimitSolution_iff.1 hlim) (fun τ hτ ↦ isKawaharaEntropySolution_iff.1 (hq τ hτ)) hM
    (by positivity) (fun _ _ ↦ .of_forall fun _ ↦ htay _ _) (fun _ _ ↦ .of_forall fun _ ↦ hlip _ _)

/-- Rate-`O(τ)` convergence for generalized Kawahara equations with `f ∈ W^{2,∞}_loc` and
`f'' ∈ L^∞(ℝ)` under well-prepared initial data `kawaharaWellPreparedInit u₀`. -/
theorem convergence_gen_kawahara_wellPrepared {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) {f : ℝ → ℝ}
    (hf_loc : MemW2InftyLoc f) (hf_bdd : HasBoundedSecondWeakDeriv f)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ 5 u) (hu₀ : MemPeriodicSpaceWkp L ⊤ 5 u₀)
    (hlim : IsGenKawaharaLimitSolution L T f u₀ u) {q : ℝ → Fin 5 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsGenKawaharaEntropySolution L T f τ (kawaharaWellPreparedInit u₀) (q τ)) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        (∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
          weakPartial L T ⊤ 5 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x)) +
        Real.sqrt τ * linfL2Norm T (fun t x ↦
          (weakPartial L T ⊤ 5 0 4 u t x - weakPartial L T ⊤ 5 0 2 u t x) - q τ 4 t x)) id := by
  obtain ⟨M, hM, htay, hlip⟩ := hf_loc.exists_taylor_sq_and_lipschitz_deriv hf_bdd
  exact convergence_gen_kawahara_wellPrepared_of_taylor_bound hT hf_loc.contDiff_one hu hu₀ hlim hq
    hM (by positivity) (fun _ _ ↦ .of_forall fun _ ↦ htay _ _)
    (fun _ _ ↦ .of_forall fun _ ↦ hlip _ _)

/-- Rate-`O(√τ)` convergence for generalized Kawahara equations with `f ∈ W^{2,∞}_loc` and
`f'' ∈ L^∞(ℝ)` under unmodified initial data `kawaharaUnmodifiedInit u₀`. -/
theorem convergence_gen_kawahara_unmodified_sqrt {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) {f : ℝ → ℝ}
    (hf_loc : MemW2InftyLoc f) (hf_bdd : HasBoundedSecondWeakDeriv f)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ 5 u) (hu₀ : MemPeriodicSpaceWkp L ⊤ 5 u₀)
    (hlim : IsGenKawaharaLimitSolution L T f u₀ u) {q : ℝ → Fin 5 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsGenKawaharaEntropySolution L T f τ (kawaharaUnmodifiedInit u₀) (q τ)) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        ∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
          weakPartial L T ⊤ 5 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x)) Real.sqrt := by
  obtain ⟨M, hM, htay, hlip⟩ := hf_loc.exists_taylor_sq_and_lipschitz_deriv hf_bdd
  exact convergence_gen_kawahara_unmodified_sqrt_of_taylor_bound hT hf_loc.contDiff_one hu hu₀ hlim
    hq hM (by positivity) (fun _ _ ↦ .of_forall fun _ ↦ htay _ _)
    (fun _ _ ↦ .of_forall fun _ ↦ hlip _ _)

/-- Rate-`O(τ)` convergence for generalized Kawahara equations with `f ∈ C^2(ℝ)` (including the
cubic-quadratic flux `genKawaharaFlux σ`) under well-prepared initial data when `q̄₀` and `q τ 0`
take values in a fixed compact interval `[-R, R]` almost everywhere for `τ ∈ (0, 1]`. -/
theorem convergence_gen_kawahara_of_compact_range {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ 5 u) (hu₀ : MemPeriodicSpaceWkp L ⊤ 5 u₀)
    (hlim : IsGenKawaharaLimitSolution L T f u₀ u) {q : ℝ → Fin 5 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsGenKawaharaEntropySolution L T f τ (kawaharaWellPreparedInit u₀) (q τ))
    (hrange : ∃ R > 0, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z : ℝ × AddCircle L
      ∂((volume.restrict (Ioo 0 T)).prod volume),
        evalJetPoly L T 5 u τ (kawaharaApproxJet 0) z.1 z.2 ∈ Icc (-R) R ∧
          q τ 0 z.1 z.2 ∈ Icc (-R) R) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        (∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
          weakPartial L T ⊤ 5 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x)) +
        Real.sqrt τ * linfL2Norm T (fun t x ↦
          (weakPartial L T ⊤ 5 0 4 u t x - weakPartial L T ⊤ 5 0 2 u t x) - q τ 4 t x)) id := by
  obtain ⟨R₀, hR₀, hrg⟩ := hrange
  obtain ⟨B_u, _, hB_u⟩ := exists_uniform_bound_evalJetPoly hu
    (JetPoly.maxOrder_single (d := 0) (α := 0) (β := 0) 1 (Nat.zero_le 5))
  let R : ℝ := max R₀ B_u; have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
  obtain ⟨M, hM, htay_Icc⟩ := exists_taylor_sq_on_Icc_of_contDiff hf hR
  have hdf1 : ContDiff ℝ 1 (deriv f) := by
    simpa only [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] using (contDiff_succ_iff_deriv.1 hf).2.2
  obtain ⟨K_lip, hK_lip⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hdf1.continuous_deriv le_rfl).continuousOn : ContinuousOn (deriv (deriv f)) (Icc (-R) R))
  refine convergence_gen_kawahara_wellPrepared_of_taylor_bound hT (hf.of_le one_le_two) hu hu₀ hlim
    hq hM (le_max_right K_lip 0) (fun τ hτ ↦ (hrg τ hτ).mono fun z ⟨hbz, hqz⟩ ↦
      htay_Icc _ ⟨(neg_le_neg (le_max_left _ _)).trans hbz.1, hbz.2.trans (le_max_left _ _)⟩
        _ ⟨(neg_le_neg (le_max_left _ _)).trans hqz.1, hqz.2.trans (le_max_left _ _)⟩)
    fun τ hτ ↦ ?_
  filter_upwards [hrg τ hτ, (hB_u τ hτ).1] with z ⟨hbz, _⟩ huz
  have hu_abs : |u z.1 z.2| ≤ B_u := by simpa [JetPoly.single_def] using huz
  simpa only [Real.norm_eq_abs] using (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ hdf1.differentiable one_ne_zero y)
    (fun y hy ↦ (hK_lip y hy).trans (le_max_left _ _))
    (abs_le.1 (hu_abs.trans (le_max_right _ _)))
    ⟨(neg_le_neg (le_max_left _ _)).trans hbz.1, hbz.2.trans (le_max_left _ _)⟩

end Papers.arxiv_2508_04112
