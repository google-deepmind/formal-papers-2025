module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Probability.Distributions.Cauchy
public import Papers.arxiv_2512_11910.AlgebraicIdentities
public import Papers.arxiv_2512_11910.BranchCalculus
public import Papers.arxiv_2512_11910.Defs
public import Papers.arxiv_2512_11910.PolynomialIdentities

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Cauchy.Affine
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Pure-Pole Monotonicity, Letac's Cauchy-Law Invariance, and Iterated Transformations

Formalizes the Conclusion of `arXiv:2512.11910v1` (`EIMT.tex`,
Equations (25)–(26) and Reference [5]):

1. **Pure-pole strict antitonicity** (`purePoleMap_strictAntiOn_interval`, Equation (25)):
   `u_1(x) = ∑ k, a_k / (x - b_k)` is strictly decreasing on each open branch interval.
2. **General Letac Cauchy-law theorem** (`glasser_cauchy_branch_density_identity`,
   `map_glasserMap_cauchyMeasure`, `letac_normalized_cauchy_measurePreserving`):
   for `a_k ≥ 0`, `glasserMap` pushes forward `cauchyMeasure x₀ γ` to
   `cauchyMeasure (cauchyPushLoc n a b x₀ γ) (cauchyPushScale n a b x₀ γ)`, and the normalized
   map `letacMap n a b x₀ γ` preserves `cauchyMeasure x₀ γ` and all its iterates.
3. **Lebesgue `MeasurePreserving` & iterated Cauchy–Schlömilch chain**:
   `glasserMap` preserves Lebesgue `volume` on `ℝ`, yielding the Gaussian integral chain
   `∫ x, exp (-((y ↦ y - 1/y)^[k] x)^2) = √π` (`cauchy_schlomilch_first_iterate_eq`,
   `cauchy_schlomilch_second_iterate_eq`), an explicit counterexample to the printed second-iterate
   numerator `1 - 2 x` in Equation (26) (`eq26_printed_counterexample`), and non-vacuity witnesses.
-/

namespace Papers.arxiv_2512_11910

open Polynomial MeasureTheory Set Filter Topology Real

open scoped NNReal

public section

/-! ### 1. Pure-Pole Strict Antitonicity (Equation (25)) -/

/-- **Pure-pole map monotonicity (Equation (25) of `EIMT.tex`)**:
For `n ≥ 1`, `a_k > 0`, and strictly increasing poles `b_k`, the pure-pole rational function
`u_1(x) = ∑_{k=0}^{n-1} a_k / (x - b_k)` has strictly negative derivative away from the poles
and is strictly antitone on every open component `glasserInterval n b j`. -/
theorem purePoleMap_strictAntiOn_interval {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) (hb : StrictMono b) (j : Fin (n + 1)) :
    StrictAntiOn (purePoleMap n a b) (glasserInterval n b j) := by
  have hderiv : ∀ x ∈ glasserInterval n b j,
      HasDerivAt (purePoleMap n a b) (-∑ k : Fin n, a k / (x - b k) ^ 2) x := by
    intro x hx
    have hne : ∀ k : Fin n, x - b k ≠ 0 := fun k =>
      sub_ne_zero.mpr (notMem_range_of_mem_glasserInterval hb hx k)
    have hterm : ∀ k : Fin n,
        HasDerivAt (fun t : ℝ => a k / (t - b k)) (-a k / (x - b k) ^ 2) x := by
      intro k
      have hlin : HasDerivAt (fun t : ℝ => t - b k) 1 x :=
        (hasDerivAt_id x).sub_const (b k)
      have hinv : HasDerivAt (fun t : ℝ => (t - b k)⁻¹) (-1 / (x - b k) ^ 2) x := by
        convert hlin.inv (hne k) using 1
      convert hinv.const_mul (a k) using 1
      · ext t; ring
      · ring
    have hfin : ∀ s : Finset (Fin n),
        HasDerivAt (fun t : ℝ => ∑ k ∈ s, a k / (t - b k))
          (∑ k ∈ s, (-a k / (x - b k) ^ 2)) x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hasDerivAt_const x (0 : ℝ)
      | @insert k t hk ih =>
        have hadd := (hterm k).add ih
        rw [Finset.sum_insert hk]
        convert hadd using 1
        ext y; exact Finset.sum_insert hk
    convert hfin Finset.univ using 1
    · ext t; rw [purePoleMap_apply]
    · simp only [Finset.sum_neg_distrib, neg_div]
  refine strictAntiOn_of_deriv_neg (convex_glasserInterval n b j)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [(isOpen_glasserInterval n b j).interior_eq] at hx
  rw [(hderiv x hx).deriv]
  have hk0 : Fin n := ⟨0, by omega⟩
  have hpos_sum : 0 < ∑ k : Fin n, a k / (x - b k) ^ 2 :=
    Finset.sum_pos (fun k _ => div_pos (ha k)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (notMem_range_of_mem_glasserInterval hb hx k))))
      ⟨hk0, Finset.mem_univ hk0⟩
  linarith

/-! ### 2. General Letac Cauchy-Law Branch Density, Pushforward, and `MeasurePreserving` -/

/-- Pushforward location parameter for `cauchyMeasure x₀ γ` under `glasserMap n a b`. -/
noncomputable def cauchyPushLoc (n : ℕ) (a b : Fin n → ℝ) (x₀ γ : ℝ) : ℝ :=
  x₀ - ∑ k : Fin n, a k * (x₀ - b k) / ((x₀ - b k) ^ 2 + γ ^ 2)

theorem cauchyPushLoc_def (n : ℕ) (a b : Fin n → ℝ) (x₀ γ : ℝ) :
    cauchyPushLoc n a b x₀ γ =
      x₀ - ∑ k : Fin n, a k * (x₀ - b k) / ((x₀ - b k) ^ 2 + γ ^ 2) := by
  unfold cauchyPushLoc; rfl

/-- Pushforward scale parameter for `cauchyMeasure x₀ γ` under `glasserMap n a b`. -/
noncomputable def cauchyPushScale (n : ℕ) (a b : Fin n → ℝ) (x₀ : ℝ) (γ : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal ((γ : ℝ) * (1 + ∑ k : Fin n, a k / ((x₀ - b k) ^ 2 + (γ : ℝ) ^ 2)))

theorem cauchyPushScale_def (n : ℕ) (a b : Fin n → ℝ) (x₀ : ℝ) (γ : ℝ≥0) :
    cauchyPushScale n a b x₀ γ =
      Real.toNNReal ((γ : ℝ) * (1 + ∑ k : Fin n, a k / ((x₀ - b k) ^ 2 + (γ : ℝ) ^ 2))) := by
  unfold cauchyPushScale; rfl

theorem coe_cauchyPushScale {n : ℕ} {a : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k) (b : Fin n → ℝ)
    (x₀ : ℝ) (γ : ℝ≥0) :
    (cauchyPushScale n a b x₀ γ : ℝ) =
      (γ : ℝ) * (1 + ∑ k : Fin n, a k / ((x₀ - b k) ^ 2 + (γ : ℝ) ^ 2)) := by
  have hsum : 0 ≤ ∑ k : Fin n, a k / ((x₀ - b k) ^ 2 + (γ : ℝ) ^ 2) :=
    Finset.sum_nonneg fun k _ => div_nonneg (ha k) (by positivity)
  rw [cauchyPushScale_def]
  exact Real.coe_toNNReal _ (mul_nonneg γ.2 (by linarith))

theorem cauchyPushScale_ne_zero {n : ℕ} {a : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k) (b : Fin n → ℝ)
    (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    cauchyPushScale n a b x₀ γ ≠ 0 := by
  rw [← NNReal.coe_ne_zero, coe_cauchyPushScale ha]
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  have hsum : 0 ≤ ∑ k : Fin n, a k / ((x₀ - b k) ^ 2 + (γ : ℝ) ^ 2) :=
    Finset.sum_nonneg fun k _ => div_nonneg (ha k) (by positivity)
  positivity

/-- Normalized Letac transformation preserving `cauchyMeasure x₀ γ`. -/
noncomputable def letacMap (n : ℕ) (a b : Fin n → ℝ) (x₀ : ℝ) (γ : ℝ≥0) (x : ℝ) : ℝ :=
  x₀ + (glasserMap n a b x - cauchyPushLoc n a b x₀ γ) /
    (1 + ∑ k : Fin n, a k / ((x₀ - b k) ^ 2 + (γ : ℝ) ^ 2))

theorem letacMap_def (n : ℕ) (a b : Fin n → ℝ) (x₀ : ℝ) (γ : ℝ≥0) (x : ℝ) :
    letacMap n a b x₀ γ x =
      x₀ + (glasserMap n a b x - cauchyPushLoc n a b x₀ γ) /
        (1 + ∑ k : Fin n, a k / ((x₀ - b k) ^ 2 + (γ : ℝ) ^ 2)) := by
  unfold letacMap; rfl

private lemma glasserBranch_deriv_mul_prod_sub {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (u : ℝ) (j : Fin (n + 1)) :
    deriv (glasserBranch a b ha hb j) u *
        ∏ i ∈ Finset.univ.erase j,
          (glasserBranch a b ha hb j u - glasserBranch a b ha hb i u) =
      ∏ k : Fin n, (glasserBranch a b ha hb j u - b k) := by
  set xj := glasserBranch a b ha hb j u
  let x : Fin (n + 1) → ℝ := fun i => glasserBranch a b ha hb i u
  have hx_mem : xj ∈ glasserInterval n b j := glasserBranch_mem_interval ha hb j u
  have hx_ne_b : ∀ k : Fin n, xj ≠ b k := notMem_range_of_mem_glasserInterval hb hx_mem
  have hfactor : (glasserCharPoly n a b u) =
      (X - C xj) * ∏ i ∈ Finset.univ.erase j, (X - C (x i)) := by
    rw [glasserCharPoly_eq_prod_branches ha hb u]
    exact (Finset.mul_prod_erase Finset.univ (fun i => X - C (x i)) (Finset.mem_univ j)).symm
  have hd_poly : HasDerivAt (fun t : ℝ => (glasserCharPoly n a b u).eval t)
      (∏ i ∈ Finset.univ.erase j, (xj - x i)) xj := by
    have h1 : HasDerivAt (fun t : ℝ => t - xj) 1 xj := (hasDerivAt_id xj).sub_const xj
    let Q : Polynomial ℝ := ∏ i ∈ Finset.univ.erase j, (X - C (x i))
    have hQ : ∀ t : ℝ, (∏ i ∈ Finset.univ.erase j, (t - x i)) = Q.eval t := fun t => by
      simp [Q, eval_prod]
    have h2 : HasDerivAt (fun t : ℝ => ∏ i ∈ Finset.univ.erase j, (t - x i)) (Q.derivative.eval xj)
        xj := (Q.hasDerivAt xj).congr_of_eventuallyEq (Filter.Eventually.of_forall hQ)
    have hmul := h1.mul h2
    have heq_fn : (fun t : ℝ => (glasserCharPoly n a b u).eval t) =
        fun t : ℝ => (t - xj) * ∏ i ∈ Finset.univ.erase j, (t - x i) := by
      ext t; rw [hfactor, eval_mul, eval_sub, eval_X, eval_C, eval_prod]
      simp [eval_sub, eval_X, eval_C]
    rw [heq_fn]; convert hmul using 1; simp [xj, x]
  have hd_map : HasDerivAt (fun t : ℝ => (glasserMap n a b t - u) * ∏ k : Fin n, (t - b k))
      ((1 + ∑ k : Fin n, a k / (xj - b k) ^ 2) * ∏ k : Fin n, (xj - b k)) xj := by
    have hm := (hasDerivAt_glasserMap n a b hx_ne_b).sub_const u
    have hp : HasDerivAt (fun t : ℝ => ∏ k : Fin n, (t - b k))
        ((∏ k : Fin n, (X - C (b k))).derivative.eval xj) xj := by
      convert (∏ k : Fin n, (X - C (b k))).hasDerivAt xj using 1
      ext t; simp [eval_prod]
    convert hm.mul hp using 1
    rw [glasserMap_glasserBranch ha hb j u, sub_self, zero_mul, add_zero]
  have heq_nhds : (fun t : ℝ => (glasserCharPoly n a b u).eval t) =ᶠ[𝓝 xj]
      fun t : ℝ => (glasserMap n a b t - u) * ∏ k : Fin n, (t - b k) := by
    filter_upwards [(isOpen_glasserInterval n b j).mem_nhds hx_mem] with t ht
    exact glasserCharPoly_eval_eq n a b u (notMem_range_of_mem_glasserInterval hb ht)
  have hd_eq : ∏ i ∈ Finset.univ.erase j, (xj - x i) =
      (1 + ∑ k : Fin n, a k / (xj - b k) ^ 2) * ∏ k : Fin n, (xj - b k) :=
    hd_poly.unique (hd_map.congr_of_eventuallyEq heq_nhds)
  rw [(hasDerivAt_glasserBranch ha hb j u).deriv]
  change (1 + ∑ k : Fin n, a k / (xj - b k) ^ 2)⁻¹ *
      ∏ i ∈ Finset.univ.erase j, (xj - x i) = ∏ k : Fin n, (xj - b k)
  rw [hd_eq, ← mul_assoc, inv_mul_cancel₀, one_mul]
  have hnn : 0 ≤ ∑ k : Fin n, a k / (xj - b k) ^ 2 :=
    Finset.sum_nonneg fun k _ => div_nonneg (le_of_lt (ha k)) (sq_nonneg _)
  linarith

private lemma branch_pairwise_ne {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (u : ℝ) :
    Function.Injective (fun j : Fin (n + 1) => (glasserBranch a b ha hb j u : ℂ)) := by
  intro i j hij
  have hij_r : glasserBranch a b ha hb i u = glasserBranch a b ha hb j u :=
    Complex.ofReal_injective hij
  by_contra hne
  have hi := glasserBranch_mem_interval ha hb i u
  have hj := glasserBranch_mem_interval ha hb j u
  rw [hij_r] at hi
  exact Set.disjoint_left.mp (pairwise_disjoint_glasserInterval hb hne) hi hj

private lemma neg_inv_im_div_pi {z : ℂ} (_hz : z ≠ 0) :
    -(z⁻¹).im / Real.pi = Real.pi⁻¹ * z.im * (z.re ^ 2 + z.im ^ 2)⁻¹ := by
  rw [Complex.inv_im, Complex.normSq_apply]
  have h : z.re * z.re + z.im * z.im = z.re ^ 2 + z.im ^ 2 := by ring
  rw [h]; ring

/-- **General Letac Cauchy-law branch density identity (Conclusion, Ref. [5] of `EIMT.tex`)**:
For arbitrary `n : ℕ`, positive weights `a_k > 0`, strictly increasing poles `b_k`, location
`x₀ : ℝ`, and scale `γ ≠ 0`, the branch-sum pushforward of `cauchyPDFReal x₀ γ` under
`glasserMap n a b` equals `cauchyPDFReal (cauchyPushLoc n a b x₀ γ) (cauchyPushScale n a b x₀ γ)`.
-/
theorem glasser_cauchy_branch_density_identity {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (u : ℝ) :
    (∑ j : Fin (n + 1),
      deriv (glasserBranch a b ha hb j) u *
        ProbabilityTheory.cauchyPDFReal x₀ γ (glasserBranch a b ha hb j u)) =
      ProbabilityTheory.cauchyPDFReal
        (cauchyPushLoc n a b x₀ γ) (cauchyPushScale n a b x₀ γ) u := by
  let x : Fin (n + 1) → ℝ := fun j => glasserBranch a b ha hb j u
  let d : Fin (n + 1) → ℝ := fun j => deriv (glasserBranch a b ha hb j) u
  let B : Polynomial ℂ := ∏ k : Fin n, (X - C (b k : ℂ))
  let L : Polynomial ℂ :=
    ∑ j : Fin (n + 1), C (d j : ℂ) * ∏ i ∈ Finset.univ.erase j, (X - C (x i : ℂ))
  have hB_deg : B.natDegree = n := by simp [B]
  have hL_deg : L.natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le Finset.univ _ fun j _ =>
      (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans (by simp))
  have hBL_eval : ∀ j : Fin (n + 1), B.eval (x j : ℂ) = L.eval (x j : ℂ) := fun j => by
    have hL_j : L.eval (x j : ℂ) =
        (d j : ℂ) * ∏ i ∈ Finset.univ.erase j, ((x j : ℂ) - (x i : ℂ)) := by
      dsimp [L]; rw [← Polynomial.coe_evalRingHom (x j : ℂ), map_sum]
      simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      refine Finset.sum_eq_single j (fun m _ hm => ?_) (fun hj => absurd (Finset.mem_univ j) hj)
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hm.symm, Finset.mem_univ j⟩) (sub_self _),
        mul_zero]
    rw [hL_j, show B.eval (x j : ℂ) = ∏ k : Fin n, ((x j : ℂ) - (b k : ℂ)) by simp [B, eval_prod]]
    simpa [x, d] using (congrArg (algebraMap ℝ ℂ) (glasserBranch_deriv_mul_prod_sub ha hb u j)).symm
  have hBL : B = L := Polynomial.eq_of_natDegree_lt_card_of_eval_eq B L
    (branch_pairwise_ne ha hb u) hBL_eval (by rw [Fintype.card_fin]; omega)
  let w₀ : ℂ := (x₀ : ℂ) + (γ : ℝ) * Complex.I
  have hw₀_re : w₀.re = x₀ := by simp [w₀]
  have hw₀_im : w₀.im = (γ : ℝ) := by simp [w₀]
  have hw₀_ne_real : ∀ r : ℝ, w₀ - (r : ℂ) ≠ 0 := fun r h => hγ (NNReal.coe_eq_zero.mp (by
    simpa [w₀] using congrArg Complex.im h))
  let P : Polynomial ℂ := glasserCharPolyComplex n a b (u : ℂ)
  have hP_eval : P.eval w₀ = ∏ j : Fin (n + 1), (w₀ - (x j : ℂ)) := by
    have hP_prod : P = ∏ j : Fin (n + 1), (X - C (x j : ℂ)) := by
      dsimp [P]
      rw [← glasserCharPolyComplex_ofReal, glasserCharPoly_eq_prod_branches ha hb u,
        Polynomial.map_prod]
      simp [x]
    rw [hP_prod, eval_prod]; simp
  have hP_ne : P.eval w₀ ≠ 0 := hP_eval ▸ Finset.prod_ne_zero_iff.mpr fun j _ => hw₀_ne_real (x j)
  have hB_eval_w₀ : B.eval w₀ = ∏ k : Fin n, (w₀ - (b k : ℂ)) := by simp [B, eval_prod]
  have hB_ne : B.eval w₀ ≠ 0 :=
    hB_eval_w₀ ▸ Finset.prod_ne_zero_iff.mpr fun k _ => hw₀_ne_real (b k)
  let W : ℂ := w₀ - (u : ℂ) - ∑ k : Fin n, (a k : ℂ) / (w₀ - (b k : ℂ))
  have hP_eq_W_mul_B : P.eval w₀ = W * B.eval w₀ := by
    rw [glasserCharPolyComplex_eval, hB_eval_w₀]; dsimp [W]
    conv_rhs => rw [sub_mul, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun l => w₀ - (b l : ℂ)) (Finset.mem_univ k),
      ← mul_assoc, div_mul_cancel₀ _ (hw₀_ne_real (b k))]
  have hW_ne : W ≠ 0 := fun h => hP_ne (by rw [hP_eq_W_mul_B, h, zero_mul])
  have hsum_complex : (∑ j : Fin (n + 1), (d j : ℂ) / (w₀ - (x j : ℂ))) = W⁻¹ := by
    have hL_div : L.eval w₀ / P.eval w₀ = ∑ j : Fin (n + 1), (d j : ℂ) / (w₀ - (x j : ℂ)) := by
      rw [hP_eval]; dsimp [L]; rw [← Polynomial.coe_evalRingHom w₀, map_sum, Finset.sum_div]
      simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun i => w₀ - (x i : ℂ)) (Finset.mem_univ j),
        mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => hw₀_ne_real (x i))]
    have hB_div : B.eval w₀ / P.eval w₀ = W⁻¹ := by
      rw [hP_eq_W_mul_B, mul_comm W (B.eval w₀), ← div_div, div_self hB_ne, one_div]
    rw [← hL_div, ← congrArg (fun q : Polynomial ℂ => q.eval w₀) hBL, hB_div]
  have him_eq := congrArg (fun z : ℂ => -z.im / Real.pi) hsum_complex
  have hterm_im : ∀ j : Fin (n + 1),
      -((d j : ℂ) / (w₀ - (x j : ℂ))).im / Real.pi =
        d j * ProbabilityTheory.cauchyPDFReal x₀ γ (x j) := fun j => by
    have hd_mul : (d j : ℂ) / (w₀ - (x j : ℂ)) = (d j : ℂ) * (w₀ - (x j : ℂ))⁻¹ :=
      div_eq_mul_inv _ _
    rw [hd_mul, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re,
      ← mul_neg, mul_div_assoc, neg_inv_im_div_pi (hw₀_ne_real (x j)),
      ProbabilityTheory.cauchyPDFReal_def]
    rw [show (w₀ - (x j : ℂ)).re = x₀ - x j by simp [w₀],
      show (w₀ - (x j : ℂ)).im = (γ : ℝ) by simp [w₀],
      show (x₀ - x j) ^ 2 = (x j - x₀) ^ 2 by ring]
  have hW_re : W.re = cauchyPushLoc n a b x₀ γ - u := by
    have hterm_re : ∀ k : Fin n,
        ((a k : ℂ) / (w₀ - (b k : ℂ))).re =
          a k * (x₀ - b k) / ((x₀ - b k) ^ 2 + (γ : ℝ) ^ 2) := fun k => by
      rw [div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.inv_re, Complex.normSq_apply,
        show (w₀ - (b k : ℂ)).re = x₀ - b k by simp [w₀],
        show (w₀ - (b k : ℂ)).im = (γ : ℝ) by simp [w₀]]
      ring
    dsimp only [W]
    rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.re_sum, hw₀_re,
      cauchyPushLoc_def]
    simp_rw [hterm_re]; ring
  have hW_im : W.im = (cauchyPushScale n a b x₀ γ : ℝ) := by
    have hterm_im' : ∀ k : Fin n,
        ((a k : ℂ) / (w₀ - (b k : ℂ))).im =
          -(a k * (γ : ℝ) / ((x₀ - b k) ^ 2 + (γ : ℝ) ^ 2)) := fun k => by
      rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.inv_im, Complex.normSq_apply,
        show (w₀ - (b k : ℂ)).re = x₀ - b k by simp [w₀],
        show (w₀ - (b k : ℂ)).im = (γ : ℝ) by simp [w₀]]
      ring
    dsimp only [W]
    rw [Complex.sub_im, Complex.sub_im, Complex.ofReal_im, Complex.im_sum, hw₀_im, sub_zero,
      coe_cauchyPushScale (fun k => le_of_lt (ha k))]
    simp_rw [hterm_im']
    rw [Finset.sum_neg_distrib, sub_neg_eq_add, mul_add, mul_one, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  have hLHS : -(∑ j : Fin (n + 1), (d j : ℂ) / (w₀ - (x j : ℂ))).im / Real.pi =
      ∑ j : Fin (n + 1), d j * ProbabilityTheory.cauchyPDFReal x₀ γ (x j) := by
    rw [Complex.im_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by simpa [neg_div] using hterm_im j
  have hRHS : -(W⁻¹).im / Real.pi =
      ProbabilityTheory.cauchyPDFReal (cauchyPushLoc n a b x₀ γ)
        (cauchyPushScale n a b x₀ γ) u := by
    rw [neg_inv_im_div_pi hW_ne, hW_re, hW_im, ProbabilityTheory.cauchyPDFReal_def,
      show (cauchyPushLoc n a b x₀ γ - u) ^ 2 = (u - cauchyPushLoc n a b x₀ γ) ^ 2 by ring]
  simpa [d, x] using hLHS.symm.trans (him_eq.trans hRHS)

private lemma measurable_glasserMap (n : ℕ) (a b : Fin n → ℝ) :
    Measurable (glasserMap n a b) := by
  rw [show glasserMap n a b = fun x : ℝ => x - ∑ k : Fin n, a k / (x - b k) from
    funext fun x => glasserMap_apply n a b x]
  exact measurable_id.sub
    (Finset.measurable_sum Finset.univ fun k _ => measurable_const.div (measurable_id.sub_const _))

private lemma measurable_letacMap (n : ℕ) (a b : Fin n → ℝ) (x₀ : ℝ) (γ : ℝ≥0) :
    Measurable (letacMap n a b x₀ γ) := by
  rw [show letacMap n a b x₀ γ = fun x : ℝ => x₀ + (glasserMap n a b x -
      cauchyPushLoc n a b x₀ γ) / (1 + ∑ k : Fin n, a k / ((x₀ - b k) ^ 2 + (γ : ℝ) ^ 2)) from
    funext fun x => letacMap_def n a b x₀ γ x]
  exact measurable_const.add (((measurable_glasserMap n a b).sub_const _).div_const _)

private lemma glasserMap_nonneg_eq_reduced_cauchy (n : ℕ) (a b : Fin n → ℝ)
    (ha : ∀ k, 0 ≤ a k) :
    ∃ (M : ℕ) (a' b' : Fin M → ℝ),
      (∀ i, 0 < a' i) ∧ StrictMono b' ∧ glasserMap n a b =ᵐ[volume] glasserMap M a' b' ∧
        (∀ x₀ (γ : ℝ≥0), cauchyPushLoc n a b x₀ γ = cauchyPushLoc M a' b' x₀ γ) ∧
        (∀ x₀ (γ : ℝ≥0), cauchyPushScale n a b x₀ γ = cauchyPushScale M a' b' x₀ γ) := by
  classical
  let B : Finset ℝ := Finset.image b Finset.univ
  let S : Finset ℝ := B.filter (fun c => ∑ k : Fin n with b k = c, a k ≠ 0)
  let emb : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  let b' : Fin S.card → ℝ := fun i => emb i
  let a' : Fin S.card → ℝ := fun i => ∑ k : Fin n with b k = b' i, a k
  have hsum_fn : ∀ g : ℝ → ℝ, ∑ k : Fin n, a k * g (b k) = ∑ i : Fin S.card, a' i * g (b' i) :=
    fun g => by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := B) (g := b)
        (f := fun k => a k * g (b k)) (fun k _ => Finset.mem_image_of_mem b (Finset.mem_univ k))]
      have hfib : ∀ c ∈ B, (∑ k : Fin n with b k = c, a k * g (b k)) =
          (∑ k : Fin n with b k = c, a k) * g c := fun c _ => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [Finset.sum_congr rfl hfib, ← Finset.sum_subset (Finset.filter_subset _ B : S ⊆ B)]
      · symm
        refine Finset.sum_bij (s := Finset.univ) (t := S) (fun i _ => b' i)
          (fun i _ => Finset.orderEmbOfFin_mem S rfl i) (fun _ _ _ _ h => emb.injective h)
          (fun c hc => ?_) (fun _ _ => rfl)
        obtain ⟨i, rfl⟩ := (Finset.range_orderEmbOfFin S rfl).symm ▸ Finset.mem_coe.mpr hc
        exact ⟨i, Finset.mem_univ i, rfl⟩
      · intro c hcB hcS
        simp only [Finset.mem_filter, hcB, true_and, not_not] at hcS; rw [hcS, zero_mul]
  refine ⟨S.card, a', b', fun i => lt_of_le_of_ne (Finset.sum_nonneg fun k _ => ha k)
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl i)).2.symm, emb.strictMono,
    Filter.Eventually.of_forall fun x => ?_, fun x₀ γ => ?_, fun x₀ γ => ?_⟩
  · simp only [glasserMap_apply, div_eq_mul_inv]; rw [hsum_fn (fun c => (x - c)⁻¹)]
  · simp only [cauchyPushLoc_def, mul_div_assoc]
    rw [hsum_fn (fun c => (x₀ - c) / ((x₀ - c) ^ 2 + (γ : ℝ) ^ 2))]
  · simp only [cauchyPushScale_def, div_eq_mul_inv]
    rw [hsum_fn (fun c => ((x₀ - c) ^ 2 + (γ : ℝ) ^ 2)⁻¹)]

private lemma lintegral_set_ofReal_cauchyPDF (x₁ : ℝ) (γ₁ : ℝ≥0) {t : Set ℝ}
    (ht : MeasurableSet t) :
    ∫⁻ x in t, ProbabilityTheory.cauchyPDF x₁ γ₁ x =
      ENNReal.ofReal (∫ x : ℝ, t.indicator (ProbabilityTheory.cauchyPDFReal x₁ γ₁) x) := by
  rw [← lintegral_indicator ht, show t.indicator (ProbabilityTheory.cauchyPDF x₁ γ₁) =
      fun x => ENNReal.ofReal (t.indicator (ProbabilityTheory.cauchyPDFReal x₁ γ₁) x) from
    funext fun x => by by_cases hx : x ∈ t <;> simp [hx, ProbabilityTheory.cauchyPDF_def]]
  refine (ofReal_integral_eq_lintegral_ofReal
    ((ProbabilityTheory.integrable_cauchyPDFReal x₁).indicator ht)
    (Filter.Eventually.of_forall fun x => ?_)).symm
  by_cases hx : x ∈ t
  · simp only [Set.indicator_of_mem hx, ProbabilityTheory.cauchyPDFReal_def]; positivity
  · simp [hx]

/-- **General Letac Cauchy-law pushforward for positive weights and ordered poles (`EIMT.tex:109`,
Ref. [5])**. -/
theorem map_glasserMap_cauchyMeasure_pos {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    (ProbabilityTheory.cauchyMeasure x₀ γ).map (glasserMap n a b) =
      ProbabilityTheory.cauchyMeasure (cauchyPushLoc n a b x₀ γ)
        (cauchyPushScale n a b x₀ γ) := by
  refine Measure.ext fun s hs => ?_
  have hm := measurable_glasserMap n a b
  have hγ' := cauchyPushScale_ne_zero (fun k => le_of_lt (ha k)) b x₀ hγ
  rw [Measure.map_apply hm hs, ProbabilityTheory.cauchyMeasure_of_scale_ne_zero x₀ hγ,
    ProbabilityTheory.cauchyMeasure_of_scale_ne_zero _ hγ', withDensity_apply _ (hs.preimage hm),
    withDensity_apply _ hs, lintegral_set_ofReal_cauchyPDF x₀ γ (hs.preimage hm),
    lintegral_set_ofReal_cauchyPDF _ _ hs]
  congr 1
  let F : ℝ → ℝ := s.indicator 1
  have hind_eq : (glasserMap n a b ⁻¹' s).indicator (ProbabilityTheory.cauchyPDFReal x₀ γ) =
      fun x : ℝ => ProbabilityTheory.cauchyPDFReal x₀ γ x * F (glasserMap n a b x) := by
    ext x; by_cases hx : glasserMap n a b x ∈ s
    · simp only [F, Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_preimage.mpr hx),
        Pi.one_apply, mul_one]
    · simp only [F, Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (mt Set.mem_preimage.mp hx), mul_zero]
  have hint : Integrable (fun x : ℝ =>
      ProbabilityTheory.cauchyPDFReal x₀ γ x * F (glasserMap n a b x)) :=
    hind_eq ▸ (ProbabilityTheory.integrable_cauchyPDFReal x₀).indicator (hs.preimage hm)
  rw [hind_eq, integral_mul_comp_glasserMap_eq_sum ha hb hint]
  congr 1 with u
  rw [(Finset.sum_congr rfl fun j _ => mul_comm _ _).trans
    (glasser_cauchy_branch_density_identity ha hb x₀ hγ u)]
  by_cases hu : u ∈ s <;> simp [F, hu]

/-- **General Letac Cauchy-law pushforward (`EIMT.tex:109`, Ref. [5])**:
for any `n : ℕ`, `a_k ≥ 0`, arbitrary `b : Fin n → ℝ`, `x₀ : ℝ`, and `γ ≠ 0`. -/
theorem map_glasserMap_cauchyMeasure {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    (ProbabilityTheory.cauchyMeasure x₀ γ).map (glasserMap n a b) =
      ProbabilityTheory.cauchyMeasure (cauchyPushLoc n a b x₀ γ)
        (cauchyPushScale n a b x₀ γ) := by
  obtain ⟨M, a', b', ha', hb', hmap_ae, hloc, hscale⟩ :=
    glasserMap_nonneg_eq_reduced_cauchy n a b ha
  have hac : ProbabilityTheory.cauchyMeasure x₀ γ ≪ volume :=
    (ProbabilityTheory.cauchyMeasure_of_scale_ne_zero x₀ hγ) ▸ withDensity_absolutelyContinuous _ _
  rw [Measure.map_congr (hac.ae_eq hmap_ae),
    map_glasserMap_cauchyMeasure_pos ha' hb' x₀ hγ, hloc x₀ γ, hscale x₀ γ]

/-- **Normalized Letac `MeasurePreserving` theorem (`EIMT.tex:109`, Ref. [5])**:
for `a_k ≥ 0`, `x₀ : ℝ`, and `γ ≠ 0`, `letacMap n a b x₀ γ` preserves `cauchyMeasure x₀ γ`. -/
theorem letac_normalized_cauchy_measurePreserving {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ k, 0 ≤ a k) (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    MeasurePreserving (letacMap n a b x₀ γ)
      (ProbabilityTheory.cauchyMeasure x₀ γ) (ProbabilityTheory.cauchyMeasure x₀ γ) := by
  refine ⟨measurable_letacMap n a b x₀ γ, ?_⟩
  let s : ℝ := 1 + ∑ k : Fin n, a k / ((x₀ - b k) ^ 2 + (γ : ℝ) ^ 2)
  have hs_pos : 0 < s := by
    have hnn : 0 ≤ ∑ k : Fin n, a k / ((x₀ - b k) ^ 2 + (γ : ℝ) ^ 2) :=
      Finset.sum_nonneg fun k _ => div_nonneg (ha k) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  let m : ℝ := cauchyPushLoc n a b x₀ γ
  let aff : ℝ → ℝ := fun y => (x₀ - m / s) + s⁻¹ * y
  have hcomp : letacMap n a b x₀ γ = aff ∘ glasserMap n a b :=
    funext fun x => by simp only [Function.comp_apply, letacMap_def, aff, m, s]; ring
  have haff : Measurable aff :=
    (continuous_const.add (continuous_const.mul continuous_id)).measurable
  rw [hcomp, ← Measure.map_map haff (measurable_glasserMap n a b),
    map_glasserMap_cauchyMeasure ha x₀ hγ, TauCeti.Probability.cauchyMeasure_map_affine]
  have hscale : ‖s⁻¹‖₊ * cauchyPushScale n a b x₀ γ = γ := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
      coe_cauchyPushScale ha]
    change s⁻¹ * ((γ : ℝ) * s) = (γ : ℝ); field_simp [hs_pos.ne']
  rw [show x₀ - m / s + s⁻¹ * m = x₀ by ring, hscale]

/-- Every iterate `(letacMap n a b x₀ γ)^[k]` preserves `cauchyMeasure x₀ γ`. -/
theorem letac_normalized_cauchy_iterate_measurePreserving {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ k, 0 ≤ a k) (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (k : ℕ) :
    MeasurePreserving (letacMap n a b x₀ γ)^[k]
      (ProbabilityTheory.cauchyMeasure x₀ γ) (ProbabilityTheory.cauchyMeasure x₀ γ) :=
  (letac_normalized_cauchy_measurePreserving ha x₀ hγ).iterate k

/-- Cauchy-measure integral invariance under `letacMap`. -/
theorem letac_cauchy_integral_invariance {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : AEStronglyMeasurable g (ProbabilityTheory.cauchyMeasure x₀ γ)) :
    ∫ x : ℝ, g (letacMap n a b x₀ γ x) ∂ProbabilityTheory.cauchyMeasure x₀ γ =
      ∫ x : ℝ, g x ∂ProbabilityTheory.cauchyMeasure x₀ γ := by
  have hmp := letac_normalized_cauchy_measurePreserving (b := b) ha x₀ hγ
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hg)).symm

/-- General Cauchy-density integral transformation under `glasserMap`. -/
theorem glasser_cauchy_integral_identity {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) :
    ∫ x : ℝ, g (glasserMap n a b x) * ProbabilityTheory.cauchyPDFReal x₀ γ x =
      ∫ u : ℝ, g u * ProbabilityTheory.cauchyPDFReal
        (cauchyPushLoc n a b x₀ γ) (cauchyPushScale n a b x₀ γ) u := by
  have hγ' := cauchyPushScale_ne_zero ha b x₀ hγ
  have hgm : AEStronglyMeasurable g
      ((ProbabilityTheory.cauchyMeasure x₀ γ).map (glasserMap n a b)) := by
    rw [map_glasserMap_cauchyMeasure ha x₀ hγ,
      ProbabilityTheory.cauchyMeasure_of_scale_ne_zero _ hγ']
    exact hg.mono_ac (withDensity_absolutelyContinuous _ _)
  simp_rw [mul_comm (g _), ← smul_eq_mul, ← TauCeti.Probability.integral_cauchyMeasure_eq x₀ hγ,
    ← TauCeti.Probability.integral_cauchyMeasure_eq _ hγ', ← map_glasserMap_cauchyMeasure ha x₀ hγ]
  exact (integral_map (measurable_glasserMap n a b).aemeasurable hgm).symm

/-- Standard Cauchy-law invariance under inversion `x ↦ x⁻¹` (`n = 1` pure-pole case). -/
theorem inv_cauchyMeasure_measurePreserving :
    MeasurePreserving (fun x : ℝ => x⁻¹)
      (ProbabilityTheory.cauchyMeasure 0 1) (ProbabilityTheory.cauchyMeasure 0 1) := by
  refine ⟨measurable_inv, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply measurable_inv hs,
    ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
    withDensity_apply _ (hs.preimage measurable_inv), withDensity_apply _ hs]
  let t : Set ℝ := ((fun x : ℝ => x⁻¹) ⁻¹' s) \ {0}
  have ht_meas : MeasurableSet t := (hs.preimage measurable_inv).diff (measurableSet_singleton 0)
  have hnull : ∀ u : Set ℝ, u \ {0} =ᵐ[volume] u := fun u =>
    sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton 0))
  have himg : (fun x : ℝ => x⁻¹) '' t = s \ {0} := by
    ext y; simp only [t, Set.mem_image, Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, ⟨hxs, hx0⟩, hxy⟩ => hxy ▸ ⟨hxs, inv_ne_zero hx0⟩,
      fun ⟨hys, hy0⟩ => ⟨y⁻¹, ⟨by simpa using hys, inv_ne_zero hy0⟩, inv_inv y⟩⟩
  rw [← setLIntegral_congr (hnull s), ← setLIntegral_congr (hnull _), ← himg,
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul ht_meas
      (fun x hx => (hasDerivAt_inv hx.2).hasDerivWithinAt) inv_injective.injOn]
  refine setLIntegral_congr_fun ht_meas fun x hx => ?_
  have hx0 : x ≠ 0 := hx.2
  simp only [ProbabilityTheory.cauchyPDF_def, ProbabilityTheory.cauchyPDFReal_def,
    NNReal.coe_one, sub_zero, one_pow, mul_one]
  rw [abs_neg, abs_inv, abs_of_nonneg (sq_nonneg x),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg x))]
  congr 1; field_simp; ring

/-! ### 3. Lebesgue `MeasurePreserving` & Iterated Cauchy–Schlömilch Gaussian Chain (Eq. (26)) -/

/-- For any `n : ℕ`, `a_k ≥ 0`, and `b : Fin n → ℝ`, `glasserMap n a b` preserves `volume`. -/
theorem glasserMap_measurePreserving {n : ℕ} {a : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (b : Fin n → ℝ) :
    MeasurePreserving (glasserMap n a b) volume volume := by
  have hm := measurable_glasserMap n a b
  refine ⟨hm, (Measure.ext_of_Ioc volume (volume.map (glasserMap n a b)) fun c d _ => ?_).symm⟩
  rw [Measure.map_apply hm measurableSet_Ioc]
  let F : ℝ → ℝ := (Ioc c d).indicator 1
  have hF_comp : Integrable (fun x : ℝ => F (glasserMap n a b x)) :=
    (integrable_comp_glasserMap_iff ha).mpr
      ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne))
  have hmeas_pre : MeasurableSet (glasserMap n a b ⁻¹' Ioc c d) := measurableSet_Ioc.preimage hm
  have hind : (fun x : ℝ => F (glasserMap n a b x)) =
      (glasserMap n a b ⁻¹' Ioc c d).indicator 1 := by
    ext x; by_cases hx : glasserMap n a b x ∈ Ioc c d
    · simp only [F, Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_preimage.mpr hx),
        Pi.one_apply]
    · simp only [F, Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (mt Set.mem_preimage.mp hx)]
  have hfin_pre : volume (glasserMap n a b ⁻¹' Ioc c d) ≠ ⊤ :=
    ((integrableOn_const_iff (C := (1 : ℝ))).mp
      ((integrable_indicator_iff hmeas_pre).mp (hind ▸ hF_comp))).elim
      (fun h0 => by simp at h0) (fun hlt => hlt.ne)
  have hint_eq := glasser_integral_deg_zero ha hF_comp
  rw [hind, integral_indicator_one hmeas_pre, integral_indicator_one measurableSet_Ioc] at hint_eq
  exact (ENNReal.toReal_eq_toReal_iff' measure_Ioc_lt_top.ne hfin_pre).mp hint_eq.symm

/-- Every iterate `(glasserMap n a b)^[k]` (`k : ℕ`) preserves Lebesgue `volume`. -/
theorem glasserMap_iterate_measurePreserving {n : ℕ} {a : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (b : Fin n → ℝ) (k : ℕ) : MeasurePreserving (glasserMap n a b)^[k] volume volume :=
  (glasserMap_measurePreserving ha b).iterate k

/-- Integrability equivalence for arbitrary iterates `(glasserMap n a b)^[k]`. -/
theorem integrable_comp_glasserMap_iterate_iff {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (k : ℕ) {F : ℝ → ℝ} :
    Integrable (fun x : ℝ => F ((glasserMap n a b)^[k] x)) ↔ Integrable F := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [Function.iterate_succ_apply]
    exact (integrable_comp_glasserMap_iff (n := n) (a := a) (b := b) ha
      (F := fun y => F ((glasserMap n a b)^[k] y))).trans ih

/-- Iterated degree-0 reduction identity: `∫ x, F (u^[k] x) = ∫ x, F x` for all `k : ℕ`. -/
theorem glasser_iterate_integral_deg_zero {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (k : ℕ) {F : ℝ → ℝ} (hF : Integrable (fun x : ℝ => F ((glasserMap n a b)^[k] x))) :
    ∫ x : ℝ, F ((glasserMap n a b)^[k] x) = ∫ x : ℝ, F x := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [Function.iterate_succ_apply] at hF ⊢
    rw [glasser_integral_deg_zero (n := n) (a := a) (b := b) ha
      (F := fun y => F ((glasserMap n a b)^[k] y)) hF]
    exact ih ((integrable_comp_glasserMap_iff (n := n) (a := a) (b := b) ha
      (F := fun y => F ((glasserMap n a b)^[k] y))).mp hF)

/-- The classical Cauchy–Schlömilch map `x ↦ x - 1 / x` preserves Lebesgue `volume`. -/
theorem cauchy_schlomilch_measurePreserving :
    MeasurePreserving (fun x : ℝ => x - 1 / x) volume volume := by
  rw [show (fun x : ℝ => x - 1 / x) = glasserMap 1 (fun _ => 1) (fun _ => 0) from
    funext fun x => by simp [glasserMap_apply]]
  exact glasserMap_measurePreserving (fun _ => zero_le_one) (fun _ => 0)

/-- **Iterated Cauchy–Schlömilch Gaussian chain (`EIMT.tex:109–111`, Eq. (26))**:
for every `k : ℕ`, `∫ x, exp (-((y ↦ y - 1 / y)^[k] x)^2) = √π`. -/
theorem iterated_cauchy_schlomilch_gaussian (k : ℕ) :
    ∫ x : ℝ, Real.exp (-((fun y : ℝ => y - 1 / y)^[k] x) ^ 2) = Real.sqrt Real.pi := by
  have hmap : glasserMap 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) =
      fun y : ℝ => y - 1 / y := funext fun y => by simp [glasserMap_apply]
  have hint := (integrable_comp_glasserMap_iterate_iff (n := 1) (a := fun _ => 1)
    (b := fun _ => 0) (fun _ => zero_le_one) k (F := fun y => Real.exp (-y ^ 2))).mpr
      ((integrable_exp_neg_mul_sq zero_lt_one).congr (Filter.Eventually.of_forall fun y => by simp))
  have hred := glasser_iterate_integral_deg_zero (n := 1) (a := fun _ => 1) (b := fun _ => 0)
    (fun _ => zero_le_one) k (F := fun y => Real.exp (-y ^ 2)) hint
  rw [hmap] at hred; rw [hred]; simpa using integral_gaussian 1

/-- First iterate of `y ↦ y - 1 / y` in explicit rational form (Equation (26)). -/
theorem cauchy_schlomilch_first_iterate_eq {x : ℝ} (hx : x ≠ 0) :
    (fun y : ℝ => y - 1 / y)^[1] x = (x ^ 2 - 1) / x := by
  simp only [Function.iterate_one]; field_simp

/-- Second iterate of `y ↦ y - 1 / y` in explicit rational form `(x^4 - 3 x^2 + 1)/(x (x^2 - 1))`
(repairing the printed numerator `1 - 2 x` in Equation (26)). -/
theorem cauchy_schlomilch_second_iterate_eq {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) :
    (fun y : ℝ => y - 1 / y)^[2] x = (x ^ 4 - 3 * x ^ 2 + 1) / (x * (x ^ 2 - 1)) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  field_simp; ring

/-- First Gaussian integral in Equation (26): `∫ x, exp (-((x^2 - 1) / x)^2) = √π`. -/
theorem cauchy_schlomilch_first_iterate_gaussian :
    ∫ x : ℝ, Real.exp (-((x ^ 2 - 1) / x) ^ 2) = Real.sqrt Real.pi := by
  have hae : (fun x : ℝ => Real.exp (-((x ^ 2 - 1) / x) ^ 2)) =ᵐ[volume]
      fun x : ℝ => Real.exp (-((fun y : ℝ => y - 1 / y)^[1] x) ^ 2) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    rw [cauchy_schlomilch_first_iterate_eq (by simpa using hx)]
  rw [integral_congr_ae hae]; exact iterated_cauchy_schlomilch_gaussian 1

/-- Corrected second Gaussian integral in Equation (26):
`∫ x, exp (-((x^4 - 3 x^2 + 1) / (x (x^2 - 1)))^2) = √π`. -/
theorem cauchy_schlomilch_second_iterate_gaussian :
    ∫ x : ℝ, Real.exp (-((x ^ 4 - 3 * x ^ 2 + 1) / (x * (x ^ 2 - 1))) ^ 2) =
      Real.sqrt Real.pi := by
  have hae : (fun x : ℝ => Real.exp (-((x ^ 4 - 3 * x ^ 2 + 1) / (x * (x ^ 2 - 1))) ^ 2))
      =ᵐ[volume] fun x : ℝ => Real.exp (-((fun y : ℝ => y - 1 / y)^[2] x) ^ 2) := by
    filter_upwards [compl_mem_ae_iff.mpr (Set.Finite.measure_zero (by simp) volume :
      volume ({(0 : ℝ), 1, -1} : Set ℝ) = 0)] with x hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rw [cauchy_schlomilch_second_iterate_eq hx.1 (fun h => by
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with rfl | rfl <;> tauto)]
  rw [integral_congr_ae hae]; exact iterated_cauchy_schlomilch_gaussian 2

/-- **Counterexample to the printed second iterate in Equation (26) (`EIMT.tex:111`)**:
the printed numerator `1 - 2 x` disagrees at `x = 2`, is non-integrable on `ℝ`, and has
divergent Lebesgue integral `∫⁻ = ⊤`. -/
theorem eq26_printed_counterexample :
    (fun y : ℝ => y - 1 / y)^[2] (2 : ℝ) ≠ (1 - 2 * (2 : ℝ)) / (2 * (2 ^ 2 - 1)) ∧
      ¬ Integrable (fun x : ℝ => Real.exp (-((1 - 2 * x) / (x * (x ^ 2 - 1))) ^ 2)) ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-((1 - 2 * x) / (x * (x ^ 2 - 1))) ^ 2))) = ⊤ := by
  have hnot_int : ¬ Integrable
      (fun x : ℝ => Real.exp (-((1 - 2 * x) / (x * (x ^ 2 - 1))) ^ 2)) := fun hf => by
    have hconst : IntegrableOn (fun _ : ℝ => Real.exp (-1)) (Ici 2) := by
      refine hf.integrableOn.mono' aestronglyMeasurable_const
        (ae_restrict_of_forall_mem measurableSet_Ici fun x hx => ?_)
      have hx2 : (2 : ℝ) ≤ x := hx; have hden : 0 < x * (x ^ 2 - 1) := by nlinarith
      have hrat : |(1 - 2 * x) / (x * (x ^ 2 - 1))| ≤ 1 := by
        rw [abs_div, abs_of_pos hden, abs_of_neg (by linarith)]
        exact (div_le_one hden).mpr (by nlinarith [show x * (x ^ 2 - 1) - -(1 - 2 * x) =
          (x - 2) * (x ^ 2 + 2 * x + 1) + 3 by ring, sq_nonneg x])
      have hsq := sq_le_sq' (abs_le.mp hrat).1 (abs_le.mp hrat).2
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (by linarith)
    rcases (integrableOn_const_iff (C := Real.exp (-1))).mp hconst with h0 | hfin
    · exact (Real.exp_pos (-1)).ne' (eNorm_eq_zero.mp h0)
    · exact hfin.ne Real.volume_Ici
  have hf_meas : AEStronglyMeasurable
      (fun x : ℝ => Real.exp (-((1 - 2 * x) / (x * (x ^ 2 - 1))) ^ 2)) volume :=
    (Real.continuous_exp.measurable.comp
      (((measurable_const.sub (measurable_const.mul measurable_id)).div
        (measurable_id.mul ((measurable_id.pow_const 2).sub measurable_const))).pow_const
        2).neg).aestronglyMeasurable
  have hlin_top : (∫⁻ x : ℝ,
      ENNReal.ofReal (Real.exp (-((1 - 2 * x) / (x * (x ^ 2 - 1))) ^ 2))) = ⊤ := by
    by_contra hne
    have hfin : HasFiniteIntegral
        (fun x : ℝ => Real.exp (-((1 - 2 * x) / (x * (x ^ 2 - 1))) ^ 2)) volume := by
      rw [HasFiniteIntegral]
      refine (lt_top_iff_ne_top.mpr hne).trans_eq' (lintegral_congr fun x => ?_)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    exact hnot_int ⟨hf_meas, hfin⟩
  refine ⟨by simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
    Function.comp_apply]; norm_num, hnot_int, hlin_top⟩

/-! ### 4. Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for Glasser's polynomial reduction theorem (`n = 2`, positive
residues, strictly increasing poles, degree-2 polynomial, and `F(y) = exp(-y^2)`). -/
theorem nonvacuity_glasser_reduction_witness :
    ∃ (n : ℕ) (a b : Fin n → ℝ) (p : Polynomial ℝ) (F : ℝ → ℝ),
      n = 2 ∧ (∀ k, 0 < a k) ∧ StrictMono b ∧ p.natDegree = 2 ∧
        Integrable (fun x : ℝ => p.eval x * F (glasserMap n a b x)) ∧
        (glasserPolyTransform n a b p).natDegree = 2 ∧
        ∫ x : ℝ, p.eval x * F (glasserMap n a b x) =
          ∫ u : ℝ, (glasserPolyTransform n a b p).eval u * F u := by
  let a : Fin 2 → ℝ := ![1, 3]; let b : Fin 2 → ℝ := ![-1, 2]
  let p : Polynomial ℝ := X ^ 2; let F : ℝ → ℝ := fun y => Real.exp (-y ^ 2)
  have ha : ∀ k, 0 < a k := fun k => by fin_cases k <;> norm_num [a]
  have hb : StrictMono b := Fin.strictMono_iff_lt_succ.mpr fun k => by fin_cases k; norm_num [b]
  have hp_deg : p.natDegree = 2 := by simp [p]
  have hdom : Integrable (fun x : ℝ => Real.exp 25 * (x ^ 2 * Real.exp (-(1 / 4 : ℝ) * x ^ 2))) :=
    ((integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (-1 : ℝ) < 2)).congr (Filter.Eventually.of_forall fun x => by
        dsimp only; rw [Real.rpow_two])).const_mul _
  have hmeas : AEStronglyMeasurable (fun x : ℝ => p.eval x * F (glasserMap 2 a b x)) volume :=
    (p.continuous.measurable.mul
      ((Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).measurable.comp
        (measurable_glasserMap 2 a b))).aestronglyMeasurable
  have hint : Integrable (fun x : ℝ => p.eval x * F (glasserMap 2 a b x)) := by
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
    simp only [p, F, eval_pow, eval_X, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x),
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-glasserMap 2 a b x ^ 2) ≤
        Real.exp 25 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
      by_cases hx : 10 ≤ |x|
      · have hmap : glasserMap 2 a b x = x - (1 / (x + 1) + 3 / (x - 2)) := by
          simp [glasserMap_apply, Fin.sum_univ_two, a, b]
        have h1 : 9 ≤ |x + 1| := by
          have := abs_sub_abs_le_abs_sub x (-1)
          rw [show x - (-1 : ℝ) = x + 1 by ring, abs_neg, abs_one] at this; linarith
        have h2 : 8 ≤ |x - 2| := by
          have := abs_sub_abs_le_abs_sub x 2
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this; linarith
        have htail : |1 / (x + 1) + 3 / (x - 2)| ≤ 1 := (abs_add_le _ _).trans (by
          rw [abs_div, abs_div, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 9) h1,
            div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 8) h2])
        have hu_abs : |x| / 2 ≤ |glasserMap 2 a b x| := by
          have := abs_sub_abs_le_abs_sub x (1 / (x + 1) + 3 / (x - 2))
          rw [← hmap] at this; linarith
        have hu_sq : (1 / 4 : ℝ) * x ^ 2 ≤ glasserMap 2 a b x ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hu_abs 2
          rw [div_pow, sq_abs, sq_abs] at hsq; linarith
        exact (Real.exp_le_exp.mpr (by linarith)).trans
          (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by norm_num)))
      · push Not at hx
        have hsq := sq_le_sq' (abs_lt.mp hx).1.le (abs_lt.mp hx).2.le
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (glasserMap 2 a b x)])
    exact (mul_le_mul_of_nonneg_left hexp (sq_nonneg x)).trans_eq (by ring)
  exact ⟨2, a, b, p, F, rfl, ha, hb, hp_deg, hint,
    (glasserPolyTransform_natDegree 2 a b p).trans hp_deg,
    glasser_polynomial_reduction (fun k => le_of_lt (ha k)) p hint⟩

/-- Joint non-vacuity witness for Letac's Cauchy-law pushforward and `MeasurePreserving`
invariance (`n = 2`, `x₀ = 1`, `γ = 2`, `a = ![1, 3]`, `b = ![-1, 2]`). -/
theorem nonvacuity_letac_cauchy_witness :
    let a : Fin 2 → ℝ := ![1, 3]
    let b : Fin 2 → ℝ := ![-1, 2]
    let γ : ℝ≥0 := 2
    (∀ k, 0 < a k) ∧ StrictMono b ∧ γ ≠ 0 ∧
      cauchyPushLoc 2 a b 1 γ = 27 / 20 ∧ (cauchyPushScale 2 a b 1 γ : ℝ) = 69 / 20 ∧
      (ProbabilityTheory.cauchyMeasure 1 γ).map (glasserMap 2 a b) =
        ProbabilityTheory.cauchyMeasure (cauchyPushLoc 2 a b 1 γ)
          (cauchyPushScale 2 a b 1 γ) ∧
      MeasurePreserving (letacMap 2 a b 1 γ)
        (ProbabilityTheory.cauchyMeasure 1 γ) (ProbabilityTheory.cauchyMeasure 1 γ) := by
  intro a b γ
  have ha : ∀ k, 0 < a k := fun k => by fin_cases k <;> norm_num [a]
  have hb : StrictMono b := Fin.strictMono_iff_lt_succ.mpr fun k => by fin_cases k; norm_num [b]
  have hloc : cauchyPushLoc 2 a b 1 γ = 27 / 20 := by
    simp only [cauchyPushLoc_def, Fin.sum_univ_two, a, b, γ]; norm_num
  have hscale : (cauchyPushScale 2 a b 1 γ : ℝ) = 69 / 20 := by
    rw [coe_cauchyPushScale (fun k => le_of_lt (ha k))]
    simp only [Fin.sum_univ_two, a, b, γ]; norm_num
  exact ⟨ha, hb, by norm_num [γ], hloc, hscale, map_glasserMap_cauchyMeasure_pos ha hb 1
    (by norm_num [γ]), letac_normalized_cauchy_measurePreserving (fun k => le_of_lt (ha k)) 1
      (by norm_num [γ])⟩

end

end Papers.arxiv_2512_11910
