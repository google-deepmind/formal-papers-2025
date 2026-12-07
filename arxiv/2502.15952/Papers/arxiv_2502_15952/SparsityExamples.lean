module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15952.FeedForwardSparsity
public import Papers.arxiv_2502_15952.ZeroKKTExample

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Feed-Forward Sparsity Joint Non-Vacuity Example (`bal_r1_kkt`, `main_thm_sp`)

Concrete intended-domain joint non-vacuity example for Lemma `\label{bal_r1_kkt}` and Theorem
`\label{main_thm_sp}` from Kumar & Haupt, `arXiv:2502.15952v3`.

Constructs a 2-layer homogeneous feed-forward network (`M = 2`, widths `![1, 2, 1]`, cubic ReLU
activation `σ(t) = max(t, 0)^3` with `p = 3`, `α = 0`, total homogeneity degree `L = 4`), a
balanced positive second-order KKT point `spWStar` with nonempty zero-preserving subset
`ffKKTZeroSubset spDims spWStar`, and a unit stable-set initialization `spW0 ∈ stableSet ...
spWStar` with `spW0 ≠ spWStar` and nontrivial weight support on the zero-preserving subset
(`‖projZeroSub (ffKKTZeroSubset spDims spWStar) spW0‖ = 1 / 10`), jointly inhabiting `bal_r1_kkt`
and `main_thm_sp`.

## Main declarations

* `spDims`, `spDims_last`, `spVec`, `spDataX`, `spDataY`, `spWStar`, `spW0`: 2-layer feed-forward
  cubic-ReLU network and training setup.
* `sp_ncf`, `sp_ncf_grad`, `sp_kkt`, `sp_balanced`, `sp_zeroSubset_nontrivial`: explicit NCF,
  `Δ`-second-order KKT verification (`Δ = 3√3/2`), balancedness (`bal_r1_kkt`), and nonempty
  `ffKKTZeroSubset` with nonzero `projZeroSub wz spW0`.
* `sp_ncfSol_and_stableSet`: explicit finite-time blowup NCF trajectory (`Tb = (100/99)/(3√3)`)
  establishing `spW0 ∈ stableSet`.
* `main_thm_sp_nonvacuous`: joint non-vacuity example instantiating `main_thm_sp`.

## Source correspondence

* `sample.tex`:
  - Lem. `\label{bal_r1_kkt}` & Thm. `\label{main_thm_sp}` intended-domain non-vacuity:
    `sp_balanced`, `sp_zeroSubset_nontrivial`, `main_thm_sp_nonvacuous`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section SparsityExample

/-- Layer widths `[1, 2, 1]` for a 2-layer (`M = 2`) feed-forward network with 2 hidden
neurons. -/
def spDims : Fin 3 → ℕ := ![1, 2, 1]

theorem spDims_last : spDims (Fin.last 2) = 1 := rfl

/-- Weight coordinate index for incoming weight $a$ of hidden neuron 0 (`W_0[0, 0]`). -/
noncomputable def spIdxA : Fin (ffTotalDim spDims) :=
  ffIdxEquiv spDims ⟨0, (⟨0, by decide⟩, ⟨0, by decide⟩)⟩

/-- Weight coordinate index for incoming weight $b$ of hidden neuron 1 (`W_0[1, 0]`). -/
noncomputable def spIdxB : Fin (ffTotalDim spDims) :=
  ffIdxEquiv spDims ⟨0, (⟨1, by decide⟩, ⟨0, by decide⟩)⟩

/-- Weight coordinate index for outgoing weight $u$ of hidden neuron 0 (`W_1[0, 0]`). -/
noncomputable def spIdxU : Fin (ffTotalDim spDims) :=
  ffIdxEquiv spDims ⟨1, (⟨0, by decide⟩, ⟨0, by decide⟩)⟩

/-- Weight coordinate index for outgoing weight $v$ of hidden neuron 1 (`W_1[0, 1]`). -/
noncomputable def spIdxV : Fin (ffTotalDim spDims) :=
  ffIdxEquiv spDims ⟨1, (⟨0, by decide⟩, ⟨1, by decide⟩)⟩

private lemma sp_ext {x y : EuclideanSpace ℝ (Fin (ffTotalDim spDims))}
    (hA : x spIdxA = y spIdxA) (hB : x spIdxB = y spIdxB)
    (hU : x spIdxU = y spIdxU) (hV : x spIdxV = y spIdxV) : x = y := by
  ext idx
  have hid : ffIdxEquiv spDims ((ffIdxEquiv spDims).symm idx) = idx :=
    Equiv.apply_symm_apply _ _
  rw [← hid]
  rcases (ffIdxEquiv spDims).symm idx with ⟨l, i, j⟩
  fin_cases l
  · fin_cases i <;> fin_cases j
    · exact hA
    · exact hB
  · fin_cases i; fin_cases j
    · exact hU
    · exact hV

private lemma sp_sum_univ (f : Fin (ffTotalDim spDims) → ℝ) :
    (∑ idx : Fin (ffTotalDim spDims), f idx) =
      f spIdxA + f spIdxB + f spIdxU + f spIdxV := by
  rw [← Equiv.sum_comp (ffIdxEquiv spDims), Fintype.sum_sigma, Fin.sum_univ_two]
  simp only [Fintype.sum_prod_type]
  have s0 : (∑ a : Fin (spDims (0 : Fin 2).succ), ∑ b : Fin (spDims (0 : Fin 2).castSucc),
      f (ffIdxEquiv spDims ⟨(0 : Fin 2), (a, b)⟩)) = f spIdxA + f spIdxB := by
    change (∑ a : Fin 2, ∑ b : Fin 1, f (ffIdxEquiv spDims ⟨(0 : Fin 2), (a, b)⟩)) = _
    rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    rfl
  have s1 : (∑ a : Fin (spDims (1 : Fin 2).succ), ∑ b : Fin (spDims (1 : Fin 2).castSucc),
      f (ffIdxEquiv spDims ⟨(1 : Fin 2), (a, b)⟩)) = f spIdxU + f spIdxV := by
    change (∑ a : Fin 1, ∑ b : Fin 2, f (ffIdxEquiv spDims ⟨(1 : Fin 2), (a, b)⟩)) = _
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    rfl
  rw [s0, s1]
  ring

/-- Pack four scalar weights `(a, b, u, v)` into `EuclideanSpace ℝ (Fin (ffTotalDim spDims))`,
representing incoming weights `(a, b)` for hidden neurons `0, 1` and outgoing weights `(u, v)`. -/
noncomputable def spVec (a b u v : ℝ) : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) :=
  ffPack spDims fun l ↦ match l with
    | ⟨0, _⟩ => Matrix.of fun i _ ↦ if i.val = 0 then a else b
    | ⟨1, _⟩ => Matrix.of fun _ j ↦ if j.val = 0 then u else v

@[simp]
theorem spVec_idxA (a b u v : ℝ) : spVec a b u v spIdxA = a := by
  simpa [spVec, spIdxA] using
    ffPack_apply spDims (fun l ↦ match l with
      | ⟨0, _⟩ => Matrix.of fun i _ ↦ if i.val = 0 then a else b
      | ⟨1, _⟩ => Matrix.of fun _ j ↦ if j.val = 0 then u else v)
      0 ⟨0, by decide⟩ ⟨0, by decide⟩

@[simp]
theorem spVec_idxB (a b u v : ℝ) : spVec a b u v spIdxB = b := by
  simpa [spVec, spIdxB] using
    ffPack_apply spDims (fun l ↦ match l with
      | ⟨0, _⟩ => Matrix.of fun i _ ↦ if i.val = 0 then a else b
      | ⟨1, _⟩ => Matrix.of fun _ j ↦ if j.val = 0 then u else v)
      0 ⟨1, by decide⟩ ⟨0, by decide⟩

@[simp]
theorem spVec_idxU (a b u v : ℝ) : spVec a b u v spIdxU = u := by
  simpa [spVec, spIdxU] using
    ffPack_apply spDims (fun l ↦ match l with
      | ⟨0, _⟩ => Matrix.of fun i _ ↦ if i.val = 0 then a else b
      | ⟨1, _⟩ => Matrix.of fun _ j ↦ if j.val = 0 then u else v)
      1 ⟨0, by decide⟩ ⟨0, by decide⟩

@[simp]
theorem spVec_idxV (a b u v : ℝ) : spVec a b u v spIdxV = v := by
  simpa [spVec, spIdxV] using
    ffPack_apply spDims (fun l ↦ match l with
      | ⟨0, _⟩ => Matrix.of fun i _ ↦ if i.val = 0 then a else b
      | ⟨1, _⟩ => Matrix.of fun _ j ↦ if j.val = 0 then u else v)
      1 ⟨0, by decide⟩ ⟨1, by decide⟩

private lemma sp_decomp (w : EuclideanSpace ℝ (Fin (ffTotalDim spDims))) :
    w = (w spIdxA) • spVec 1 0 0 0 + (w spIdxB) • spVec 0 1 0 0 +
      (w spIdxU) • spVec 0 0 1 0 + (w spIdxV) • spVec 0 0 0 1 := by
  apply sp_ext <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma tendsto_sp4 {α : Type*} {F : Filter α}
    {f : α → EuclideanSpace ℝ (Fin (ffTotalDim spDims))}
    {v : EuclideanSpace ℝ (Fin (ffTotalDim spDims))}
    (hA : Tendsto (fun s ↦ f s spIdxA) F (𝓝 (v spIdxA)))
    (hB : Tendsto (fun s ↦ f s spIdxB) F (𝓝 (v spIdxB)))
    (hU : Tendsto (fun s ↦ f s spIdxU) F (𝓝 (v spIdxU)))
    (hV : Tendsto (fun s ↦ f s spIdxV) F (𝓝 (v spIdxV))) : Tendsto f F (𝓝 v) := by
  rw [show f = fun s ↦ (f s spIdxA) • spVec 1 0 0 0 + (f s spIdxB) • spVec 0 1 0 0 +
      (f s spIdxU) • spVec 0 0 1 0 + (f s spIdxV) • spVec 0 0 0 1 from
      funext fun s ↦ sp_decomp (f s), sp_decomp v]
  exact (((hA.smul_const _).add (hB.smul_const _)).add (hU.smul_const _)).add (hV.smul_const _)

private lemma hasDerivAt_sp4 {y : ℝ → EuclideanSpace ℝ (Fin (ffTotalDim spDims))} {s : ℝ}
    {v : EuclideanSpace ℝ (Fin (ffTotalDim spDims))}
    (hdA : HasDerivAt (fun τ ↦ y τ spIdxA) (v spIdxA) s)
    (hdB : HasDerivAt (fun τ ↦ y τ spIdxB) (v spIdxB) s)
    (hdU : HasDerivAt (fun τ ↦ y τ spIdxU) (v spIdxU) s)
    (hdV : HasDerivAt (fun τ ↦ y τ spIdxV) (v spIdxV) s) :
    HasDerivAt y v s := by
  have hsum : HasDerivAt (fun τ ↦ (y τ spIdxA) • spVec 1 0 0 0 + (y τ spIdxB) • spVec 0 1 0 0 +
      (y τ spIdxU) • spVec 0 0 1 0 + (y τ spIdxV) • spVec 0 0 0 1)
      ((v spIdxA) • spVec 1 0 0 0 + (v spIdxB) • spVec 0 1 0 0 +
        (v spIdxU) • spVec 0 0 1 0 + (v spIdxV) • spVec 0 0 0 1) s :=
    (((hdA.smul_const _).add (hdB.smul_const _)).add (hdU.smul_const _)).add (hdV.smul_const _)
  exact (hsum.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ sp_decomp (y τ))).congr_deriv
    (sp_decomp v).symm

/-- Training input `x₀ = ![1]` for the feed-forward sparsity example. -/
noncomputable def spDataX : Fin 1 → EuclideanSpace ℝ (Fin (spDims 0)) :=
  ![WithLp.toLp 2 ![1]]

/-- Training target `y₀ = 1` for the feed-forward sparsity example. -/
def spDataY : Fin 1 → ℝ := ![1]

/-- Balanced positive second-order KKT direction `spWStar` with neuron 0 active
`(a_* = √3/2, u_* = 1/2)` and neuron 1 zero `(b_* = 0, v_* = 0)`. -/
noncomputable def spWStar : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) :=
  spVec (Real.sqrt 3 / 2) 0 (1 / 2) 0

/-- Unit stable-set initialization `spW0` with active neuron 0 at scale `r₀ = √99/10` and
inactive nonzero neuron 1 weights `b₀ = -1/(10√2), v₀ = 1/(10√2)`. -/
noncomputable def spW0 : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) :=
  spVec (Real.sqrt 99 / 10 * (Real.sqrt 3 / 2)) (-(1 / (10 * Real.sqrt 2)))
    (Real.sqrt 99 / 10 * (1 / 2)) (1 / (10 * Real.sqrt 2))

theorem spNet_eq (z : EuclideanSpace ℝ (Fin (spDims 0)))
    (w : EuclideanSpace ℝ (Fin (ffTotalDim spDims))) :
    ffNet spDims_last (polyLeakyReLU 0 3) z w =
      w spIdxU * (max (w spIdxA * z ⟨0, by decide⟩) 0) ^ 3 +
        w spIdxV * (max (w spIdxB * z ⟨0, by decide⟩) 0) ^ 3 := by
  rw [ffNet_apply, ffLayerAct_succ]
  dsimp only
  simp only [lt_self_iff_false, ↓reduceIte]
  have hact : ∀ r : Fin (spDims ⟨1, by decide⟩),
      ffLayerAct (polyLeakyReLU 0 3) (ffUnpack spDims w) z 1 (by decide) r =
        polyLeakyReLU 0 3
          (ffUnpack spDims w ⟨0, by decide⟩ r ⟨0, by decide⟩ * z ⟨0, by decide⟩) :=
    fun r ↦ by
    rw [ffLayerAct_succ]
    dsimp only
    simp only [show (0 : ℕ) + 1 < 2 by decide, ↓reduceIte]
    congr 1
    have huniq : ∀ r₁ : Fin (spDims ⟨0, by decide⟩), r₁ = ⟨0, by decide⟩ := fun r₁ ↦ by
      ext; have hlt := r₁.isLt; simp [spDims] at hlt; omega
    rw [Finset.sum_eq_single ⟨0, by decide⟩ (fun b _ hb ↦ absurd (huniq b) hb)
      (fun h ↦ absurd (Finset.mem_univ _) h), ffLayerAct_zero]
  simp_rw [hact]
  have hsum : (∑ r : Fin (spDims ⟨1, by decide⟩),
      ffUnpack spDims w ⟨1, by decide⟩ ⟨0, by decide⟩ r *
        polyLeakyReLU 0 3
          (ffUnpack spDims w ⟨0, by decide⟩ r ⟨0, by decide⟩ * z ⟨0, by decide⟩)) =
      w spIdxU * polyLeakyReLU 0 3 (w spIdxA * z ⟨0, by decide⟩) +
        w spIdxV * polyLeakyReLU 0 3 (w spIdxB * z ⟨0, by decide⟩) := by
    have heq : (∑ r : Fin (spDims ⟨1, by decide⟩),
        ffUnpack spDims w ⟨1, by decide⟩ ⟨0, by decide⟩ r *
          polyLeakyReLU 0 3
            (ffUnpack spDims w ⟨0, by decide⟩ r ⟨0, by decide⟩ * z ⟨0, by decide⟩)) =
        ∑ r : Fin 2,
          w (ffIdxEquiv spDims ⟨1, (⟨0, by decide⟩, r)⟩) *
            polyLeakyReLU 0 3
              (w (ffIdxEquiv spDims ⟨0, (r, ⟨0, by decide⟩)⟩) * z ⟨0, by decide⟩) := by
      refine Fintype.sum_equiv (finCongr (rfl : spDims ⟨1, by decide⟩ = 2)) _ _ fun r ↦ ?_
      simp only [ffUnpack_apply]
      rfl
    rw [heq, Fin.sum_univ_two]
    rfl
  rw [hsum]
  simp only [polyLeakyReLU_apply, zero_mul]

theorem sp_ncf (w : EuclideanSpace ℝ (Fin (ffTotalDim spDims))) :
    neuralCorrelation (fun z u ↦ ffNet spDims_last (polyLeakyReLU 0 3) z u)
      spDataX spDataY sqLoss w =
      2 * (w spIdxU * (max (w spIdxA) 0) ^ 3 + w spIdxV * (max (w spIdxB) 0) ^ 3) := by
  rw [neuralCorrelation_apply, Fin.sum_univ_one, spNet_eq]
  simp_rw [deriv_sqLoss]
  have hx0 : (spDataX 0) ⟨0, by decide⟩ = 1 := rfl
  simp only [spDataY, hx0, Matrix.cons_val_zero, Fin.isValue, mul_one]
  norm_num

private lemma hasDerivAt_max_t_zero_cube (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (max u 0) ^ 3) (3 * (max t 0) ^ 2) t := by
  have hp := polyLeakyReLU_hasDerivAt_of_two_le 0 (by decide : 2 ≤ 3) t
  have heq : (fun u : ℝ ↦ (max u 0) ^ 3) = polyLeakyReLU 0 3 := by
    funext u; simp [polyLeakyReLU_apply]
  rw [heq]
  refine hp.congr_deriv ?_
  by_cases ht : 0 ≤ t
  · simp [ht]
  · simp [ht, (lt_of_not_ge ht).le]

private lemma hasDerivAt_three_max_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 3 * (max u 0) ^ 2) (6 * max t 0) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : (fun u : ℝ ↦ 3 * (max u 0) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (Iio_mem_nhds hlt) fun u hu ↦ by
        change 3 * (max u 0) ^ 2 = 0
        rw [max_eq_right (Set.mem_Iio.mp hu).le, zero_pow two_ne_zero, mul_zero]
    rw [max_eq_right hlt.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hbd : ∀ y : ℝ, y ≠ 0 → ‖slope (fun u : ℝ ↦ 3 * (max u 0) ^ 2) 0 y‖ ≤ 3 * |y| :=
      fun y hy ↦ by
      rw [slope_def_field, max_self, zero_pow two_ne_zero, mul_zero, sub_zero, sub_zero,
        Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos zero_lt_three, abs_pow]
      by_cases hy0 : 0 ≤ y
      · rw [max_eq_left hy0, abs_of_nonneg hy0,
          show 3 * y ^ 2 / y = 3 * y by field_simp [hy]]
      · rw [max_eq_right (le_of_not_ge hy0), abs_zero, zero_pow two_ne_zero, mul_zero, zero_div]
        positivity
    have hlim : Tendsto (fun y : ℝ ↦ 3 * |y|) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun y : ℝ ↦ 3 * |y|) (𝓝[≠] 0) (𝓝 (3 * |(0 : ℝ)|)) :=
        ((continuous_const.mul continuous_abs).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      rwa [abs_zero, mul_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (mem_of_superset self_mem_nhdsWithin hbd)
  · have hev : (fun u : ℝ ↦ 3 * (max u 0) ^ 2) =ᶠ[𝓝 t] fun u ↦ 3 * u ^ 2 :=
      Filter.mem_of_superset (Ioi_mem_nhds hgt) fun u hu ↦ by
        change 3 * (max u 0) ^ 2 = 3 * u ^ 2
        rw [max_eq_left (Set.mem_Ioi.mp hu).le]
    have hd : HasDerivAt (fun u : ℝ ↦ 3 * u ^ 2) (6 * t) t := by
      have h := ((hasDerivAt_pow 2 t).const_mul (3 : ℝ))
      refine h.congr_deriv ?_; norm_num; ring
    rw [max_eq_left hgt.le]
    exact hd.congr_of_eventuallyEq hev

private lemma contDiff_two_max_cube : ContDiff ℝ 2 (fun t : ℝ ↦ (max t 0) ^ 3) := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_max_t_zero_cube t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  have hder : deriv (fun t : ℝ ↦ (max t 0) ^ 3) = fun t ↦ 3 * (max t 0) ^ 2 :=
    funext fun t ↦ (hasDerivAt_max_t_zero_cube t).deriv
  rw [hder, contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_three_max_sq t).differentiableAt, ?_⟩
  have hder2 : deriv (fun t : ℝ ↦ 3 * (max t 0) ^ 2) = fun t ↦ 6 * max t 0 :=
    funext fun t ↦ (hasDerivAt_three_max_sq t).deriv
  rw [hder2]
  exact continuous_const.mul (continuous_id.max continuous_const)

theorem sp_ncf_grad (w : EuclideanSpace ℝ (Fin (ffTotalDim spDims))) :
    ∇ (neuralCorrelation (fun z u ↦ ffNet spDims_last (polyLeakyReLU 0 3) z u)
      spDataX spDataY sqLoss) w =
      spVec (6 * w spIdxU * (max (w spIdxA) 0) ^ 2) (6 * w spIdxV * (max (w spIdxB) 0) ^ 2)
        (2 * (max (w spIdxA) 0) ^ 3) (2 * (max (w spIdxB) 0) ^ 3) := by
  let N := neuralCorrelation (fun z u ↦ ffNet spDims_last (polyLeakyReLU 0 3) z u)
    spDataX spDataY sqLoss
  have hNfun : N = fun u ↦
      2 * (u spIdxU * (max (u spIdxA) 0) ^ 3 + u spIdxV * (max (u spIdxB) 0) ^ 3) :=
    funext sp_ncf
  have hpA := (EuclideanSpace.proj spIdxA :
    EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ] ℝ).hasFDerivAt (x := w)
  have hpB := (EuclideanSpace.proj spIdxB :
    EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ] ℝ).hasFDerivAt (x := w)
  have hpU := (EuclideanSpace.proj spIdxU :
    EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ] ℝ).hasFDerivAt (x := w)
  have hpV := (EuclideanSpace.proj spIdxV :
    EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ] ℝ).hasFDerivAt (x := w)
  have hcA := (hasDerivAt_max_t_zero_cube (w spIdxA)).comp_hasFDerivAt w hpA
  have hcB := (hasDerivAt_max_t_zero_cube (w spIdxB)).comp_hasFDerivAt w hpB
  have hterm1 := hpU.mul hcA
  have hterm2 := hpV.mul hcB
  have htot := (hterm1.add hterm2).const_mul (2 : ℝ)
  have hgrad : HasGradientAt N
      (spVec (6 * w spIdxU * (max (w spIdxA) 0) ^ 2) (6 * w spIdxV * (max (w spIdxB) 0) ^ 2)
        (2 * (max (w spIdxA) 0) ^ 3) (2 * (max (w spIdxB) 0) ^ 3)) w := by
    rw [hasGradientAt_iff_hasFDerivAt, hNfun]
    refine htot.congr_fderiv ?_
    ext v
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, sp_sum_univ]
    simp only [add_apply, smul_apply, PiLp.proj_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul, Function.comp_apply, spVec_idxA, spVec_idxB, spVec_idxU, spVec_idxV]
    ring
  exact hgrad.gradient

theorem sp_ncf_wstar :
    neuralCorrelation (fun z u ↦ ffNet spDims_last (polyLeakyReLU 0 3) z u)
      spDataX spDataY sqLoss spWStar = 3 * Real.sqrt 3 / 8 := by
  rw [sp_ncf]
  simp only [spWStar, spVec_idxA, spVec_idxB, spVec_idxU, spVec_idxV]
  rw [max_eq_left (by positivity : 0 ≤ Real.sqrt 3 / 2), max_self, zero_pow (by decide : 3 ≠ 0),
    mul_zero, add_zero]
  have hrt : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [div_pow, hrt]
  ring

theorem sp_kkt :
    IsSecondOrderKKT
      (neuralCorrelation (fun z u ↦ ffNet spDims_last (polyLeakyReLU 0 3) z u)
        spDataX spDataY sqLoss)
      (3 * Real.sqrt 3 / 2) spWStar := by
  let N := neuralCorrelation (fun z u ↦ ffNet spDims_last (polyLeakyReLU 0 3) z u)
    spDataX spDataY sqLoss
  have hNfun : N = fun u ↦
      2 * (u spIdxU * (max (u spIdxA) 0) ^ 3 + u spIdxV * (max (u spIdxB) 0) ^ 3) :=
    funext sp_ncf
  have hcd : ContDiff ℝ 2 N := by
    rw [hNfun]
    have hA : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) ↦ u spIdxA) :=
      (EuclideanSpace.proj spIdxA : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ] ℝ).contDiff
    have hB : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) ↦ u spIdxB) :=
      (EuclideanSpace.proj spIdxB : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ] ℝ).contDiff
    have hU : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) ↦ u spIdxU) :=
      (EuclideanSpace.proj spIdxU : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ] ℝ).contDiff
    have hV : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) ↦ u spIdxV) :=
      (EuclideanSpace.proj spIdxV : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ] ℝ).contDiff
    exact contDiff_const.mul
      ((hU.mul (contDiff_two_max_cube.comp hA)).add (hV.mul (contDiff_two_max_cube.comp hB)))
  have hwstar : ‖spWStar‖ = 1 := by
    rw [EuclideanSpace.norm_eq, sp_sum_univ]
    simp only [Real.norm_eq_abs, sq_abs, spWStar, spVec_idxA, spVec_idxB, spVec_idxU, spVec_idxV]
    have h3 : (Real.sqrt 3 / 2) ^ 2 + 0 ^ 2 + (1 / 2) ^ 2 + 0 ^ 2 = 1 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [h3, Real.sqrt_one]
  let lam : ℝ := 3 * Real.sqrt 3 / 4
  have hgrad : ∇ N spWStar = (2 * lam) • spWStar := by
    apply sp_ext <;> simp only [N, sp_ncf_grad, PiLp.smul_apply, smul_eq_mul, spWStar, spVec_idxA,
      spVec_idxB, spVec_idxU, spVec_idxV]
    · dsimp [lam]
      rw [max_eq_left (by positivity : 0 ≤ Real.sqrt 3 / 2)]
      ring_nf
    · norm_num
    · dsimp [lam]
      rw [max_eq_left (by positivity : 0 ≤ Real.sqrt 3 / 2), div_pow,
        show Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 by
          rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]
      ring
    · norm_num
  let dN0 : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ]
      EuclideanSpace ℝ (Fin (ffTotalDim spDims)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦
          spVec (3 * Real.sqrt 3 * v spIdxA + (9 / 2) * v spIdxU) 0 ((9 / 2) * v spIdxA) 0
        map_add' := fun u v ↦ by
          apply sp_ext
          · simp [PiLp.add_apply]; ring
          · simp [PiLp.add_apply]
          · simp [PiLp.add_apply]; ring
          · simp [PiLp.add_apply]
        map_smul' := fun c u ↦ by
          apply sp_ext
          · simp [PiLp.smul_apply, smul_eq_mul]; ring
          · simp [PiLp.smul_apply, smul_eq_mul]
          · simp [PiLp.smul_apply, smul_eq_mul]; ring
          · simp [PiLp.smul_apply, smul_eq_mul] }
  have hd_grad : HasFDerivAt (∇ N) dN0 spWStar := by
    have hfun : (∇ N) = fun w ↦
        (6 * w spIdxU * (max (w spIdxA) 0) ^ 2) • spVec 1 0 0 0 +
        (6 * w spIdxV * (max (w spIdxB) 0) ^ 2) • spVec 0 1 0 0 +
        (2 * (max (w spIdxA) 0) ^ 3) • spVec 0 0 1 0 +
        (2 * (max (w spIdxB) 0) ^ 3) • spVec 0 0 0 1 := by
      funext w
      rw [sp_ncf_grad]
      apply sp_ext <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show ∇ N = _ from hfun]
    have hpA := (EuclideanSpace.proj spIdxA :
      EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ] ℝ).hasFDerivAt (x := spWStar)
    have hpB := (EuclideanSpace.proj spIdxB :
      EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ] ℝ).hasFDerivAt (x := spWStar)
    have hpU := (EuclideanSpace.proj spIdxU :
      EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ] ℝ).hasFDerivAt (x := spWStar)
    have hpV := (EuclideanSpace.proj spIdxV :
      EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ] ℝ).hasFDerivAt (x := spWStar)
    have hA_max : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) ↦
        (max (w spIdxA) 0) ^ 2)
        ((2 * spWStar spIdxA) • (EuclideanSpace.proj spIdxA :
          EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ] ℝ)) spWStar := by
      have hc := (hasDerivAt_three_max_sq (spWStar spIdxA)).comp_hasFDerivAt spWStar hpA
      refine ((hc.const_mul (1 / 3 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp; ring)).congr_fderiv ?_
      ext v
      simp only [smul_apply, PiLp.proj_apply, smul_eq_mul, spWStar, spVec_idxA]
      rw [max_eq_left (by positivity : 0 ≤ Real.sqrt 3 / 2)]
      ring
    have hd_tA := ((hpU.const_mul (6 : ℝ)).mul hA_max).smul_const (spVec 1 0 0 0)
    have hB_max2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) ↦
        (max (w spIdxB) 0) ^ 2)
        (0 : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) →L[ℝ] ℝ) spWStar := by
      have hc := (hasDerivAt_three_max_sq (spWStar spIdxB)).comp_hasFDerivAt spWStar hpB
      refine ((hc.const_mul (1 / 3 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp; ring)).congr_fderiv ?_
      ext v
      simp [spWStar, spVec_idxB]
    have hd_tB := ((hpV.const_mul (6 : ℝ)).mul hB_max2).smul_const (spVec 0 1 0 0)
    have hd_tU := (((hasDerivAt_max_t_zero_cube (spWStar spIdxA)).comp_hasFDerivAt
      spWStar hpA).const_mul (2 : ℝ)).smul_const (spVec 0 0 1 0)
    have hd_tV := (((hasDerivAt_max_t_zero_cube (spWStar spIdxB)).comp_hasFDerivAt
      spWStar hpB).const_mul (2 : ℝ)).smul_const (spVec 0 0 0 1)
    have hsum := ((hd_tA.add hd_tB).add hd_tU).add hd_tV
    have hfun' : (fun x : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) ↦
        (6 * x spIdxU * (max (x spIdxA) 0) ^ 2) • spVec 1 0 0 0 +
        (6 * x spIdxV * (max (x spIdxB) 0) ^ 2) • spVec 0 1 0 0 +
        (2 * (max (x spIdxA) 0) ^ 3) • spVec 0 0 1 0 +
        (2 * (max (x spIdxB) 0) ^ 3) • spVec 0 0 0 1) =
        (fun x : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) ↦
          ((6 * x spIdxU) * (max (x spIdxA) 0) ^ 2) • spVec 1 0 0 0 +
          ((6 * x spIdxV) * (max (x spIdxB) 0) ^ 2) • spVec 0 1 0 0 +
          (2 * (max (x spIdxA) 0) ^ 3) • spVec 0 0 1 0 +
          (2 * (max (x spIdxB) 0) ^ 3) • spVec 0 0 0 1) := by
      funext x; simp only [mul_assoc]
    rw [hfun']
    refine hsum.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    apply sp_ext
    · simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, zero_apply,
        PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dN0,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, spVec_idxA, spWStar,
        spVec_idxU, spVec_idxB, spVec_idxV, max_self]
      rw [max_eq_left (by positivity : 0 ≤ Real.sqrt 3 / 2), div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    · simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, zero_apply,
        PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dN0,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, spVec_idxB, spWStar,
        spVec_idxU, spVec_idxA, spVec_idxV, max_self]
      norm_num
    · simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, zero_apply,
        PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dN0,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, spVec_idxU, spWStar,
        spVec_idxA, spVec_idxB, spVec_idxV, max_self]
      rw [max_eq_left (by positivity : 0 ≤ Real.sqrt 3 / 2), div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    · simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, zero_apply,
        PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dN0,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, spVec_idxV, spWStar,
        spVec_idxA, spVec_idxB, spVec_idxU, max_self]
      norm_num
  refine ⟨hcd.contDiffAt, by positivity, lam, hwstar, hgrad, fun b hb hbo ↦ ?_⟩
  have hbo' : b spIdxA * (Real.sqrt 3 / 2) + b spIdxU * (1 / 2) = 0 := by
    rw [PiLp.inner_apply, sp_sum_univ] at hbo
    simp only [RCLike.inner_apply, conj_trivial, spWStar, spVec_idxA, spVec_idxB, spVec_idxU,
      spVec_idxV, add_zero, zero_mul] at hbo
    linarith
  have hbu : b spIdxU = -(Real.sqrt 3 * b spIdxA) := by linarith
  rw [fderiv_two_eq_inner_fderiv_gradient hd_grad.differentiableAt, hd_grad.fderiv,
    PiLp.inner_apply, sp_sum_univ]
  simp only [RCLike.inner_apply, conj_trivial, dN0, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, spVec_idxA, spVec_idxB, spVec_idxU, spVec_idxV, mul_zero,
    add_zero]
  rw [hbu]
  have hquad :
      b spIdxA * (3 * Real.sqrt 3 * b spIdxA + 9 / 2 * -(Real.sqrt 3 * b spIdxA)) +
        -(Real.sqrt 3 * b spIdxA) * (9 / 2 * b spIdxA) =
      -(6 * Real.sqrt 3 * (b spIdxA) ^ 2) := by ring
  rw [hquad]
  have hnn : 0 ≤ 6 * Real.sqrt 3 * (b spIdxA) ^ 2 := by positivity
  dsimp [lam]
  linarith

theorem sp_balanced :
    ∀ (m : Fin (2 - 1)) (j : Fin (spDims ⟨m.val + 1, by omega⟩)),
      let l₀ : Fin 2 := ⟨m.val, by omega⟩
      let l₁ : Fin 2 := ⟨m.val + 1, by omega⟩
      ∑ r : Fin (spDims l₀.castSucc), (ffUnpack spDims spWStar l₀ j r) ^ 2 =
        (3 : ℝ) * ∑ q : Fin (spDims l₁.succ), (ffUnpack spDims spWStar l₁ q j) ^ 2 := by
  have hNpos : 0 < neuralCorrelation (fun z u ↦ ffNet spDims_last (polyLeakyReLU 0 3) z u)
      spDataX spDataY sqLoss spWStar := by
    rw [sp_ncf_wstar]; positivity
  exact bal_r1_kkt le_rfl spDims_last (Or.inl (by decide : 2 ≤ 3)) spDataX spDataY sqLoss
    sp_kkt.toFirstOrderKKT hNpos

theorem sp_zeroSubset_nontrivial :
    let wz := ffKKTZeroSubset spDims spWStar
    spIdxB ∈ wz ∧ spIdxV ∈ wz ∧ ‖projZeroSub wz spW0‖ = 1 / 10 ∧ spW0 ≠ spWStar := by
  intro wz
  have hrowB : spIdxB ∈ ffLayerRowSet spDims 0 ⟨1, by decide⟩ :=
    mem_ffLayerRowSet_iff.mpr ⟨⟨0, by decide⟩, rfl⟩
  have hcolV : spIdxV ∈ ffLayerColSet spDims 1 ⟨1, by decide⟩ :=
    mem_ffLayerColSet_iff.mpr ⟨⟨0, by decide⟩, rfl⟩
  have hrow0 : ‖projZeroSub (ffLayerRowSet spDims 0 ⟨1, by decide⟩) spWStar‖ = 0 := by
    rw [norm_projZeroSub_eq_zero_iff]
    intro idx hidx
    obtain ⟨r, hr⟩ := mem_ffLayerRowSet_iff.mp hidx
    fin_cases r
    rw [← hr]
    change spWStar spIdxB = 0
    simp [spWStar]
  have hcol0 : ‖projZeroSub (ffLayerColSet spDims 1 ⟨1, by decide⟩) spWStar‖ = 0 := by
    rw [norm_projZeroSub_eq_zero_iff]
    intro idx hidx
    obtain ⟨q, hq⟩ := mem_ffLayerColSet_iff.mp hidx
    fin_cases q
    rw [← hq]
    change spWStar spIdxV = 0
    simp [spWStar]
  have hBmem : spIdxB ∈ wz :=
    mem_ffKKTZeroSubset_iff.mpr ⟨0, ⟨1, by decide⟩, Or.inl ⟨hrow0, hrowB⟩⟩
  have hVmem : spIdxV ∈ wz :=
    mem_ffKKTZeroSubset_iff.mpr ⟨0, ⟨1, by decide⟩, Or.inr ⟨hcol0, hcolV⟩⟩
  have hrowA : ‖projZeroSub (ffLayerRowSet spDims 0 ⟨0, by decide⟩) spWStar‖ ≠ 0 := by
    intro hz
    have h0 := (norm_projZeroSub_eq_zero_iff.mp hz) spIdxA
      (mem_ffLayerRowSet_iff.mpr ⟨⟨0, by decide⟩, rfl⟩)
    simp only [spWStar, spVec_idxA] at h0
    have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    linarith
  have hcolU : ‖projZeroSub (ffLayerColSet spDims 1 ⟨0, by decide⟩) spWStar‖ ≠ 0 := by
    intro hz
    have h0 := (norm_projZeroSub_eq_zero_iff.mp hz) spIdxU
      (mem_ffLayerColSet_iff.mpr ⟨⟨0, by decide⟩, rfl⟩)
    simp only [spWStar, spVec_idxU] at h0
    norm_num at h0
  have hAnmem : spIdxA ∉ wz := by
    intro hmem
    obtain ⟨m, j, ⟨hz, hr⟩ | ⟨hz, hc⟩⟩ := mem_ffKKTZeroSubset_iff.mp hmem
    · obtain ⟨r, hr_eq⟩ := mem_ffLayerRowSet_iff.mp hr
      have hinj := (ffIdxEquiv spDims).injective hr_eq
      fin_cases m; fin_cases j
      · exact hrowA hz
      · have hj : (1 : ℕ) = 0 :=
          congrArg (fun x : FFWeightIdx spDims ↦ (x.2.1 : ℕ)) hinj
        omega
    · obtain ⟨q, hq_eq⟩ := mem_ffLayerColSet_iff.mp hc
      have hinj := (ffIdxEquiv spDims).injective hq_eq
      fin_cases m
      have hval : (1 : ℕ) = 0 := congrArg (fun x : FFWeightIdx spDims ↦ x.1.val) hinj
      omega
  have hUnmem : spIdxU ∉ wz := by
    intro hmem
    obtain ⟨m, j, ⟨hz, hr⟩ | ⟨hz, hc⟩⟩ := mem_ffKKTZeroSubset_iff.mp hmem
    · obtain ⟨r, hr_eq⟩ := mem_ffLayerRowSet_iff.mp hr
      have hinj := (ffIdxEquiv spDims).injective hr_eq
      fin_cases m
      have hval : (0 : ℕ) = 1 := congrArg (fun x : FFWeightIdx spDims ↦ x.1.val) hinj
      omega
    · obtain ⟨q, hq_eq⟩ := mem_ffLayerColSet_iff.mp hc
      have hinj := (ffIdxEquiv spDims).injective hq_eq
      fin_cases m; fin_cases j
      · exact hcolU hz
      · have hj : (1 : ℕ) = 0 :=
          congrArg (fun x : FFWeightIdx spDims ↦ (x.2.2 : ℕ)) hinj
        omega
  have hnorm_wz : ‖projZeroSub wz spW0‖ = 1 / 10 := by
    rw [EuclideanSpace.norm_eq, sp_sum_univ]
    simp only [Real.norm_eq_abs, sq_abs, projZeroSub_apply, hAnmem, hBmem, hUnmem, hVmem,
      ↓reduceIte, zero_pow two_ne_zero, zero_add, add_zero]
    simp only [spW0, spVec_idxB, spVec_idxV, neg_sq, div_pow, one_pow, mul_pow,
      Real.sq_sqrt zero_le_two]
    have hsum : 1 / (10 ^ 2 * 2) + 1 / (10 ^ 2 * 2) = (1 / 10 : ℝ) ^ 2 := by norm_num
    rw [hsum, Real.sqrt_sq (by norm_num)]
  refine ⟨hBmem, hVmem, hnorm_wz, fun heq ↦ ?_⟩
  have hV := congrArg (fun u : EuclideanSpace ℝ (Fin (ffTotalDim spDims)) ↦ u spIdxV) heq
  simp only [spW0, spWStar, spVec_idxV] at hV
  have hpos : (0 : ℝ) < 1 / (10 * Real.sqrt 2) := by positivity
  linarith

theorem sp_ncfSol_and_stableSet :
    ncfMaxTime (fun z u ↦ ffNet spDims_last (polyLeakyReLU 0 3) z u)
        spDataX spDataY sqLoss spW0 = (((100 / 99 : ℝ) / (3 * Real.sqrt 3) : ℝ) : WithTop ℝ) ∧
      spW0 ∈ stableSet (fun z u ↦ ffNet spDims_last (polyLeakyReLU 0 3) z u)
        spDataX spDataY sqLoss spWStar := by
  let H := fun z u ↦ ffNet spDims_last (polyLeakyReLU 0 3) z u
  have hH : IsPosHomogNetwork H (ffHomogDeg 2 3) :=
    ffNet_isPosHomogNetwork le_rfl spDims_last 0 (Or.inl (by decide : 2 ≤ 3))
  have hv := neuralCorrelation_locallyLipschitz_grad hH spDataX spDataY sqLoss
  let Tb : ℝ := (100 / 99 : ℝ) / (3 * Real.sqrt 3)
  have hTb : 0 < Tb := by positivity
  let c : ℝ → ℝ := fun s ↦ 1 / Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * s)
  let y : ℝ → EuclideanSpace ℝ (Fin (ffTotalDim spDims)) :=
    fun s ↦ spVec (c s * (Real.sqrt 3 / 2)) (-(1 / (10 * Real.sqrt 2)))
      (c s * (1 / 2)) (1 / (10 * Real.sqrt 2))
  have hy0 : y 0 = spW0 := by
    apply sp_ext <;> simp only [y, spW0, spVec_idxA, spVec_idxB, spVec_idxU, spVec_idxV]
    · have hc0 : c 0 = Real.sqrt 99 / 10 := by
        dsimp [c]
        rw [mul_zero, sub_zero, one_div, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 100), inv_div,
          show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hc0]
    · have hc0 : c 0 = Real.sqrt 99 / 10 := by
        dsimp [c]
        rw [mul_zero, sub_zero, one_div, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 100), inv_div,
          show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hc0]
  have hc_pos : ∀ s ∈ Ico 0 Tb, 0 < c s := fun s hs ↦ by
    have hden : 0 < 100 / 99 - 3 * Real.sqrt 3 * s := by
      dsimp [Tb] at hs
      have hmul : 3 * Real.sqrt 3 * s < 3 * Real.sqrt 3 * ((100 / 99 : ℝ) / (3 * Real.sqrt 3)) :=
        mul_lt_mul_of_pos_left hs.2 (by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith
    exact one_div_pos.mpr (Real.sqrt_pos.mpr hden)
  have hc_deriv : ∀ s ∈ Ico 0 Tb, HasDerivAt c ((3 * Real.sqrt 3 / 2) * c s ^ 3) s :=
    fun s hs ↦ by
    have hden : 0 < 100 / 99 - 3 * Real.sqrt 3 * s := by
      dsimp [Tb] at hs
      have hmul : 3 * Real.sqrt 3 * s < 3 * Real.sqrt 3 * ((100 / 99 : ℝ) / (3 * Real.sqrt 3)) :=
        mul_lt_mul_of_pos_left hs.2 (by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith
    have hsub : HasDerivAt (fun τ ↦ 100 / 99 - 3 * Real.sqrt 3 * τ) (-(3 * Real.sqrt 3)) s := by
      have h := ((hasDerivAt_id' s).const_mul (3 * Real.sqrt 3)).const_sub (100 / 99 : ℝ)
      exact h.congr_deriv (by ring)
    have hsq : HasDerivAt (fun τ ↦ Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * τ))
        (-(3 * Real.sqrt 3) / (2 * Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * s))) s :=
      hsub.sqrt hden.ne'
    have hinv : HasDerivAt (fun τ ↦ (Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * τ))⁻¹)
        (-(-(3 * Real.sqrt 3) / (2 * Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * s))) /
          (Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * s)) ^ 2) s :=
      hsq.inv (Real.sqrt_pos.mpr hden).ne'
    refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      dsimp only [c]; exact one_div _)).congr_deriv ?_
    have hrt_sq : Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * s) ^ 2 =
        100 / 99 - 3 * Real.sqrt 3 * s := Real.sq_sqrt hden.le
    have hrt_ne : Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * s) ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
    dsimp [c]
    rw [div_pow, one_pow, show Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * s) ^ 3 =
      Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * s) *
        Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * s) ^ 2 by ring]
    field_simp [hrt_ne]
  have hy_d : ∀ s ∈ Ico 0 Tb,
      HasDerivAt y (∇ (neuralCorrelation H spDataX spDataY sqLoss) (y s)) s := fun s hs ↦ by
    have hcs := hc_pos s hs
    have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have hcu3 : (Real.sqrt 3 / 2) ^ 3 = 3 * Real.sqrt 3 / 8 := by
      rw [div_pow, pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    have hdA : HasDerivAt (fun τ ↦ y τ spIdxA)
        ((∇ (neuralCorrelation H spDataX spDataY sqLoss) (y s)) spIdxA) s := by
      have h := (hc_deriv s hs).mul_const (Real.sqrt 3 / 2)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [y])).congr_deriv ?_
      rw [sp_ncf_grad]
      simp only [y, spVec_idxA, spVec_idxU]
      rw [max_eq_left (by positivity : 0 ≤ c s * (Real.sqrt 3 / 2)), mul_pow, hsq3]
      calc (3 * Real.sqrt 3 / 2) * c s ^ 3 * (Real.sqrt 3 / 2)
          = 3 * (Real.sqrt 3 * Real.sqrt 3) / 4 * c s ^ 3 := by ring
        _ = 3 * 3 / 4 * c s ^ 3 := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        _ = 6 * (c s * (1 / 2)) * (c s ^ 2 * (3 / 4)) := by ring
    have hdB : HasDerivAt (fun τ ↦ y τ spIdxB)
        ((∇ (neuralCorrelation H spDataX spDataY sqLoss) (y s)) spIdxB) s := by
      have h := hasDerivAt_const s (-(1 / (10 * Real.sqrt 2)))
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [y])).congr_deriv ?_
      rw [sp_ncf_grad]
      simp only [y, spVec_idxB]
      rw [max_eq_right (neg_nonpos.mpr (by positivity) : -(1 / (10 * Real.sqrt 2)) ≤ 0),
        zero_pow two_ne_zero, mul_zero]
    have hdU : HasDerivAt (fun τ ↦ y τ spIdxU)
        ((∇ (neuralCorrelation H spDataX spDataY sqLoss) (y s)) spIdxU) s := by
      have h := (hc_deriv s hs).mul_const (1 / 2 : ℝ)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [y])).congr_deriv ?_
      rw [sp_ncf_grad]
      simp only [y, spVec_idxA, spVec_idxU]
      rw [max_eq_left (by positivity : 0 ≤ c s * (Real.sqrt 3 / 2)), mul_pow, hcu3]
      ring
    have hdV : HasDerivAt (fun τ ↦ y τ spIdxV)
        ((∇ (neuralCorrelation H spDataX spDataY sqLoss) (y s)) spIdxV) s := by
      have h := hasDerivAt_const s (1 / (10 * Real.sqrt 2))
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [y])).congr_deriv ?_
      rw [sp_ncf_grad]
      simp only [y, spVec_idxB, spVec_idxV]
      rw [max_eq_right (neg_nonpos.mpr (by positivity) : -(1 / (10 * Real.sqrt 2)) ≤ 0),
        zero_pow (by decide : 3 ≠ 0), mul_zero]
    exact hasDerivAt_sp4 hdA hdB hdU hdV
  have hy_eq : ∀ s ∈ Ico 0 Tb, ncfSol H spDataX spDataY sqLoss spW0 s = y s := fun s hs ↦ by
    have hloc : ODE.IsLocalForwardODESol
        (fun u ↦ ∇ (neuralCorrelation H spDataX spDataY sqLoss) u) univ spW0 s y :=
      ⟨hs.1, hy0, fun _ _ ↦ mem_univ _, fun τ hτ ↦
        (hy_d τ ⟨hτ.1, hτ.2.trans_lt hs.2⟩).hasDerivWithinAt⟩
    exact (maximalForwardSol_eqOn_of_isLocalForwardODESol hv hloc).2 ⟨hs.1, le_rfl⟩ |>.symm
  have hc_mono : ∀ ⦃s₁ s₂ : ℝ⦄, s₁ ≤ s₂ → s₂ < Tb → c s₁ ≤ c s₂ := fun s₁ s₂ hs12 hs2 ↦ by
    have hden2 : 0 < 100 / 99 - 3 * Real.sqrt 3 * s₂ := by
      dsimp [Tb] at hs2
      have hmul : 3 * Real.sqrt 3 * s₂ < 3 * Real.sqrt 3 * ((100 / 99 : ℝ) / (3 * Real.sqrt 3)) :=
        mul_lt_mul_of_pos_left hs2 (by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith
    have hden_le : 100 / 99 - 3 * Real.sqrt 3 * s₂ ≤ 100 / 99 - 3 * Real.sqrt 3 * s₁ := by
      have : 3 * Real.sqrt 3 * s₁ ≤ 3 * Real.sqrt 3 * s₂ :=
        mul_le_mul_of_nonneg_left hs12 (by positivity)
      linarith
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hden2) (Real.sqrt_le_sqrt hden_le)
  have hge : (Tb : WithTop ℝ) ≤ ncfMaxTime H spDataX spDataY sqLoss spW0 := by
    by_contra hlt
    rw [not_le] at hlt
    cases hmax : ncfMaxTime H spDataX spDataY sqLoss spW0 with
    | top => rw [hmax] at hlt; exact not_top_lt hlt
    | coe Tm =>
      rw [hmax, WithTop.coe_lt_coe] at hlt
      have hTm_pos := (maximalForwardSol_isIco hv spW0 hmax).1
      have hblow := (maximalForwardSol_isIco hv spW0 hmax).2.2.2
      have hnot : ∀ s ∈ Ioo 0 Tm, ‖ncfSol H spDataX spDataY sqLoss spW0 s‖ ≤ ‖y Tm‖ :=
        fun s hs ↦ by
        rw [hy_eq s ⟨hs.1.le, hs.2.trans hlt⟩]
        have hcle := hc_mono hs.2.le hlt
        have hcs := (hc_pos s ⟨hs.1.le, hs.2.trans hlt⟩).le
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, sp_sum_univ, sp_sum_univ]
        refine Real.sqrt_le_sqrt ?_
        simp only [Real.norm_eq_abs, sq_abs, y, spVec_idxA, spVec_idxB, spVec_idxU, spVec_idxV]
        have hc_sq : c s ^ 2 ≤ c Tm ^ 2 := pow_le_pow_left₀ hcs hcle 2
        have h3 : (c s * (Real.sqrt 3 / 2)) ^ 2 ≤ (c Tm * (Real.sqrt 3 / 2)) ^ 2 := by
          rw [mul_pow, mul_pow]; gcongr
        have h1 : (c s * (1 / 2)) ^ 2 ≤ (c Tm * (1 / 2)) ^ 2 := by
          rw [mul_pow, mul_pow]; gcongr
        linarith
      have hmem : ∀ᶠ s in 𝓝[<] Tm, ‖ncfSol H spDataX spDataY sqLoss spW0 s‖ ≤ ‖y Tm‖ :=
        mem_of_superset (Ioo_mem_nhdsLT hTm_pos) hnot
      obtain ⟨s, hs1, hs2⟩ := (hmem.and (hblow.eventually (eventually_gt_atTop ‖y Tm‖))).exists
      change ‖y Tm‖ < ‖ncfSol H spDataX spDataY sqLoss spW0 s‖ at hs2
      linarith
  have hle : ncfMaxTime H spDataX spDataY sqLoss spW0 ≤ (Tb : WithTop ℝ) := by
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
      (maximalForwardSol_continuousOn hv spW0 hTb.le hgt).norm).bddAbove
    let K : ℝ := max B 0 + 1
    have hK_pos : 0 < K := by positivity
    let gap : ℝ := 1 / (K ^ 2 * (3 * Real.sqrt 3))
    have hgap : 0 < gap := by positivity
    let s : ℝ := max 0 (Tb - gap / 2)
    have hs_lt : s < Tb := max_lt hTb (by linarith)
    have hs_nn : 0 ≤ s := le_max_left _ _
    have hns := hB ⟨s, ⟨hs_nn, hs_lt.le⟩, rfl⟩
    change ‖ncfSol H spDataX spDataY sqLoss spW0 s‖ ≤ B at hns
    have hden_pos : 0 < 100 / 99 - 3 * Real.sqrt 3 * s := by
      dsimp [Tb] at hs_lt
      have hmul : 3 * Real.sqrt 3 * s < 3 * Real.sqrt 3 * ((100 / 99 : ℝ) / (3 * Real.sqrt 3)) :=
        mul_lt_mul_of_pos_left hs_lt (by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith
    have hden_le : 100 / 99 - 3 * Real.sqrt 3 * s < 1 / K ^ 2 := by
      have hs_ge : Tb - gap / 2 ≤ s := le_max_right _ _
      have h1 : 3 * Real.sqrt 3 * (Tb - gap / 2) ≤ 3 * Real.sqrt 3 * s :=
        mul_le_mul_of_nonneg_left hs_ge (by positivity)
      have h2 : 3 * Real.sqrt 3 * Tb = 100 / 99 := by
        dsimp [Tb]; field_simp [(by positivity : 3 * Real.sqrt 3 ≠ 0)]
      have h3 : 3 * Real.sqrt 3 * (gap / 2) = 1 / (2 * K ^ 2) := by
        dsimp [gap]; field_simp [(by positivity : 3 * Real.sqrt 3 ≠ 0), hK_pos.ne']
      linarith [div_lt_div_of_pos_left one_pos (sq_pos_of_pos hK_pos)
        (lt_two_mul_self (sq_pos_of_pos hK_pos))]
    have hnorm_ge : K < ‖y s‖ := by
      have hc_gt : K < c s := by
        have hsqrt : Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * s) < 1 / K := by
          calc Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * s)
              < Real.sqrt (1 / K ^ 2) := Real.sqrt_lt_sqrt hden_pos.le hden_le
            _ = 1 / K := by
                rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hK_pos.le]
        dsimp [c]
        exact (lt_div_iff₀ (Real.sqrt_pos.mpr hden_pos)).mpr (by
          calc K * Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * s) < K * (1 / K) :=
                mul_lt_mul_of_pos_left hsqrt hK_pos
            _ = 1 := mul_one_div_cancel hK_pos.ne')
      have hsq : c s ^ 2 ≤ ‖y s‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, sp_sum_univ]
        simp only [Real.norm_eq_abs, sq_abs, y, spVec_idxA, spVec_idxB, spVec_idxU, spVec_idxV]
        have hact : (c s * (Real.sqrt 3 / 2)) ^ 2 + (c s * (1 / 2)) ^ 2 = c s ^ 2 := by
          rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          ring
        linarith [sq_nonneg (-(1 / (10 * Real.sqrt 2))), sq_nonneg (1 / (10 * Real.sqrt 2))]
      have hcy : c s ≤ ‖y s‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
      exact hc_gt.trans_le hcy
    rw [hy_eq s ⟨hs_nn, hs_lt⟩] at hns
    linarith [le_max_left B 0]
  have hmax_eq : ncfMaxTime H spDataX spDataY sqLoss spW0 = (Tb : WithTop ℝ) :=
    le_antisymm hle hge
  refine ⟨hmax_eq, ?_⟩
  rw [mem_stableSet_iff, hmax_eq, ncfApproachFilter_coe]
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_eq, sp_sum_univ]
    simp only [Real.norm_eq_abs, sq_abs, spW0, spVec_idxA, spVec_idxB, spVec_idxU, spVec_idxV,
      neg_sq, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 99),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt zero_le_two]
    norm_num
  · have hc_inv : Tendsto (fun s : ℝ ↦ (c s)⁻¹) (𝓝[<] Tb) (𝓝 0) := by
      have hc0 : ContinuousAt (fun s : ℝ ↦ Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * s)) Tb :=
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sqrt
      have hval : Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * Tb) = 0 := by
        dsimp [Tb]
        rw [mul_div_cancel₀ _ (by positivity), sub_self, Real.sqrt_zero]
      have hlim : Tendsto (fun s : ℝ ↦ Real.sqrt (100 / 99 - 3 * Real.sqrt 3 * s))
          (𝓝[<] Tb) (𝓝 0) := by
        simpa only [hval] using hc0.tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr fun s ↦ ?_
      simp [c]
    have hnorm_y : ∀ s ∈ Ioo (0 : ℝ) Tb,
        ‖y s‖ = c s * Real.sqrt (1 + 1 / (100 * c s ^ 2)) := fun s hs ↦ by
      have hcs := hc_pos s ⟨hs.1.le, hs.2⟩
      rw [EuclideanSpace.norm_eq, sp_sum_univ]
      simp only [Real.norm_eq_abs, sq_abs, y, spVec_idxA, spVec_idxB, spVec_idxU, spVec_idxV]
      have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have hsq2 : (1 / (10 * Real.sqrt 2)) ^ 2 = 1 / 200 := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      have hsq : (c s * (Real.sqrt 3 / 2)) ^ 2 + (-(1 / (10 * Real.sqrt 2))) ^ 2 +
          (c s * (1 / 2)) ^ 2 + (1 / (10 * Real.sqrt 2)) ^ 2 =
          c s ^ 2 * (1 + 1 / (100 * c s ^ 2)) := by
        rw [neg_sq, mul_pow, mul_pow, hsq3, hsq2]
        field_simp [hcs.ne']
        ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcs.le]
    have hinv_den : Tendsto (fun s : ℝ ↦ 1 / Real.sqrt (1 + 1 / (100 * c s ^ 2)))
        (𝓝[<] Tb) (𝓝 1) := by
      have hsq : Tendsto (fun s : ℝ ↦ 1 / (100 * c s ^ 2)) (𝓝[<] Tb) (𝓝 0) := by
        have hlim : Tendsto (fun s : ℝ ↦ (c s)⁻¹ ^ 2 / 100) (𝓝[<] Tb) (𝓝 ((0 : ℝ) ^ 2 / 100)) :=
          (hc_inv.pow 2).div_const 100
        rw [zero_pow two_ne_zero, zero_div] at hlim
        refine hlim.congr fun s ↦ ?_
        field_simp
      have h1 : Tendsto (fun s : ℝ ↦ 1 + 1 / (100 * c s ^ 2)) (𝓝[<] Tb) (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hsq
      rw [add_zero] at h1
      have hrt : Tendsto (fun s : ℝ ↦ Real.sqrt (1 + 1 / (100 * c s ^ 2))) (𝓝[<] Tb) (𝓝 1) := by
        simpa only [Real.sqrt_one] using h1.sqrt
      have hdiv : Tendsto (fun s : ℝ ↦ 1 / Real.sqrt (1 + 1 / (100 * c s ^ 2)))
          (𝓝[<] Tb) (𝓝 (1 / 1)) :=
        tendsto_const_nhds.div hrt one_ne_zero
      rwa [div_one] at hdiv
    have hdA : Tendsto (fun s : ℝ ↦
        (‖ncfSol H spDataX spDataY sqLoss spW0 s‖⁻¹ •
          ncfSol H spDataX spDataY sqLoss spW0 s) spIdxA)
        (𝓝[<] Tb) (𝓝 (Real.sqrt 3 / 2)) := by
      have hlim : Tendsto (fun s : ℝ ↦
          (Real.sqrt 3 / 2) * (1 / Real.sqrt (1 + 1 / (100 * c s ^ 2))))
          (𝓝[<] Tb) (𝓝 ((Real.sqrt 3 / 2) * 1)) :=
        tendsto_const_nhds.mul hinv_den
      rw [mul_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hTb] with s hs
      have hcs := hc_pos s ⟨hs.1.le, hs.2⟩
      have hsq_ne : Real.sqrt (1 + 1 / (100 * c s ^ 2)) ≠ 0 := by positivity
      rw [hy_eq s ⟨hs.1.le, hs.2⟩]
      simp only [PiLp.smul_apply, smul_eq_mul, hnorm_y s hs, y, spVec_idxA]
      field_simp [hcs.ne', hsq_ne]
    have hdU : Tendsto (fun s : ℝ ↦
        (‖ncfSol H spDataX spDataY sqLoss spW0 s‖⁻¹ •
          ncfSol H spDataX spDataY sqLoss spW0 s) spIdxU)
        (𝓝[<] Tb) (𝓝 (1 / 2)) := by
      have hlim : Tendsto (fun s : ℝ ↦
          (1 / 2 : ℝ) * (1 / Real.sqrt (1 + 1 / (100 * c s ^ 2))))
          (𝓝[<] Tb) (𝓝 ((1 / 2 : ℝ) * 1)) :=
        tendsto_const_nhds.mul hinv_den
      rw [mul_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hTb] with s hs
      have hcs := hc_pos s ⟨hs.1.le, hs.2⟩
      have hsq_ne : Real.sqrt (1 + 1 / (100 * c s ^ 2)) ≠ 0 := by positivity
      rw [hy_eq s ⟨hs.1.le, hs.2⟩]
      simp only [PiLp.smul_apply, smul_eq_mul, hnorm_y s hs, y, spVec_idxU]
      field_simp [hcs.ne', hsq_ne]
    have hd_zero_mul : Tendsto (fun s : ℝ ↦
        (c s)⁻¹ / Real.sqrt (1 + 1 / (100 * c s ^ 2))) (𝓝[<] Tb) (𝓝 0) := by
      have hlim : Tendsto (fun s : ℝ ↦ (c s)⁻¹ * (1 / Real.sqrt (1 + 1 / (100 * c s ^ 2))))
          (𝓝[<] Tb) (𝓝 (0 * 1)) := hc_inv.mul hinv_den
      rw [zero_mul] at hlim
      simpa only [mul_one_div] using hlim
    have hdB : Tendsto (fun s : ℝ ↦
        (‖ncfSol H spDataX spDataY sqLoss spW0 s‖⁻¹ •
          ncfSol H spDataX spDataY sqLoss spW0 s) spIdxB)
        (𝓝[<] Tb) (𝓝 0) := by
      have hlim : Tendsto (fun s : ℝ ↦ (-(1 / (10 * Real.sqrt 2))) *
          ((c s)⁻¹ / Real.sqrt (1 + 1 / (100 * c s ^ 2)))) (𝓝[<] Tb) (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hd_zero_mul
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hTb] with s hs
      have hcs := hc_pos s ⟨hs.1.le, hs.2⟩
      have hsq_ne : Real.sqrt (1 + 1 / (100 * c s ^ 2)) ≠ 0 := by positivity
      rw [hy_eq s ⟨hs.1.le, hs.2⟩]
      simp only [PiLp.smul_apply, smul_eq_mul, hnorm_y s hs, y, spVec_idxB]
      field_simp [hcs.ne', hsq_ne]
    have hdV : Tendsto (fun s : ℝ ↦
        (‖ncfSol H spDataX spDataY sqLoss spW0 s‖⁻¹ •
          ncfSol H spDataX spDataY sqLoss spW0 s) spIdxV)
        (𝓝[<] Tb) (𝓝 0) := by
      have hlim : Tendsto (fun s : ℝ ↦ (1 / (10 * Real.sqrt 2)) *
          ((c s)⁻¹ / Real.sqrt (1 + 1 / (100 * c s ^ 2)))) (𝓝[<] Tb) (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hd_zero_mul
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hTb] with s hs
      have hcs := hc_pos s ⟨hs.1.le, hs.2⟩
      have hsq_ne : Real.sqrt (1 + 1 / (100 * c s ^ 2)) ≠ 0 := by positivity
      rw [hy_eq s ⟨hs.1.le, hs.2⟩]
      simp only [PiLp.smul_apply, smul_eq_mul, hnorm_y s hs, y, spVec_idxV]
      field_simp [hcs.ne', hsq_ne]
    refine tendsto_sp4 ?_ ?_ ?_ ?_
    · simpa [spWStar] using hdA
    · simpa [spWStar] using hdB
    · simpa [spWStar] using hdU
    · simpa [spWStar] using hdV

/-- Joint intended-domain non-vacuity example for **Theorem `main_thm_sp`** (`main_thm_sp`),
with `M = 2`, `dims = ![1, 2, 1]`, `p = 3`, `α = 0`, `L = 4`, nonempty zero-preserving subset `wz`,
and `‖projZeroSub wz spW0‖ = 1 / 10`. -/
theorem main_thm_sp_nonvacuous :
    let H : EuclideanSpace ℝ (Fin (spDims 0)) →
        EuclideanSpace ℝ (Fin (ffTotalDim spDims)) → ℝ :=
      fun z w ↦ ffNet spDims_last (polyLeakyReLU 0 3) z w
    let L : ℝ := (ffHomogDeg 2 3 : ℝ)
    let Nbar := neuralCorrelation H spDataX spDataY sqLoss spWStar
    let wz := ffKKTZeroSubset spDims spWStar
    ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ T : ℝ,
      ∃ b₁ > (0 : ℝ), ∃ b₂ > (0 : ℝ), ∃ δtilde b : ℝ → ℝ, ∃ δ_pre > (0 : ℝ),
        1 / (L * (L - 2) * Nbar) ≤ T ∧
        (∀ δ ∈ Ioo (0 : ℝ) δ_pre,
          let T₁_tilde := T₁ / δ ^ (L - 2) +
            (T / δtilde δ ^ (L - 2)) *
              (1 - δtilde δ ^ (2 * (L - 2) * L ^ 2 * Nbar /
                (2 * L ^ 2 * Nbar + 3 * Real.sqrt 3 / 2)))
          δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ (L + 1)) (A₂ * δ + A₁ * δ ^ (L + 1)) ∧
          0 < δtilde δ ∧ δtilde δ < 1 ∧
          0 < b δ ∧
          b δ ^ (L - 2) ∈ Icc (1 / (T * L * (L - 2) * Nbar)) 1 ∧
          0 < ‖gfSol H spDataX spDataY sqLoss (δ • spW0) T₁_tilde‖ ∧
          ‖gfSol H spDataX spDataY sqLoss (δ • spW0) T₁_tilde‖ ≤
            b₁ * δ ^ ((3 * Real.sqrt 3 / 2) / ((3 * Real.sqrt 3 / 2) + 2 * L ^ 2 * Nbar)) ∧
          ‖projZeroSub wz (gfSol H spDataX spDataY sqLoss (δ • spW0) T₁_tilde)‖ /
              ‖gfSol H spDataX spDataY sqLoss (δ • spW0) T₁_tilde‖ ≤
            b₂ * δ ^ (L * (3 * Real.sqrt 3 / 2) /
              ((3 * Real.sqrt 3 / 2) + 2 * L ^ 2 * Nbar))) ∧
        (∀ Ttilde : ℝ, ∃ Ctilde > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
          let T₂_tilde := T₁ / δ ^ (L - 2) +
            ((1 / b δ ^ (L - 2)) / (L * (L - 2) * Nbar) - T) *
              δtilde δ ^ (-((L - 2) * (3 * Real.sqrt 3 / 2)) /
                (2 * L ^ 2 * Nbar + 3 * Real.sqrt 3 / 2)) +
            T / δtilde δ ^ (L - 2)
          δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ (L + 1)) (A₂ * δ + A₁ * δ ^ (L + 1)) ∧
          0 < δtilde δ ∧ δtilde δ < 1 ∧
          0 < b δ ∧
          b δ ^ (L - 2) ∈ Icc (1 / (T * L * (L - 2) * Nbar)) 1 ∧
          ∀ t ∈ Icc (-Ttilde) Ttilde,
            ‖projZeroSub wz (gfSol H spDataX spDataY sqLoss (δ • spW0) (t + T₂_tilde))‖ ≤
              Ctilde * δ ^ ((3 * Real.sqrt 3 / 2) /
                (2 * L ^ 2 * Nbar + 3 * Real.sqrt 3 / 2))) := by
  intro H L Nbar wz
  have hNpos : 0 < Nbar := by
    change 0 < neuralCorrelation (fun z u ↦ ffNet spDims_last (polyLeakyReLU 0 3) z u)
      spDataX spDataY sqLoss spWStar
    rw [sp_ncf_wstar]
    positivity
  exact (main_thm_sp le_rfl spDims_last (Or.inl (by decide : 2 ≤ 3))
    (isSmoothConvexLoss_sqLoss spDataY) spDataX sp_kkt hNpos sp_ncfSol_and_stableSet.2).2
    (Or.inr (by decide : 2 ≤ 3)) (fun _ ↦ sqLoss_bddBelow _)

end SparsityExample

end Papers.arxiv_2502_15952
