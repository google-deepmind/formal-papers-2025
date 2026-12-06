module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chidi Elijah Nwakpa, Chinedu Izuchukwu,
   Chibueze Christian Okeke, "Forward-Backward-Forward Dynamical System for Solving Mixed
   Variational Inequality Problems", arXiv:2511.18638, https://arxiv.org/abs/2511.18638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18638.Stability

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Analytical Examples and Joint Intended-Domain Non-Vacuity Witnesses

Formalization of the analytical properties of the examples in Section 4 of
Nwakpa, Izuchukwu, and Okeke (`arXiv:2511.18638`), together with a concrete intended-domain
non-vacuity witness satisfying all hypotheses of Theorems 3.6 and 3.7 simultaneously:

1. **Example 4.1**: $\mathcal{C} = [3, 5] \subset \mathbb{R}$,
   $h(u) = u^2$ on $[3, 5]$ (and $+\infty$ outside), $\mathcal{T}(u) = 4 - u$.
   We prove $h$ is proper, convex, lower semicontinuous, and $10$-Lipschitz on $[3, 5]$;
   $\mathcal{T}$ is $1$-Lipschitz and $h$-pseudomonotone on $[3, 5]$; $\mathcal{T}$ is not
   pseudomonotone on $[3, 5]$ (at $u = 3, v = 5$); and
   $S^{MVI(\mathcal{T}; h; \mathcal{C})} = \{3\}$.
2. **Example 4.2**:
   $\mathcal{C} = \{x \in [-5, 5]^3 : x_1 + x_2 + x_3 = 0\} \subset \mathbb{R}^3$ and
   $\mathcal{T}(x) = (e^{-\|x\|^2} + 0.2) M x$. We prove $\mathcal{C}$ is nonempty, closed, and
   convex; $\mathcal{T}$ is globally Lipschitz continuous and $0$-strongly pseudomonotone on
   $\mathbb{R}^3$ (with modulus $\mu = \frac{1}{20} \le q \lambda_{\min}(M) \approx 0.0764$);
   and $\mathcal{T}$ is not monotone on $\mathbb{R}^3$ (at $x = (-1, 0, 0)^T, y = (-2, 0, 0)^T$).
3. **Example 4.3**: Convexity of the $\ell_1$-regularized logistic regression
   objective $\sum_{i=1}^n \log(1 + \exp(-a_i b_i^T x)) + \eta \|x\|_1$ on $\mathbb{R}^d$.
4. **Joint Intended-Domain Witness**: On $\mathcal{C} = [3, 5] \subset \mathbb{R}$ with
   $h(u) = u^2 + \iota_{[3, 5]}(u)$ and $\mathcal{T}(u) = u - 2$, all hypotheses of
   Assumptions 3.1, Theorem 3.6, and Theorem 3.7 hold simultaneously at the unique solution
   $\bar{c} = 3$.

## Main declarations

* Example 4.1: `ex1Set`, `ex1Potential`, `ex1Op`, `ex1_isProperPotential`,
  `ex1_convexEpigraph`, `ex1_lowerSemicontinuous`, `ex1_isLipschitzOnSet_potential`,
  `ex1_lipschitzWith_op`, `ex1_isHPseudomonotoneOnSet`, `ex1_not_isPseudomonotoneOnSet`,
  `ex1_mviSolutionSet_eq`, `ex1_hasMVILyapunovAssumptions`.
* Example 4.2: `ex2Set`, `ex2MatOp`, `ex2Op`, `ex2Set_nonempty`, `ex2Set_closed`,
  `ex2Set_convex`, `ex2MatOp_inner_self_ge`, `ex2Op_isHStronglyPseudomonotone`,
  `ex2Op_not_monotone`, `ex2Op_lipschitzWith`.
* Example 4.3: `logisticLoss`, `l1Reg`, `ex3Loss`, `convexOn_logisticLoss`,
  `convexOn_l1Reg`, `convexOn_ex3Loss`.
* Joint non-vacuity witness: `jointWitnessOp`, `jointWitness_hasMVIConvergenceAssumptions`,
  `jointWitness_isHStronglyPseudomonotone`, `jointWitness_globallyExponentiallyStable`.

## Source correspondence

- `Dynamical_system_for_MVIP.tex` (`arXiv:2511.18638`), Section 4:
  - Example 4.1: `ex1Set`, `ex1Potential`, `ex1Op`, and `ex1_*` theorems.
  - Example 4.2: `ex2Set`, `ex2MatOp`, `ex2Op`, and `ex2_*` theorems.
  - Example 4.3: `logisticLoss`, `l1Reg`, `ex3Loss`, `convexOn_*` theorems.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2511_18638

/-! ### 1. Example 4.1: $h$-Pseudomonotone Non-Pseudomonotone Operator on $[3, 5]$ -/

section Example41

/-- Constraint set $\mathcal{C} = [3, 5] \subset \mathbb{R}$ in Example 4.1. -/
@[nolint defsWithUnderscore]
def ex1Set : Set ℝ := Set.Icc 3 5

/-- Extended-real potential $h(u) = u^2$ for $u \in [3, 5]$ and $+\infty$ otherwise in
Example 4.1. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Potential (u : ℝ) : EReal :=
  by classical exact if u ∈ ex1Set then ((u ^ 2 : ℝ) : EReal) else ⊤

/-- Operator $\mathcal{T}(u) = 4 - u$ on $\mathbb{R}$ in Example 4.1. -/
@[nolint defsWithUnderscore]
def ex1Op (u : ℝ) : ℝ := 4 - u

@[simp]
lemma ex1Potential_of_mem {u : ℝ} (hu : u ∈ ex1Set) :
    ex1Potential u = ((u ^ 2 : ℝ) : EReal) := by
  classical
  simp only [ex1Potential]
  split_ifs
  rfl

@[simp]
lemma ex1Potential_of_notMem {u : ℝ} (hu : u ∉ ex1Set) :
    ex1Potential u = ⊤ := by
  classical
  simp only [ex1Potential]
  split_ifs
  rfl

lemma ex1_dom_subset : ∀ u, ex1Potential u ≠ ⊤ → u ∈ ex1Set := by
  intro u hu
  by_contra hnot
  exact hu (ex1Potential_of_notMem hnot)

lemma ex1_finiteOn : ∀ u ∈ ex1Set, ex1Potential u ≠ ⊤ := by
  intro u hu
  rw [ex1Potential_of_mem hu]
  exact EReal.coe_ne_top _

theorem ex1_isProperPotential : VariationalAnalysis.IsProperPotential ex1Potential := by
  refine ⟨fun u ↦ ?_, ⟨3, ?_⟩⟩
  · by_cases hu : u ∈ ex1Set
    · rw [ex1Potential_of_mem hu]
      exact EReal.coe_ne_bot _
    · rw [ex1Potential_of_notMem hu]
      simp
  · rw [ex1Potential_of_mem ⟨le_rfl, by norm_num⟩]
    exact EReal.coe_ne_top _

theorem ex1_convexEpigraph : Convex ℝ {p : ℝ × ℝ | ex1Potential p.1 ≤ p.2} := by
  classical
  have hconv_sq : ConvexOn ℝ ex1Set (fun u : ℝ ↦ u ^ 2) :=
    (Even.convexOn_pow (by decide : Even 2)).subset (subset_univ _) (convex_Icc 3 5)
  have hiff := TauCeti.convexOn_iff_convex_epigraph_ite (Ω := ex1Set) (u := fun u : ℝ ↦ u ^ 2)
  have heq : {p : ℝ × ℝ | ex1Potential p.1 ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | (if p.1 ∈ ex1Set then ((p.1 ^ 2 : ℝ) : EReal) else ⊤) ≤ (p.2 : EReal)} := by
    ext p
    by_cases hp : p.1 ∈ ex1Set <;> simp [ex1Potential_of_mem, ex1Potential_of_notMem, hp]
  rw [heq]
  exact hiff.mp hconv_sq

theorem ex1_lowerSemicontinuous : LowerSemicontinuous ex1Potential := by
  intro u r hr
  dsimp only at hr ⊢
  by_cases hu : u ∈ ex1Set
  · rw [ex1Potential_of_mem hu] at hr
    obtain ⟨s, hs_coe, hs_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hr
    rw [EReal.coe_lt_coe_iff] at hs_lt
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ 2) u := (continuous_pow 2).continuousAt
    have hnhds : ∀ᶠ x in 𝓝 u, s < x ^ 2 := hcont.eventually (Ioi_mem_nhds hs_lt)
    refine hnhds.mono fun x hx ↦ ?_
    by_cases hxC : x ∈ ex1Set
    · rw [ex1Potential_of_mem hxC]
      exact lt_trans hs_coe (EReal.coe_lt_coe_iff.mpr hx)
    · rw [ex1Potential_of_notMem hxC]
      exact lt_trans hs_coe (EReal.coe_lt_top _)
  · have hopen : IsOpen (ex1Setᶜ) := isClosed_Icc.isOpen_compl
    refine Filter.mem_of_superset (hopen.mem_nhds hu) fun x hx ↦ ?_
    simp only [mem_ofPred_eq]
    rw [ex1Potential_of_notMem hx]
    exact lt_of_lt_of_le hr le_top

/-- In Example 4.1, $h$ is $10$-Lipschitz continuous on $\mathcal{C} = [3, 5]$. -/
theorem ex1_isLipschitzOnSet_potential :
    IsLipschitzOnSet ex1Set 10 (fun u ↦ (ex1Potential u).toReal) := by
  rw [isLipschitzOnSet_iff]
  refine ⟨by norm_num, fun u hu v hv ↦ ?_⟩
  rw [ex1Potential_of_mem hu, ex1Potential_of_mem hv, EReal.toReal_coe, EReal.toReal_coe,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hfac : u ^ 2 - v ^ 2 = (u + v) * (u - v) := by ring
  rw [hfac, abs_mul]
  have habs_sum : |u + v| ≤ 10 := by
    rw [abs_of_nonneg (by linarith [hu.1, hv.1])]
    linarith [hu.2, hv.2]
  exact mul_le_mul_of_nonneg_right habs_sum (abs_nonneg _)

/-- In Example 4.1, $\mathcal{T}(u) = 4 - u$ is $1$-Lipschitz continuous on $\mathbb{R}$. -/
theorem ex1_lipschitzWith_op : LipschitzWith (Real.toNNReal 1) ex1Op := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simp only [ex1Op, Real.coe_toNNReal 1 zero_le_one, one_mul, Real.dist_eq]
  have h : 4 - u - (4 - v) = -(u - v) := by ring
  rw [h, abs_neg]

/-- In Example 4.1, $\mathcal{T}$ is $h$-pseudomonotone on $\mathcal{C} = [3, 5]$. -/
theorem ex1_isHPseudomonotoneOnSet : IsHPseudomonotoneOnSet ex1Set ex1Potential ex1Op := by
  rw [isHPseudomonotoneOnSet_iff]
  intro u hu v hv _ _ _ _ hle
  rw [ex1Potential_of_mem hu, ex1Potential_of_mem hv, EReal.toReal_coe, EReal.toReal_coe] at hle ⊢
  simp only [ex1Op, RCLike.inner_apply, conj_trivial] at hle ⊢
  have hfac1 : (v - u) * (4 - u) + (v ^ 2 - u ^ 2) = (v - u) * (4 + v) := by ring
  rw [hfac1] at hle
  have hpos_v : 0 < 4 + v := by linarith [hv.1]
  have hvu_nonneg : 0 ≤ v - u := nonneg_of_mul_nonneg_left hle hpos_v
  have hfac2 : (v - u) * (4 - v) + (v ^ 2 - u ^ 2) = (v - u) * (4 + u) := by ring
  rw [hfac2]
  have hpos_u : 0 ≤ 4 + u := by linarith [hu.1]
  exact mul_nonneg hvu_nonneg hpos_u

/-- In Example 4.1, $\mathcal{T}$ is not pseudomonotone on $[3, 5]$ (witnessed at
$\underline{u} = 3$, $\underline{v} = 5$). -/
theorem ex1_not_isPseudomonotoneOnSet : ¬ IsPseudomonotoneOnSet ex1Set ex1Op := by
  rw [isPseudomonotoneOnSet_iff]
  push Not
  refine ⟨3, ⟨le_rfl, by norm_num⟩, 5, ⟨by norm_num, le_rfl⟩, ?_, ?_⟩
  · simp only [ex1Op, RCLike.inner_apply, conj_trivial]
    norm_num
  · simp only [ex1Op, RCLike.inner_apply, conj_trivial]
    norm_num

/-- In Example 4.1, $\bar{x} = 3$ is the unique solution of $MVI(\mathcal{T}; h; \mathcal{C})$. -/
theorem ex1_mviSolutionSet_eq : mviSolutionSet ex1Op ex1Potential ex1Set = {3} := by
  ext u
  rw [mem_mviSolutionSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hu, _, _, hmvi⟩
    have h3 : (3 : ℝ) ∈ ex1Set := ⟨le_rfl, by norm_num⟩
    have h := hmvi 3 h3 (ex1_isProperPotential.ne_bot 3) (ex1_finiteOn 3 h3)
    rw [ex1Potential_of_mem hu, ex1Potential_of_mem h3, EReal.toReal_coe, EReal.toReal_coe] at h
    simp only [ex1Op, RCLike.inner_apply, conj_trivial] at h
    have hfac : (3 - u) * (4 - u) + (3 ^ 2 - u ^ 2) = 7 * (3 - u) := by ring
    rw [hfac] at h
    have hu_le : u ≤ 3 := by linarith
    exact le_antisymm hu_le hu.1
  · rintro rfl
    have h3 : (3 : ℝ) ∈ ex1Set := ⟨le_rfl, by norm_num⟩
    refine ⟨h3, ex1_isProperPotential.ne_bot 3, ex1_finiteOn 3 h3, fun v hv _ _ ↦ ?_⟩
    rw [ex1Potential_of_mem h3, ex1Potential_of_mem hv, EReal.toReal_coe, EReal.toReal_coe]
    simp only [ex1Op, RCLike.inner_apply, conj_trivial]
    have hfac : (v - 3) * (4 - 3) + (v ^ 2 - 3 ^ 2) = (v - 3) * (4 + v) := by ring
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr hv.1) (by linarith [hv.1])

/-- Example 4.1 satisfies all Lyapunov standing hypotheses (`HasMVILyapunovAssumptions`). -/
theorem ex1_hasMVILyapunovAssumptions :
    HasMVILyapunovAssumptions ex1Set ex1Potential ex1Op 1 :=
  ⟨⟨3, le_rfl, by norm_num⟩, isClosed_Icc, convex_Icc 3 5,
    ⟨3, by rw [ex1_mviSolutionSet_eq]; exact mem_singleton 3⟩,
    zero_lt_one, ex1_lipschitzWith_op, ex1_isProperPotential, ex1_convexEpigraph,
    ex1_lowerSemicontinuous, ex1_dom_subset, ex1_finiteOn,
    ex1_isHPseudomonotoneOnSet.hasGeneralMonotonicityOn⟩

end Example41

/-! ### 2. Example 4.2: Strongly Pseudomonotone Non-Monotone Operator in $\mathbb{R}^3$ -/

section Example42

/-- Constraint set $\mathcal{C} = \{x \in [-5, 5]^3 : x_1 + x_2 + x_3 = 0\} \subseteq \mathbb{R}^3$
in Example 4.2. -/
@[nolint defsWithUnderscore]
def ex2Set : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Set.Icc (-5) 5 ∧ x 1 ∈ Set.Icc (-5) 5 ∧ x 2 ∈ Set.Icc (-5) 5 ∧
    x 0 + x 1 + x 2 = 0}

/-- Linear operator $x \mapsto M x$ on $\mathbb{R}^3$ in Example 4.2, where
$M = \begin{bmatrix} 1 & 0 & -1 \\ 0 & 1.5 & 0 \\ -1 & 0 & 2 \end{bmatrix}$. -/
@[nolint defsWithUnderscore]
noncomputable def ex2MatOp : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![x 0 - x 2, (3 / 2 : ℝ) * x 1, -x 0 + 2 * x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Operator $\mathcal{T}(x) = (e^{-\|x\|^2} + 0.2) M x$ on $\mathbb{R}^3$ in Example 4.2. -/
@[nolint defsWithUnderscore]
noncomputable def ex2Op (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (Real.exp (-‖x‖ ^ 2) + 1 / 5) • ex2MatOp x

theorem ex2Set_nonempty : ex2Set.Nonempty :=
  ⟨0, by simp [ex2Set]⟩

theorem ex2Set_closed : IsClosed ex2Set := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1
  have hc2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin 3) | x 0 ∈ Set.Icc (-5) 5} :=
    isClosed_Icc.preimage hc0
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin 3) | x 1 ∈ Set.Icc (-5) 5} :=
    isClosed_Icc.preimage hc1
  have h3 : IsClosed {x : EuclideanSpace ℝ (Fin 3) | x 2 ∈ Set.Icc (-5) 5} :=
    isClosed_Icc.preimage hc2
  have h4 : IsClosed {x : EuclideanSpace ℝ (Fin 3) | x 0 + x 1 + x 2 = 0} :=
    isClosed_eq ((hc0.add hc1).add hc2) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem ex2Set_convex : Convex ℝ ex2Set := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact convex_Icc (-5 : ℝ) 5 hx.1 hy.1 ha hb hab
  · exact convex_Icc (-5 : ℝ) 5 hx.2.1 hy.2.1 ha hb hab
  · exact convex_Icc (-5 : ℝ) 5 hx.2.2.1 hy.2.2.1 ha hb hab
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * x 0 + b * y 0 + (a * x 1 + b * y 1) + (a * x 2 + b * y 2)
        = a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) := by ring
      _ = 0 := by rw [hx.2.2.2, hy.2.2.2]; ring

/-- Positive definiteness of $M$: $\langle M x, x \rangle \ge \frac{1}{4} \|x\|^2$ for all
$x \in \mathbb{R}^3$. -/
theorem ex2MatOp_inner_self_ge (x : EuclideanSpace ℝ (Fin 3)) :
    (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ ⟪ex2MatOp x, x⟫_ℝ := by
  rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [ex2MatOp, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, RCLike.inner_apply, conj_trivial]
  nlinarith [sq_nonneg (x 0 - (4 / 3 : ℝ) * x 2), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- In Example 4.2, $\mathcal{T}$ is $0$-strongly pseudomonotone on $\mathbb{R}^3$ with modulus
$\mu = \frac{1}{20} > 0$. -/
theorem ex2Op_isHStronglyPseudomonotone :
    IsHStronglyPseudomonotoneOnSet (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
      (fun _ ↦ (0 : EReal)) (1 / 20) ex2Op := by
  rw [isHStronglyPseudomonotoneOnSet_iff]
  refine ⟨by norm_num, fun x _ y _ _ _ _ _ hinner ↦ ?_⟩
  rw [norm_sub_rev]
  simp only [EReal.toReal_zero, sub_zero, add_zero, ex2Op, real_inner_smul_left] at hinner ⊢
  have hpos_x : 0 < Real.exp (-‖x‖ ^ 2) + 1 / 5 := by positivity
  have hMx : 0 ≤ ⟪ex2MatOp x, y - x⟫_ℝ := nonneg_of_mul_nonneg_right hinner hpos_x
  have hMy_split : ⟪ex2MatOp y, y - x⟫_ℝ =
      ⟪ex2MatOp x, y - x⟫_ℝ + ⟪ex2MatOp (y - x), y - x⟫_ℝ := by
    have hlin : ex2MatOp y = ex2MatOp x + ex2MatOp (y - x) := by
      rw [← map_add, add_sub_cancel]
    rw [hlin, inner_add_left]
  have hMy_ge : (1 / 4 : ℝ) * ‖y - x‖ ^ 2 ≤ ⟪ex2MatOp y, y - x⟫_ℝ := by
    linarith [ex2MatOp_inner_self_ge (y - x)]
  have hpos_y : (1 / 5 : ℝ) ≤ Real.exp (-‖y‖ ^ 2) + 1 / 5 := by
    linarith [Real.exp_pos (-‖y‖ ^ 2)]
  calc (1 / 20 : ℝ) * ‖y - x‖ ^ 2
      = (1 / 5 : ℝ) * ((1 / 4 : ℝ) * ‖y - x‖ ^ 2) := by ring
    _ ≤ (Real.exp (-‖y‖ ^ 2) + 1 / 5) * ⟪ex2MatOp y, y - x⟫_ℝ :=
        mul_le_mul hpos_y hMy_ge (by positivity) (by positivity)

/-- In Example 4.2, $\mathcal{T}$ is not monotone on $\mathbb{R}^3$ (witnessed at
$x = (-1, 0, 0)^T$ and $y = (-2, 0, 0)^T$). -/
theorem ex2Op_not_monotone : ¬ IsMonotoneOnSet Set.univ ex2Op := by
  intro hmono
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-2, 0, 0]
  have hinner_nonneg : 0 ≤ ⟪ex2Op x - ex2Op y, x - y⟫_ℝ :=
    hmono x trivial y trivial
  have hx_norm : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [x]
  have hy_norm : ‖y‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [y]
  have hx_val : ex2Op x 0 = -(Real.exp (-1) + 1 / 5) := by
    simp only [ex2Op, ex2MatOp, PiLp.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, x, hx_norm]
    ring
  have hy_val : ex2Op y 0 = -2 * (Real.exp (-4) + 1 / 5) := by
    simp only [ex2Op, ex2MatOp, PiLp.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, y, hy_norm]
    ring
  have hinner_eq : ⟪ex2Op x - ex2Op y, x - y⟫_ℝ = ex2Op x 0 - ex2Op y 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have hxy0 : x 0 - y 0 = 1 := by norm_num [x, y]
    have hxy1 : x 1 - y 1 = 0 := by norm_num [x, y]
    have hxy2 : x 2 - y 2 = 0 := by norm_num [x, y]
    rw [hxy0, hxy1, hxy2]
    ring
  rw [hinner_eq, hx_val, hy_val] at hinner_nonneg
  have hexp1 : (8 / 27 : ℝ) ≤ Real.exp (-1) := by
    have h1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by
      have h := Real.add_one_le_exp (-1 / 3 : ℝ)
      linarith
    have h3 : Real.exp (-1) = (Real.exp (-1 / 3)) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    nlinarith [sq_nonneg (Real.exp (-1 / 3)), sq_nonneg (Real.exp (-1 / 3) - 2 / 3)]
  have hexp4 : Real.exp (-4) < 1 / 21 := by
    rw [Real.exp_neg]
    have h1 : (5 / 3 : ℝ) ≤ Real.exp (2 / 3) := by
      have h := Real.add_one_le_exp (2 / 3 : ℝ)
      linarith
    have h6 : Real.exp 4 = (Real.exp (2 / 3)) ^ 6 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hgt : (21 : ℝ) < Real.exp 4 := by
      rw [h6]
      have hsq : (25 / 9 : ℝ) ≤ (Real.exp (2 / 3)) ^ 2 := by nlinarith
      have hpow : (Real.exp (2 / 3)) ^ 6 = ((Real.exp (2 / 3)) ^ 2) ^ 3 := by ring
      rw [hpow]
      nlinarith [sq_nonneg ((Real.exp (2 / 3)) ^ 2), sq_nonneg ((Real.exp (2 / 3)) ^ 2 - 25 / 9)]
    rw [inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]
    linarith
  linarith

/-- In Example 4.2, $\mathcal{T}$ is globally Lipschitz continuous on $\mathbb{R}^3$. -/
theorem ex2Op_lipschitzWith : ∃ β : ℝ, 0 < β ∧ LipschitzWith (Real.toNNReal β) ex2Op := by
  have hM_norm : ∀ z : EuclideanSpace ℝ (Fin 3), ‖ex2MatOp z‖ ≤ 4 * ‖z‖ := by
    intro z
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [ex2MatOp, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    nlinarith [sq_nonneg (z 0 + z 2), sq_nonneg (z 1), sq_nonneg (z 2)]
  have hderiv_phi : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (-2 * t * Real.exp (-t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-(2 * t)) t := by
      convert (hasDerivAt_pow 2 t).neg using 1
      ring
    have h2 : HasDerivAt (Real.exp ∘ fun s : ℝ ↦ -s ^ 2) (Real.exp (-t ^ 2) * -(2 * t)) t :=
      (Real.hasDerivAt_exp (-t ^ 2)).comp t h1
    exact h2.congr_deriv (by ring)
  have hphi_lip : LipschitzWith 1 (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
    rw [← lipschitzOnWith_univ]
    refine convex_univ.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t _ ↦ (hderiv_phi t).hasDerivWithinAt) fun t _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _), Real.exp_neg]
    have hexp_ge : 2 * |t| ≤ Real.exp (t ^ 2) := by
      have h1 := Real.add_one_le_exp (t ^ 2)
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [sq_nonneg (|t| - 1)]
    rw [mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  have hscalar_diff : ∀ x y : EuclideanSpace ℝ (Fin 3),
      |Real.exp (-‖x‖ ^ 2) - Real.exp (-‖y‖ ^ 2)| ≤ ‖x - y‖ := by
    intro x y
    have h1 := hphi_lip.dist_le_mul ‖x‖ ‖y‖
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1
    exact h1.trans (abs_norm_sub_norm_le x y)
  have hscalar_weighted : ∀ x y : EuclideanSpace ℝ (Fin 3),
      |Real.exp (-‖x‖ ^ 2) - Real.exp (-‖y‖ ^ 2)| * ‖x‖ ≤ 4 * ‖x - y‖ := by
    intro x y
    by_cases hx2 : ‖x‖ ≤ 2
    · calc |Real.exp (-‖x‖ ^ 2) - Real.exp (-‖y‖ ^ 2)| * ‖x‖
          ≤ ‖x - y‖ * 2 := mul_le_mul (hscalar_diff x y) hx2 (norm_nonneg _) (norm_nonneg _)
        _ ≤ 4 * ‖x - y‖ := by linarith [norm_nonneg (x - y)]
    · push Not at hx2
      by_cases hy_half : ‖y‖ ≤ ‖x‖ / 2
      · have hdiff_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
          have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
            simpa [sub_add_cancel] using norm_add_le (x - y) y
          linarith
        have hosc : |Real.exp (-‖x‖ ^ 2) - Real.exp (-‖y‖ ^ 2)| ≤ 1 := by
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · have h1 : Real.exp (-‖y‖ ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
            linarith [Real.exp_pos (-‖x‖ ^ 2)]
          · have h1 : Real.exp (-‖x‖ ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
            linarith [Real.exp_pos (-‖y‖ ^ 2)]
        calc |Real.exp (-‖x‖ ^ 2) - Real.exp (-‖y‖ ^ 2)| * ‖x‖
            ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hosc (norm_nonneg _)
          _ ≤ 2 * ‖x - y‖ := by linarith
          _ ≤ 4 * ‖x - y‖ := by linarith [norm_nonneg (x - y)]
      · push Not at hy_half
        let r : ℝ := ‖x‖ / 2
        have hr_pos : 0 < r := by dsimp only [r]; linarith
        have hderiv_bound : ∀ t ∈ Set.Ici r,
            ‖-2 * t * Real.exp (-t ^ 2)‖₊ ≤ Real.toNNReal (4 / ‖x‖) := by
          intro t ht
          have ht_ge_r : ‖x‖ / 2 ≤ t := ht
          have ht_gt1 : 1 < t := by linarith
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
            Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (hr_pos.trans_le ht), abs_of_pos (Real.exp_pos _), Real.exp_neg,
            mul_inv_le_iff₀ (Real.exp_pos _)]
          have hexp_half := Real.add_one_le_exp (t ^ 2 / 2)
          have hexp_sq : Real.exp (t ^ 2) = (Real.exp (t ^ 2 / 2)) ^ 2 := by
            rw [sq (Real.exp (t ^ 2 / 2)), ← Real.exp_add]
            congr 1
            ring
          have hexp_ge_sq : t ^ 2 ≤ Real.exp (t ^ 2) := by
            rw [hexp_sq]
            nlinarith [sq_nonneg (t ^ 2)]
          have hexp_ge : ‖x‖ * t ≤ 2 * Real.exp (t ^ 2) := by
            have ht2 : (‖x‖ / 2) * t ≤ t ^ 2 := by
              calc (‖x‖ / 2) * t ≤ t * t := mul_le_mul_of_nonneg_right ht_ge_r (by linarith)
                _ = t ^ 2 := by ring
            linarith
          have hdiv : 4 / ‖x‖ * Real.exp (t ^ 2) ≥ 2 * t := by
            calc 4 / ‖x‖ * Real.exp (t ^ 2)
                ≥ 4 / ‖x‖ * ((‖x‖ * t) / 2) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = 2 * t := by field_simp [(by linarith : ‖x‖ ≠ 0)]; norm_num
          linarith
        have hlip_on := (convex_Ici r).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
          (fun t _ ↦ (hderiv_phi t).hasDerivWithinAt) hderiv_bound
        have hxr : ‖x‖ ∈ Set.Ici r := by change r ≤ ‖x‖; dsimp only [r]; linarith
        have hyr : ‖y‖ ∈ Set.Ici r := by change r ≤ ‖y‖; dsimp only [r]; linarith
        have hsub_le := hlip_on.dist_le_mul ‖x‖ hxr ‖y‖ hyr
        simp only [Real.dist_eq, Real.coe_toNNReal _ (by positivity : 0 ≤ 4 / ‖x‖)] at hsub_le
        calc |Real.exp (-‖x‖ ^ 2) - Real.exp (-‖y‖ ^ 2)| * ‖x‖
            ≤ (4 / ‖x‖ * |‖x‖ - ‖y‖|) * ‖x‖ :=
              mul_le_mul_of_nonneg_right hsub_le (norm_nonneg _)
          _ = 4 * |‖x‖ - ‖y‖| := by field_simp [(by linarith : ‖x‖ ≠ 0)]
          _ ≤ 4 * ‖x - y‖ :=
              mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by norm_num)
  refine ⟨21, by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, Real.coe_toNNReal 21 (by norm_num)]
  have hsplit : ex2Op x - ex2Op y =
      (Real.exp (-‖x‖ ^ 2) - Real.exp (-‖y‖ ^ 2)) • ex2MatOp x +
        (Real.exp (-‖y‖ ^ 2) + 1 / 5) • ex2MatOp (x - y) := by
    simp only [ex2Op, map_sub]
    module
  rw [hsplit]
  have hy_scalar : |Real.exp (-‖y‖ ^ 2) + 1 / 5| ≤ 6 / 5 := by
    rw [abs_of_pos (by positivity)]
    have h1 : Real.exp (-‖y‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
    linarith
  have hweighted := hscalar_weighted x y
  calc ‖(Real.exp (-‖x‖ ^ 2) - Real.exp (-‖y‖ ^ 2)) • ex2MatOp x +
          (Real.exp (-‖y‖ ^ 2) + 1 / 5) • ex2MatOp (x - y)‖
      ≤ ‖(Real.exp (-‖x‖ ^ 2) - Real.exp (-‖y‖ ^ 2)) • ex2MatOp x‖ +
          ‖(Real.exp (-‖y‖ ^ 2) + 1 / 5) • ex2MatOp (x - y)‖ := norm_add_le _ _
    _ = |Real.exp (-‖x‖ ^ 2) - Real.exp (-‖y‖ ^ 2)| * ‖ex2MatOp x‖ +
          |Real.exp (-‖y‖ ^ 2) + 1 / 5| * ‖ex2MatOp (x - y)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |Real.exp (-‖x‖ ^ 2) - Real.exp (-‖y‖ ^ 2)| * (4 * ‖x‖) +
          (6 / 5) * (4 * ‖x - y‖) := by
        gcongr
        · exact hM_norm x
        · exact hM_norm (x - y)
    _ ≤ 21 * ‖x - y‖ := by linarith [norm_nonneg (x - y)]

end Example42

/-! ### 3. Example 4.3: $\ell_1$-Regularized Logistic Regression Objective -/

section Example43

/-- Smooth logistic loss $\sum_{i=1}^n \log(1 + \exp(-a_i b_i^T x))$ in Example 4.3. -/
@[nolint defsWithUnderscore]
noncomputable def logisticLoss {n d : ℕ} (a : Fin n → ℝ) (b : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, Real.log (1 + Real.exp (-a i * ⟪b i, x⟫_ℝ))

/-- Nonsmooth $\ell_1$-regularization penalty $\eta \|x\|_1$ in Example 4.3. -/
@[nolint defsWithUnderscore]
def l1Reg {d : ℕ} (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  η * ∑ j, |x j|

/-- Composite objective function $\text{Loss}(x) = \text{LogisticLoss}(x) + \eta \|x\|_1$ in
Example 4.3. -/
@[nolint defsWithUnderscore]
noncomputable def ex3Loss {n d : ℕ} (η : ℝ) (a : Fin n → ℝ) (b : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  logisticLoss a b x + l1Reg η x

private lemma convexOn_finset_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        (fun x ↦ f a x + ∑ i ∈ s, f i x) := by
      ext x
      rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma convexOn_log_one_add_exp :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (1 + Real.exp t)) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.log (1 + Real.exp t)) :=
    Continuous.log (continuous_const.add Real.continuous_exp) fun t ↦ by
      linarith [Real.exp_pos t]
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (f' := fun t ↦ Real.exp t / (1 + Real.exp t))
    (f'' := fun t ↦ Real.exp t / (1 + Real.exp t) ^ 2)
    hcont.continuousOn
    (fun t _ ↦ ?_)
    (fun t _ ↦ ?_)
    (fun t _ ↦ by positivity)
  · have h1 : HasDerivAt (fun s ↦ 1 + Real.exp s) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_add 1
    exact (h1.log (by linarith [Real.exp_pos t] : 1 + Real.exp t ≠ 0)).hasDerivWithinAt
  · have hnum : HasDerivAt (fun s : ℝ ↦ Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
    have hden : HasDerivAt (fun s ↦ 1 + Real.exp s) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_add 1
    have hne : 1 + Real.exp t ≠ 0 := by linarith [Real.exp_pos t]
    have hq : HasDerivAt (fun s : ℝ ↦ Real.exp s / (1 + Real.exp s))
        (Real.exp t / (1 + Real.exp t) ^ 2) t :=
      (hnum.div hden hne).congr_deriv (by ring)
    exact hq.hasDerivWithinAt

/-- Convexity of the smooth logistic loss term in Example 4.3. -/
theorem convexOn_logisticLoss {n d : ℕ} (a : Fin n → ℝ) (b : Fin n → EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (logisticLoss a b) := by
  refine convexOn_finset_sum Finset.univ fun i _ ↦ ?_
  let lin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ -a i * ⟪b i, x⟫_ℝ
      map_add' := fun x y ↦ by simp [inner_add_right]; ring
      map_smul' := fun c x ↦ by simp [inner_smul_right]; ring }
  have hcomp : ConvexOn ℝ Set.univ ((fun s : ℝ ↦ Real.log (1 + Real.exp s)) ∘ lin) := by
    simpa only [Set.preimage_univ] using convexOn_log_one_add_exp.comp_linearMap lin
  exact hcomp

/-- Convexity of the nonsmooth $\ell_1$-regularization penalty $\eta \|x\|_1$ for $\eta \ge 0$. -/
theorem convexOn_l1Reg {d : ℕ} {η : ℝ} (hη : 0 ≤ η) :
    ConvexOn ℝ Set.univ (l1Reg (d := d) η) := by
  have hsum : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j, |x j|) := by
    refine convexOn_finset_sum Finset.univ fun j _ ↦ ?_
    let proj : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hcomp : ConvexOn ℝ Set.univ (norm ∘ proj) := by
      simpa only [Set.preimage_univ] using (convexOn_norm convex_univ).comp_linearMap proj
    exact hcomp
  exact hsum.smul hη

/-- Convexity of the composite $\ell_1$-regularized logistic regression objective in Example 4.3
for every $\eta \ge 0$. -/
theorem convexOn_ex3Loss {n d : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (a : Fin n → ℝ) (b : Fin n → EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (ex3Loss η a b) :=
  (convexOn_logisticLoss a b).add (convexOn_l1Reg hη)

end Example43

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness (Theorems 3.6 and 3.7) -/

section JointNonVacuityWitness

/-- Strongly monotone $1$-Lipschitz operator $\mathcal{T}(u) = u - 2$ paired with
$\mathcal{C} = [3, 5]$ and $h(u) = u^2 + \iota_{[3, 5]}(u)$ to witness joint non-vacuity of
Assumptions 3.1, Theorem 3.6, and Theorem 3.7. -/
@[nolint defsWithUnderscore]
def jointWitnessOp (u : ℝ) : ℝ := u - 2

theorem jointWitness_isHStronglyPseudomonotone :
    IsHStronglyPseudomonotoneOnSet ex1Set ex1Potential 1 jointWitnessOp := by
  rw [isHStronglyPseudomonotoneOnSet_iff]
  refine ⟨zero_lt_one, fun u hu v hv _ _ _ _ hle ↦ ?_⟩
  rw [ex1Potential_of_mem hu, ex1Potential_of_mem hv, EReal.toReal_coe, EReal.toReal_coe] at hle ⊢
  simp only [jointWitnessOp, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at hle ⊢
  have hfac : (v - u) * (u - 2) + (v ^ 2 - u ^ 2) = (v - u) * (2 * u + v - 2) := by ring
  rw [hfac] at hle
  have hvu : 0 ≤ v - u := nonneg_of_mul_nonneg_left hle (by linarith [hu.1, hv.1])
  nlinarith [hu.1, hv.1]

theorem jointWitness_mviSolutionSet_eq :
    mviSolutionSet jointWitnessOp ex1Potential ex1Set = {3} := by
  ext u
  rw [mem_mviSolutionSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hu, _, _, hmvi⟩
    have h3 : (3 : ℝ) ∈ ex1Set := ⟨le_rfl, by norm_num⟩
    have h := hmvi 3 h3 (ex1_isProperPotential.ne_bot 3) (ex1_finiteOn 3 h3)
    rw [ex1Potential_of_mem hu, ex1Potential_of_mem h3, EReal.toReal_coe, EReal.toReal_coe] at h
    simp only [jointWitnessOp, RCLike.inner_apply, conj_trivial] at h
    have hfac : (3 - u) * (u - 2) + (3 ^ 2 - u ^ 2) = -(u - 3) * (2 * u + 1) := by ring
    rw [hfac] at h
    have hu_le : u ≤ 3 := by nlinarith [hu.1]
    exact le_antisymm hu_le hu.1
  · rintro rfl
    have h3 : (3 : ℝ) ∈ ex1Set := ⟨le_rfl, by norm_num⟩
    refine ⟨h3, ex1_isProperPotential.ne_bot 3, ex1_finiteOn 3 h3, fun v hv _ _ ↦ ?_⟩
    rw [ex1Potential_of_mem h3, ex1Potential_of_mem hv, EReal.toReal_coe, EReal.toReal_coe]
    simp only [jointWitnessOp, RCLike.inner_apply, conj_trivial]
    nlinarith [hv.1]

theorem jointWitness_hasMVIConvergenceAssumptions :
    HasMVIConvergenceAssumptions ex1Set ex1Potential jointWitnessOp 1 := by
  have hT_lip : LipschitzWith (Real.toNNReal 1) jointWitnessOp := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [jointWitnessOp, Real.coe_toNNReal 1 zero_le_one, one_mul, Real.dist_eq]
    have h : u - 2 - (v - 2) = u - v := by ring
    rw [h]
  refine ⟨⟨⟨3, le_rfl, by norm_num⟩, isClosed_Icc, convex_Icc 3 5,
    ⟨3, by rw [jointWitness_mviSolutionSet_eq]; exact mem_singleton 3⟩,
    zero_lt_one, hT_lip, ex1_isProperPotential, ex1_convexEpigraph,
    ex1_lowerSemicontinuous, ex1_dom_subset, ex1_finiteOn,
    jointWitness_isHStronglyPseudomonotone.isHPseudomonotoneOnSet.hasGeneralMonotonicityOn⟩,
    ⟨fun u _ v _ ↦ ?_, fun x seq _ hseq ↦ ?_⟩⟩
  · simp only [jointWitnessOp, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (u - v)]
  · have hconst : Tendsto (fun _ : ℕ ↦ toWeakSpace ℝ ℝ (2 : ℝ)) atTop
        (𝓝 (toWeakSpace ℝ ℝ (2 : ℝ))) := tendsto_const_nhds
    have hsub := hseq.sub hconst
    simpa only [jointWitnessOp, map_sub] using hsub

/-- Concrete instantiation of Theorem 3.7: $\bar{c} = 3$ is a globally exponentially stable
equilibrium point of the FBF dynamical system for `jointWitnessOp` and `ex1Potential` at
$\lambda = \frac{1}{4} < \frac{1}{1 + 1^2}$. -/
theorem jointWitness_globallyExponentiallyStable :
    IsGloballyExponentiallyStable
      (fbfVectorField ex1Potential jointWitnessOp ⟨1 / 4, by norm_num⟩) 3 := by
  have hA := jointWitness_hasMVIConvergenceAssumptions.toLyapunov
  have hlam : (0 : ℝ≥0) < ⟨1 / 4, by norm_num⟩ := Subtype.mk_lt_mk.mpr (by norm_num)
  have hlam_lt : ((⟨1 / 4, by norm_num⟩ : ℝ≥0) : ℝ) < 1 / (1 + (1 : ℝ) ^ 2) := by norm_num
  exact isGloballyExponentiallyStable_fbfVectorField
    hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.1
    hA.2.2.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2.1
    jointWitness_isHStronglyPseudomonotone hlam hlam_lt
    (by rw [jointWitness_mviSolutionSet_eq]; exact mem_singleton 3)

/-- Counterexample for Remark 2.6(1) without nontriviality of $\mathcal{C}$:
on the nonempty closed convex singleton $\mathcal{C} = \{0\} \subseteq \mathbb{R}$, the zero
operator is $2$-strongly monotone and $1$-Lipschitz continuous with $2 > 1$. -/
theorem singleton_strongMonotone_gt_lipschitz :
    IsStronglyMonotoneOnSet ({0} : Set ℝ) 2 (fun _ ↦ 0) ∧
      IsLipschitzOnSet ({0} : Set ℝ) 1 (fun _ ↦ 0) ∧ (1 : ℝ) < 2 := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨zero_lt_one, ?_⟩, by norm_num⟩
  · intro u hu v hv
    rw [mem_singleton_iff] at hu hv
    subst hu hv
    simp
  · intro u hu v hv
    rw [mem_singleton_iff] at hu hv
    subst hu hv
    simp

/-- Counterexample for Lemma 2.11 codomain without
$\mathrm{dom}\,h \subseteq \mathcal{C}$: with $\mathcal{C} = \{0\} \subseteq \mathbb{R}$,
$h \equiv 0$, $\mathcal{T} \equiv 0$, and $\lambda = 1$,
$y(1) = \mathrm{prox}_0(1) = 1 \notin \mathcal{C}$. -/
theorem fbfAuxMap_not_mem_without_dom_subset :
    fbfAuxMap (fun _ : ℝ ↦ (0 : EReal)) (fun _ ↦ 0) 1 1 ∉ ({0} : Set ℝ) := by
  have hconv : Convex ℝ {p : ℝ × ℝ | (0 : EReal) ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb _
    rw [mem_ofPred_eq, EReal.coe_nonneg] at hp hq ⊢
    rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  have hprox : VariationalAnalysis.proximalOp (fun _ : ℝ ↦ (0 : EReal)) 1 (1 : ℝ) = 1 := by
    have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
      ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩
      hconv continuous_const.lowerSemicontinuous (zero_lt_one : (0 : ℝ≥0) < 1) (1 : ℝ)
    have hineq := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
      (innerₗ ℝ) (fun _ ↦ EReal.zero_ne_bot)
      (VariationalAnalysis.apply_proximalOp_ne_top
        ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩
        hconv continuous_const.lowerSemicontinuous (zero_lt_one : (0 : ℝ≥0) < 1) (1 : ℝ))).1 hsub
    set p := VariationalAnalysis.proximalOp (fun _ : ℝ ↦ (0 : EReal)) 1 (1 : ℝ)
    have h1 := hineq (p + 1) EReal.zero_ne_top
    have h2 := hineq (p - 1) EReal.zero_ne_top
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, NNReal.coe_one, inv_one,
      one_smul, EReal.toReal_zero] at h1 h2
    linarith
  simp only [fbfAuxMap_def, NNReal.coe_one, smul_zero, sub_zero, hprox, mem_singleton_iff]
  norm_num

end JointNonVacuityWitness

end Papers.arxiv_2511_18638
