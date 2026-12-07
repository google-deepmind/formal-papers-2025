module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hong Wang, Hongfei Fu,
   "High-order nonuniform time-stepping and MBP-preserving linear schemes for the time-fractional
   Allen-Cahn equation", arXiv:2508.19965, https://arxiv.org/abs/2508.19965. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2508_19965.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Analysis of the Nonuniform $L1$-sESAV Scheme: Iteration Convergence, Energy Stability, and MBP

Formalizes the complete numerical analysis of the nonuniform $L1$-sESAV scheme on the
two-dimensional periodic grid `ZMod M × ZMod M → ℝ` (`[NeZero M]`):

1. **Uniform matrix-vector reformulation, SPD invertibility, and unique solvability**:
   equivalences `l1Step1_iff_l1UniformForm` and `l1StepN_iff_l1UniformForm`, positive definiteness
   `l1UniformForm_matrix_posDef`, invertibility `l1UniformForm_matrix_isUnit`, single-step unique
   solvability `existsUnique_l1UniformForm_step`, and full-trajectory unique solvability
   `existsUnique_l1SESAV_step`.
2. **Prediction iteration, unconditional MBP, contraction, and Theorem 2.5**:
   iteration-map bridges `isL1PredIterSeq_iff_iterate` and `isL1PredSolution_iff_isFixedPt`,
   unconditional MBP preservation `l1PredIterMap_mem_closedBall` and `l1PredIterSeq_mbp`,
   contraction estimate `l1PredIterMap_contractingWith`, sharp strict time-step condition
   `l1PredContractionFactor_lt_one`, Banach fixed-point convergence and full-scheme unique
   solvability `thm_cover_L1_iter`, explicit error and iteration complexity bound
   `thm_l1PredIter_error_bound` (with monotonicity in $\kappa$ `l1PredContractionFactor_mono`),
   and Algorithm 1 well-posedness `alg_l1_wellPosed`.
3. **Discrete Caputo positive semidefiniteness (2D bridge) and Theorem 2.7**:
   spatial inner-product bridge `lem_DC_positive_2D`, single-step modified energy identity and
   inequality `l1Step_energy_diff_eq` / `l1Step_energy_diff`, and unconditional energy stability
   `thm_energy_L1`.
4. **Discrete maximum-bound principle (Theorem 2.8)**:
   strong-induction MBP preservation `l1SESAV_mbp_of_pred` and bundled Theorem 2.8 `thm_MBP_L1`.

## Main declarations

- `Papers.arxiv_2508_19965.l1Step1_iff_l1UniformForm`,
  `Papers.arxiv_2508_19965.l1StepN_iff_l1UniformForm`,
  `Papers.arxiv_2508_19965.l1UniformForm_matrix_posDef`,
  `Papers.arxiv_2508_19965.l1UniformForm_matrix_isUnit`,
  `Papers.arxiv_2508_19965.existsUnique_l1UniformForm_step`,
  `Papers.arxiv_2508_19965.existsUnique_l1SESAV_step`.
- `Papers.arxiv_2508_19965.isL1PredIterSeq_iff_iterate`,
  `Papers.arxiv_2508_19965.isL1PredSolution_iff_isFixedPt`,
  `Papers.arxiv_2508_19965.l1PredIterMap_mem_closedBall`,
  `Papers.arxiv_2508_19965.l1PredIterSeq_mbp`,
  `Papers.arxiv_2508_19965.l1PredIterMap_contractingWith`,
  `Papers.arxiv_2508_19965.l1PredContractionFactor_lt_one`,
  `Papers.arxiv_2508_19965.l1PredContractionFactor_mono`,
  `Papers.arxiv_2508_19965.thm_cover_L1_iter`,
  `Papers.arxiv_2508_19965.l1PredSolution_mbp_of_isPotentialMonotone`,
  `Papers.arxiv_2508_19965.thm_cover_L1_iter_dom_unique`,
  `Papers.arxiv_2508_19965.thm_l1PredIter_error_bound`,
  `Papers.arxiv_2508_19965.alg_l1_wellPosed`.
- `Papers.arxiv_2508_19965.lem_DC_positive_2D`,
  `Papers.arxiv_2508_19965.l1Step_energy_diff_eq`,
  `Papers.arxiv_2508_19965.l1Step_energy_diff`,
  `Papers.arxiv_2508_19965.thm_energy_L1`.
- `Papers.arxiv_2508_19965.l1SESAV_mbp_of_pred`,
  `Papers.arxiv_2508_19965.thm_MBP_L1`.

## Source correspondence

- `tFAC_sESAV_MBP.tex` (`arXiv:2508.19965`):
  - Section 2.1 Algorithm 1 (L476–496): `alg_l1_wellPosed`.
  - Section 2.2 Theorem 2.5 (Eqs. (2.18)–(2.19), Eqs. (2.21)–(2.23),
    L605–677): `l1Step1_iff_l1UniformForm`, `l1StepN_iff_l1UniformForm`,
    `l1UniformForm_matrix_posDef`, `l1UniformForm_matrix_isUnit`,
    `existsUnique_l1UniformForm_step`, `existsUnique_l1SESAV_step`,
    `isL1PredIterSeq_iff_iterate`, `isL1PredSolution_iff_isFixedPt`,
    `l1PredIterMap_mem_closedBall`, `l1PredIterSeq_mbp`,
    `l1PredIterMap_contractingWith`, `l1PredContractionFactor_lt_one`, `thm_cover_L1_iter`.
  - Section 2.2 Remark 4 (L679–687): `thm_l1PredIter_error_bound`,
    `l1PredContractionFactor_mono`.
  - Section 2.3 Lemma 2.6 (L701–706): `lem_DC_positive_2D`.
  - Section 2.3 Theorem 2.7 (Eq. (2.24), L708–737):
    `l1Step_energy_diff_eq`, `l1Step_energy_diff`, `thm_energy_L1`.
  - Section 2.3 Theorem 2.8 (Eqs. (2.25)–(2.26), L740–772):
    `l1SESAV_mbp_of_pred`, `thm_MBP_L1`.

## Formalization Notes

- In Theorem 2.5 (Eq. (2.19), L613 and L660), the non-strict
  bound $\tau_1 \le (\kappa m \Gamma(2 - \alpha))^{-1/\alpha}$ yields contraction factor
  $\ell_{\mathcal{T}} = 1$ at equality rather than $\ell_{\mathcal{T}} < 1$. The theorem is
  formalized under the sharp strict condition $\tau_1 < (\kappa m \Gamma(2 - \alpha))^{-1/\alpha}$
  for $\kappa > 0$ (and unconditionally when $\kappa = 0$).
-/

public section

namespace Papers.arxiv_2508_19965

open Filter Matrix NumericalAnalysis Real Set
open scoped BigOperators NNReal Topology

/-! ### 1. Uniform Matrix-Vector Form, SPD Invertibility, and Unique Solvability -/

section UniformFormAndSolvability

private lemma mulVec_eq_iff_eq_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (u b : ι → ℝ) :
    A *ᵥ u = b ↔ u = A⁻¹ *ᵥ b := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  constructor
  · intro h
    rw [← h, mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, one_mulVec]
  · rintro rfl
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, one_mulVec]

private lemma periodicInner_div_right (M : ℕ) [NeZero M] (h c : ℝ)
    (u v : ZMod M × ZMod M → ℝ) :
    periodicInner M h u (fun p ↦ v p / c) = periodicInner M h u v / c := by
  simp only [periodicInner_def, dotProduct, ← mul_div_assoc, ← Finset.sum_div]

private lemma l1Caputo_split_last (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    l1Caputo α t v n =
      l1Kernel α t n n * (v n - v (n - 1)) +
        ∑ k ∈ Finset.Icc 1 (n - 1), l1Kernel α t n k * (v k - v (k - 1)) := by
  have hsp : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [l1Caputo_def, hsp, Finset.sum_insert hnot]

private lemma l1Eqns_iff_l1UniformForm (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hτ : gridStep t n ≠ 0) :
    ((∀ p, l1Caputo α t (fun k ↦ φ k p) n =
        m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φ n) p +
          V (esavRatio M h F (φhat n) (R (n - 1))) * f (φhat n p) -
          κ * V (esavRatio M h F (φhat n) (R (n - 1))) * (φ n p - φhat n p))) ∧
      (R n - R (n - 1)) / gridStep t n =
        V (esavRatio M h F (φhat n) (R (n - 1))) *
          periodicInner M h
            (fun p ↦ -f (φhat n p) + κ * (φ n p - φhat n p))
            (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n)) ↔
      IsL1UniformForm M α h m ε κ t F f V φ φhat R n := by
  rw [isL1UniformForm_iff]
  refine and_congr ?_ ?_
  · rw [funext_iff]
    refine forall_congr' fun p ↦ ?_
    rw [l1Caputo_split_last α t (fun k ↦ φ k p) hn, sub_mulVec, smul_mulVec, one_mulVec,
      smul_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    constructor <;> intro hp <;> linarith
  · have hsub : (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n) =
        fun p ↦ (φ n - φ (n - 1)) p / gridStep t n := rfl
    rw [hsub, periodicInner_div_right, ← mul_div_assoc, div_left_inj₀ hτ]
    constructor <;> intro hR <;> linarith

/-- Equivalence between Step 1 of the $L1$-sESAV scheme and the uniform matrix-vector form at
level $n = 1$, whenever the first time step is nonzero. -/
theorem l1Step1_iff_l1UniformForm (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ)
    (hτ : gridStep t 1 ≠ 0) :
    IsL1Step1 M α h m ε κ t F f V φ φhat R ↔
      IsL1UniformForm M α h m ε κ t F f V φ φhat R 1 := by
  rw [isL1Step1_iff]
  simpa using l1Eqns_iff_l1UniformForm M α h m ε κ t F f V φ φhat R le_rfl hτ

/-- Equivalence between Step $n$ ($n \ge 2$) of the $L1$-sESAV scheme and the cut-off predictor
equation together with the uniform matrix-vector form at level $n$. -/
theorem l1StepN_iff_l1UniformForm (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) {n : ℕ}
    (hn : 2 ≤ n) (hτ : gridStep t n ≠ 0) :
    IsL1StepN M α h m ε κ β t F f V φ φhat R n ↔
      φhat n = cutOffExtrap (gridRatio t n) β (φ (n - 1)) (φ (n - 2)) ∧
        IsL1UniformForm M α h m ε κ t F f V φ φhat R n := by
  rw [isL1StepN_iff]
  exact and_congr_right fun _ ↦
    l1Eqns_iff_l1UniformForm M α h m ε κ t F f V φ φhat R (by omega) hτ

/-- The implicit system matrix `(A₀^(n) + κ m Vn) I - m ε² Δ_h` of the uniform $L1$-sESAV step
is symmetric positive definite whenever `α < 1`, `StrictMono t`, `1 ≤ n`, `0 ≤ κ`, `0 ≤ m`,
`0 ≤ Vn`, and `h ≠ 0`. -/
theorem l1UniformForm_matrix_posDef (M : ℕ) [NeZero M] {α h m ε κ Vn : ℝ}
    (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) {n : ℕ} (hn : 1 ≤ n)
    (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hVn : 0 ≤ Vn) (hh : h ≠ 0) :
    ((l1Kernel α t n n + κ * m * Vn) •
        (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        (m * ε ^ 2) • periodicLaplacian2DMatrix M h).PosDef := by
  have hA0 : 0 < l1Kernel α t n n := l1Kernel_pos hα1 ht hn le_rfl
  have hlam : 0 < l1Kernel α t n n + κ * m * Vn :=
    add_pos_of_pos_of_nonneg hA0 (by positivity)
  have hc : 0 ≤ m * ε ^ 2 := by positivity
  exact posDef_scalar_sub_smul_periodicLaplacian2DMatrix M hlam hc hh

/-- Invertibility (`IsUnit`) of the implicit system matrix of the uniform $L1$-sESAV step. -/
theorem l1UniformForm_matrix_isUnit (M : ℕ) [NeZero M] {α h m ε κ Vn : ℝ}
    (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) {n : ℕ} (hn : 1 ≤ n)
    (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hVn : 0 ≤ Vn) (hh : h ≠ 0) :
    IsUnit ((l1Kernel α t n n + κ * m * Vn) •
      (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      (m * ε ^ 2) • periodicLaplacian2DMatrix M h) :=
  (l1UniformForm_matrix_posDef M hα1 ht hn hκ hm hVn hh).isUnit

/-- Unique solvability of a single step `(φ n, R n)` of the uniform $L1$-sESAV formulation at any
level `n ≥ 1`, given the prior history `φ 0, ..., φ (n - 1)`, predictor `φhat n`, and previous
auxiliary variable `R (n - 1)`. -/
theorem existsUnique_l1UniformForm_step (M : ℕ) [NeZero M] {α h m ε κ : ℝ}
    (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) {n : ℕ} (hn : 1 ≤ n)
    (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : h ≠ 0) (F f V : ℝ → ℝ)
    (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ)
    (hVn : 0 ≤ V (esavRatio M h F (φhat n) (R (n - 1)))) :
    ∃! p : (ZMod M × ZMod M → ℝ) × ℝ,
      IsL1UniformForm M α h m ε κ t F f V
        (Function.update φ n p.1) φhat (Function.update R n p.2) n := by
  let Vn : ℝ := V (esavRatio M h F (φhat n) (R (n - 1)))
  let A : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
    (l1Kernel α t n n + κ * m * Vn) •
      (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      (m * ε ^ 2) • periodicLaplacian2DMatrix M h
  let rhs : ZMod M × ZMod M → ℝ := fun p ↦
    l1Kernel α t n n * φ (n - 1) p -
      ∑ k ∈ Finset.Icc 1 (n - 1), l1Kernel α t n k * (φ k p - φ (k - 1) p) +
      m * Vn * (κ * φhat n p + f (φhat n p))
  have hA : IsUnit A := l1UniformForm_matrix_isUnit M hα1 ht hn hκ hm hVn hh
  have hn1 : n - 1 ≠ n := by omega
  have hsum_eq : ∀ (u : ZMod M × ZMod M → ℝ) (p : ZMod M × ZMod M),
      (∑ k ∈ Finset.Icc 1 (n - 1),
        l1Kernel α t n k * (Function.update φ n u k p - Function.update φ n u (k - 1) p)) =
      ∑ k ∈ Finset.Icc 1 (n - 1), l1Kernel α t n k * (φ k p - φ (k - 1) p) := by
    intro u p
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_ne : k ≠ n := by omega
    have hk1_ne : k - 1 ≠ n := by omega
    rw [Function.update_of_ne hk_ne, Function.update_of_ne hk1_ne]
  let u₀ : ZMod M × ZMod M → ℝ := A⁻¹ *ᵥ rhs
  let r₀ : ℝ := R (n - 1) +
    Vn * periodicInner M h (fun p ↦ -f (φhat n p) + κ * (u₀ p - φhat n p)) (u₀ - φ (n - 1))
  refine ⟨(u₀, r₀), ?_, ?_⟩
  · dsimp only
    rw [isL1UniformForm_iff, Function.update_self, Function.update_self,
      Function.update_of_ne hn1, Function.update_of_ne hn1]
    simp_rw [hsum_eq]
    exact ⟨((mulVec_eq_iff_eq_inv_mulVec hA u₀ rhs).mpr rfl), rfl⟩
  · rintro ⟨u, r⟩ hstep
    dsimp only at hstep
    rw [isL1UniformForm_iff, Function.update_self, Function.update_self,
      Function.update_of_ne hn1, Function.update_of_ne hn1] at hstep
    simp_rw [hsum_eq] at hstep
    have hu : u = u₀ := (mulVec_eq_iff_eq_inv_mulVec hA u rhs).mp hstep.1
    subst hu
    exact Prod.ext rfl hstep.2

private noncomputable def l1TrajStep (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ₀ φhat₁ : ZMod M × ZMod M → ℝ) (R₀ : ℝ)
    (n : ℕ) (prev : ∀ k, k < n → (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ) × ℝ) :
    (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ) × ℝ :=
  if h0 : n = 0 then (φ₀, φ₀, R₀)
  else
    let φhat_n : ZMod M × ZMod M → ℝ :=
      if h1 : n = 1 then φhat₁
      else cutOffExtrap (gridRatio t n) β
        (prev (n - 1) (by omega)).1 (prev (n - 2) (by omega)).1
    let φprev : ZMod M × ZMod M → ℝ := (prev (n - 1) (by omega)).1
    let Rprev : ℝ := (prev (n - 1) (by omega)).2.2
    let Vn : ℝ := V (esavRatio M h F φhat_n Rprev)
    let A : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
      (l1Kernel α t n n + κ * m * Vn) •
        (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        (m * ε ^ 2) • periodicLaplacian2DMatrix M h
    let rhs : ZMod M × ZMod M → ℝ := fun p ↦
      l1Kernel α t n n * φprev p -
        ∑ k ∈ Finset.Icc 1 (n - 1),
          l1Kernel α t n k *
            ((if hk : k < n then (prev k hk).1 p else 0) -
              (if hk1 : k - 1 < n then (prev (k - 1) hk1).1 p else 0)) +
        m * Vn * (κ * φhat_n p + f (φhat_n p))
    let φ_n : ZMod M × ZMod M → ℝ := A⁻¹ *ᵥ rhs
    let R_n : ℝ := Rprev +
      Vn * periodicInner M h (fun p ↦ -f (φhat_n p) + κ * (φ_n p - φhat_n p)) (φ_n - φprev)
    (φ_n, φhat_n, R_n)

private noncomputable def l1Traj (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ₀ φhat₁ : ZMod M × ZMod M → ℝ) (R₀ : ℝ) :
    ℕ → (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ) × ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf (l1TrajStep M α h m ε κ β t F f V φ₀ φhat₁ R₀)

private lemma l1Traj_zero (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ₀ φhat₁ : ZMod M × ZMod M → ℝ) (R₀ : ℝ) :
    l1Traj M α h m ε κ β t F f V φ₀ φhat₁ R₀ 0 = (φ₀, φ₀, R₀) := by
  rw [l1Traj, WellFounded.fix_eq]
  simp [l1TrajStep]

private lemma l1Traj_pos_eq (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ₀ φhat₁ : ZMod M × ZMod M → ℝ) (R₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let traj := l1Traj M α h m ε κ β t F f V φ₀ φhat₁ R₀
    let φ : ℕ → ZMod M × ZMod M → ℝ := fun k ↦ (traj k).1
    let φhat : ℕ → ZMod M × ZMod M → ℝ := fun k ↦ (traj k).2.1
    let R : ℕ → ℝ := fun k ↦ (traj k).2.2
    (n = 1 → φhat 1 = φhat₁) ∧
      (2 ≤ n → φhat n = cutOffExtrap (gridRatio t n) β (φ (n - 1)) (φ (n - 2))) ∧
      (α < 1 → StrictMono t → 0 ≤ κ → 0 ≤ m → h ≠ 0 →
        (∀ z, 0 ≤ V z) → IsL1UniformForm M α h m ε κ t F f V φ φhat R n) := by
  intro traj φ φhat R
  have hn0 : n ≠ 0 := by omega
  have hfix : traj n =
      l1TrajStep M α h m ε κ β t F f V φ₀ φhat₁ R₀ n (fun k _ ↦ traj k) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf (l1TrajStep M α h m ε κ β t F f V φ₀ φhat₁ R₀) n
  have hφhat_eq : φhat n =
      if n = 1 then φhat₁ else cutOffExtrap (gridRatio t n) β (φ (n - 1)) (φ (n - 2)) := by
    change (traj n).2.1 = _
    rw [hfix]
    simp only [l1TrajStep, hn0, ↓reduceDIte]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    simpa using hφhat_eq
  · intro hn2
    have hn1 : n ≠ 1 := by omega
    simpa [hn1] using hφhat_eq
  · intro hα1 ht hκ hm hh hV
    let Vn : ℝ := V (esavRatio M h F (φhat n) (R (n - 1)))
    let A : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
      (l1Kernel α t n n + κ * m * Vn) •
        (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        (m * ε ^ 2) • periodicLaplacian2DMatrix M h
    let rhs : ZMod M × ZMod M → ℝ := fun p ↦
      l1Kernel α t n n * φ (n - 1) p -
        ∑ k ∈ Finset.Icc 1 (n - 1), l1Kernel α t n k * (φ k p - φ (k - 1) p) +
        m * Vn * (κ * φhat n p + f (φhat n p))
    have hA : IsUnit A := l1UniformForm_matrix_isUnit M hα1 ht hn hκ hm (hV _) hh
    have hsum_simp : ∀ p,
        (∑ k ∈ Finset.Icc 1 (n - 1),
          l1Kernel α t n k *
            ((if hk : k < n then (traj k).1 p else 0) -
              (if hk1 : k - 1 < n then (traj (k - 1)).1 p else 0))) =
        ∑ k ∈ Finset.Icc 1 (n - 1), l1Kernel α t n k * (φ k p - φ (k - 1) p) := by
      intro p
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk_lt : k < n := by omega
      have hk1_lt : k - 1 < n := by omega
      simp only [hk_lt, hk1_lt, ↓reduceDIte]
      rfl
    have hφ_eq : φ n = A⁻¹ *ᵥ rhs := by
      change (traj n).1 = _
      rw [hfix]
      simp only [l1TrajStep, hn0, ↓reduceDIte]
      have hhat_eq' : (if h1 : n = 1 then φhat₁
          else cutOffExtrap (gridRatio t n) β (traj (n - 1)).1 (traj (n - 2)).1) = φhat n := by
        rw [hφhat_eq]; rfl
      simp only [hhat_eq', hsum_simp]
      rfl
    have hR_eq : R n = R (n - 1) +
        Vn * periodicInner M h (fun p ↦ -f (φhat n p) + κ * (φ n p - φhat n p))
          (φ n - φ (n - 1)) := by
      change (traj n).2.2 = _
      rw [hfix]
      simp only [l1TrajStep, hn0, ↓reduceDIte]
      have hhat_eq' : (if h1 : n = 1 then φhat₁
          else cutOffExtrap (gridRatio t n) β (traj (n - 1)).1 (traj (n - 2)).1) = φhat n := by
        rw [hφhat_eq]; rfl
      have hφ_eq' : (A⁻¹ *ᵥ fun p ↦
          l1Kernel α t n n * (traj (n - 1)).1 p -
            (∑ k ∈ Finset.Icc 1 (n - 1),
              l1Kernel α t n k *
                ((if hk : k < n then (traj k).1 p else 0) -
                  (if hk1 : k - 1 < n then (traj (k - 1)).1 p else 0))) +
            m * Vn * (κ * φhat n p + f (φhat n p))) = φ n := by
        simp only [hsum_simp]
        exact hφ_eq.symm
      simp only [hhat_eq']
      exact congrArg (fun u ↦ R (n - 1) +
        Vn * periodicInner M h (fun p ↦ -f (φhat n p) + κ * (u p - φhat n p))
          (u - φ (n - 1))) hφ_eq'
    rw [isL1UniformForm_iff]
    exact ⟨(mulVec_eq_iff_eq_inv_mulVec hA (φ n) rhs).mpr hφ_eq, hR_eq⟩

/-- **Unique solvability of the $L1$-sESAV time-stepping trajectory** given initial data
`(φ₀, R₀)` and any first-step predictor `φhat₁` (without yet requiring `IsL1PredSolution`):
Steps 2–6 uniquely determine `(φ, φhat, R)` for all `n ≥ 0`. -/
theorem existsUnique_l1SESAV_step (M : ℕ) [NeZero M] {α h m ε κ β : ℝ}
    (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hh : h ≠ 0)
    (F f V : ℝ → ℝ) (hV : ∀ z, 0 ≤ V z) (φ₀ φhat₁ : ZMod M × ZMod M → ℝ) (R₀ : ℝ) :
    ∃! tr : (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ℝ),
      tr.1 0 = φ₀ ∧ tr.2.1 0 = φ₀ ∧ tr.2.2 0 = R₀ ∧ tr.2.1 1 = φhat₁ ∧
        IsL1Step1 M α h m ε κ t F f V tr.1 tr.2.1 tr.2.2 ∧
        ∀ n : ℕ, 2 ≤ n → IsL1StepN M α h m ε κ β t F f V tr.1 tr.2.1 tr.2.2 n := by
  let traj := l1Traj M α h m ε κ β t F f V φ₀ φhat₁ R₀
  let φ₀' : ℕ → ZMod M × ZMod M → ℝ := fun k ↦ (traj k).1
  let φhat₀' : ℕ → ZMod M × ZMod M → ℝ := fun k ↦ (traj k).2.1
  let R₀' : ℕ → ℝ := fun k ↦ (traj k).2.2
  have h0 : traj 0 = (φ₀, φ₀, R₀) := l1Traj_zero M α h m ε κ β t F f V φ₀ φhat₁ R₀
  refine ⟨(φ₀', φhat₀', R₀'), ?_, ?_⟩
  · refine ⟨congrArg Prod.fst h0, congrArg (fun x ↦ x.2.1) h0, congrArg (fun x ↦ x.2.2) h0,
      (l1Traj_pos_eq M α h m ε κ β t F f V φ₀ φhat₁ R₀ le_rfl).1 rfl, ?_, ?_⟩
    · exact (l1Step1_iff_l1UniformForm M α h m ε κ t F f V φ₀' φhat₀' R₀'
        (gridStep_pos ht le_rfl).ne').mpr
        ((l1Traj_pos_eq M α h m ε κ β t F f V φ₀ φhat₁ R₀ le_rfl).2.2 hα1 ht hκ hm hh hV)
    · intro n hn
      have hpos := l1Traj_pos_eq M α h m ε κ β t F f V φ₀ φhat₁ R₀ (by omega : 1 ≤ n)
      exact (l1StepN_iff_l1UniformForm M α h m ε κ β t F f V φ₀' φhat₀' R₀' hn
        (gridStep_pos ht (by omega)).ne').mpr ⟨hpos.2.1 hn, hpos.2.2 hα1 ht hκ hm hh hV⟩
  · rintro ⟨φ, φhat, R⟩ ⟨hφ0, hφhat0, hR0, hφhat1, hstep1, hstepN⟩
    have hall : ∀ n : ℕ, φ n = φ₀' n ∧ φhat n = φhat₀' n ∧ R n = R₀' n := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rcases n with _ | m'
        · exact ⟨hφ0.trans (congrArg Prod.fst h0).symm,
            hφhat0.trans (congrArg (fun x ↦ x.2.1) h0).symm,
            hR0.trans (congrArg (fun x ↦ x.2.2) h0).symm⟩
        · have hn1 : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le m')
          have hpos := l1Traj_pos_eq M α h m ε κ β t F f V φ₀ φhat₁ R₀ hn1
          have hhat_eq : φhat (m' + 1) = φhat₀' (m' + 1) := by
            rcases m' with _ | m''
            · exact hφhat1.trans (hpos.1 rfl).symm
            · have hn2 : 2 ≤ m'' + 2 := by omega
              have hhat_l : φhat (m'' + 2) =
                  cutOffExtrap (gridRatio t (m'' + 2)) β (φ (m'' + 1)) (φ m'') :=
                ((l1StepN_iff_l1UniformForm M α h m ε κ β t F f V φ φhat R hn2
                  (gridStep_pos ht (by omega)).ne').mp (hstepN _ hn2)).1
              have hhat_r : φhat₀' (m'' + 2) =
                  cutOffExtrap (gridRatio t (m'' + 2)) β (φ₀' (m'' + 1)) (φ₀' m'') :=
                hpos.2.1 hn2
              change φhat (m'' + 2) = φhat₀' (m'' + 2)
              rw [hhat_l, hhat_r, (ih (m'' + 1) (by omega)).1, (ih m'' (by omega)).1]
          have huni_left : IsL1UniformForm M α h m ε κ t F f V φ φhat R (m' + 1) := by
            rcases m' with _ | m''
            · exact (l1Step1_iff_l1UniformForm M α h m ε κ t F f V φ φhat R
                (gridStep_pos ht le_rfl).ne').mp hstep1
            · exact ((l1StepN_iff_l1UniformForm M α h m ε κ β t F f V φ φhat R (by omega)
                (gridStep_pos ht (by omega)).ne').mp (hstepN _ (by omega))).2
          have huni_right : IsL1UniformForm M α h m ε κ t F f V φ₀' φhat₀' R₀' (m' + 1) :=
            hpos.2.2 hα1 ht hκ hm hh hV
          rw [isL1UniformForm_iff] at huni_left huni_right
          have hprev_φ : φ m' = φ₀' m' := (ih m' (Nat.lt_succ_self m')).1
          have hprev_R : R m' = R₀' m' := (ih m' (Nat.lt_succ_self m')).2.2
          have hsum_eq : ∀ p,
              (∑ k ∈ Finset.Icc 1 m', l1Kernel α t (m' + 1) k * (φ k p - φ (k - 1) p)) =
              ∑ k ∈ Finset.Icc 1 m', l1Kernel α t (m' + 1) k * (φ₀' k p - φ₀' (k - 1) p) := by
            intro p
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            rw [(ih k (by omega)).1, (ih (k - 1) (by omega)).1]
          simp only [Nat.add_sub_cancel] at huni_left huni_right
          rw [hhat_eq, hprev_φ, hprev_R] at huni_left
          simp_rw [hsum_eq] at huni_left
          have hA : IsUnit ((l1Kernel α t (m' + 1) (m' + 1) +
              κ * m * V (esavRatio M h F (φhat₀' (m' + 1)) (R₀' m'))) •
              (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
              (m * ε ^ 2) • periodicLaplacian2DMatrix M h) :=
            l1UniformForm_matrix_isUnit M hα1 ht hn1 hκ hm (hV _) hh
          have hφ_eq : φ (m' + 1) = φ₀' (m' + 1) := by
            have h1 := (mulVec_eq_iff_eq_inv_mulVec hA (φ (m' + 1)) _).mp huni_left.1
            have h2 := (mulVec_eq_iff_eq_inv_mulVec hA (φ₀' (m' + 1)) _).mp huni_right.1
            exact h1.trans h2.symm
          have hR_eq : R (m' + 1) = R₀' (m' + 1) := by
            rw [huni_left.2, huni_right.2, hφ_eq]
          exact ⟨hφ_eq, hhat_eq, hR_eq⟩
    exact Prod.ext (funext fun n ↦ (hall n).1)
      (Prod.ext (funext fun n ↦ (hall n).2.1) (funext fun n ↦ (hall n).2.2))

end UniformFormAndSolvability

/-! ### 2. Theorem 2.5 (`thm:cover_L1_iter`), Remark 4, and Algorithm 1 -/

section PredIterationAndTheorem24

private lemma l1PredIter_step_iff (M : ℕ) [NeZero M] {α h m ε κ : ℝ} {t : ℕ → ℝ}
    (hlam : 0 < l1Kernel α t 1 1 + κ * m) (hc : 0 ≤ m * ε ^ 2) (hh : h ≠ 0)
    (f : ℝ → ℝ) (φ₀ v w : ZMod M × ZMod M → ℝ) :
    l1Kernel α t 1 1 • (w - φ₀) =
        m • ((ε ^ 2) • (periodicLaplacian2DMatrix M h *ᵥ w) +
          (fun p ↦ f (v p)) - κ • (w - v)) ↔
      w = l1PredIterMap M α h m ε κ t f φ₀ v := by
  let A : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
    (l1Kernel α t 1 1 + κ * m) •
      (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      (m * ε ^ 2) • periodicLaplacian2DMatrix M h
  let rhs : ZMod M × ZMod M → ℝ :=
    l1Kernel α t 1 1 • φ₀ + m • (κ • v + fun p ↦ f (v p))
  have hA : IsUnit A := isUnit_scalar_sub_smul_periodicLaplacian2DMatrix M hlam hc hh
  have hlin : l1Kernel α t 1 1 • (w - φ₀) =
      m • ((ε ^ 2) • (periodicLaplacian2DMatrix M h *ᵥ w) +
        (fun p ↦ f (v p)) - κ • (w - v)) ↔ A *ᵥ w = rhs := by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun p ↦ ?_
    simp only [A, rhs, sub_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    constructor <;> intro hp <;> linarith
  rw [hlin, mulVec_eq_iff_eq_inv_mulVec hA w rhs, l1PredIterMap_def]

/-- Equivalence between the stabilized first-step iteration predicate `IsL1PredIterSeq` and
iterating the linear resolvent operator `l1PredIterMap` from `φ₀`. -/
theorem isL1PredIterSeq_iff_iterate (M : ℕ) [NeZero M] {α h m ε κ : ℝ} {t : ℕ → ℝ}
    (hlam : 0 < l1Kernel α t 1 1 + κ * m) (hc : 0 ≤ m * ε ^ 2) (hh : h ≠ 0)
    (f : ℝ → ℝ) (φ₀ : ZMod M × ZMod M → ℝ) (ψseq : ℕ → ZMod M × ZMod M → ℝ) :
    IsL1PredIterSeq M α h m ε κ t f φ₀ ψseq ↔
      ∀ s : ℕ, ψseq s = (l1PredIterMap M α h m ε κ t f φ₀)^[s] φ₀ := by
  rw [isL1PredIterSeq_iff]
  constructor
  · rintro ⟨h0, hstep⟩ s
    induction s with
    | zero => simpa using h0
    | succ s ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact (l1PredIter_step_iff M hlam hc hh f φ₀ (ψseq s) (ψseq (s + 1))).mp (hstep s)
  · intro h
    refine ⟨by simpa using h 0, fun s ↦ ?_⟩
    refine (l1PredIter_step_iff M hlam hc hh f φ₀ (ψseq s) (ψseq (s + 1))).mpr ?_
    rw [h (s + 1), h s, Function.iterate_succ_apply']

/-- Equivalence between solutions of the nonlinear first-step predictor equation
`IsL1PredSolution` and fixed points of the stabilized iteration operator `l1PredIterMap`. -/
theorem isL1PredSolution_iff_isFixedPt (M : ℕ) [NeZero M] {α h m ε κ : ℝ} {t : ℕ → ℝ}
    (hlam : 0 < l1Kernel α t 1 1 + κ * m) (hc : 0 ≤ m * ε ^ 2) (hh : h ≠ 0)
    (f : ℝ → ℝ) (φ₀ ψ : ZMod M × ZMod M → ℝ) :
    IsL1PredSolution M α h m ε t f φ₀ ψ ↔
      Function.IsFixedPt (l1PredIterMap M α h m ε κ t f φ₀) ψ := by
  rw [isL1PredSolution_iff, Function.IsFixedPt]
  have hstep := (l1PredIter_step_iff M hlam hc hh f φ₀ ψ ψ).trans eq_comm
  simpa [sub_self, smul_zero, sub_zero] using hstep

/-- **Unconditional MBP invariance of `l1PredIterMap`**: whenever `‖φ₀‖_∞ ≤ β` and `‖v‖_∞ ≤ β`
with `f(-β) ≥ 0`, `f(β) ≤ 0`, and `|f'| ≤ κ` on `[-β, β]`, the stabilized iteration map
satisfies `‖l1PredIterMap ... v‖_∞ ≤ β` without any restriction on the step size `τ₁`. -/
theorem l1PredIterMap_mem_closedBall (M : ℕ) [NeZero M] {α h m ε κ β : ℝ}
    (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 ≤ m) (hκ : 0 ≤ κ)
    {f : ℝ → ℝ} (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ_bound : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ)
    {φ₀ v : ZMod M × ZMod M → ℝ} (hφ₀ : gridSupNorm M φ₀ ≤ β) (hv : gridSupNorm M v ≤ β) :
    gridSupNorm M (l1PredIterMap M α h m ε κ t f φ₀ v) ≤ β := by
  have hA0 : 0 < l1Kernel α t 1 1 := l1Kernel_pos hα1 ht le_rfl le_rfl
  have hlam : 0 < l1Kernel α t 1 1 + κ * m := add_pos_of_pos_of_nonneg hA0 (mul_nonneg hκ hm)
  have hc : 0 ≤ m * ε ^ 2 := by positivity
  rw [l1PredIterMap_def]
  have hleft := lem_MBP_left M hlam hc hh (l1Kernel α t 1 1 • φ₀ + m • (κ • v + fun p ↦ f (v p)))
  have hrhs :
      gridSupNorm M (l1Kernel α t 1 1 • φ₀ + m • (κ • v + fun p ↦ f (v p))) ≤
        (l1Kernel α t 1 1 + κ * m) * β := by
    rw [gridSupNorm_le_iff]
    intro p
    have hφp : |φ₀ p| ≤ β := (abs_le_gridSupNorm M φ₀ p).trans hφ₀
    have hvp : v p ∈ Icc (-β) β := abs_le.mp ((abs_le_gridSupNorm M v p).trans hv)
    have hfp : |κ * v p + f (v p)| ≤ κ * β := by
      rw [add_comm]
      exact lem_MBP_right hf_neg hf_pos hdiff hκ_bound hvp
    have htri : |(l1Kernel α t 1 1 • φ₀ + m • (κ • v + fun q ↦ f (v q))) p| ≤
        l1Kernel α t 1 1 * |φ₀ p| + m * |κ * v p + f (v p)| := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hA0, abs_of_nonneg hm]
    have hmul1 : l1Kernel α t 1 1 * |φ₀ p| ≤ l1Kernel α t 1 1 * β :=
      mul_le_mul_of_nonneg_left hφp hA0.le
    have hmul2 : m * |κ * v p + f (v p)| ≤ m * (κ * β) :=
      mul_le_mul_of_nonneg_left hfp hm
    linarith
  have hmul := mul_le_mul_of_nonneg_left hrhs (inv_nonneg.mpr hlam.le)
  rw [inv_mul_cancel_left₀ hlam.ne'] at hmul
  exact hleft.trans hmul

/-- **Unconditional discrete MBP for the first-step iteration sequence**: under the stabilization
condition `|f'| ≤ κ` on `[-β, β]` with `f(-β) ≥ 0` and `f(β) ≤ 0`, every iterate `ψseq s` of
`IsL1PredIterSeq` satisfies `‖ψseq s‖_∞ ≤ β` for all `s ≥ 0` with no step-size restriction. -/
theorem l1PredIterSeq_mbp (M : ℕ) [NeZero M] {α h m ε κ β : ℝ}
    (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 ≤ m) (hκ : 0 ≤ κ)
    {f : ℝ → ℝ} (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ_bound : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ)
    {φ₀ : ZMod M × ZMod M → ℝ} (hφ₀ : gridSupNorm M φ₀ ≤ β)
    {ψseq : ℕ → ZMod M × ZMod M → ℝ} (hseq : IsL1PredIterSeq M α h m ε κ t f φ₀ ψseq) :
    ∀ s : ℕ, gridSupNorm M (ψseq s) ≤ β := by
  have hA0 : 0 < l1Kernel α t 1 1 := l1Kernel_pos hα1 ht le_rfl le_rfl
  have hlam : 0 < l1Kernel α t 1 1 + κ * m := add_pos_of_pos_of_nonneg hA0 (mul_nonneg hκ hm)
  have hc : 0 ≤ m * ε ^ 2 := by positivity
  have hiter := (isL1PredIterSeq_iff_iterate M hlam hc hh f φ₀ ψseq).mp hseq
  intro s
  induction s with
  | zero =>
    rw [hiter 0]
    simpa using hφ₀
  | succ s ih =>
    rw [hiter (s + 1), Function.iterate_succ_apply', ← hiter s]
    exact l1PredIterMap_mem_closedBall M hα1 ht hh hm hκ hf_neg hf_pos hdiff hκ_bound hφ₀ ih

/-- **Lipschitz contraction estimate** for `l1PredIterMap` on the closed ball `‖·‖_∞ ≤ β`:
`‖T u - T v‖_∞ ≤ (2 κ m / (A₀^(1) + κ m)) ‖u - v‖_∞`. -/
theorem l1PredIterMap_contractingWith (M : ℕ) [NeZero M] {α h m ε κ β : ℝ}
    (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 ≤ m) (hκ : 0 ≤ κ)
    {f : ℝ → ℝ} (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ_bound : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ)
    (φ₀ : ZMod M × ZMod M → ℝ) {u v : ZMod M × ZMod M → ℝ}
    (hu : gridSupNorm M u ≤ β) (hv : gridSupNorm M v ≤ β) :
    gridSupNorm M (l1PredIterMap M α h m ε κ t f φ₀ u -
        l1PredIterMap M α h m ε κ t f φ₀ v) ≤
      (2 * κ * m / (l1Kernel α t 1 1 + κ * m)) * gridSupNorm M (u - v) := by
  have hA0 : 0 < l1Kernel α t 1 1 := l1Kernel_pos hα1 ht le_rfl le_rfl
  have hlam : 0 < l1Kernel α t 1 1 + κ * m := add_pos_of_pos_of_nonneg hA0 (mul_nonneg hκ hm)
  have hc : 0 ≤ m * ε ^ 2 := by positivity
  let A : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
    (l1Kernel α t 1 1 + κ * m) •
      (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      (m * ε ^ 2) • periodicLaplacian2DMatrix M h
  have hA : IsUnit A := isUnit_scalar_sub_smul_periodicLaplacian2DMatrix M hlam hc hh
  have hdiff_eq : A *ᵥ (l1PredIterMap M α h m ε κ t f φ₀ u -
      l1PredIterMap M α h m ε κ t f φ₀ v) =
      m • (κ • (u - v) + fun p ↦ f (u p) - f (v p)) := by
    rw [mulVec_sub, scalar_sub_smul_mulVec_l1PredIterMap M hlam hc hh f φ₀ u,
      scalar_sub_smul_mulVec_l1PredIterMap M hlam hc hh f φ₀ v]
    ext p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hinv_eq : l1PredIterMap M α h m ε κ t f φ₀ u - l1PredIterMap M α h m ε κ t f φ₀ v =
      A⁻¹ *ᵥ (m • (κ • (u - v) + fun p ↦ f (u p) - f (v p))) :=
    (mulVec_eq_iff_eq_inv_mulVec hA _ _).mp hdiff_eq
  rw [hinv_eq]
  have hleft := lem_MBP_left M hlam hc hh (m • (κ • (u - v) + fun p ↦ f (u p) - f (v p)))
  have hrhs :
      gridSupNorm M (m • (κ • (u - v) + fun p ↦ f (u p) - f (v p))) ≤
        (2 * κ * m) * gridSupNorm M (u - v) := by
    rw [gridSupNorm_le_iff]
    intro p
    have hup : u p ∈ Icc (-β) β := abs_le.mp ((abs_le_gridSupNorm M u p).trans hu)
    have hvp : v p ∈ Icc (-β) β := abs_le.mp ((abs_le_gridSupNorm M v p).trans hv)
    have hlip := lem_MBP_right_lipschitz hdiff hκ_bound hup hvp
    have hpt : |u p - v p| ≤ gridSupNorm M (u - v) := abs_le_gridSupNorm M (u - v) p
    have htri : |(m • (κ • (u - v) + fun q ↦ f (u q) - f (v q))) p| ≤
        m * (κ * |u p - v p| + |f (u p) - f (v p)|) := by
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      rw [abs_mul, abs_of_nonneg hm]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hm
      rw [abs_mul, abs_of_nonneg hκ]
    have h2 : κ * |u p - v p| + |f (u p) - f (v p)| ≤ 2 * κ * gridSupNorm M (u - v) := by
      have hκpt : κ * |u p - v p| ≤ κ * gridSupNorm M (u - v) :=
        mul_le_mul_of_nonneg_left hpt hκ
      linarith
    have h3 : m * (κ * |u p - v p| + |f (u p) - f (v p)|) ≤
        m * (2 * κ * gridSupNorm M (u - v)) :=
      mul_le_mul_of_nonneg_left h2 hm
    linarith
  have hmul := mul_le_mul_of_nonneg_left hrhs (inv_nonneg.mpr hlam.le)
  refine hleft.trans (hmul.trans_eq ?_)
  ring

/-- **Sharp strict time-step condition** for contraction: for `0 < α < 1`, `StrictMono t`,
`0 < m`, and `0 ≤ κ`, the contraction factor `2 κ m / (A₀^(1) + κ m)` is strictly less than `1`
whenever `0 < κ → gridStep t 1 < (κ * m * Real.Gamma (2 - α)) ^ (-(1 / α))`. -/
theorem l1PredContractionFactor_lt_one {α m κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℕ → ℝ} (ht : StrictMono t) (hm : 0 < m) (hκ : 0 ≤ κ)
    (hτ₁ : 0 < κ → gridStep t 1 < (κ * m * Real.Gamma (2 - α)) ^ (-(1 / α))) :
    2 * κ * m / (l1Kernel α t 1 1 + κ * m) < 1 := by
  have hA0 : 0 < l1Kernel α t 1 1 := l1Kernel_pos hα1 ht le_rfl le_rfl
  have hlam : 0 < l1Kernel α t 1 1 + κ * m := add_pos_of_pos_of_nonneg hA0 (mul_nonneg hκ hm.le)
  rw [div_lt_one hlam]
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · linarith
  · have hτ_pos : 0 < gridStep t 1 := gridStep_pos ht le_rfl
    have hΓ_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hC_pos : 0 < κ * m * Real.Gamma (2 - α) := mul_pos (mul_pos hκ_pos hm) hΓ_pos
    have hpow := Real.rpow_lt_rpow hτ_pos.le (hτ₁ hκ_pos) hα0
    rw [← Real.rpow_mul hC_pos.le,
      show -(1 / α) * α = (-1 : ℝ) by field_simp [hα0.ne'],
      Real.rpow_neg_one] at hpow
    have hinv : κ * m * Real.Gamma (2 - α) < gridStep t 1 ^ (-α) := by
      have hmul := mul_lt_mul_of_pos_right hpow hC_pos
      rw [inv_mul_cancel₀ hC_pos.ne'] at hmul
      rw [Real.rpow_neg hτ_pos.le, ← one_div, lt_div_iff₀' (Real.rpow_pos_of_pos hτ_pos α)]
      exact hmul
    have hdiag : κ * m < l1Kernel α t 1 1 := by
      rw [l1Kernel_diag hα1 ht le_rfl, lt_div_iff₀ hΓ_pos]
      exact hinv
    linarith

/-- Monotonicity of the contraction factor in the stabilization constant $\kappa$: a smaller
$\kappa$ produces a smaller contraction factor `2 κ m / (A₀^(1) + κ m)`. -/
theorem l1PredContractionFactor_mono {α m κ₁ κ₂ : ℝ} (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) (hm : 0 ≤ m) (hκ₁ : 0 ≤ κ₁) (hκ12 : κ₁ ≤ κ₂) :
    2 * κ₁ * m / (l1Kernel α t 1 1 + κ₁ * m) ≤
      2 * κ₂ * m / (l1Kernel α t 1 1 + κ₂ * m) := by
  have hA0 : 0 < l1Kernel α t 1 1 := l1Kernel_pos hα1 ht le_rfl le_rfl
  have h1 : 0 < l1Kernel α t 1 1 + κ₁ * m := add_pos_of_pos_of_nonneg hA0 (mul_nonneg hκ₁ hm)
  have h2 : 0 < l1Kernel α t 1 1 + κ₂ * m :=
    add_pos_of_pos_of_nonneg hA0 (mul_nonneg (hκ₁.trans hκ12) hm)
  rw [div_le_div_iff₀ h1 h2]
  have hdiff : 0 ≤ 2 * m * l1Kernel α t 1 1 * (κ₂ - κ₁) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hκ12)
  linarith

/-- **Theorem 2.5 (`thm:cover_L1_iter`, sharpened with strict step-size bound)**:
under the reaction bounds `f(-β) ≥ 0`, `f(β) ≤ 0`, `|f'| ≤ κ` on `[-β, β]`, initial MBP bound
`‖φ₀‖_∞ ≤ β`, and the strict step-size restriction
`0 < κ → gridStep t 1 < (κ * m * Γ(2 - α)) ^ (-(1 / α))`:
1. there exists a unique first-step predictor `φhat₁` with `‖φhat₁‖_∞ ≤ β` solving
   `IsL1PredSolution`;
2. every iteration sequence `ψseq` satisfying `IsL1PredIterSeq` preserves `‖ψseq s‖_∞ ≤ β` for
   all `s` and converges to `φhat₁` in the maximum norm (`gridSupNorm`);
3. for any `R₀` and nonnegative auxiliary functional `V`, the full $L1$-sESAV scheme
   `IsL1SESAVScheme` admits a unique trajectory `(φ, φhat, R)` with `φ 0 = φ₀`, `R 0 = R₀`, and
   `‖φhat 1‖_∞ ≤ β`. -/
theorem thm_cover_L1_iter (M : ℕ) [NeZero M] {α h m ε κ β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) (hh : h ≠ 0)
    (hm : 0 < m) (hκ : 0 ≤ κ) {f : ℝ → ℝ}
    (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ_bound : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ)
    (hτ₁ : 0 < κ → gridStep t 1 < (κ * m * Real.Gamma (2 - α)) ^ (-(1 / α)))
    {φ₀ : ZMod M × ZMod M → ℝ} (hφ₀ : gridSupNorm M φ₀ ≤ β) :
    (∃! φhat₁ : ZMod M × ZMod M → ℝ,
        gridSupNorm M φhat₁ ≤ β ∧ IsL1PredSolution M α h m ε t f φ₀ φhat₁ ∧
        ∀ ψseq : ℕ → ZMod M × ZMod M → ℝ,
          IsL1PredIterSeq M α h m ε κ t f φ₀ ψseq →
            (∀ s : ℕ, gridSupNorm M (ψseq s) ≤ β) ∧
            Tendsto ψseq atTop (𝓝 φhat₁) ∧
            Tendsto (fun s ↦ gridSupNorm M (ψseq s - φhat₁)) atTop (𝓝 0)) ∧
      (∀ (F V : ℝ → ℝ) (_ : ∀ z, 0 ≤ V z) (R₀ : ℝ),
        ∃! tr : (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ℝ),
          tr.1 0 = φ₀ ∧ tr.2.2 0 = R₀ ∧ gridSupNorm M (tr.2.1 1) ≤ β ∧
            IsL1SESAVScheme M α h m ε κ β t F f V tr.1 tr.2.1 tr.2.2) := by
  have hA0 : 0 < l1Kernel α t 1 1 := l1Kernel_pos hα1 ht le_rfl le_rfl
  have hlam : 0 < l1Kernel α t 1 1 + κ * m := add_pos_of_pos_of_nonneg hA0 (mul_nonneg hκ hm.le)
  have hc : 0 ≤ m * ε ^ 2 := by positivity
  let T : (ZMod M × ZMod M → ℝ) → (ZMod M × ZMod M → ℝ) :=
    l1PredIterMap M α h m ε κ t f φ₀
  let s : Set (ZMod M × ZMod M → ℝ) := Metric.closedBall 0 β
  let L : ℝ := 2 * κ * m / (l1Kernel α t 1 1 + κ * m)
  have hL_nn : 0 ≤ L := div_nonneg (by positivity) hlam.le
  have hL_lt : L < 1 := l1PredContractionFactor_lt_one hα0 hα1 ht hm hκ hτ₁
  let K : ℝ≥0 := ⟨L, hL_nn⟩
  have hK_lt : K < 1 := NNReal.coe_lt_coe.mp hL_lt
  have hs_comp : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hφ₀_mem : φ₀ ∈ s := (mem_closedBall_zero_iff_gridSupNorm_le M).mpr hφ₀
  have hmaps : MapsTo T s s := fun v hv ↦ by
    rw [mem_closedBall_zero_iff_gridSupNorm_le M] at hv ⊢
    exact l1PredIterMap_mem_closedBall M hα1 ht hh hm.le hκ hf_neg hf_pos hdiff hκ_bound hφ₀ hv
  have hcontr : ContractingWith K (hmaps.restrict T s s) := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    have hu : gridSupNorm M u.1 ≤ β := (mem_closedBall_zero_iff_gridSupNorm_le M).mp u.2
    have hv : gridSupNorm M v.1 ≤ β := (mem_closedBall_zero_iff_gridSupNorm_le M).mp v.2
    change dist (T u.1) (T v.1) ≤ L * dist u.1 v.1
    rw [← gridSupNorm_sub_eq_dist M (T u.1) (T v.1), ← gridSupNorm_sub_eq_dist M u.1 v.1]
    exact l1PredIterMap_contractingWith M hα1 ht hh hm.le hκ hdiff hκ_bound φ₀ hu hv
  have hfixed_unique : ∀ {u v : ZMod M × ZMod M → ℝ},
      gridSupNorm M u ≤ β → gridSupNorm M v ≤ β →
      IsL1PredSolution M α h m ε t f φ₀ u → IsL1PredSolution M α h m ε t f φ₀ v → u = v := by
    intro u v hu hv hsu hsv
    have hfu : T u = u := (isL1PredSolution_iff_isFixedPt M hlam hc hh f φ₀ u).mp hsu
    have hfv : T v = v := (isL1PredSolution_iff_isFixedPt M hlam hc hh f φ₀ v).mp hsv
    have hlip :=
      l1PredIterMap_contractingWith M (ε := ε) hα1 ht hh hm.le hκ hdiff hκ_bound φ₀ hu hv
    rw [show l1PredIterMap M α h m ε κ t f φ₀ u = T u from rfl,
      show l1PredIterMap M α h m ε κ t f φ₀ v = T v from rfl, hfu, hfv] at hlip
    have hzero : gridSupNorm M (u - v) = 0 := by
      have hnn := gridSupNorm_nonneg M (u - v)
      nlinarith
    exact sub_eq_zero.mp ((gridSupNorm_eq_zero M).mp hzero)
  obtain ⟨φhat₁, hφhat₁_mem, hφhat₁_fp, htend, _⟩ :=
    hcontr.exists_fixedPoint' hs_comp hmaps hφ₀_mem (edist_ne_top φ₀ (T φ₀))
  have hφhat₁_ball : gridSupNorm M φhat₁ ≤ β :=
    (mem_closedBall_zero_iff_gridSupNorm_le M).mp hφhat₁_mem
  have hφhat₁_sol : IsL1PredSolution M α h m ε t f φ₀ φhat₁ :=
    (isL1PredSolution_iff_isFixedPt M hlam hc hh f φ₀ φhat₁).mpr hφhat₁_fp
  constructor
  · refine ⟨φhat₁, ⟨hφhat₁_ball, hφhat₁_sol, ?_⟩, ?_⟩
    · intro ψseq hseq
      have hmbp := l1PredIterSeq_mbp M hα1 ht hh hm.le hκ hf_neg hf_pos hdiff hκ_bound hφ₀ hseq
      have hiter := (isL1PredIterSeq_iff_iterate M hlam hc hh f φ₀ ψseq).mp hseq
      have htend_seq : Tendsto ψseq atTop (𝓝 φhat₁) := by
        simpa only [show ψseq = fun s ↦ T^[s] φ₀ from funext hiter] using htend
      have htend_norm : Tendsto (fun s ↦ gridSupNorm M (ψseq s - φhat₁)) atTop (𝓝 0) := by
        simp_rw [gridSupNorm_sub_eq_dist M]
        exact tendsto_iff_dist_tendsto_zero.mp htend_seq
      exact ⟨hmbp, htend_seq, htend_norm⟩
    · rintro ψ ⟨hψ_ball, hψ_sol, _⟩
      exact hfixed_unique hψ_ball hφhat₁_ball hψ_sol hφhat₁_sol
  · intro F V hV R₀
    obtain ⟨⟨φ, φhat, R⟩, ⟨hφ0, hφhat0, hR0, hφhat1_eq, hstep1, hstepN⟩, huniq⟩ :=
      existsUnique_l1SESAV_step M hα1 ht hκ hm.le hh F f V hV φ₀ φhat₁ R₀
    refine ⟨(φ, φhat, R), ⟨hφ0, hR0, hφhat1_eq ▸ hφhat₁_ball, ?_⟩, ?_⟩
    · rw [isL1SESAVScheme_iff]
      exact ⟨hφhat0.trans hφ0.symm, hφ0.symm ▸ hφhat1_eq.symm ▸ hφhat₁_sol, hstep1, hstepN⟩
    · rintro ⟨φ', φhat', R'⟩ ⟨hφ'0, hR'0, hball', hsch'⟩
      rw [isL1SESAVScheme_iff] at hsch'
      rcases hsch' with ⟨hhat'0, hpred', hstep1', hstepN'⟩
      rw [hφ'0] at hpred' hhat'0
      have hhat1_eq : φhat' 1 = φhat₁ :=
        hfixed_unique hball' hφhat₁_ball hpred' hφhat₁_sol
      exact huniq (φ', φhat', R') ⟨hφ'0, hhat'0, hR'0, hhat1_eq, hstep1', hstepN'⟩

/-- Under `IsPotentialMonotone dom f β`, any `dom`-valued solution `ψ` of the nonlinear first-step
predictor equation `IsL1PredSolution` (Eq. (2.9)) automatically satisfies
`‖ψ‖_∞ ≤ β` unconditionally for any step size `τ₁ > 0`. -/
theorem l1PredSolution_mbp_of_isPotentialMonotone (M : ℕ) [NeZero M] {α h m ε β : ℝ}
    {t : ℕ → ℝ} (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m)
    {dom : Set ℝ} {f : ℝ → ℝ} (hpot : IsPotentialMonotone dom f β)
    {φ₀ ψ : ZMod M × ZMod M → ℝ} (hφ₀ : gridSupNorm M φ₀ ≤ β)
    (hdom : ∀ p, ψ p ∈ dom) (hsol : IsL1PredSolution M α h m ε t f φ₀ ψ) :
    gridSupNorm M ψ ≤ β := by
  have hA0 : 0 < l1Kernel α t 1 1 := l1Kernel_pos hα1 ht le_rfl le_rfl
  rw [isL1PredSolution_iff] at hsol
  have heq : ∀ p, l1Kernel α t 1 1 * (ψ p - φ₀ p) =
      m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ ψ) p + f (ψ p)) := fun p ↦ by
    simpa only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] using congrFun hsol p
  obtain ⟨pmax, _, hpmax⟩ := Finset.exists_max_image Finset.univ ψ Finset.univ_nonempty
  obtain ⟨pmin, _, hpmin⟩ := Finset.exists_min_image Finset.univ ψ Finset.univ_nonempty
  have hupper : ψ pmax ≤ β := by
    by_contra hgt; push Not at hgt
    have hφ_le : φ₀ pmax ≤ β := (le_abs_self _).trans ((abs_le_gridSupNorm M φ₀ pmax).trans hφ₀)
    rcases pmax with ⟨i, j⟩
    have hlap : (periodicLaplacian2DMatrix M h *ᵥ ψ) (i, j) ≤ 0 := by
      rw [periodicLaplacian2DMatrix_mulVec]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_pos_of_ne_zero hh).le
      linarith [hpmax (i + 1, j) (Finset.mem_univ _), hpmax (i - 1, j) (Finset.mem_univ _),
        hpmax (i, j + 1) (Finset.mem_univ _), hpmax (i, j - 1) (Finset.mem_univ _)]
    have hlhs := mul_pos hA0 (by linarith : 0 < ψ (i, j) - φ₀ (i, j))
    have hneg : ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ ψ) (i, j) + f (ψ (i, j)) < 0 := by
      nlinarith [sq_nonneg ε, hpot.neg_of_gt (hdom (i, j)) hgt]
    have hrhs := mul_neg_of_pos_of_neg hm hneg; linarith [heq (i, j)]
  have hlower : -β ≤ ψ pmin := by
    by_contra hlt; push Not at hlt
    have hφ_ge : -β ≤ φ₀ pmin := (abs_le.mp ((abs_le_gridSupNorm M φ₀ pmin).trans hφ₀)).1
    rcases pmin with ⟨i, j⟩
    have hlap : 0 ≤ (periodicLaplacian2DMatrix M h *ᵥ ψ) (i, j) := by
      rw [periodicLaplacian2DMatrix_mulVec]
      refine div_nonneg ?_ (sq_pos_of_ne_zero hh).le
      linarith [hpmin (i + 1, j) (Finset.mem_univ _), hpmin (i - 1, j) (Finset.mem_univ _),
        hpmin (i, j + 1) (Finset.mem_univ _), hpmin (i, j - 1) (Finset.mem_univ _)]
    have hlhs := mul_neg_of_pos_of_neg hA0 (by linarith : ψ (i, j) - φ₀ (i, j) < 0)
    have hpos : 0 < ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ ψ) (i, j) + f (ψ (i, j)) := by
      nlinarith [sq_nonneg ε, hpot.pos_of_lt_neg (hdom (i, j)) hlt]
    have hrhs := mul_pos hm hpos; linarith [heq (i, j)]
  exact (gridSupNorm_le_iff M).mpr fun p ↦ abs_le.mpr
    ⟨hlower.trans (hpmin p (Finset.mem_univ p)), (hpmax p (Finset.mem_univ p)).trans hupper⟩

/-- Global `dom`-valued uniqueness refinement of `thm_cover_L1_iter`: under
`IsPotentialMonotone dom f β`, the nonlinear predictor equation `IsL1PredSolution` admits a unique
`dom`-valued solution `φhat₁` (without pre-assuming `‖φhat₁‖_∞ ≤ β`), and `IsL1SESAVScheme` admits
a unique trajectory among all trajectories whose first-step predictor is `dom`-valued. -/
theorem thm_cover_L1_iter_dom_unique (M : ℕ) [NeZero M] {α h m ε κ β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) (hh : h ≠ 0)
    (hm : 0 < m) (hκ : 0 ≤ κ) {dom : Set ℝ} {f : ℝ → ℝ}
    (hpot : IsPotentialMonotone dom f β) (hsub_dom : Icc (-β) β ⊆ dom)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ_bound : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ)
    (hτ₁ : 0 < κ → gridStep t 1 < (κ * m * Real.Gamma (2 - α)) ^ (-(1 / α)))
    {φ₀ : ZMod M × ZMod M → ℝ} (hφ₀ : gridSupNorm M φ₀ ≤ β) :
    (∃! φhat₁ : ZMod M × ZMod M → ℝ,
        (∀ p, φhat₁ p ∈ dom) ∧ IsL1PredSolution M α h m ε t f φ₀ φhat₁) ∧
      (∀ (F V : ℝ → ℝ) (_ : ∀ z, 0 ≤ V z) (R₀ : ℝ),
        ∃! tr : (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ℝ),
          tr.1 0 = φ₀ ∧ tr.2.2 0 = R₀ ∧ (∀ p, tr.2.1 1 p ∈ dom) ∧
            IsL1SESAVScheme M α h m ε κ β t F f V tr.1 tr.2.1 tr.2.2) := by
  have hf_neg : 0 ≤ f (-β) := hpot.apply_neg_beta.ge
  have hf_pos : f β ≤ 0 := hpot.apply_beta.le
  obtain ⟨⟨φhat₁, ⟨hball, hsol, _⟩, _⟩, huniq_sch⟩ :=
    thm_cover_L1_iter M hα0 hα1 ht hh hm hκ hf_neg hf_pos hdiff hκ_bound hτ₁ hφ₀
  have hdom₁ : ∀ p, φhat₁ p ∈ dom := fun p ↦
    hsub_dom (abs_le.mp ((abs_le_gridSupNorm M φhat₁ p).trans hball))
  refine ⟨⟨φhat₁, ⟨hdom₁, hsol⟩, fun ψ ⟨hψ_dom, hψ_sol⟩ ↦ ?_⟩, fun F V hV R₀ ↦ ?_⟩
  · have hψ_ball := l1PredSolution_mbp_of_isPotentialMonotone M hα1 ht hh hm hpot hφ₀ hψ_dom hψ_sol
    have hEq : ψ = φhat₁ := by
      have hlam : 0 < l1Kernel α t 1 1 + κ * m :=
        add_pos_of_pos_of_nonneg (l1Kernel_pos hα1 ht le_rfl le_rfl) (mul_nonneg hκ hm.le)
      have hc : 0 ≤ m * ε ^ 2 := by positivity
      have hfψ := (isL1PredSolution_iff_isFixedPt M hlam hc hh f φ₀ ψ).mp hψ_sol
      have hf1 := (isL1PredSolution_iff_isFixedPt M hlam hc hh f φ₀ φhat₁).mp hsol
      have hlip :=
        l1PredIterMap_contractingWith M (ε := ε) hα1 ht hh hm.le hκ hdiff hκ_bound φ₀ hψ_ball hball
      have hlt1 := l1PredContractionFactor_lt_one hα0 hα1 ht hm hκ hτ₁
      rw [Function.IsFixedPt] at hfψ hf1
      rw [hfψ, hf1] at hlip
      have hnn := gridSupNorm_nonneg M (ψ - φhat₁)
      exact sub_eq_zero.mp ((gridSupNorm_eq_zero M).mp (by nlinarith))
    exact hEq
  · obtain ⟨tr, ⟨htr1, htrR, htr_ball, htr_sch⟩, htr_uniq⟩ := huniq_sch F V hV R₀
    have htr_dom : ∀ p, tr.2.1 1 p ∈ dom := fun p ↦
      hsub_dom (abs_le.mp ((abs_le_gridSupNorm M (tr.2.1 1) p).trans htr_ball))
    refine ⟨tr, ⟨htr1, htrR, htr_dom, htr_sch⟩, fun tr' ⟨h1', hR', hdom', hsch'⟩ ↦ ?_⟩
    have hpred' : IsL1PredSolution M α h m ε t f φ₀ (tr'.2.1 1) := by
      rw [isL1SESAVScheme_iff] at hsch'
      exact h1' ▸ hsch'.2.1
    have hball' :=
      l1PredSolution_mbp_of_isPotentialMonotone M hα1 ht hh hm hpot hφ₀ hdom' hpred'
    exact htr_uniq tr' ⟨h1', hR', hball', hsch'⟩

/-- **Remark 4 (Eq. (2.21) and iteration complexity $\mathfrak{s}^*$)**:
for the first-step iteration sequence `ψseq` converging to the unique predictor `φhat₁` in the
closed ball `‖·‖_∞ ≤ β`:
1. `‖ψseq s - φhat₁‖_∞ ≤ L ^ s * (2 * β)` for every `s : ℕ`, where
   `L = 2 κ m / (A₀^(1) + κ m)`;
2. when `κ = 0`, `ψseq 1 = φhat₁` (exact convergence in one step);
3. for any termination tolerance `tol > 0`, choosing
   `s* = Nat.ceil (Real.log (tol / (2 * β)) / Real.log L) + 1` guarantees
   `‖ψseq s* - φhat₁‖_∞ ≤ tol` (uniformly for both `κ = 0` and `0 < κ`, and for both
   `tol < 2 * β` and `2 * β ≤ tol`). -/
theorem thm_l1PredIter_error_bound (M : ℕ) [NeZero M] {α h m ε κ β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) (hh : h ≠ 0)
    (hm : 0 < m) (hκ : 0 ≤ κ) (hβ : 0 < β) {f : ℝ → ℝ}
    (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ_bound : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ)
    (hτ₁ : 0 < κ → gridStep t 1 < (κ * m * Real.Gamma (2 - α)) ^ (-(1 / α)))
    {φ₀ φhat₁ : ZMod M × ZMod M → ℝ} (hφ₀ : gridSupNorm M φ₀ ≤ β)
    (hφhat₁_ball : gridSupNorm M φhat₁ ≤ β)
    (hφhat₁_sol : IsL1PredSolution M α h m ε t f φ₀ φhat₁)
    {ψseq : ℕ → ZMod M × ZMod M → ℝ} (hseq : IsL1PredIterSeq M α h m ε κ t f φ₀ ψseq) :
    let L : ℝ := 2 * κ * m / (l1Kernel α t 1 1 + κ * m)
    (∀ s : ℕ, gridSupNorm M (ψseq s - φhat₁) ≤ L ^ s * (2 * β)) ∧
      (κ = 0 → ψseq 1 = φhat₁) ∧
      (∀ {tol : ℝ}, 0 < tol →
        let sstar : ℕ := Nat.ceil (Real.log (tol / (2 * β)) / Real.log L) + 1
        gridSupNorm M (ψseq sstar - φhat₁) ≤ tol) := by
  intro L
  have hA0 : 0 < l1Kernel α t 1 1 := l1Kernel_pos hα1 ht le_rfl le_rfl
  have hlam : 0 < l1Kernel α t 1 1 + κ * m := add_pos_of_pos_of_nonneg hA0 (mul_nonneg hκ hm.le)
  have hc : 0 ≤ m * ε ^ 2 := by positivity
  have hiter := (isL1PredIterSeq_iff_iterate M hlam hc hh f φ₀ ψseq).mp hseq
  have hfp : l1PredIterMap M α h m ε κ t f φ₀ φhat₁ = φhat₁ :=
    (isL1PredSolution_iff_isFixedPt M hlam hc hh f φ₀ φhat₁).mp hφhat₁_sol
  have hmbp := l1PredIterSeq_mbp M hα1 ht hh hm.le hκ hf_neg hf_pos hdiff hκ_bound hφ₀ hseq
  have hL_nn : 0 ≤ L := div_nonneg (by positivity) hlam.le
  have hL_lt : L < 1 := l1PredContractionFactor_lt_one hα0 hα1 ht hm hκ hτ₁
  have hgeom : ∀ s : ℕ, gridSupNorm M (ψseq s - φhat₁) ≤ L ^ s * (2 * β) := by
    intro s
    induction s with
    | zero =>
      rw [pow_zero, one_mul, hiter 0]
      simp only [Function.iterate_zero, id_eq]
      have htri : gridSupNorm M (φ₀ - φhat₁) ≤ gridSupNorm M φ₀ + gridSupNorm M φhat₁ := by
        rw [sub_eq_add_neg]
        exact (gridSupNorm_add_le M φ₀ (-φhat₁)).trans_eq (by rw [gridSupNorm_neg])
      linarith
    | succ s ih =>
      rw [hiter (s + 1), Function.iterate_succ_apply', ← hiter s, ← hfp]
      have hlip := l1PredIterMap_contractingWith M (ε := ε) hα1 ht hh hm.le hκ hdiff hκ_bound φ₀
        (hmbp s) hφhat₁_ball
      have hmul := mul_le_mul_of_nonneg_left ih hL_nn
      refine hlip.trans (hmul.trans_eq ?_)
      rw [pow_succ']
      ring
  have hceil_bound : ∀ {tol : ℝ}, 0 < tol →
      L ^ (Nat.ceil (Real.log (tol / (2 * β)) / Real.log L) + 1) * (2 * β) ≤ tol := by
    intro tol htol
    set sstar : ℕ := Nat.ceil (Real.log (tol / (2 * β)) / Real.log L) + 1
    rcases hκ.eq_or_lt with rfl | hκ_pos
    · have hL0 : L = 0 := by simp [L]
      rw [hL0, zero_pow (Nat.succ_ne_zero _), zero_mul]
      exact htol.le
    · have hL_pos : 0 < L := div_pos (by positivity) hlam
      have hlogL : Real.log L < 0 := Real.log_neg hL_pos hL_lt
      have h2β : 0 < 2 * β := by positivity
      let r : ℝ := Real.log (tol / (2 * β)) / Real.log L
      have hr_lt : r < (sstar : ℝ) := by
        have hceil : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
        have hs_cast : (sstar : ℝ) = (Nat.ceil r : ℝ) + 1 := by
          dsimp [sstar, r]
          push_cast
          rfl
        linarith
      have hmul_log : (sstar : ℝ) * Real.log L < Real.log (tol / (2 * β)) := by
        have h1 := mul_lt_mul_of_neg_right hr_lt hlogL
        rwa [div_mul_cancel₀ _ hlogL.ne] at h1
      have hexp : L ^ sstar < tol / (2 * β) := by
        rw [← Real.rpow_natCast L sstar, Real.rpow_def_of_pos hL_pos, mul_comm]
        have h2 := Real.exp_lt_exp.mpr hmul_log
        rwa [Real.exp_log (div_pos htol h2β)] at h2
      have hfinal := mul_lt_mul_of_pos_right hexp h2β
      rw [div_mul_cancel₀ _ h2β.ne'] at hfinal
      exact hfinal.le
  refine ⟨hgeom, ?_, ?_⟩
  · rintro rfl
    have h1 := hgeom 1
    have hL0 : L = 0 := by simp [L]
    rw [hL0, pow_one, zero_mul] at h1
    have h0 : gridSupNorm M (ψseq 1 - φhat₁) = 0 :=
      le_antisymm h1 (gridSupNorm_nonneg M _)
    exact sub_eq_zero.mp ((gridSupNorm_eq_zero M).mp h0)
  · intro tol htol sstar
    exact (hgeom sstar).trans (hceil_bound htol)

/-- **Algorithm 1 (`alg:L1`) well-posedness and finite-tolerance termination**:
under the hypotheses of Theorem 2.5, for any `tol > 0`, nonnegative auxiliary functional `V`, and
initial data `(φ₀, R₀)` with `‖φ₀‖_∞ ≤ β`:
1. there is a unique Step-1 iteration sequence `ψseq` satisfying `IsL1PredIterSeq`, it preserves
   `‖ψseq s‖_∞ ≤ β` for all `s`, and the stopping criterion `‖ψseq s - ψseq (s - 1)‖_∞ ≤ tol` is
   satisfied at a finite step `s ≥ 1`;
2. for every stopped predictor `φhat₁ = ψseq s` (Steps 1–6), there exists a unique discrete
   trajectory `(φ, φhat, R)` matching `(φ₀, R₀, φhat₁)` and satisfying `IsL1Step1` and
   `∀ n ≥ 2, IsL1StepN`. -/
theorem alg_l1_wellPosed (M : ℕ) [NeZero M] {α h m ε κ β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) (hh : h ≠ 0)
    (hm : 0 < m) (hκ : 0 ≤ κ) (hβ : 0 < β) {F f V : ℝ → ℝ}
    (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ_bound : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ)
    (hτ₁ : 0 < κ → gridStep t 1 < (κ * m * Real.Gamma (2 - α)) ^ (-(1 / α)))
    (hV : ∀ z, 0 ≤ V z) {φ₀ : ZMod M × ZMod M → ℝ} (hφ₀ : gridSupNorm M φ₀ ≤ β) (R₀ : ℝ)
    {tol : ℝ} (htol : 0 < tol) :
    (∃! ψseq : ℕ → ZMod M × ZMod M → ℝ, IsL1PredIterSeq M α h m ε κ t f φ₀ ψseq) ∧
      (∀ ψseq : ℕ → ZMod M × ZMod M → ℝ, IsL1PredIterSeq M α h m ε κ t f φ₀ ψseq →
        (∀ s : ℕ, gridSupNorm M (ψseq s) ≤ β) ∧
        (∃ s : ℕ, 1 ≤ s ∧ gridSupNorm M (ψseq s - ψseq (s - 1)) ≤ tol) ∧
        (∀ s : ℕ, ∃! tr : (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ℝ),
          tr.1 0 = φ₀ ∧ tr.2.1 0 = φ₀ ∧ tr.2.2 0 = R₀ ∧ tr.2.1 1 = ψseq s ∧
            IsL1Step1 M α h m ε κ t F f V tr.1 tr.2.1 tr.2.2 ∧
            ∀ n : ℕ, 2 ≤ n → IsL1StepN M α h m ε κ β t F f V tr.1 tr.2.1 tr.2.2 n)) := by
  have hA0 : 0 < l1Kernel α t 1 1 := l1Kernel_pos hα1 ht le_rfl le_rfl
  have hlam : 0 < l1Kernel α t 1 1 + κ * m := add_pos_of_pos_of_nonneg hA0 (mul_nonneg hκ hm.le)
  have hc : 0 ≤ m * ε ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · refine ⟨fun s ↦ (l1PredIterMap M α h m ε κ t f φ₀)^[s] φ₀,
      (isL1PredIterSeq_iff_iterate M hlam hc hh f φ₀ _).mpr (fun _ ↦ rfl), ?_⟩
    intro ψseq hseq
    exact funext ((isL1PredIterSeq_iff_iterate M hlam hc hh f φ₀ ψseq).mp hseq)
  · intro ψseq hseq
    have hmbp := l1PredIterSeq_mbp M hα1 ht hh hm.le hκ hf_neg hf_pos hdiff hκ_bound hφ₀ hseq
    obtain ⟨⟨φhat₁, ⟨hball₁, hsol₁, _⟩, _⟩, _⟩ :=
      thm_cover_L1_iter M hα0 hα1 ht hh hm hκ hf_neg hf_pos hdiff hκ_bound hτ₁ hφ₀
    have herr := (thm_l1PredIter_error_bound M hα0 hα1 ht hh hm hκ hβ hf_neg hf_pos hdiff
      hκ_bound hτ₁ hφ₀ hball₁ hsol₁ hseq).2.2 (half_pos htol)
    let L : ℝ := 2 * κ * m / (l1Kernel α t 1 1 + κ * m)
    let s₀ : ℕ := Nat.ceil (Real.log ((tol / 2) / (2 * β)) / Real.log L) + 1
    have hs_step : gridSupNorm M (ψseq (s₀ + 1) - ψseq s₀) ≤ tol := by
      have hiter := (isL1PredIterSeq_iff_iterate M hlam hc hh f φ₀ ψseq).mp hseq
      have hfp : l1PredIterMap M α h m ε κ t f φ₀ φhat₁ = φhat₁ :=
        (isL1PredSolution_iff_isFixedPt M hlam hc hh f φ₀ φhat₁).mp hsol₁
      have hL_le : L ≤ 1 := (l1PredContractionFactor_lt_one hα0 hα1 ht hm hκ hτ₁).le
      have htri : gridSupNorm M (ψseq (s₀ + 1) - ψseq s₀) ≤
          gridSupNorm M (ψseq (s₀ + 1) - φhat₁) + gridSupNorm M (ψseq s₀ - φhat₁) := by
        have hdecomp : ψseq (s₀ + 1) - ψseq s₀ =
            (ψseq (s₀ + 1) - φhat₁) + (-(ψseq s₀ - φhat₁)) := by
          ext p
          simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
          ring
        rw [hdecomp]
        exact (gridSupNorm_add_le M _ _).trans_eq (by rw [gridSupNorm_neg])
      have hs1_le : gridSupNorm M (ψseq (s₀ + 1) - φhat₁) ≤ tol / 2 := by
        rw [hiter (s₀ + 1), Function.iterate_succ_apply', ← hiter s₀, ← hfp]
        have hlip := l1PredIterMap_contractingWith M (ε := ε) hα1 ht hh hm.le hκ hdiff hκ_bound φ₀
          (hmbp s₀) hball₁
        have hle1 : L * gridSupNorm M (ψseq s₀ - φhat₁) ≤ gridSupNorm M (ψseq s₀ - φhat₁) :=
          mul_le_of_le_one_left (gridSupNorm_nonneg M _) hL_le
        exact (hlip.trans hle1).trans herr
      linarith [herr]
    refine ⟨hmbp, ⟨s₀ + 1, by omega, by simpa only [Nat.add_sub_cancel] using hs_step⟩, ?_⟩
    intro s
    exact existsUnique_l1SESAV_step M hα1 ht hκ hm.le hh F f V hV φ₀ (ψseq s) R₀

end PredIterationAndTheorem24

/-! ### 3. Lemma 2.6 (2D Spatial Bridge) and Theorem 2.7 (`thm:energy_L1`) -/

section EnergyStability

/-- **Lemma 2.6 (2D spatial bridge, `lem:DC_positive`)**: for $0 < \alpha < 1$ and any strictly
increasing temporal grid $t$, the spatial inner-product double sum of the nonuniform $L1$ Caputo
derivative paired with backward differences is nonnegative:
`0 ≤ ∑ k ∈ Icc 1 n, ⟨(D_τ^α φ)^k, φ^k - φ^(k - 1)⟩`. -/
theorem lem_DC_positive_2D (M : ℕ) [NeZero M] {α h : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℕ → ℝ} (ht : StrictMono t) (n : ℕ) (φ : ℕ → ZMod M × ZMod M → ℝ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n,
      periodicInner M h (fun p ↦ l1Caputo α t (fun j ↦ φ j p) k)
        (fun p ↦ φ k p - φ (k - 1) p) := by
  simp only [periodicInner_def, dotProduct]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun p _ ↦ ?_)
  simpa only [mul_comm] using l1Caputo_inner_nonneg hα0 hα1 ht n (fun j ↦ φ j p)

/-- Exact single-step discrete modified energy balance identity for the $L1$-sESAV scheme
at level `k ≥ 1`. -/
theorem l1Step_energy_diff_eq (M : ℕ) [NeZero M] {α h m ε κ : ℝ} {t : ℕ → ℝ}
    {F f V : ℝ → ℝ} {φ φhat : ℕ → ZMod M × ZMod M → ℝ} {R : ℕ → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hτ : gridStep t k ≠ 0) (hh : h ≠ 0) (hm : m ≠ 0)
    (hstep : IsL1UniformForm M α h m ε κ t F f V φ φhat R k) :
    discreteEnergy M h ε (φ k) (R k) - discreteEnergy M h ε (φ (k - 1)) (R (k - 1)) =
      -(ε ^ 2 / 2) * periodicGradNormSq M h (φ k - φ (k - 1)) -
        (1 / m) * periodicInner M h (fun p ↦ l1Caputo α t (fun j ↦ φ j p) k)
          (fun p ↦ φ k p - φ (k - 1) p) := by
  have heqns := (l1Eqns_iff_l1UniformForm M α h m ε κ t F f V φ φhat R hk hτ).mpr hstep
  have hR : R k - R (k - 1) =
      V (esavRatio M h F (φhat k) (R (k - 1))) *
        periodicInner M h (fun p ↦ -f (φhat k p) + κ * (φ k p - φhat k p))
          (φ k - φ (k - 1)) := by
    rw [isL1UniformForm_iff] at hstep
    linarith [hstep.2]
  have hgreen : -periodicInner M h (periodicLaplacian2DMatrix M h *ᵥ φ k) (φ k - φ (k - 1)) =
      (1 / 2) * periodicGradNormSq M h (φ k) - (1 / 2) * periodicGradNormSq M h (φ (k - 1)) +
        (1 / 2) * periodicGradNormSq M h (φ k - φ (k - 1)) := by
    simpa using neg_periodicInner_periodicLaplacian2DMatrix_weighted M 0 hh (φ k) (φ (k - 1))
  have hinner :
      periodicInner M h (fun p ↦ l1Caputo α t (fun j ↦ φ j p) k) (fun p ↦ φ k p - φ (k - 1) p) =
        m * ε ^ 2 * periodicInner M h (periodicLaplacian2DMatrix M h *ᵥ φ k) (φ k - φ (k - 1)) -
          m * (R k - R (k - 1)) := by
    rw [hR]
    simp only [periodicInner_def, dotProduct, Pi.sub_apply]
    have hsum :
        (∑ p : ZMod M × ZMod M, l1Caputo α t (fun j ↦ φ j p) k * (φ k p - φ (k - 1) p)) =
          m * ε ^ 2 *
            (∑ p : ZMod M × ZMod M, (periodicLaplacian2DMatrix M h *ᵥ φ k) p *
              (φ k p - φ (k - 1) p)) -
          m * V (esavRatio M h F (φhat k) (R (k - 1))) *
            (∑ p : ZMod M × ZMod M, (-f (φhat k p) + κ * (φ k p - φhat k p)) *
              (φ k p - φ (k - 1) p)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [heqns.1 p]
      ring
    rw [hsum]
    ring
  rw [discreteEnergy_def, discreteEnergy_def, hinner]
  have hlap : periodicInner M h (periodicLaplacian2DMatrix M h *ᵥ φ k) (φ k - φ (k - 1)) =
      -((1 / 2) * periodicGradNormSq M h (φ k) - (1 / 2) * periodicGradNormSq M h (φ (k - 1)) +
        (1 / 2) * periodicGradNormSq M h (φ k - φ (k - 1))) := by
    linarith [hgreen]
  rw [hlap]
  field_simp [hm]
  ring

/-- Single-step discrete modified energy inequality (Eq. (2.24)) for the $L1$-sESAV scheme
at level `k ≥ 1`. -/
theorem l1Step_energy_diff (M : ℕ) [NeZero M] {α h m ε κ β : ℝ} {t : ℕ → ℝ}
    (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m)
    {F f V : ℝ → ℝ} {φ φhat : ℕ → ZMod M × ZMod M → ℝ} {R : ℕ → ℝ}
    (hscheme : IsL1SESAVScheme M α h m ε κ β t F f V φ φhat R) {k : ℕ} (hk : 1 ≤ k) :
    discreteEnergy M h ε (φ k) (R k) - discreteEnergy M h ε (φ (k - 1)) (R (k - 1)) ≤
      -(ε ^ 2 / 2) * periodicGradNormSq M h (φ k - φ (k - 1)) -
        (1 / m) * periodicInner M h (fun p ↦ l1Caputo α t (fun j ↦ φ j p) k)
          (fun p ↦ φ k p - φ (k - 1) p) := by
  rw [isL1SESAVScheme_iff] at hscheme
  have huni : IsL1UniformForm M α h m ε κ t F f V φ φhat R k := by
    rcases eq_or_lt_of_le hk with rfl | hgt
    · exact (l1Step1_iff_l1UniformForm M α h m ε κ t F f V φ φhat R
        (gridStep_pos ht le_rfl).ne').mp hscheme.2.2.1
    · exact ((l1StepN_iff_l1UniformForm M α h m ε κ β t F f V φ φhat R (by omega)
        (gridStep_pos ht hk).ne').mp (hscheme.2.2.2 k (by omega))).2
  exact (l1Step_energy_diff_eq M hk (gridStep_pos ht hk).ne' hh hm.ne' huni).le

private lemma sum_Icc_sub_pred (E : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (E k - E (k - 1))) = E n - E 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsp, Finset.sum_insert hnot, Nat.add_sub_cancel, ih]
    ring

/-- **Theorem 2.7 (`thm:energy_L1`, unconditional discrete energy stability)**:
every solution `(φ, φhat, R)` of the nonuniform $L1$-sESAV scheme satisfies
`discreteEnergy M h ε (φ n) (R n) ≤ discreteEnergy M h ε (φ 0) (R 0)` for all `n ≥ 0`. -/
theorem thm_energy_L1 (M : ℕ) [NeZero M] {α h m ε κ β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m)
    {F f V : ℝ → ℝ} {φ φhat : ℕ → ZMod M × ZMod M → ℝ} {R : ℕ → ℝ}
    (hscheme : IsL1SESAVScheme M α h m ε κ β t F f V φ φhat R) (n : ℕ) :
    discreteEnergy M h ε (φ n) (R n) ≤ discreteEnergy M h ε (φ 0) (R 0) := by
  have htel :
      discreteEnergy M h ε (φ n) (R n) - discreteEnergy M h ε (φ 0) (R 0) =
        ∑ k ∈ Finset.Icc 1 n,
          (discreteEnergy M h ε (φ k) (R k) - discreteEnergy M h ε (φ (k - 1)) (R (k - 1))) :=
    (sum_Icc_sub_pred (fun k ↦ discreteEnergy M h ε (φ k) (R k)) n).symm
  have hsum_le :
      (∑ k ∈ Finset.Icc 1 n,
        (discreteEnergy M h ε (φ k) (R k) - discreteEnergy M h ε (φ (k - 1)) (R (k - 1)))) ≤
        -(1 / m) * ∑ k ∈ Finset.Icc 1 n,
          periodicInner M h (fun p ↦ l1Caputo α t (fun j ↦ φ j p) k)
            (fun p ↦ φ k p - φ (k - 1) p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hstep := l1Step_energy_diff M ht hh hm hscheme hk.1
    have hgrad : 0 ≤ (ε ^ 2 / 2) * periodicGradNormSq M h (φ k - φ (k - 1)) :=
      mul_nonneg (by positivity) (periodicGradNormSq_nonneg M h _)
    linarith
  have hdc := lem_DC_positive_2D M (h := h) hα0 hα1 ht n φ
  have hneg : -(1 / m) * ∑ k ∈ Finset.Icc 1 n,
      periodicInner M h (fun p ↦ l1Caputo α t (fun j ↦ φ j p) k)
        (fun p ↦ φ k p - φ (k - 1) p) ≤ 0 := by
    have hpos : 0 ≤ (1 / m) * ∑ k ∈ Finset.Icc 1 n,
        periodicInner M h (fun p ↦ l1Caputo α t (fun j ↦ φ j p) k)
          (fun p ↦ φ k p - φ (k - 1) p) :=
      mul_nonneg (div_nonneg zero_le_one hm.le) hdc
    linarith
  linarith

end EnergyStability

/-! ### 4. Theorem 2.8 (`thm:MBP_L1`): Unconditional Discrete MBP of the $L1$-sESAV Scheme -/

section DiscreteMBP

/-- **Theorem 2.8 (given MBP-preserving first-step predictor)**: for any solution `(φ, φhat, R)`
of `IsL1SESAVScheme` with `0 ≤ V`, `f(-β) ≥ 0`, `f(β) ≤ 0`, `|f'| ≤ κ` on `[-β, β]`,
`‖φ 0‖_∞ ≤ β`, and `‖φhat 1‖_∞ ≤ β`, every time level satisfies `‖φ n‖_∞ ≤ β` and
`‖φhat n‖_∞ ≤ β`. -/
theorem l1SESAV_mbp_of_pred (M : ℕ) [NeZero M] {α h m ε κ β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) (hh : h ≠ 0)
    (hm : 0 ≤ m) (hκ : 0 ≤ κ) {F f V : ℝ → ℝ}
    (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ_bound : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ)
    (hV : ∀ z, 0 ≤ V z) {φ φhat : ℕ → ZMod M × ZMod M → ℝ} {R : ℕ → ℝ}
    (hscheme : IsL1SESAVScheme M α h m ε κ β t F f V φ φhat R)
    (hφ₀ : gridSupNorm M (φ 0) ≤ β) (hφhat₁ : gridSupNorm M (φhat 1) ≤ β) :
    ∀ n : ℕ, gridSupNorm M (φ n) ≤ β ∧ gridSupNorm M (φhat n) ≤ β := by
  have hβ_nn : 0 ≤ β := (gridSupNorm_nonneg M (φ 0)).trans hφ₀
  rw [isL1SESAVScheme_iff] at hscheme
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · exact ⟨hφ₀, hscheme.1 ▸ hφ₀⟩
    · have hn1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hhat_n : gridSupNorm M (φhat (k + 1)) ≤ β := by
        rcases k with _ | k'
        · exact hφhat₁
        · have hn2 : 2 ≤ k' + 2 := by omega
          have hstepN := (l1StepN_iff_l1UniformForm M α h m ε κ β t F f V φ φhat R hn2
            (gridStep_pos ht (by omega)).ne').mp (hscheme.2.2.2 _ hn2)
          rw [hstepN.1]
          exact gridSupNorm_cutOffExtrap_le M (gridRatio t (k' + 2)) hβ_nn _ _
      have huni : IsL1UniformForm M α h m ε κ t F f V φ φhat R (k + 1) := by
        rcases k with _ | k'
        · exact (l1Step1_iff_l1UniformForm M α h m ε κ t F f V φ φhat R
            (gridStep_pos ht le_rfl).ne').mp hscheme.2.2.1
        · exact ((l1StepN_iff_l1UniformForm M α h m ε κ β t F f V φ φhat R (by omega)
            (gridStep_pos ht (by omega)).ne').mp (hscheme.2.2.2 _ (by omega))).2
      rw [isL1UniformForm_iff] at huni
      set Vn : ℝ := V (esavRatio M h F (φhat (k + 1)) (R k))
      have hVn : 0 ≤ Vn := hV _
      have hA0 : 0 < l1Kernel α t (k + 1) (k + 1) := l1Kernel_pos hα1 ht hn1 le_rfl
      have hlam : 0 < l1Kernel α t (k + 1) (k + 1) + κ * m * Vn :=
        add_pos_of_pos_of_nonneg hA0 (by positivity)
      have hc : 0 ≤ m * ε ^ 2 := by positivity
      have hcoerc := mul_gridSupNorm_le_gridSupNorm_sub_smul M hlam.le hc hh (φ (k + 1))
      have huni1 :
          ((l1Kernel α t (k + 1) (k + 1) + κ * m * Vn) •
              (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
              (m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ (k + 1) =
            (fun p ↦ l1Kernel α t (k + 1) (k + 1) * φ k p -
              ∑ j ∈ Finset.Icc 1 k, l1Kernel α t (k + 1) j * (φ j p - φ (j - 1) p) +
              m * Vn * (κ * φhat (k + 1) p + f (φhat (k + 1) p))) := by
        simpa only [Nat.add_sub_cancel] using huni.1
      rw [huni1] at hcoerc
      have hrhs :
          gridSupNorm M (fun p ↦ l1Kernel α t (k + 1) (k + 1) * φ k p -
              ∑ j ∈ Finset.Icc 1 k, l1Kernel α t (k + 1) j * (φ j p - φ (j - 1) p) +
              m * Vn * (κ * φhat (k + 1) p + f (φhat (k + 1) p))) ≤
            (l1Kernel α t (k + 1) (k + 1) + κ * m * Vn) * β := by
        rw [gridSupNorm_le_iff]
        intro p
        have hhist :
            |l1Kernel α t (k + 1) (k + 1) * φ k p -
                ∑ j ∈ Finset.Icc 1 k, l1Kernel α t (k + 1) j * (φ j p - φ (j - 1) p)| ≤
              l1Kernel α t (k + 1) (k + 1) * β := by
          simpa only [Nat.add_sub_cancel] using
            abs_l1History_le hα0 hα1 ht hn1 (v := fun j ↦ φ j p) (β := β) fun j hj ↦
              (abs_le_gridSupNorm M (φ j) p).trans (ih j (by omega)).1
        have hhat_p : φhat (k + 1) p ∈ Icc (-β) β :=
          abs_le.mp ((abs_le_gridSupNorm M (φhat (k + 1)) p).trans hhat_n)
        have hfp : |κ * φhat (k + 1) p + f (φhat (k + 1) p)| ≤ κ * β := by
          rw [add_comm]
          exact lem_MBP_right hf_neg hf_pos hdiff hκ_bound hhat_p
        have hterm2 : |m * Vn * (κ * φhat (k + 1) p + f (φhat (k + 1) p))| ≤ κ * m * Vn * β := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hm hVn)]
          have hmul := mul_le_mul_of_nonneg_left hfp (mul_nonneg hm hVn)
          linarith
        have htri := abs_add_le
          (l1Kernel α t (k + 1) (k + 1) * φ k p -
            ∑ j ∈ Finset.Icc 1 k, l1Kernel α t (k + 1) j * (φ j p - φ (j - 1) p))
          (m * Vn * (κ * φhat (k + 1) p + f (φhat (k + 1) p)))
        linarith
      have hφ_n : gridSupNorm M (φ (k + 1)) ≤ β :=
        le_of_mul_le_mul_left (hcoerc.trans hrhs) hlam
      exact ⟨hφ_n, hhat_n⟩

/-- **Theorem 2.8 (`thm:MBP_L1`, unconditional discrete MBP of the $L1$-sESAV scheme)**:
under the hypotheses of Theorem 2.5 together with nonnegativity of the auxiliary functional `V`
(`(A2)`), for any initial data `(φ₀, R₀)` with `‖φ₀‖_∞ ≤ β`, the unique $L1$-sESAV trajectory
`(φ, φhat, R)` with `‖φhat 1‖_∞ ≤ β` preserves the discrete maximum-bound principle
`‖φ n‖_∞ ≤ β` and `‖φhat n‖_∞ ≤ β` for every time level `n ≥ 0`. -/
theorem thm_MBP_L1 (M : ℕ) [NeZero M] {α h m ε κ β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) (hh : h ≠ 0)
    (hm : 0 < m) (hκ : 0 ≤ κ) {F f V : ℝ → ℝ}
    (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ_bound : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ)
    (hτ₁ : 0 < κ → gridStep t 1 < (κ * m * Real.Gamma (2 - α)) ^ (-(1 / α)))
    (hV : ∀ z, 0 ≤ V z) {φ₀ : ZMod M × ZMod M → ℝ} (hφ₀ : gridSupNorm M φ₀ ≤ β) (R₀ : ℝ) :
    ∃! tr : (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ℝ),
      tr.1 0 = φ₀ ∧ tr.2.2 0 = R₀ ∧ gridSupNorm M (tr.2.1 1) ≤ β ∧
        IsL1SESAVScheme M α h m ε κ β t F f V tr.1 tr.2.1 tr.2.2 ∧
        (∀ n : ℕ, gridSupNorm M (tr.1 n) ≤ β ∧ gridSupNorm M (tr.2.1 n) ≤ β) := by
  obtain ⟨⟨φ, φhat, R⟩, ⟨hφ0, hR0, hhat1, hsch⟩, huniq⟩ :=
    (thm_cover_L1_iter M hα0 hα1 ht hh hm hκ hf_neg hf_pos hdiff hκ_bound hτ₁ hφ₀).2 F V hV R₀
  have hmbp := l1SESAV_mbp_of_pred M hα0 hα1 ht hh hm.le hκ hf_neg hf_pos hdiff hκ_bound hV
    hsch (hφ0 ▸ hφ₀) hhat1
  refine ⟨(φ, φhat, R), ⟨hφ0, hR0, hhat1, hsch, hmbp⟩, ?_⟩
  rintro tr ⟨h1, h2, h3, h4, _⟩
  exact huniq tr ⟨h1, h2, h3, h4⟩

end DiscreteMBP

end Papers.arxiv_2508_19965
