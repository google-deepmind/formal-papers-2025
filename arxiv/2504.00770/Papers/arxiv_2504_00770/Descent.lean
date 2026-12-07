module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Daniela Lupu, Ion
   Necoara, "Coordinate projected gradient descent minimization and its application to
   orthogonal nonnegative matrix factorization", arXiv:2504.00770 (v1),
   https://arxiv.org/abs/2504.00770, DOI: https://doi.org/10.1109/CDC51059.2022.9992996.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00770.Defs

import PaperLib.Optimization.VariationalAnalysis.NormalCone
import PaperLib.Optimization.VariationalAnalysis.TwoSidedKL
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sufficient Descent and Subgradient Bounds for Cyclic CPGD (Lemmas 1 and 2)

Formalizes the block-coordinate descent analysis and subgradient norm bound for the cyclic
Coordinate Projected Gradient Descent (CPGD) algorithm from Section III and the Appendix of
Chorobura, Lupu, and Necoara (`arXiv:2504.00770v1`):

1. **Block-coordinate Lipschitz descent**: quadratic upper bound for `f` along
   single-block perturbations `x + U_i h`.
2. **Block `C^2` Hessian gradient increment bound**: polynomial-growth bound on
   `‖U_i^T (∇ ψ(x + t U_i d) - ∇ ψ(x))‖` for `t ∈ [0, 1]`.
3. **Single-block descent and Lemma 1**: per-block and full-sweep descent
   inequalities `F(x_{k+1}) ≤ F(x_k) - (η_min / 2) ‖x_{k+1} - x_k‖^2`.
4. **Assumption 2, subdifferential separability, and Lemma 2**:
   subgradient bound
   `S_F(x_{k+1})^2 ≤ (4 N L^2 + 4 N H_{ψ,\max}^2 + 2 H_{F,\max}^2) ‖x_{k+1} - x_k‖^2`.
5. **Source discrepancy counterexample for Lemma 2**: explicit 1D example showing the
   unsquared `2 H_{F,\max}` coefficient in the source statement fails (`1 ≤ 2/3` is false).

## Main declarations

- `Papers.arxiv_2504_00770.block_descent_of_grad_lip`
- `Papers.arxiv_2504_00770.norm_blockProj_gradient_sub_le_of_hess_bound`
- `Papers.arxiv_2504_00770.cpgdBlockUpdate_descent`
- `Papers.arxiv_2504_00770.cpgdSeq_descent`,
  `Papers.arxiv_2504_00770.compositeObj_cpgdSeq_descent`
- `Papers.arxiv_2504_00770.Assumption2`,
  `Papers.arxiv_2504_00770.mem_limitingSubdiff_compositeObj_of_normalCone`,
  `Papers.arxiv_2504_00770.subdiffDist_sq_le_of_assumption2`
- `Papers.arxiv_2504_00770.lemma2_unsquared_counterexample`

## Source correspondence (`RCD_matrix_fact_cdc22_vers2.tex`)

- Eq. (18) (`RCD_matrix_fact_cdc22_vers2.tex:598`): `block_descent_of_grad_lip`.
- Lemma 1 (`RCD_matrix_fact_cdc22_vers2.tex:280`): `cpgdBlockUpdate_descent`, `cpgdSeq_descent`,
  `compositeObj_cpgdSeq_descent`.
- Assumption 2, Eq. (11) (`RCD_matrix_fact_cdc22_vers2.tex:296-309`): `Assumption2`,
  `exists_HF_max_of_assumption2`.
- Lemma 2, Eq. (12), Eqs. (21)-(24) (`RCD_matrix_fact_cdc22_vers2.tex:316-323, 696-726`):
  `mem_limitingSubdiff_compositeObj_of_normalCone`, `subdiffDist_sq_le_of_assumption2`.

## Formalization Notes

- Lemma 2 (`RCD_matrix_fact_cdc22_vers2.tex:318, 689, 699, 724`) prints `2 H_{F,\max}` instead of
  `2 H_{F,\max}^2` when bounding `‖H_{F_{i_k}^k} d_{k}^{(i_k)}‖^2`.
  `subdiffDist_sq_le_of_assumption2` proves the corrected bound with `2 * H_F_max ^ 2`, and
  `lemma2_unsquared_counterexample` exhibits an explicit 1D instance where the unsquared bound
  fails (`1 > 2 / 3`).
- `Assumption2` makes explicit the uniform upper bound `H_f_seq k i ≤ HfMax`, which is needed
  for `H_{F,\max} < ∞` in Eq. (11) (`RCD_matrix_fact_cdc22_vers2.tex:308`) and stationarity in
  Lemma 3 when `H_f_seq` can vary with `k`.
-/

public section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace Papers.arxiv_2504_00770

/-! ### Block-Coordinate Descent and C^2 Hessian Increment Lemmas -/

section BlockCalculus

variable {N : ℕ} {E : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

private lemma gradient_add_apply {g₁ g₂ : BlockVec E → ℝ} {x : BlockVec E}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    gradient (fun z ↦ g₁ z + g₂ z) x = gradient g₁ x + gradient g₂ x := by
  have hsum : HasFDerivAt (fun z ↦ g₁ z + g₂ z)
      (InnerProductSpace.toDual ℝ (BlockVec E) (gradient g₁ x) +
        InnerProductSpace.toDual ℝ (BlockVec E) (gradient g₂ x)) x :=
    hg₁.hasGradientAt.add hg₂.hasGradientAt
  rw [← map_add] at hsum
  exact HasGradientAt.gradient hsum

private lemma hasDerivAt_comp_blockLine {g : BlockVec E → ℝ} (hg : Differentiable ℝ g)
    (x : BlockVec E) (i : Fin N) (d : E i) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (x + s • blockInject E i d))
      ⟪blockProj E i (gradient g (x + t • blockInject E i d)), d⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • blockInject E i d)
      (blockInject E i d) t := by
    simpa using ((hasDerivAt_id t).smul_const (blockInject E i d)).const_add x
  have hgrad : HasFDerivAt g
      (InnerProductSpace.toDual ℝ (BlockVec E) (gradient g (x + t • blockInject E i d)))
      (x + t • blockInject E i d) :=
    (hg (x + t • blockInject E i d)).hasGradientAt
  have hcomp : HasDerivAt (g ∘ fun s : ℝ ↦ x + s • blockInject E i d)
      ((InnerProductSpace.toDual ℝ (BlockVec E)
        (gradient g (x + t • blockInject E i d))) (blockInject E i d)) t :=
    hgrad.comp_hasDerivAt t hline
  have hval : ((InnerProductSpace.toDual ℝ (BlockVec E)
      (gradient g (x + t • blockInject E i d))) (blockInject E i d)) =
      ⟪blockProj E i (gradient g (x + t • blockInject E i d)), d⟫_ℝ := by
    change ⟪gradient g (x + t • blockInject E i d), blockInject E i d⟫_ℝ = _
    exact inner_blockInject_right E i (gradient g (x + t • blockInject E i d)) d
  rwa [hval] at hcomp

/-- **Block-coordinate Lipschitz gradient descent inequality**: if `f` is
differentiable and `∇ f` has block-`i` Lipschitz constant `L_i` along `x + U_i d`, then
`f (x + U_i h) ≤ f x + ⟪U_i^T ∇ f(x), h⟫ + (L_i / 2) ‖h‖^2`. -/
theorem block_descent_of_grad_lip {f : BlockVec E → ℝ} (hf : Differentiable ℝ f)
    {i : Fin N} {x : BlockVec E} {L_i : ℝ}
    (hlip : ∀ d : E i,
      ‖blockProj E i (gradient f (x + blockInject E i d)) -
        blockProj E i (gradient f x)‖ ≤ L_i * ‖d‖)
    (h : E i) :
    f (x + blockInject E i h) ≤
      f x + ⟪blockProj E i (gradient f x), h⟫_ℝ + (L_i / 2) * ‖h‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • blockInject E i h)
  let c : ℝ := L_i * ‖h‖ ^ 2
  let φ : ℝ → ℝ := fun t ↦ g t - g 0 - ⟪blockProj E i (gradient f x), h⟫_ℝ * t - (c / 2) * t ^ 2
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g ⟪blockProj E i (gradient f (x + t • blockInject E i h)), h⟫_ℝ t :=
    hasDerivAt_comp_blockLine hf x i h
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ (⟪blockProj E i (gradient f (x + t • blockInject E i h)), h⟫_ℝ -
        ⟪blockProj E i (gradient f x), h⟫_ℝ - c * t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ ⟪blockProj E i (gradient f x), h⟫_ℝ * s)
        (⟪blockProj E i (gradient f x), h⟫_ℝ * 1) t :=
      (hasDerivAt_id t).const_mul _
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (1 * t + t * 1) t := by
      have hm := (hasDerivAt_id t).mul (hasDerivAt_id t)
      have hfun : (id * id : ℝ → ℝ) = fun s : ℝ ↦ s ^ 2 := by ext s; exact (sq s).symm
      rwa [hfun] at hm
    have hquad : HasDerivAt (fun s : ℝ ↦ (c / 2) * s ^ 2) ((c / 2) * (1 * t + t * 1)) t :=
      hsq.const_mul (c / 2)
    have hraw := (((hg_deriv t).sub_const (g 0)).sub hlin).sub hquad
    have heq : ⟪blockProj E i (gradient f (x + t • blockInject E i h)), h⟫_ℝ -
        ⟪blockProj E i (gradient f x), h⟫_ℝ * 1 - (c / 2) * (1 * t + t * 1) =
        ⟪blockProj E i (gradient f (x + t • blockInject E i h)), h⟫_ℝ -
          ⟪blockProj E i (gradient f x), h⟫_ℝ - c * t := by ring
    rwa [heq] at hraw
  have hanti : AntitoneOn φ (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
    have ht0 : 0 ≤ t := (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht).1.le
    rw [(hφ_deriv t).deriv]
    have hsmul : t • blockInject E i h = blockInject E i (t • h) :=
      (map_smul (blockInject E i) t h).symm
    have hcs : ⟪blockProj E i (gradient f (x + t • blockInject E i h)), h⟫_ℝ -
        ⟪blockProj E i (gradient f x), h⟫_ℝ ≤
        ‖blockProj E i (gradient f (x + t • blockInject E i h)) -
          blockProj E i (gradient f x)‖ * ‖h‖ := by
      rw [← inner_sub_left]
      exact real_inner_le_norm _ _
    have hbound : ‖blockProj E i (gradient f (x + t • blockInject E i h)) -
        blockProj E i (gradient f x)‖ * ‖h‖ ≤ c * t := by
      rw [hsmul]
      calc ‖blockProj E i (gradient f (x + blockInject E i (t • h))) -
              blockProj E i (gradient f x)‖ * ‖h‖
          ≤ (L_i * ‖t • h‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (hlip (t • h)) (norm_nonneg h)
        _ = (L_i * (|t| * ‖h‖)) * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = (L_i * (t * ‖h‖)) * ‖h‖ := by rw [abs_of_nonneg ht0]
        _ = c * t := by dsimp [c]; ring
    linarith
  have hle := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = f (x + blockInject E i h) - f x -
      ⟪blockProj E i (gradient f x), h⟫_ℝ - (L_i / 2) * ‖h‖ ^ 2 := by
    simp only [φ, g, c, one_smul, zero_smul, add_zero, mul_one, one_pow]
    ring
  linarith

private lemma contDiff_one_gradient {ψ : BlockVec E → ℝ} (hpsi : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (gradient ψ) := by
  have hgrad_eq : gradient ψ =
      fun y ↦ (InnerProductSpace.toDual ℝ (BlockVec E)).symm (fderiv ℝ ψ y) := rfl
  rw [hgrad_eq]
  exact ((InnerProductSpace.toDual ℝ (BlockVec E)).symm.contDiff).comp
    (hpsi.fderiv_right (by norm_num))

/-- **Block `C^2` Hessian gradient increment bound**: if `ψ` is `C^2` and
`‖U_i^T ∇^2 ψ(y) U_i‖ ≤ H_{ψ_i} ‖y‖^p` with `1 ≤ p` and `0 ≤ H_{ψ_i}`, then for all `t ∈ [0, 1]`
and `d : E i`,
`‖U_i^T (∇ ψ(x + t U_i d) - ∇ ψ(x))‖ ≤ 2^{p-1} H_{ψ_i} (‖x‖^p + ‖d‖^p) ‖d‖`. -/
theorem norm_blockProj_gradient_sub_le_of_hess_bound {ψ : BlockVec E → ℝ}
    (hpsi : ContDiff ℝ 2 ψ) {p : ℕ} (hp : 1 ≤ p) {i : Fin N} {H_psi_i : ℝ}
    (hHpsi : 0 ≤ H_psi_i)
    (hhess : ∀ (y : BlockVec E) (h : E i),
      ‖blockProj E i (fderiv ℝ (gradient ψ) y (blockInject E i h))‖ ≤
        H_psi_i * ‖y‖ ^ p * ‖h‖)
    (x : BlockVec E) (d : E i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖blockProj E i (gradient ψ (x + t • blockInject E i d)) -
      blockProj E i (gradient ψ x)‖ ≤
      (2 : ℝ) ^ (p - 1) * H_psi_i * (‖x‖ ^ p + ‖d‖ ^ p) * ‖d‖ := by
  let γ : ℝ → E i := fun s ↦ blockProj E i (gradient ψ (x + s • blockInject E i d))
  let M : ℝ := (2 : ℝ) ^ (p - 1) * H_psi_i * (‖x‖ ^ p + ‖d‖ ^ p) * ‖d‖
  have hgrad_diff : Differentiable ℝ (gradient ψ) :=
    (contDiff_one_gradient hpsi).differentiable one_ne_zero
  have hγ_deriv : ∀ s : ℝ,
      HasDerivAt γ
        (blockProj E i (fderiv ℝ (gradient ψ) (x + s • blockInject E i d) (blockInject E i d)))
        s := by
    intro s
    have hline : HasDerivAt (fun u : ℝ ↦ x + u • blockInject E i d) (blockInject E i d) s := by
      simpa using ((hasDerivAt_id s).smul_const (blockInject E i d)).const_add x
    have hf := (hgrad_diff (x + s • blockInject E i d)).hasFDerivAt.comp_hasDerivAt s hline
    exact (blockProj E i).hasFDerivAt.comp_hasDerivAt s hf
  have hbound : ∀ s ∈ Icc (0 : ℝ) t,
      ‖blockProj E i (fderiv ℝ (gradient ψ) (x + s • blockInject E i d) (blockInject E i d))‖ ≤
        M := by
    intro s hs
    have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hrpow := VariationalAnalysis.norm_add_rpow_le
      (a := x) (b := s • blockInject E i d) hp_real
    have h2 : (2 : ℝ) ^ ((p : ℝ) - 1) = (2 : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_natCast (2 : ℝ) (p - 1), Nat.cast_sub hp, Nat.cast_one]
    rw [h2, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at hrpow
    have hs_le : ‖s • blockInject E i d‖ ≤ ‖d‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, norm_blockInject]
      exact mul_le_of_le_one_left (norm_nonneg d) (hs.2.trans ht.2)
    have hpow_le : ‖s • blockInject E i d‖ ^ p ≤ ‖d‖ ^ p :=
      pow_le_pow_left₀ (norm_nonneg _) hs_le p
    have hnorm_p : ‖x + s • blockInject E i d‖ ^ p ≤
        (2 : ℝ) ^ (p - 1) * (‖x‖ ^ p + ‖d‖ ^ p) :=
      hrpow.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    calc ‖blockProj E i (fderiv ℝ (gradient ψ) (x + s • blockInject E i d) (blockInject E i d))‖
        ≤ H_psi_i * ‖x + s • blockInject E i d‖ ^ p * ‖d‖ := hhess _ d
      _ ≤ H_psi_i * ((2 : ℝ) ^ (p - 1) * (‖x‖ ^ p + ‖d‖ ^ p)) * ‖d‖ := by
            gcongr
      _ = M := by dsimp [M]; ring
  have hmvi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hγ_deriv s).hasDerivWithinAt) hbound (convex_Icc 0 t)
    (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hdist : ‖t - 0‖ ≤ 1 := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  have hγ0 : γ 0 = blockProj E i (gradient ψ x) := by simp [γ]
  have hγt : γ t = blockProj E i (gradient ψ (x + t • blockInject E i d)) := rfl
  rw [← hγt, ← hγ0]
  calc ‖γ t - γ 0‖ ≤ M * ‖t - 0‖ := hmvi
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hdist hM_nn
    _ = M := mul_one M

end BlockCalculus

/-! ### Single-Block Descent and Lemma 1 -/

section DescentLemma1

variable {N : ℕ} {E : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

private lemma cpgdBlockUpdate_eq_add_blockInject (f ψ : BlockVec E → ℝ)
    (Q : ∀ i : Fin N, Set (E i)) (p : ℕ) (H_psi : Fin N → ℝ) (i : Fin N)
    (H_f : ℝ) (x : BlockVec E) :
    cpgdBlockUpdate f ψ Q p H_psi i H_f x =
      x + blockInject E i
        (blockProj E i (cpgdBlockUpdate f ψ Q p H_psi i H_f x) - blockProj E i x) := by
  rw [cpgdBlockUpdate_def]
  dsimp only
  congr 1
  simp

/-- **Single-block descent inequality** for one inner step of Algorithm CPGD: under `Assumption1`,
for `x ∈ Q` and `H_f > L_i(x) / 2`,
`f(x') + ψ(x') ≤ f(x) + ψ(x) - (H_f - L_i(x) / 2) ‖x'^{(i)} - x^{(i)}‖^2`. -/
theorem cpgdBlockUpdate_descent {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    (A1 : Assumption1 f ψ Q) (i : Fin N) {H_f : ℝ} {x : BlockVec E}
    (hx : x ∈ Optimization.productSet Q) (hHf : A1.L i x / 2 < H_f) :
    let x' := cpgdBlockUpdate f ψ Q A1.p A1.HPsi i H_f x
    f x' + ψ x' ≤ f x + ψ x - (H_f - A1.L i x / 2) * ‖blockProj E i x' - blockProj E i x‖ ^ 2 := by
  intro x'
  have hHf_pos : 0 < H_f := lt_of_le_of_lt (div_nonneg (A1.L_nonneg i x) zero_le_two) hHf
  let g_i : E i := blockProj E i (gradient (fun z ↦ f z + ψ z) x)
  let H_F : ℝ := adaptiveStepHF A1.p (A1.HPsi i) ‖x‖ H_f ‖g_i‖
  let xbar_i : E i := blockProj E i x - (1 / H_F) • g_i
  let x_next_i : E i := Optimization.metricProj (Q i) xbar_i
  let d : E i := x_next_i - blockProj E i x
  have hx'_eq : x' = x + blockInject E i d := by
    dsimp [x']
    exact cpgdBlockUpdate_def f ψ Q A1.p A1.HPsi i H_f x
  have hproj_diff : blockProj E i x' - blockProj E i x = d := by
    simp [hx'_eq, d]
  have hHF_pos : 0 < H_F :=
    adaptiveStepHF_pos A1.p (A1.H_psi_nonneg i) (norm_nonneg x) hHf_pos (norm_nonneg g_i)
  have hpsi_diff : Differentiable ℝ ψ := A1.psi_contDiff.differentiable (by decide)
  -- Mean value theorem for `ψ` along `x + s • U_i d` on `[0, 1]`
  have hmvt_psi : ∃ t ∈ Ioo (0 : ℝ) 1,
      ⟪blockProj E i (gradient ψ (x + t • blockInject E i d)), d⟫_ℝ = ψ x' - ψ x := by
    have h := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ ψ (x + s • blockInject E i d))
      (fun s : ℝ ↦ ⟪blockProj E i (gradient ψ (x + s • blockInject E i d)), d⟫_ℝ)
      zero_lt_one
      (fun s _ ↦ (hasDerivAt_comp_blockLine hpsi_diff x i d s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hasDerivAt_comp_blockLine hpsi_diff x i d s)
    rcases h with ⟨t, ht, heq⟩
    refine ⟨t, ht, ?_⟩
    rw [sub_zero, div_one, one_smul, zero_smul, add_zero, ← hx'_eq] at heq
    exact heq
  rcases hmvt_psi with ⟨t, ht, hpsi_eq⟩
  -- Block Lipschitz descent for `f`
  have hf_desc : f x' ≤ f x + ⟪blockProj E i (gradient f x), d⟫_ℝ + (A1.L i x / 2) * ‖d‖ ^ 2 := by
    rw [hx'_eq]
    exact block_descent_of_grad_lip A1.f_diff (A1.grad_f_block_lip i x) d
  -- Gradient sum decomposition
  have hgrad_sum : g_i = blockProj E i (gradient f x) + blockProj E i (gradient ψ x) := by
    dsimp [g_i]
    rw [gradient_add_apply (A1.f_diff x) (hpsi_diff x), map_add]
  -- Projection variational inequality for `x_next_i = proj_{Q_i}(xbar_i)`
  have hx_proj : blockProj E i x ∈ Q i := by
    rw [blockProj_apply]
    exact hx i
  have hvi : ⟪g_i, d⟫_ℝ ≤ -H_F * ‖d‖ ^ 2 := by
    have hobtuse : ⟪xbar_i - x_next_i, blockProj E i x - x_next_i⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero (A1.Q_nonempty i) (A1.Q_closed i)
        (A1.Q_convex i) xbar_i hx_proj
    have h1 : xbar_i - x_next_i = -d - (1 / H_F) • g_i := by
      dsimp [xbar_i, d]; abel
    have h2 : blockProj E i x - x_next_i = -d := by
      dsimp [d]; abel
    rw [h1, h2, inner_sub_left, inner_neg_left, inner_neg_right, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq, real_inner_smul_left] at hobtuse
    have hmul := mul_le_mul_of_nonneg_left hobtuse hHF_pos.le
    have hcancel : H_F * (1 / H_F) = 1 := mul_one_div_cancel hHF_pos.ne'
    have hexp : H_F * (‖d‖ ^ 2 - -(1 / H_F * ⟪g_i, d⟫_ℝ)) = H_F * ‖d‖ ^ 2 + ⟪g_i, d⟫_ℝ := by
      calc H_F * (‖d‖ ^ 2 - -(1 / H_F * ⟪g_i, d⟫_ℝ))
          = H_F * ‖d‖ ^ 2 + (H_F * (1 / H_F)) * ⟪g_i, d⟫_ℝ := by ring
        _ = H_F * ‖d‖ ^ 2 + ⟪g_i, d⟫_ℝ := by rw [hcancel, one_mul]
    rw [hexp] at hmul
    linarith
  -- Non-expansiveness of projection: `‖d‖ ≤ α_i`
  let α_i : ℝ := adaptiveStepAlpha A1.p (A1.HPsi i) ‖x‖ H_f ‖g_i‖
  have hd_le_alpha : ‖d‖ ≤ α_i := by
    have hproj_x : Optimization.metricProj (Q i) (blockProj E i x) = blockProj E i x :=
      Optimization.metricProj_eq_self hx_proj
    have hlip1 :=
      (Optimization.lipschitzWith_one_metricProj (Q i)).dist_le_mul xbar_i (blockProj E i x)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hproj_x] at hlip1
    have halpha_eq : ‖xbar_i - blockProj E i x‖ = α_i :=
      norm_xbar_sub_eq_alpha A1.p (A1.H_psi_nonneg i) (norm_nonneg x) hHf_pos
        (blockProj E i x) g_i
    exact hlip1.trans_eq halpha_eq
  -- Block `C^2` Hessian bound for `ψ`
  have hpsi_inc :
      ⟪blockProj E i (gradient ψ (x + t • blockInject E i d)) - blockProj E i (gradient ψ x),
        d⟫_ℝ ≤ (H_F - H_f) * ‖d‖ ^ 2 := by
    have hcs : ⟪blockProj E i (gradient ψ (x + t • blockInject E i d)) -
        blockProj E i (gradient ψ x), d⟫_ℝ ≤
        ‖blockProj E i (gradient ψ (x + t • blockInject E i d)) -
          blockProj E i (gradient ψ x)‖ * ‖d‖ :=
      real_inner_le_norm _ _
    have hhess_b := norm_blockProj_gradient_sub_le_of_hess_bound A1.psi_contDiff A1.one_le_p
      (A1.H_psi_nonneg i) (A1.hess_psi_bound i) x d ⟨ht.1.le, ht.2.le⟩
    have hpow_d : ‖d‖ ^ A1.p ≤ α_i ^ A1.p :=
      pow_le_pow_left₀ (norm_nonneg d) hd_le_alpha A1.p
    have hcoeff_nn : 0 ≤ (2 : ℝ) ^ (A1.p - 1) * A1.HPsi i := by
      have := A1.H_psi_nonneg i; positivity
    have hHF_sub : (2 : ℝ) ^ (A1.p - 1) * A1.HPsi i * (‖x‖ ^ A1.p + α_i ^ A1.p) = H_F - H_f := by
      dsimp [H_F, α_i]
      rw [adaptiveStepHF_def]
      ring
    calc ⟪blockProj E i (gradient ψ (x + t • blockInject E i d)) -
            blockProj E i (gradient ψ x), d⟫_ℝ
        ≤ ‖blockProj E i (gradient ψ (x + t • blockInject E i d)) -
            blockProj E i (gradient ψ x)‖ * ‖d‖ := hcs
      _ ≤ ((2 : ℝ) ^ (A1.p - 1) * A1.HPsi i * (‖x‖ ^ A1.p + ‖d‖ ^ A1.p) * ‖d‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right hhess_b (norm_nonneg d)
      _ = ((2 : ℝ) ^ (A1.p - 1) * A1.HPsi i * (‖x‖ ^ A1.p + ‖d‖ ^ A1.p)) * ‖d‖ ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ (A1.p - 1) * A1.HPsi i * (‖x‖ ^ A1.p + α_i ^ A1.p)) * ‖d‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn) (sq_nonneg _)
      _ = (H_F - H_f) * ‖d‖ ^ 2 := by rw [hHF_sub]
  -- Combine all bounds
  have hinner_split :
      ⟪blockProj E i (gradient f x), d⟫_ℝ +
        ⟪blockProj E i (gradient ψ (x + t • blockInject E i d)), d⟫_ℝ =
      ⟪g_i, d⟫_ℝ +
        ⟪blockProj E i (gradient ψ (x + t • blockInject E i d)) - blockProj E i (gradient ψ x),
          d⟫_ℝ := by
    rw [hgrad_sum, inner_add_left, inner_sub_left]
    ring
  rw [hproj_diff]
  linarith

/-- **Lemma 1**: under `Assumption1`, if `x₀ ∈ Q`, `0 < eta_min`, and
`H_{f, U_{i_k}} ≥ (L_{i_k}(x_{k, i_k - 1}) + η_min) / 2` at every step, then the iterates
`(x_k)_{k ≥ 0}` of Algorithm CPGD satisfy
`f(x_{k+1}) + ψ(x_{k+1}) ≤ f(x_k) + ψ(x_k) - (η_min / 2) ‖x_{k+1} - x_k‖^2`. -/
theorem cpgdSeq_descent {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    (A1 : Assumption1 f ψ Q) {H_f_seq : ℕ → Fin N → ℝ} {x₀ : BlockVec E}
    (hx₀ : x₀ ∈ Optimization.productSet Q) {eta_min : ℝ} (heta : 0 < eta_min)
    (hHf : ∀ (k : ℕ) (i : Fin N),
      (A1.L i (cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)) + eta_min) / 2 ≤ H_f_seq k i)
    (k : ℕ) :
    let x := cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀
    f (x (k + 1)) + ψ (x (k + 1)) ≤ f (x k) + ψ (x k) - (eta_min / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
  intro x
  have hxk_mem : x k ∈ Optimization.productSet Q :=
    cpgdSeq_mem_productSet (f := f) (ψ := ψ)
      A1.Q_nonempty A1.Q_closed A1.Q_convex A1.p A1.HPsi H_f_seq hx₀ k
  have hinner_desc : ∀ m : ℕ, m ≤ N →
      let z := cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k m (x k)
      f z + ψ z ≤ f (x k) + ψ (x k) - (eta_min / 2) * ‖z - x k‖ ^ 2 := by
    intro m hm
    induction m with
    | zero =>
        simp
    | succ m ih =>
        have hm_lt : m < N := Nat.lt_of_succ_le hm
        let i : Fin N := ⟨m, hm_lt⟩
        let z_m := cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k m (x k)
        let z_succ := cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k (m + 1) (x k)
        have hz_succ_eq : z_succ = cpgdBlockUpdate f ψ Q A1.p A1.HPsi i (H_f_seq k i) z_m :=
          cpgdInnerState_succ_of_lt f ψ Q A1.p A1.HPsi H_f_seq k hm_lt (x k)
        have hzm_mem : z_m ∈ Optimization.productSet Q :=
          cpgdInnerState_mem_productSet (f := f) (ψ := ψ) A1.Q_nonempty A1.Q_closed A1.Q_convex
            A1.p A1.HPsi H_f_seq k m hxk_mem
        have hHf_step := hHf k i
        have hHf_strict : A1.L i z_m / 2 < H_f_seq k i := by linarith
        have hblk := cpgdBlockUpdate_descent A1 i hzm_mem hHf_strict
        rw [← hz_succ_eq] at hblk
        -- Orthogonality of `z_m - x_k` and `z_succ - z_m`
        set d_m := blockProj E i z_succ - blockProj E i z_m
        have hz_diff : z_succ - x k = (z_m - x k) + blockInject E i d_m := by
          have hstep : z_succ = z_m + blockInject E i d_m := by
            rw [hz_succ_eq]
            dsimp only [d_m]
            rw [hz_succ_eq]
            exact cpgdBlockUpdate_eq_add_blockInject f ψ Q A1.p A1.HPsi i (H_f_seq k i) z_m
          rw [hstep]; abel
        have hzm_coord : blockProj E i (z_m - x k) = 0 := by
          rw [map_sub, sub_eq_zero, blockProj_apply, blockProj_apply]
          have happly := cpgdInnerState_apply_of_le (f := f) (ψ := ψ) (Q := Q)
            (p := A1.p) (H_psi := A1.HPsi) (H_f_seq := H_f_seq) (k := k) hm_lt.le (x k) i
          rw [happly, ite_eq_right (lt_irrefl m)]
        have horth : ⟪z_m - x k, blockInject E i d_m⟫_ℝ = 0 := by
          rw [inner_blockInject_right, hzm_coord, inner_zero_left]
        have hnorm_pyth : ‖z_succ - x k‖ ^ 2 = ‖z_m - x k‖ ^ 2 + ‖d_m‖ ^ 2 := by
          rw [hz_diff, norm_add_sq_real, horth, norm_blockInject]
          ring
        have hmargin : eta_min / 2 ≤ H_f_seq k i - A1.L i z_m / 2 := by linarith
        have hquad_le : (eta_min / 2) * ‖d_m‖ ^ 2 ≤
            (H_f_seq k i - A1.L i z_m / 2) * ‖d_m‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmargin (sq_nonneg _)
        have hstep_cost : (eta_min / 2) * ‖z_succ - x k‖ ^ 2 =
            (eta_min / 2) * ‖z_m - x k‖ ^ 2 + (eta_min / 2) * ‖d_m‖ ^ 2 := by
          rw [hnorm_pyth]; ring
        have hih := ih hm_lt.le
        dsimp only [z_m, z_succ, d_m] at hblk hstep_cost hquad_le hih ⊢
        linarith
  have hN := hinner_desc N le_rfl
  dsimp only [x] at hN ⊢
  rw [cpgdSeq_succ, cpgdStep_def]
  exact hN

/-- Extended-real `compositeObj` version of **Lemma 1**:
`F(x_{k+1}) ≤ F(x_k) - ((η_min / 2) ‖x_{k+1} - x_k‖^2 : EReal)`. -/
theorem compositeObj_cpgdSeq_descent {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    (A1 : Assumption1 f ψ Q) {H_f_seq : ℕ → Fin N → ℝ} {x₀ : BlockVec E}
    (hx₀ : x₀ ∈ Optimization.productSet Q) {eta_min : ℝ} (heta : 0 < eta_min)
    (hHf : ∀ (k : ℕ) (i : Fin N),
      (A1.L i (cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)) + eta_min) / 2 ≤ H_f_seq k i)
    (k : ℕ) :
    let x := cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀
    compositeObj f ψ Q (x (k + 1)) ≤
      compositeObj f ψ Q (x k) - (((eta_min / 2) * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) := by
  intro x
  have hxk := cpgdSeq_mem_productSet (f := f) (ψ := ψ)
    A1.Q_nonempty A1.Q_closed A1.Q_convex A1.p A1.HPsi H_f_seq hx₀ k
  have hxk1 := cpgdSeq_mem_productSet (f := f) (ψ := ψ)
    A1.Q_nonempty A1.Q_closed A1.Q_convex A1.p A1.HPsi H_f_seq hx₀ (k + 1)
  rw [compositeObj_of_mem hxk, compositeObj_of_mem hxk1, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact cpgdSeq_descent A1 hx₀ heta hHf k

end DescentLemma1

/-! ### Assumption 2, Subdifferential Separability, and Lemma 2 -/

section SubdiffAndLemma2

/-- **Assumption 2** for a CPGD iterate sequence `(x_k)_{k ≥ 0}`:
- `A.5`: `(x_k)_{k ≥ 0}` is bounded (`‖x_k‖ ≤ R`), `L_{i_k}(x_{k, i_k - 1}) ≤ LMax`, and
  `H_{f, U_{i_k}} ≤ H_{f,\max}`;
- `A.6`: the full gradient `∇ f` is Lipschitz continuous on every bounded subset of `BlockVec E`. -/
structure Assumption2 {N : ℕ} {E : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    (A1 : Assumption1 f ψ Q) (H_f_seq : ℕ → Fin N → ℝ) (x₀ : BlockVec E) where
  /-- Uniform norm bound `R > 0` on the iterate sequence (`A.5`). -/
  R : ℝ
  /-- Positivity of `R`. -/
  R_pos : 0 < R
  /-- Boundedness of the sequence `(x_k)_{k ≥ 0}` (`A.5`). -/
  seq_norm_le : ∀ k : ℕ, ‖cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k‖ ≤ R
  /-- Uniform upper bound `LMax > 0` on block Lipschitz constants (`A.5`). -/
  LMax : ℝ
  /-- Positivity of `LMax`. -/
  L_max_pos : 0 < LMax
  /-- Uniform bound `L_{i_k}(x_{k, i_k - 1}) ≤ LMax` (`A.5`). -/
  L_le_max : ∀ (k : ℕ) (i : Fin N),
    A1.L i (cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
      (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)) ≤ LMax
  /-- Uniform upper bound `H_{f,\max} > 0` on proximal parameters (`A.5`). -/
  HfMax : ℝ
  /-- Positivity of `H_{f,\max}`. -/
  H_f_max_pos : 0 < HfMax
  /-- Uniform bound `H_{f, U_{i_k}} ≤ H_{f,\max}` (`A.5`). -/
  H_f_le_max : ∀ (k : ℕ) (i : Fin N), H_f_seq k i ≤ HfMax
  /-- Local Lipschitz continuity of `∇ f` on bounded subsets of `BlockVec E` (`A.6`). -/
  grad_f_lipschitzOn_bounded : ∀ B : Set (BlockVec E), Bornology.IsBounded B →
    ∃ L : ℝ≥0, LipschitzOnWith L (gradient f) B

section IndicatorSum

private lemma finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι)
    {φ : ι → EReal} (hnotbot : ∀ i ∈ s, φ i ≠ ⊥) :
    ∑ i ∈ s, φ i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
      rw [Finset.sum_insert hb]
      exact EReal.add_ne_bot_iff.mpr
        ⟨hnotbot b (Finset.mem_insert_self b t),
          ih fun j hj ↦ hnotbot j (Finset.mem_insert_of_mem hj)⟩

private lemma finset_sum_ereal_eq_top_of_mem {ι : Type*} (s : Finset ι)
    {φ : ι → EReal} (hnotbot : ∀ i ∈ s, φ i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : φ i₀ = ⊤) :
    ∑ i ∈ s, φ i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty i₀ hi₀)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      rcases Finset.mem_insert.mp hi₀ with rfl | hi₀'
      · rw [htop]
        exact EReal.top_add_of_ne_bot
          (finset_sum_ereal_ne_bot s fun j hj ↦ hnotbot j (Finset.mem_insert_of_mem hj))
      · have hsum_top := ih (fun j hj ↦ hnotbot j (Finset.mem_insert_of_mem hj)) hi₀'
        rw [hsum_top]
        exact EReal.add_top_of_ne_bot (hnotbot a (Finset.mem_insert_self a s))

private lemma erealIndicator_productSet_eq_sum_charIndicator {N : ℕ} {E : Fin N → Type*}
    (Q : ∀ i : Fin N, Set (E i)) (y : BlockVec E) :
    Optimization.erealIndicator (Optimization.productSet Q) y =
      ∑ i : Fin N, VariationalAnalysis.charIndicator (Q i) (y.ofLp i) := by
  by_cases hy : y ∈ Optimization.productSet Q
  · rw [Optimization.erealIndicator_of_mem hy]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact VariationalAnalysis.charIndicator_of_mem (hy i)
  · rw [Optimization.erealIndicator_of_notMem hy]
    simp only [Optimization.mem_productSet_iff, not_forall] at hy
    rcases hy with ⟨i₀, hi₀⟩
    symm
    exact finset_sum_ereal_eq_top_of_mem Finset.univ
      (fun i _ ↦ VariationalAnalysis.charIndicator_ne_bot (Q i) (y.ofLp i))
      (Finset.mem_univ i₀) (VariationalAnalysis.charIndicator_of_notMem hi₀)

end IndicatorSum

section GeneralHilbert

variable {N : ℕ} {E : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- **Subdifferential sum/separability on `BlockVec E`**: if `f` and `ψ` are differentiable with
`fderiv ℝ (fun z ↦ f z + ψ z)` continuous at `x ∈ Q`, and `g_i i ∈ normalCone (Q i) (x.ofLp i)`
for every convex `Q i`, then the continuous linear functional corresponding to
`∇(f + ψ)(x) + ∑ i, U_i g_i` belongs to
`VariationalAnalysis.limitingSubdiff (compositeObj f ψ Q) x`. -/
theorem mem_limitingSubdiff_compositeObj_of_normalCone {f ψ : BlockVec E → ℝ}
    {Q : ∀ i : Fin N, Set (E i)} (hf : Differentiable ℝ f) (hpsi : Differentiable ℝ ψ)
    (hconv : ∀ i, Convex ℝ (Q i)) {x : BlockVec E} (hx : x ∈ Optimization.productSet Q)
    (hcont : ContinuousAt (fderiv ℝ (fun z ↦ f z + ψ z)) x)
    {g_i : ∀ i : Fin N, E i} (hg : ∀ i : Fin N, ∀ y_i ∈ Q i, ⟪g_i i, y_i - x.ofLp i⟫_ℝ ≤ 0) :
    InnerProductSpace.toDual ℝ (BlockVec E)
      (gradient (fun z ↦ f z + ψ z) x + ∑ i : Fin N, blockInject E i (g_i i)) ∈
      VariationalAnalysis.limitingSubdiff (compositeObj f ψ Q) x := by
  -- 1. Each `toDual (g_i i)` belongs to `limitingSubdiff (charIndicator (Q i)) (x.ofLp i)`
  have hcomp_i : ∀ i : Fin N,
      InnerProductSpace.toDual ℝ (E i) (g_i i) ∈
        VariationalAnalysis.limitingSubdiff
          (VariationalAnalysis.charIndicator (Q i)) (x.ofLp i) := by
    intro i
    rw [VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone (hx i)]
    refine VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone (Q i) (x.ofLp i) ?_
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (hconv i) (hx i)]
    intro y_i hy_i
    exact hg i y_i hy_i
  -- 2. Sum over `i : Fin N` on the raw Pi space `∀ i, E i`
  have hpi := VariationalAnalysis.mem_limitingSubdiff_sum_pi hcomp_i
  -- 3. Pull back along `PiLp.continuousLinearEquiv 2 ℝ E : BlockVec E ≃L[ℝ] (∀ i, E i)`
  let e : BlockVec E ≃L[ℝ] (∀ i, E i) := PiLp.continuousLinearEquiv 2 ℝ E
  have hpull := (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e).2 hpi
  have hcomp_eq :
      ((fun y : ∀ i, E i ↦ ∑ i : Fin N, VariationalAnalysis.charIndicator (Q i) (y i)) ∘ e) =
        Optimization.erealIndicator (Optimization.productSet Q) := by
    ext y
    exact (erealIndicator_productSet_eq_sum_charIndicator Q y).symm
  rw [hcomp_eq] at hpull
  -- 4. Identify the pulled-back linear functional with `toDual (∑ i, blockInject E i (g_i i))`
  have hlin_eq :
      (∑ i : Fin N, (InnerProductSpace.toDual ℝ (E i) (g_i i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)).comp (e : BlockVec E →L[ℝ] ∀ i, E i) =
        InnerProductSpace.toDual ℝ (BlockVec E) (∑ i : Fin N, blockInject E i (g_i i)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.proj_apply]
    change (∑ i : Fin N, ⟪g_i i, v.ofLp i⟫_ℝ) = ⟪∑ i : Fin N, blockInject E i (g_i i), v⟫_ℝ
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← blockProj_apply E i v]
    exact (inner_blockInject_left E i (g_i i) v).symm
  rw [hlin_eq] at hpull
  -- 5. Add the smooth term `h(z) = f(z) + ψ(z)`
  let h : BlockVec E → ℝ := fun z ↦ f z + ψ z
  have hh_diff : Differentiable ℝ h := hf.add hpsi
  have hh_fderiv : HasFDerivAt h
      (InnerProductSpace.toDual ℝ (BlockVec E) (gradient h x)) x :=
    (hh_diff x).hasGradientAt
  have hfun_eq : compositeObj f ψ Q =
      fun y ↦ Optimization.erealIndicator (Optimization.productSet Q) y + (h y : EReal) := by
    ext y
    rw [compositeObj_def, add_comm]
  rw [hfun_eq, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt
    hh_fderiv (Eventually.of_forall fun y ↦ hh_diff y) hcont]
  have hsub_eq :
      InnerProductSpace.toDual ℝ (BlockVec E)
          (gradient h x + ∑ i : Fin N, blockInject E i (g_i i)) -
        InnerProductSpace.toDual ℝ (BlockVec E) (gradient h x) =
      InnerProductSpace.toDual ℝ (BlockVec E) (∑ i : Fin N, blockInject E i (g_i i)) := by
    rw [map_add, add_sub_cancel_left]
  rwa [hsub_eq]

/-- Uniform bound `‖x_{k, i}‖ ≤ 2 * R` on all inner CPGD states under `Assumption2`. -/
theorem norm_cpgdInnerState_le_two_mul_R {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    {A1 : Assumption1 f ψ Q} {H_f_seq : ℕ → Fin N → ℝ} {x₀ : BlockVec E}
    (A2 : Assumption2 A1 H_f_seq x₀) (k : ℕ) (i : Fin N) :
    ‖cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
      (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)‖ ≤ 2 * A2.R := by
  let x_k := cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k
  let x_k1 := cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ (k + 1)
  let x_ki := cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1 x_k
  have hsq : ‖x_ki‖ ^ 2 ≤ (2 * A2.R) ^ 2 := by
    rw [norm_sq_eq_sum_blocks E x_ki]
    have hcoord : ∀ j : Fin N,
        ‖blockProj E j x_ki‖ ^ 2 ≤ ‖blockProj E j x_k1‖ ^ 2 + ‖blockProj E j x_k‖ ^ 2 := by
      intro j
      rw [blockProj_apply, blockProj_apply, blockProj_apply]
      have happly := cpgdInnerState_apply_of_le (f := f) (ψ := ψ) (Q := Q)
        (p := A1.p) (H_psi := A1.HPsi) (H_f_seq := H_f_seq) (k := k) (Nat.le_of_lt i.2) x_k j
      dsimp only [x_ki, x_k1, x_k] at happly ⊢
      rw [happly, cpgdSeq_succ]
      split_ifs
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    calc ∑ j : Fin N, ‖blockProj E j x_ki‖ ^ 2
        ≤ ∑ j : Fin N, (‖blockProj E j x_k1‖ ^ 2 + ‖blockProj E j x_k‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (∑ j : Fin N, ‖blockProj E j x_k1‖ ^ 2) + (∑ j : Fin N, ‖blockProj E j x_k‖ ^ 2) :=
          Finset.sum_add_distrib
      _ = ‖x_k1‖ ^ 2 + ‖x_k‖ ^ 2 := by
          rw [← norm_sq_eq_sum_blocks E x_k1, ← norm_sq_eq_sum_blocks E x_k]
      _ ≤ A2.R ^ 2 + A2.R ^ 2 :=
          add_le_add
            (pow_le_pow_left₀ (norm_nonneg _) (A2.seq_norm_le (k + 1)) 2)
            (pow_le_pow_left₀ (norm_nonneg _) (A2.seq_norm_le k) 2)
      _ ≤ (2 * A2.R) ^ 2 := by nlinarith [A2.R_pos]
  nlinarith [norm_nonneg x_ki, A2.R_pos]

/-- Finiteness and positivity of `H_{F,\max}` under `Assumption2` whenever
`‖∇(f + ψ)(y)‖` is bounded along the inner iterates. -/
theorem exists_HF_max_of_assumption2 {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    {A1 : Assumption1 f ψ Q} {H_f_seq : ℕ → Fin N → ℝ} {x₀ : BlockVec E}
    (A2 : Assumption2 A1 H_f_seq x₀) {eta_min : ℝ} (heta : 0 < eta_min)
    (hHf_low : ∀ (k : ℕ) (i : Fin N),
      (A1.L i (cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)) + eta_min) / 2 ≤ H_f_seq k i)
    {G_max : ℝ} (hG_nonneg : 0 ≤ G_max)
    (hG : ∀ (k : ℕ) (i : Fin N),
      ‖blockProj E i (gradient (fun z ↦ f z + ψ z)
        (cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
          (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)))‖ ≤ G_max) :
    ∃ H_F_max > 0, ∀ (k : ℕ) (i : Fin N),
      let x_ki := cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)
      adaptiveStepHF A1.p (A1.HPsi i) ‖x_ki‖ (H_f_seq k i)
        ‖blockProj E i (gradient (fun z ↦ f z + ψ z) x_ki)‖ ≤ H_F_max := by
  let H_psi_max : ℝ := ∑ i : Fin N, A1.HPsi i
  have hHpsi_max_nn : 0 ≤ H_psi_max := Finset.sum_nonneg fun i _ ↦ A1.H_psi_nonneg i
  let alpha_max : ℝ := G_max / (eta_min / 2)
  have halpha_max_nn : 0 ≤ alpha_max := div_nonneg hG_nonneg (half_pos heta).le
  let H_F_max : ℝ :=
    (2 : ℝ) ^ (A1.p - 1) * H_psi_max * (2 * A2.R) ^ A1.p +
      (2 : ℝ) ^ (A1.p - 1) * H_psi_max * alpha_max ^ A1.p + A2.HfMax
  have hHF_max_pos : 0 < H_F_max := by
    dsimp [H_F_max]
    have := A2.R_pos
    have := A2.H_f_max_pos
    positivity
  refine ⟨H_F_max, hHF_max_pos, fun k i ↦ ?_⟩
  intro x_ki
  have hHpsi_le : A1.HPsi i ≤ H_psi_max :=
    Finset.single_le_sum (fun j _ ↦ A1.H_psi_nonneg j) (Finset.mem_univ i)
  have hr_le : ‖x_ki‖ ≤ 2 * A2.R := norm_cpgdInnerState_le_two_mul_R A2 k i
  have hHf_ge : eta_min / 2 ≤ H_f_seq k i := by
    have := A1.L_nonneg i x_ki
    linarith [hHf_low k i]
  have hHf_pos : 0 < H_f_seq k i := lt_of_lt_of_le (half_pos heta) hHf_ge
  have halpha_le :
      adaptiveStepAlpha A1.p (A1.HPsi i) ‖x_ki‖ (H_f_seq k i)
        ‖blockProj E i (gradient (fun z ↦ f z + ψ z) x_ki)‖ ≤ alpha_max := by
    calc adaptiveStepAlpha A1.p (A1.HPsi i) ‖x_ki‖ (H_f_seq k i)
          ‖blockProj E i (gradient (fun z ↦ f z + ψ z) x_ki)‖
        ≤ ‖blockProj E i (gradient (fun z ↦ f z + ψ z) x_ki)‖ / H_f_seq k i :=
          adaptiveStepAlpha_le_div A1.p (A1.H_psi_nonneg i) (norm_nonneg _) hHf_pos (norm_nonneg _)
      _ ≤ G_max / (eta_min / 2) :=
          div_le_div₀ hG_nonneg (hG k i) (half_pos heta) hHf_ge
  have halpha_nn : 0 ≤ adaptiveStepAlpha A1.p (A1.HPsi i) ‖x_ki‖ (H_f_seq k i)
      ‖blockProj E i (gradient (fun z ↦ f z + ψ z) x_ki)‖ :=
    adaptiveStepAlpha_nonneg A1.p (A1.H_psi_nonneg i) (norm_nonneg _) hHf_pos (norm_nonneg _)
  rw [adaptiveStepHF_def]
  have := A2.R_pos
  have := A1.H_psi_nonneg i
  have h1 : (2 : ℝ) ^ (A1.p - 1) * A1.HPsi i * ‖x_ki‖ ^ A1.p ≤
      (2 : ℝ) ^ (A1.p - 1) * H_psi_max * (2 * A2.R) ^ A1.p := by gcongr
  have h2 : (2 : ℝ) ^ (A1.p - 1) * A1.HPsi i *
      adaptiveStepAlpha A1.p (A1.HPsi i) ‖x_ki‖ (H_f_seq k i)
        ‖blockProj E i (gradient (fun z ↦ f z + ψ z) x_ki)‖ ^ A1.p ≤
      (2 : ℝ) ^ (A1.p - 1) * H_psi_max * alpha_max ^ A1.p := by gcongr
  have h3 := A2.H_f_le_max k i
  simp only [blockProj_apply] at h1 h2 ⊢
  dsimp [H_F_max]
  linarith

/-- **Lemma 2** (`RCD_matrix_fact_cdc22_vers2.tex:316-323`, corrected with `2 H_{F,\max}^2`):
under `Assumption1` and `Assumption2`, if `L ≥ 0` is a Lipschitz constant for `∇ f` on
`closedBall 0 (2 R)`, `L_{ψ,\max} ≥ 0` bounds `‖U_i^T ∇^2 ψ(y)‖` on `closedBall 0 (2 R)`, and
`H_{F,\max} ≥ 0` bounds `H_{F_{i_k}^k}`, then for
`C = 4 N L^2 + 4 N L_{ψ,\max}^2 + 2 H_{F,\max}^2` and all `k : ℕ`,
`S_F(x_{k+1})^2 ≤ C ‖x_{k+1} - x_k‖^2`. -/
theorem subdiffDist_sq_le_of_assumption2 {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    (A1 : Assumption1 f ψ Q) {H_f_seq : ℕ → Fin N → ℝ} {x₀ : BlockVec E}
    (hx₀ : x₀ ∈ Optimization.productSet Q) (A2 : Assumption2 A1 H_f_seq x₀)
    (hHf_pos : ∀ (k : ℕ) (i : Fin N), 0 < H_f_seq k i)
    {L : ℝ≥0} (hL : LipschitzOnWith L (gradient f) (Metric.closedBall 0 (2 * A2.R)))
    {L_psi_max : ℝ} (hLpsi_nn : 0 ≤ L_psi_max)
    (hLpsi : ∀ (i : Fin N) (y : BlockVec E), y ∈ Metric.closedBall 0 (2 * A2.R) →
      ∀ v : BlockVec E, ‖blockProj E i (fderiv ℝ (gradient ψ) y v)‖ ≤ L_psi_max * ‖v‖)
    {H_F_max : ℝ}
    (hHF_max : ∀ (k : ℕ) (i : Fin N),
      let x_ki := cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)
      adaptiveStepHF A1.p (A1.HPsi i) ‖x_ki‖ (H_f_seq k i)
        ‖blockProj E i (gradient (fun z ↦ f z + ψ z) x_ki)‖ ≤ H_F_max)
    (k : ℕ) :
    let x := cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀
    let C := 4 * (N : ℝ) * (L : ℝ) ^ 2 + 4 * (N : ℝ) * L_psi_max ^ 2 + 2 * H_F_max ^ 2
    subdiffDist (compositeObj f ψ Q) (x (k + 1)) ^ 2 ≤ C * ‖x (k + 1) - x k‖ ^ 2 := by
  intro x C
  have hxk1_mem : x (k + 1) ∈ Optimization.productSet Q :=
    cpgdSeq_mem_productSet (f := f) (ψ := ψ)
      A1.Q_nonempty A1.Q_closed A1.Q_convex A1.p A1.HPsi H_f_seq hx₀ (k + 1)
  have hpsi_diff : Differentiable ℝ ψ := A1.psi_contDiff.differentiable (by decide)
  -- Continuity of `fderiv ℝ (f + ψ)` at `x (k + 1)`
  have hcont_fderiv : ContinuousAt (fderiv ℝ (fun z ↦ f z + ψ z)) (x (k + 1)) := by
    obtain ⟨L_ball, hL_ball⟩ :=
      A2.grad_f_lipschitzOn_bounded (Metric.ball (x (k + 1)) 1) Metric.isBounded_ball
    have hgrad_f_cont : ContinuousAt (gradient f) (x (k + 1)) :=
      hL_ball.continuousOn.continuousAt (Metric.ball_mem_nhds _ zero_lt_one)
    have hgrad_psi_cont : ContinuousAt (gradient ψ) (x (k + 1)) :=
      (contDiff_one_gradient A1.psi_contDiff).continuous.continuousAt
    have hsum_eq : fderiv ℝ (fun z ↦ f z + ψ z) =
        fun z ↦ InnerProductSpace.toDual ℝ (BlockVec E) (gradient f z + gradient ψ z) := by
      ext z
      have hfg : HasFDerivAt (fun w ↦ f w + ψ w)
          (InnerProductSpace.toDual ℝ (BlockVec E) (gradient (fun w ↦ f w + ψ w) z)) z :=
        ((A1.f_diff z).add (hpsi_diff z)).hasGradientAt
      rw [HasFDerivAt.fderiv hfg, gradient_add_apply (A1.f_diff z) (hpsi_diff z)]
    rw [hsum_eq]
    exact ((InnerProductSpace.toDual ℝ (BlockVec E)).continuous.continuousAt).comp
      (hgrad_f_cont.add hgrad_psi_cont)
  -- Define normal-cone multipliers `φ_i` at `x (k + 1)` from optimality of block subproblem `i`
  let x_ki : Fin N → BlockVec E := fun i ↦
    cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1 (x k)
  let g_ki : ∀ i : Fin N, E i := fun i ↦
    blockProj E i (gradient (fun z ↦ f z + ψ z) (x_ki i))
  let H_F_ki : Fin N → ℝ := fun i ↦
    adaptiveStepHF A1.p (A1.HPsi i) ‖x_ki i‖ (H_f_seq k i) ‖g_ki i‖
  let xbar_ki : ∀ i : Fin N, E i := fun i ↦
    blockProj E i (x_ki i) - (1 / H_F_ki i) • g_ki i
  let d_ki : ∀ i : Fin N, E i := fun i ↦
    blockProj E i (x (k + 1)) - blockProj E i (x_ki i)
  let φ_i : ∀ i : Fin N, E i := fun i ↦ -g_ki i - H_F_ki i • d_ki i
  have hproj_next : ∀ i : Fin N,
      blockProj E i (x (k + 1)) = Optimization.metricProj (Q i) (xbar_ki i) := by
    intro i
    rw [blockProj_apply]
    have h1 := cpgdInnerState_apply_of_le (f := f) (ψ := ψ) (Q := Q)
      (p := A1.p) (H_psi := A1.HPsi) (H_f_seq := H_f_seq) (k := k) (Nat.succ_le_of_lt i.2) (x k) i
    rw [ite_eq_left (Nat.lt_succ_self i.1), ← cpgdSeq_succ] at h1
    rw [← h1, cpgdInnerState_succ_of_lt f ψ Q A1.p A1.HPsi H_f_seq k i.2 (x k),
      cpgdBlockUpdate_def]
    simp [xbar_ki, H_F_ki, g_ki, x_ki]
  have hd_eq_step : ∀ i : Fin N, d_ki i = blockProj E i (x (k + 1) - x k) := by
    intro i
    rw [map_sub]
    dsimp only [d_ki]
    congr 1
    rw [blockProj_apply, blockProj_apply]
    have h1 := cpgdInnerState_apply_of_le (f := f) (ψ := ψ) (Q := Q)
      (p := A1.p) (H_psi := A1.HPsi) (H_f_seq := H_f_seq) (k := k) (Nat.le_of_lt i.2) (x k) i
    dsimp only [x_ki]
    rw [h1, ite_eq_right (lt_irrefl i.1)]
  have hφ_normal : ∀ (i : Fin N), ∀ y_i ∈ Q i, ⟪φ_i i, y_i - (x (k + 1)).ofLp i⟫_ℝ ≤ 0 := by
    intro i y_i hy_i
    have hHF_i_pos : 0 < H_F_ki i :=
      adaptiveStepHF_pos A1.p (A1.H_psi_nonneg i) (norm_nonneg _) (hHf_pos k i) (norm_nonneg _)
    have hobtuse : ⟪xbar_ki i - Optimization.metricProj (Q i) (xbar_ki i),
        y_i - Optimization.metricProj (Q i) (xbar_ki i)⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero (A1.Q_nonempty i) (A1.Q_closed i)
        (A1.Q_convex i) (xbar_ki i) hy_i
    rw [← hproj_next i] at hobtuse
    rw [← blockProj_apply E i (x (k + 1))]
    have hvec : xbar_ki i - blockProj E i (x (k + 1)) = (1 / H_F_ki i) • φ_i i := by
      have hcancel : (1 / H_F_ki i) * H_F_ki i = 1 := one_div_mul_cancel hHF_i_pos.ne'
      dsimp [xbar_ki, φ_i, d_ki]
      rw [smul_sub, smul_neg, ← mul_smul, hcancel, one_smul]
      abel
    rw [hvec, real_inner_smul_left] at hobtuse
    have hmul := mul_le_mul_of_nonneg_left hobtuse hHF_i_pos.le
    rw [← mul_assoc, mul_one_div_cancel hHF_i_pos.ne', one_mul, mul_zero] at hmul
    exact hmul
  -- Construct `ξ ∈ limitingSubdiff (compositeObj f ψ Q) (x (k + 1))`
  let ξ_vec : BlockVec E :=
    gradient (fun z ↦ f z + ψ z) (x (k + 1)) + ∑ i : Fin N, blockInject E i (φ_i i)
  let ξ : BlockVec E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (BlockVec E) ξ_vec
  have hξ_mem : ξ ∈ VariationalAnalysis.limitingSubdiff (compositeObj f ψ Q) (x (k + 1)) :=
    mem_limitingSubdiff_compositeObj_of_normalCone A1.f_diff hpsi_diff A1.Q_convex
      hxk1_mem hcont_fderiv hφ_normal
  have hsubdist_le : subdiffDist (compositeObj f ψ Q) (x (k + 1)) ^ 2 ≤ ‖ξ_vec‖ ^ 2 := by
    have h1 := subdiffDist_le_norm_of_mem hξ_mem
    have h2 : ‖ξ‖ = ‖ξ_vec‖ := (InnerProductSpace.toDual ℝ (BlockVec E)).norm_map ξ_vec
    rw [h2] at h1
    exact pow_le_pow_left₀ (subdiffDist_nonneg _ _) h1 2
  -- Geometric bounds on `x_{k+1} - x_{k, i}` and segment `[x_{k, i}, x_{k+1}]`
  have hxk1_ball : x (k + 1) ∈ Metric.closedBall (0 : BlockVec E) (2 * A2.R) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [A2.seq_norm_le (k + 1), A2.R_pos]
  have hxki_ball : ∀ i : Fin N, x_ki i ∈ Metric.closedBall (0 : BlockVec E) (2 * A2.R) := by
    intro i
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_cpgdInnerState_le_two_mul_R A2 k i
  have hdiff_le : ∀ i : Fin N, ‖x (k + 1) - x_ki i‖ ≤ ‖x (k + 1) - x k‖ := by
    intro i
    have hsq : ‖x (k + 1) - x_ki i‖ ^ 2 ≤ ‖x (k + 1) - x k‖ ^ 2 := by
      rw [norm_sq_eq_sum_blocks E (x (k + 1) - x_ki i),
        norm_sq_eq_sum_blocks E (x (k + 1) - x k)]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [blockProj_apply, blockProj_apply, PiLp.sub_apply, PiLp.sub_apply]
      have happly := cpgdInnerState_apply_of_le (f := f) (ψ := ψ) (Q := Q)
        (p := A1.p) (H_psi := A1.HPsi) (H_f_seq := H_f_seq) (k := k) (Nat.le_of_lt i.2) (x k) j
      dsimp only [x_ki, x] at happly ⊢
      rw [happly, cpgdSeq_succ]
      split_ifs
      · simp
      · exact le_rfl
    nlinarith [norm_nonneg (x (k + 1) - x_ki i), norm_nonneg (x (k + 1) - x k)]
  -- Blockwise bound on `‖blockProj E i ξ_vec‖ ^ 2`
  have hblock_bound : ∀ i : Fin N,
      ‖blockProj E i ξ_vec‖ ^ 2 ≤
        4 * (L : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 +
          4 * L_psi_max ^ 2 * ‖x (k + 1) - x k‖ ^ 2 +
          2 * H_F_max ^ 2 * ‖d_ki i‖ ^ 2 := by
    intro i
    have hproj_ξ : blockProj E i ξ_vec =
        (blockProj E i (gradient f (x (k + 1))) - blockProj E i (gradient f (x_ki i))) +
          (blockProj E i (gradient ψ (x (k + 1))) - blockProj E i (gradient ψ (x_ki i))) -
          H_F_ki i • d_ki i := by
      dsimp only [ξ_vec]
      rw [map_add, map_sum, Finset.sum_eq_single i]
      · rw [blockProj_blockInject_same]
        dsimp only [φ_i, g_ki]
        rw [gradient_add_apply (A1.f_diff _) (hpsi_diff _),
          gradient_add_apply (A1.f_diff _) (hpsi_diff _), map_add, map_add]
        abel
      · intro j _ hj; exact blockProj_blockInject_of_ne E hj.symm (φ_i j)
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    -- Bound on `f` gradient increment
    have hf_inc :
        ‖blockProj E i (gradient f (x (k + 1))) - blockProj E i (gradient f (x_ki i))‖ ≤
          (L : ℝ) * ‖x (k + 1) - x k‖ := by
      rw [← map_sub, blockProj_apply]
      have hproj1 : ‖(gradient f (x (k + 1)) - gradient f (x_ki i)).ofLp i‖ ≤
          ‖gradient f (x (k + 1)) - gradient f (x_ki i)‖ :=
        PiLp.norm_apply_le (gradient f (x (k + 1)) - gradient f (x_ki i)) i
      have hlip_i := hL.dist_le_mul (x (k + 1)) hxk1_ball (x_ki i) (hxki_ball i)
      rw [dist_eq_norm, dist_eq_norm] at hlip_i
      exact hproj1.trans (hlip_i.trans (mul_le_mul_of_nonneg_left (hdiff_le i) L.coe_nonneg))
    -- Bound on `ψ` gradient increment via mean value inequality on `[0, 1]`
    have hpsi_inc :
        ‖blockProj E i (gradient ψ (x (k + 1))) - blockProj E i (gradient ψ (x_ki i))‖ ≤
          L_psi_max * ‖x (k + 1) - x k‖ := by
      let γ : ℝ → E i := fun s ↦
        blockProj E i (gradient ψ (x_ki i + s • (x (k + 1) - x_ki i)))
      have hgrad_diff : Differentiable ℝ (gradient ψ) :=
        (contDiff_one_gradient A1.psi_contDiff).differentiable one_ne_zero
      have hγ_deriv : ∀ s : ℝ,
          HasDerivAt γ
            (blockProj E i (fderiv ℝ (gradient ψ)
              (x_ki i + s • (x (k + 1) - x_ki i)) (x (k + 1) - x_ki i))) s := by
        intro s
        have hline : HasDerivAt (fun u : ℝ ↦ x_ki i + u • (x (k + 1) - x_ki i))
            (x (k + 1) - x_ki i) s := by
          simpa using ((hasDerivAt_id s).smul_const (x (k + 1) - x_ki i)).const_add (x_ki i)
        have hf :=
          (hgrad_diff (x_ki i + s • (x (k + 1) - x_ki i))).hasFDerivAt.comp_hasDerivAt s hline
        exact (blockProj E i).hasFDerivAt.comp_hasDerivAt s hf
      have hseg_bound : ∀ s ∈ Icc (0 : ℝ) 1,
          ‖blockProj E i (fderiv ℝ (gradient ψ)
            (x_ki i + s • (x (k + 1) - x_ki i)) (x (k + 1) - x_ki i))‖ ≤
            L_psi_max * ‖x (k + 1) - x_ki i‖ := by
        intro s hs
        have hmem_ball : x_ki i + s • (x (k + 1) - x_ki i) ∈
            Metric.closedBall (0 : BlockVec E) (2 * A2.R) := by
          have hconv_pt : x_ki i + s • (x (k + 1) - x_ki i) =
              (1 - s) • x_ki i + s • x (k + 1) := by
            rw [sub_smul, one_smul, smul_sub]; abel
          rw [hconv_pt]
          exact (convex_closedBall (0 : BlockVec E) (2 * A2.R))
            (hxki_ball i) hxk1_ball (sub_nonneg.2 hs.2) hs.1 (by ring)
        exact hLpsi i _ hmem_ball _
      have hmvi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hγ_deriv s).hasDerivWithinAt) hseg_bound (convex_Icc 0 1)
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      have hγ0 : γ 0 = blockProj E i (gradient ψ (x_ki i)) := by simp [γ]
      have hγ1 : γ 1 = blockProj E i (gradient ψ (x (k + 1))) := by simp [γ]
      rw [← hγ1, ← hγ0]
      have hdist1 : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
      rw [hdist1, mul_one] at hmvi
      exact hmvi.trans (mul_le_mul_of_nonneg_left (hdiff_le i) hLpsi_nn)
    -- Bound on `H_F_ki i • d_ki i`
    have hHF_i_pos : 0 < H_F_ki i :=
      adaptiveStepHF_pos A1.p (A1.H_psi_nonneg i) (norm_nonneg _) (hHf_pos k i) (norm_nonneg _)
    have hHF_i_le : H_F_ki i ≤ H_F_max := hHF_max k i
    have hstep_term : ‖H_F_ki i • d_ki i‖ ≤ H_F_max * ‖d_ki i‖ := by
      rw [norm_smul, Real.norm_of_nonneg hHF_i_pos.le]
      exact mul_le_mul_of_nonneg_right hHF_i_le (norm_nonneg _)
    -- Combine via `‖u + v - w‖^2 ≤ 4 ‖u‖^2 + 4 ‖v‖^2 + 2 ‖w‖^2`
    set u := blockProj E i (gradient f (x (k + 1))) - blockProj E i (gradient f (x_ki i))
    set v := blockProj E i (gradient ψ (x (k + 1))) - blockProj E i (gradient ψ (x_ki i))
    set w := H_F_ki i • d_ki i
    have hsq1 : ‖u + v - w‖ ^ 2 ≤ 2 * ‖u + v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      have htri : ‖u + v - w‖ ≤ ‖u + v‖ + ‖w‖ := norm_sub_le (u + v) w
      have h1 : ‖u + v - w‖ ^ 2 ≤ (‖u + v‖ + ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖u + v‖ - ‖w‖)]
    have hsq2 : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    have hu_sq : ‖u‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg u) hf_inc 2
      rwa [mul_pow] at this
    have hv_sq : ‖v‖ ^ 2 ≤ L_psi_max ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg v) hpsi_inc 2
      rwa [mul_pow] at this
    have hw_sq : ‖w‖ ^ 2 ≤ H_F_max ^ 2 * ‖d_ki i‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg w) hstep_term 2
      rwa [mul_pow] at this
    rw [hproj_ξ]
    linarith
  -- Sum over `i : Fin N`
  have hsum_d : ∑ i : Fin N, ‖d_ki i‖ ^ 2 = ‖x (k + 1) - x k‖ ^ 2 := by
    rw [norm_sq_eq_sum_blocks E (x (k + 1) - x k)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hd_eq_step i]
  have hnorm_ξ_sq : ‖ξ_vec‖ ^ 2 ≤ C * ‖x (k + 1) - x k‖ ^ 2 := by
    rw [norm_sq_eq_sum_blocks E ξ_vec]
    calc ∑ i : Fin N, ‖blockProj E i ξ_vec‖ ^ 2
        ≤ ∑ i : Fin N,
            (4 * (L : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 +
              4 * L_psi_max ^ 2 * ‖x (k + 1) - x k‖ ^ 2 +
              2 * H_F_max ^ 2 * ‖d_ki i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hblock_bound i
      _ = (∑ _i : Fin N, 4 * (L : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2) +
            (∑ _i : Fin N, 4 * L_psi_max ^ 2 * ‖x (k + 1) - x k‖ ^ 2) +
            2 * H_F_max ^ 2 * (∑ i : Fin N, ‖d_ki i‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (N : ℝ) * (4 * (L : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2) +
            (N : ℝ) * (4 * L_psi_max ^ 2 * ‖x (k + 1) - x k‖ ^ 2) +
            2 * H_F_max ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
          rw [hsum_d, Finset.sum_const, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      _ = C * ‖x (k + 1) - x k‖ ^ 2 := by dsimp [C]; ring
  exact hsubdist_le.trans hnorm_ξ_sq

end GeneralHilbert

end SubdiffAndLemma2

/-! ### Counterexample for the Unsquared Coefficient in Lemma 2 -/

section Lemma2Counterexample

/-- Single-block 1D space `Fin 1 → ℝ` for the Lemma 2 counterexample. -/
abbrev CounterexampleBlock : Fin 1 → Type := fun _ ↦ ℝ

/-- Linear objective `f(x) = x_0` for the Lemma 2 counterexample. -/
noncomputable def counterexampleF (x : BlockVec CounterexampleBlock) : ℝ := x.ofLp 0

/-- Zero smooth nonseparable term `ψ(x) = 0` for the Lemma 2 counterexample. -/
def counterexamplePsi (_ : BlockVec CounterexampleBlock) : ℝ := 0

/-- Unit interval constraint `Q_0 = [0, 1]` for the Lemma 2 counterexample. -/
def counterexampleQ (_ : Fin 1) : Set ℝ := Set.Icc (0 : ℝ) 1

/-- Constant proximal parameter `H_f = 3` for the Lemma 2 counterexample. -/
def counterexampleHfSeq (_ : ℕ) (_ : Fin 1) : ℝ := 3

/-- Starting point `x_0 = 1` for the Lemma 2 counterexample. -/
noncomputable def counterexampleX₀ : BlockVec CounterexampleBlock :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private lemma ce_gradient_f (x : BlockVec CounterexampleBlock) :
    gradient counterexampleF x = counterexampleX₀ := by
  have hg : HasGradientAt counterexampleF counterexampleX₀ x := by
    have hinner : counterexampleF =
        fun y : BlockVec CounterexampleBlock ↦ ⟪counterexampleX₀, y⟫_ℝ := by
      ext y
      simp [counterexampleF, counterexampleX₀, PiLp.inner_apply]
    rw [hinner]
    exact (InnerProductSpace.toDual ℝ (BlockVec CounterexampleBlock) counterexampleX₀).hasFDerivAt
  exact hg.gradient

private lemma ce_gradient_psi (x : BlockVec CounterexampleBlock) :
    gradient counterexamplePsi x = 0 := by
  have hg : HasGradientAt counterexamplePsi 0 x := by
    change HasFDerivAt (fun _ : BlockVec CounterexampleBlock ↦ (0 : ℝ))
      (InnerProductSpace.toDual ℝ (BlockVec CounterexampleBlock) 0) x
    rw [map_zero]
    exact hasFDerivAt_const (0 : ℝ) x
  exact hg.gradient

/-- `Assumption1` witness for the 1D Lemma 2 counterexample. -/
noncomputable def counterexampleAssumption1 :
    Assumption1 counterexampleF counterexamplePsi counterexampleQ where
  L := fun _ _ ↦ 0
  f_diff := fun x ↦ by
    have hinner : counterexampleF =
        fun y : BlockVec CounterexampleBlock ↦ ⟪counterexampleX₀, y⟫_ℝ := by
      ext y; simp [counterexampleF, counterexampleX₀, PiLp.inner_apply]
    rw [hinner]
    exact (InnerProductSpace.toDual ℝ (BlockVec CounterexampleBlock)
      counterexampleX₀).differentiableAt
  L_nonneg := fun _ _ ↦ le_rfl
  L_indep_block := fun _ _ _ ↦ rfl
  grad_f_block_lip := fun i x d ↦ by
    fin_cases i
    simp [ce_gradient_f]
  psi_contDiff := contDiff_const
  p := 1
  one_le_p := le_rfl
  HPsi := fun _ ↦ 0
  H_psi_nonneg := fun _ ↦ le_rfl
  hess_psi_bound := fun i y h ↦ by
    fin_cases i
    have hgrad_zero : gradient counterexamplePsi = 0 := funext ce_gradient_psi
    simp [hgrad_zero]
  Q_nonempty := fun _ ↦ ⟨0, left_mem_Icc.2 zero_le_one⟩
  Q_closed := fun _ ↦ isClosed_Icc
  Q_convex := fun _ ↦ convex_Icc 0 1
  FStar := 0
  exists_minimizer := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)),
    fun _ ↦ left_mem_Icc.2 zero_le_one,
    by simp [counterexampleF, counterexamplePsi],
    fun x hx ↦ by
      have hx0 := (hx 0).1
      simpa [counterexampleF, counterexamplePsi] using hx0⟩

private lemma ce_cpgdBlockUpdate (x : BlockVec CounterexampleBlock) :
    cpgdBlockUpdate counterexampleF counterexamplePsi counterexampleQ 1 (fun _ ↦ 0) 0 3 x =
      WithLp.toLp 2 (fun _ : Fin 1 ↦
        Optimization.metricProj (Set.Icc (0 : ℝ) 1) (x.ofLp 0 - 1 / 3)) := by
  rw [cpgdBlockUpdate_def]
  have hg : blockProj CounterexampleBlock 0
      (gradient (fun z ↦ counterexampleF z + counterexamplePsi z) x) = 1 := by
    have hpsi_diff : Differentiable ℝ counterexamplePsi := differentiable_const 0
    rw [gradient_add_apply (counterexampleAssumption1.f_diff x) (hpsi_diff x),
      ce_gradient_f, ce_gradient_psi, add_zero]
    simp [counterexampleX₀]
  have hnorm1 : (1 : ℝ) = ‖(1 : ℝ)‖ := by norm_num
  have hHF : adaptiveStepHF 1 0 ‖x‖ 3 (1 : ℝ) = 3 := by
    rw [hnorm1, adaptiveStepHF_def]
    ring
  ext j
  fin_cases j
  simp [hg, hHF, counterexampleQ]

private lemma ce_seq_closed_form (k : ℕ) :
    cpgdSeq counterexampleF counterexamplePsi counterexampleQ
      counterexampleAssumption1.p counterexampleAssumption1.HPsi
      counterexampleHfSeq counterexampleX₀ k =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ max (0 : ℝ) (1 - (k : ℝ) / 3)) := by
  induction k with
  | zero =>
      ext j; fin_cases j
      simp [counterexampleX₀]
  | succ k ih =>
      rw [cpgdSeq_succ, cpgdStep_def,
        cpgdInnerState_succ_of_lt counterexampleF counterexamplePsi counterexampleQ
          counterexampleAssumption1.p counterexampleAssumption1.HPsi counterexampleHfSeq
          k (m := 0) (by decide : 0 < 1),
        cpgdInnerState_zero, counterexampleHfSeq, ih]
      dsimp only [counterexampleAssumption1]
      have hfin0 : (⟨0, (by decide : 0 < 1)⟩ : Fin 1) = 0 := rfl
      rw [hfin0, ce_cpgdBlockUpdate]
      ext j; fin_cases j
      have hle1 : max (0 : ℝ) (1 - (k : ℝ) / 3) - 1 / 3 ≤ 1 := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hmax_le : max (0 : ℝ) (1 - (k : ℝ) / 3) ≤ 1 := max_le zero_le_one (by linarith)
        linarith
      by_cases hnonneg : 0 ≤ 1 - ((k + 1 : ℕ) : ℝ) / 3
      · have hval : max (0 : ℝ) (1 - (k : ℝ) / 3) - 1 / 3 = 1 - ((k + 1 : ℕ) : ℝ) / 3 := by
          have h1 : 0 ≤ 1 - (k : ℝ) / 3 := by
            push_cast at hnonneg; linarith
          rw [max_eq_right h1]
          push_cast; ring
        have hmem_icc : 1 - ((k + 1 : ℕ) : ℝ) / 3 ∈ Set.Icc (0 : ℝ) 1 := ⟨hnonneg, by linarith⟩
        rw [hval, max_eq_right hnonneg, Optimization.metricProj_eq_self hmem_icc]
      · push Not at hnonneg
        have hval_le : max (0 : ℝ) (1 - (k : ℝ) / 3) - 1 / 3 ≤ 0 := by
          push_cast at hnonneg
          rcases le_total (1 - (k : ℝ) / 3) 0 with hle0 | hge0
          · rw [max_eq_left hle0]; norm_num
          · rw [max_eq_right hge0]; linarith
        rw [max_eq_left hnonneg.le]
        symm
        rw [Optimization.eq_metricProj_iff ⟨0, left_mem_Icc.2 zero_le_one⟩ isClosed_Icc
          (convex_Icc 0 1)]
        refine ⟨left_mem_Icc.2 zero_le_one, fun y hy ↦ ?_⟩
        simp only [sub_zero, RCLike.inner_apply, conj_trivial]
        nlinarith [hy.1]

/-- `Assumption2` witness for the 1D Lemma 2 counterexample. -/
noncomputable def counterexampleAssumption2 :
    Assumption2 counterexampleAssumption1 counterexampleHfSeq counterexampleX₀ where
  R := 1
  R_pos := zero_lt_one
  seq_norm_le := fun k ↦ by
    rw [ce_seq_closed_form k, PiLp.norm_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    have h0 : 0 ≤ max (0 : ℝ) (1 - (k : ℝ) / 3) := le_max_left _ _
    have h1 : max (0 : ℝ) (1 - (k : ℝ) / 3) ≤ 1 := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact max_le zero_le_one (by linarith)
    rwa [abs_of_nonneg h0]
  LMax := 1
  L_max_pos := zero_lt_one
  L_le_max := fun _ _ ↦ zero_le_one
  HfMax := 3
  H_f_max_pos := by norm_num
  H_f_le_max := fun _ _ ↦ le_rfl
  grad_f_lipschitzOn_bounded := fun B _ ↦ ⟨0, fun x _ y _ ↦ by simp [ce_gradient_f]⟩

private lemma ce_x1_eq :
    cpgdSeq counterexampleF counterexamplePsi counterexampleQ
      counterexampleAssumption1.p counterexampleAssumption1.HPsi
      counterexampleHfSeq counterexampleX₀ 1 =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) := by
  rw [ce_seq_closed_form 1]
  ext j; fin_cases j
  simp only [Nat.cast_one]
  rw [max_eq_right (by norm_num)]
  norm_num

private lemma ce_subdiffDist_sq_one :
    subdiffDist (compositeObj counterexampleF counterexamplePsi counterexampleQ)
      (cpgdSeq counterexampleF counterexamplePsi counterexampleQ
        counterexampleAssumption1.p counterexampleAssumption1.HPsi
        counterexampleHfSeq counterexampleX₀ 1) ^ 2 = 1 := by
  set x₁ := cpgdSeq counterexampleF counterexamplePsi counterexampleQ
    counterexampleAssumption1.p counterexampleAssumption1.HPsi
    counterexampleHfSeq counterexampleX₀ 1
  have hx1 : x₁ = WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) := ce_x1_eq
  have hnbhd : Optimization.productSet counterexampleQ ∈ 𝓝 x₁ := by
    have hopen : IsOpen
        (Optimization.productSet (fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1)) := by
      rw [show Optimization.productSet (fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1) =
          ⋂ i : Fin 1, (fun y : BlockVec CounterexampleBlock ↦ y.ofLp i) ⁻¹' Set.Ioo 0 1 by
        ext y; simp]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_Ioo.preimage (PiLp.continuous_apply 2 CounterexampleBlock i)
    refine Filter.mem_of_superset (hopen.mem_nhds fun i ↦ ?_)
      (fun y hy i ↦ Ioo_subset_Icc_self (hy i))
    fin_cases i
    rw [hx1]
    simp only [mem_Ioo]
    norm_num
  have hev_eq : compositeObj counterexampleF counterexamplePsi counterexampleQ =ᶠ[𝓝 x₁]
      fun z ↦ ((counterexampleF z + counterexamplePsi z : ℝ) : EReal) := by
    filter_upwards [hnbhd] with z hz
    exact compositeObj_of_mem hz
  have hsubdiff_eq :
      VariationalAnalysis.limitingSubdiff
        (compositeObj counterexampleF counterexamplePsi counterexampleQ) x₁ =
      {fderiv ℝ (fun z ↦ counterexampleF z + counterexamplePsi z) x₁} := by
    have hloc :
        VariationalAnalysis.limitingSubdiff
          (compositeObj counterexampleF counterexamplePsi counterexampleQ) x₁ =
        VariationalAnalysis.limitingSubdiff
          (fun z ↦ ((counterexampleF z + counterexamplePsi z : ℝ) : EReal)) x₁ := by
      ext ξ
      simp only [VariationalAnalysis.mem_limitingSubdiff_iff, hev_eq.eq_of_nhds]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨u, η, hmem, hu, hval, hη⟩
        obtain ⟨M, hM⟩ := eventually_atTop.1
          (hu.eventually (eventually_eventually_nhds.2 hev_eq))
        refine ⟨fun n ↦ u (n + M), fun n ↦ η (n + M), fun n ↦ ?_,
          hu.comp (tendsto_add_atTop_nat M),
          (hval.comp (tendsto_add_atTop_nat M)).congr'
            (((hu.comp (tendsto_add_atTop_nat M)).eventually hev_eq).mono fun n hn ↦
              congrArg EReal.toReal hn),
          hη.comp (tendsto_add_atTop_nat M)⟩
        have hMn : M ≤ n + M := Nat.le_add_left M n
        rcases hmem (n + M) with ⟨_, _, hfr⟩
        refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
        have heq_n :
            compositeObj counterexampleF counterexamplePsi counterexampleQ (u (n + M)) =
              ((counterexampleF (u (n + M)) + counterexamplePsi (u (n + M)) : ℝ) : EReal) :=
          (hM (n + M) hMn).self_of_nhds
        filter_upwards [hfr ε hε, hM (n + M) hMn] with y hy hy_eq
        rw [heq_n, EReal.toReal_coe] at hy
        rwa [← hy_eq]
      · rintro ⟨u, η, hmem, hu, hval, hη⟩
        obtain ⟨M, hM⟩ := eventually_atTop.1
          (hu.eventually (eventually_eventually_nhds.2 hev_eq))
        refine ⟨fun n ↦ u (n + M), fun n ↦ η (n + M), fun n ↦ ?_,
          hu.comp (tendsto_add_atTop_nat M),
          (hval.comp (tendsto_add_atTop_nat M)).congr'
            (((hu.comp (tendsto_add_atTop_nat M)).eventually hev_eq).mono fun n hn ↦
              (congrArg EReal.toReal hn).symm),
          hη.comp (tendsto_add_atTop_nat M)⟩
        have hMn : M ≤ n + M := Nat.le_add_left M n
        rcases hmem (n + M) with ⟨_, _, hfr⟩
        have heq_n :
            compositeObj counterexampleF counterexamplePsi counterexampleQ (u (n + M)) =
              ((counterexampleF (u (n + M)) + counterexamplePsi (u (n + M)) : ℝ) : EReal) :=
          (hM (n + M) hMn).self_of_nhds
        refine ⟨by rw [heq_n]; exact EReal.coe_ne_bot _,
          by rw [heq_n]; exact EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
        filter_upwards [hfr ε hε, hM (n + M) hMn] with y hy hy_eq
        rw [heq_n, EReal.toReal_coe, hy_eq]
        exact hy
    rw [hloc]
    have hcd : ContDiffAt ℝ 1 (fun z ↦ counterexampleF z + counterexamplePsi z) x₁ := by
      have hinner : (fun z ↦ counterexampleF z + counterexamplePsi z) =
          fun z : BlockVec CounterexampleBlock ↦ ⟪counterexampleX₀, z⟫_ℝ := by
        ext z; simp [counterexampleF, counterexamplePsi, counterexampleX₀, PiLp.inner_apply]
      rw [hinner]
      exact (InnerProductSpace.toDual ℝ (BlockVec CounterexampleBlock)
        counterexampleX₀).contDiff.contDiffAt
    exact VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd
  have hfderiv_norm :
      ‖fderiv ℝ (fun z ↦ counterexampleF z + counterexamplePsi z) x₁‖ = 1 := by
    have hpsi_diff : Differentiable ℝ counterexamplePsi := differentiable_const 0
    have hfg : HasFDerivAt (fun z ↦ counterexampleF z + counterexamplePsi z)
        (InnerProductSpace.toDual ℝ (BlockVec CounterexampleBlock)
          (gradient (fun z ↦ counterexampleF z + counterexamplePsi z) x₁)) x₁ :=
      ((counterexampleAssumption1.f_diff x₁).add (hpsi_diff x₁)).hasGradientAt
    rw [HasFDerivAt.fderiv hfg,
      gradient_add_apply (counterexampleAssumption1.f_diff x₁) (hpsi_diff x₁),
      ce_gradient_f, ce_gradient_psi, add_zero,
      (InnerProductSpace.toDual ℝ (BlockVec CounterexampleBlock)).norm_map,
      PiLp.norm_eq_of_L2]
    simp [counterexampleX₀]
  rw [subdiffDist_def, hsubdiff_eq, Metric.infDist_singleton, dist_zero_left, hfderiv_norm]
  norm_num

/-- **Source discrepancy counterexample for Lemma 2**: on the 1D problem
`min_{x ∈ [0, 1]} x` (`N = 1`, `f(x) = x`, `ψ = 0`, `Q = [0, 1]`, `H_f = 3`, `x_0 = 1`),
`Assumption1` and `Assumption2` hold with `L = 0`, `H_{ψ,\max} = 0`, and `H_{F,\max} = 3`,
while at `k = 0` we have `x_1 = 2/3`, `S_F(x_1)^2 = 1`, and
`(4 N L^2 + 4 N H_{ψ,\max}^2 + 2 H_{F,\max}) ‖x_1 - x_0‖^2 = 2/3 < 1`, refuting the unsquared
`2 H_{F,\max}` bound printed in Eq. (12), Eq. (21), and Eq. (24)
(`RCD_matrix_fact_cdc22_vers2.tex:318, 699, 724`). -/
theorem lemma2_unsquared_counterexample :
    let x := cpgdSeq counterexampleF counterexamplePsi counterexampleQ
      counterexampleAssumption1.p counterexampleAssumption1.HPsi
      counterexampleHfSeq counterexampleX₀
    (∀ (k : ℕ) (i : Fin 1),
      (counterexampleAssumption1.L i (cpgdInnerState counterexampleF counterexamplePsi
        counterexampleQ counterexampleAssumption1.p counterexampleAssumption1.HPsi
        counterexampleHfSeq k i.1 (x k)) + 6) / 2 ≤ counterexampleHfSeq k i) ∧
      (∀ (k : ℕ) (i : Fin 1),
        let x_ki := cpgdInnerState counterexampleF counterexamplePsi counterexampleQ
          counterexampleAssumption1.p counterexampleAssumption1.HPsi
          counterexampleHfSeq k i.1 (x k)
        adaptiveStepHF counterexampleAssumption1.p (counterexampleAssumption1.HPsi i) ‖x_ki‖
          (counterexampleHfSeq k i)
          ‖blockProj CounterexampleBlock i
            (gradient (fun z ↦ counterexampleF z + counterexamplePsi z) x_ki)‖ ≤ 3) ∧
      subdiffDist (compositeObj counterexampleF counterexamplePsi counterexampleQ) (x 1) ^ 2 = 1 ∧
      (4 * (1 : ℝ) * 0 ^ 2 + 4 * (1 : ℝ) * 0 ^ 2 + 2 * 3) * ‖x 1 - x 0‖ ^ 2 <
        subdiffDist (compositeObj counterexampleF counterexamplePsi counterexampleQ) (x 1) ^ 2 := by
  intro x
  refine ⟨fun k i ↦ by fin_cases i; norm_num [counterexampleAssumption1, counterexampleHfSeq],
    fun k i ↦ ?_, ce_subdiffDist_sq_one, ?_⟩
  · fin_cases i
    dsimp only
    change adaptiveStepHF 1 0
      ‖cpgdInnerState counterexampleF counterexamplePsi counterexampleQ
        counterexampleAssumption1.p counterexampleAssumption1.HPsi
        counterexampleHfSeq k 0 (x k)‖
      (counterexampleHfSeq k 0)
      ‖blockProj CounterexampleBlock 0
        (gradient (fun z ↦ counterexampleF z + counterexamplePsi z)
          (cpgdInnerState counterexampleF counterexamplePsi counterexampleQ
            counterexampleAssumption1.p counterexampleAssumption1.HPsi
            counterexampleHfSeq k 0 (x k)))‖ ≤ 3
    have hg : blockProj CounterexampleBlock 0
        (gradient (fun z ↦ counterexampleF z + counterexamplePsi z)
          (cpgdInnerState counterexampleF counterexamplePsi counterexampleQ
            counterexampleAssumption1.p counterexampleAssumption1.HPsi
            counterexampleHfSeq k 0 (x k))) = 1 := by
      have hpsi_diff : Differentiable ℝ counterexamplePsi := differentiable_const 0
      rw [gradient_add_apply (counterexampleAssumption1.f_diff _) (hpsi_diff _),
        ce_gradient_f, ce_gradient_psi, add_zero]
      simp [counterexampleX₀]
    rw [hg, counterexampleHfSeq]
    change adaptiveStepHF 1 0 _ 3 ‖(1 : ℝ)‖ ≤ 3
    rw [adaptiveStepHF_def]
    ring_nf
    exact le_rfl
  · have hx0 : x 0 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      simp [x, cpgdSeq_zero, counterexampleX₀]
    have hx1 : x 1 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) := ce_x1_eq
    have hnorm_diff : ‖x 1 - x 0‖ = 1 / 3 := by
      rw [hx1, hx0, PiLp.norm_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      norm_num
    rw [hnorm_diff, ce_subdiffDist_sq_one]
    norm_num

end Lemma2Counterexample

end Papers.arxiv_2504_00770
