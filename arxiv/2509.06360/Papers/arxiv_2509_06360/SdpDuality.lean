module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung Park, Dongkeun Lee, Jeongho Bang,
   Hoon Ryu, Kyunghyun Baek, "Subspace Variational Quantum Simulation: Fidelity Lower Bounds as
   Measures of Training Success", arXiv:2509.06360, https://arxiv.org/abs/2509.06360. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2509_06360.SdpSolver

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SDP Strong Duality and Polynomial Resource Scaling (Theorem 1)

This module formalizes **Theorem 1** (`thm:lb`) of `arXiv:2509.06360` for the semidefinite
relaxation Eq. (11) (`eq:sdr`):

* `sdp_weak_duality`: weak duality `sdpDualObj y ≤ hermInner F C` for all primal-feasible `F` and
  dual-feasible `y`.
* `exists_strictlyFeasible_of_lt_one`: explicit strictly positive-definite Slater point `F ≻ 0`
  (using `slaterMatrix` from `SdpRealification`) satisfying all linear inequalities strictly
  whenever `F_α, F_β⁺ < 1`.
* `slaterMatrix_paper_counterexample`: concrete `d = 2` counterexample showing that the
  intermediate proof choice `M₀ = F_max` with `0 < ε < (1 - F_max) / (d - 1)` (`main.tex:195–202`)
  need not be positive semidefinite without the upper bound `ε < M₀` and `M₀ > 0`.
* `sdp_strong_duality_of_strictlyFeasible`: strong duality (`sdpPrimalOpt = sdpDualOpt` with dual
  attainment) via `geometric_hahn_banach_open_point`.
* `exists_primalOpt_attained`: compactness of the primal feasible set and attainment of the primal
  minimum.
* `sdp_aho_iteration_cost_le` and `sdp_aho_iteration_cost_isBigO`: exact problem-size scaling
  (`N = d²`, `m = 5d - 2`) and `O(d⁷)` Alizadeh–Haeberly–Overton per-iteration arithmetic scaling.
* `thm_lb`: **Theorem 1 (`thm:lb`)** combining exact constraint counts, `O(d⁷)` AHO scaling, the
  unconditional deterministic multi-tape Turing-machine polynomial-time solver `solveSdp`
  (`solveSdp_computableInPolyTime`, `exists_polyTime_sdp_approx_of_lt_one` from `SdpSolver`),
  strict Slater feasibility, primal and dual attainment, and zero duality gap.
-/

public section

namespace Papers.arxiv_2509_06360

open scoped ComplexOrder Matrix

/-! ### Weak duality -/

/-- **Weak duality** for the semidefinite relaxation Eq. (11): for any primal-feasible `F` and
dual-feasible `y`, `sdpDualObj y ≤ Re Tr[F C]`. -/
theorem sdp_weak_duality {d : ℕ} (hd : 0 < d) (Fdiag Fsup : Fin d → ℝ)
    (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    {F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hF : IsSdpFeasible hd Fdiag Fsup F)
    {y : SdpDualVars d} (hy : IsSdpDualFeasible hd C y) :
    sdpDualObj hd Fdiag Fsup y ≤ hermInner F C := by
  have hslack : 0 ≤ hermInner F (sdpDualSlack hd C y) :=
    hermInner_nonneg_of_posSemidef hF.posSemidef hy.slack_posSemidef
  rw [sdpDualSlack_eq, hermInner_add_right, hermInner_add_right, hermInner_add_right,
    hermInner_sum_right, hermInner_sum_right, hermInner_sum_right] at hslack
  simp_rw [hermInner_smul_real_right] at hslack
  have h1 : 0 ≤ ∑ α : Fin d,
      (y.lamLower α * (hermInner F (diagConstraintMatrix α) - Fdiag α) +
       y.lamUpper α * (1 - hermInner F (diagConstraintMatrix α))) := by
    refine Finset.sum_nonneg fun α _ ↦ add_nonneg ?_ ?_
    · exact mul_nonneg (hy.lamLower_nonneg α) (sub_nonneg.mpr (hF.diag_lower α))
    · exact mul_nonneg (hy.lamUpper_nonneg α) (sub_nonneg.mpr (hF.diag_upper α))
  have h2 : 0 ≤ ∑ β : Fin d with β.val ≠ 0,
      (y.muLower β * (hermInner F (superposConstraintMatrix hd β) - Fsup β) +
       y.muUpper β * (1 - hermInner F (superposConstraintMatrix hd β))) := by
    refine Finset.sum_nonneg fun β hβ ↦ add_nonneg ?_ ?_
    · have hβ' : β.val ≠ 0 := (Finset.mem_filter.mp hβ).2
      exact mul_nonneg (hy.muLower_nonneg β hβ') (sub_nonneg.mpr (hF.sup_lower β hβ'))
    · have hβ' : β.val ≠ 0 := (Finset.mem_filter.mp hβ).2
      exact mul_nonneg (hy.muUpper_nonneg β hβ') (sub_nonneg.mpr (hF.sup_upper β hβ'))
  have h3 : 0 ≤ ∑ γ : Fin d, y.nu γ * (1 - hermInner F (normConstraintMatrix γ)) := by
    refine Finset.sum_nonneg fun γ _ ↦
      mul_nonneg (hy.nu_nonneg γ) (sub_nonneg.mpr (hF.norm_upper γ))
  have hdiff : hermInner F C - sdpDualObj hd Fdiag Fsup y =
      hermInner F C +
        (∑ α : Fin d, (y.lamUpper α - y.lamLower α) * hermInner F (diagConstraintMatrix α)) +
        (∑ β : Fin d with β.val ≠ 0,
          (y.muUpper β - y.muLower β) * hermInner F (superposConstraintMatrix hd β)) +
        (∑ γ : Fin d, y.nu γ * hermInner F (normConstraintMatrix γ)) +
        (∑ α : Fin d,
          (y.lamLower α * (hermInner F (diagConstraintMatrix α) - Fdiag α) +
           y.lamUpper α * (1 - hermInner F (diagConstraintMatrix α)))) +
        (∑ β : Fin d with β.val ≠ 0,
          (y.muLower β * (hermInner F (superposConstraintMatrix hd β) - Fsup β) +
           y.muUpper β * (1 - hermInner F (superposConstraintMatrix hd β)))) +
        (∑ γ : Fin d, y.nu γ * (1 - hermInner F (normConstraintMatrix γ))) := by
    rw [sdpDualObj_eq]
    have hα : (∑ α : Fin d, (y.lamUpper α - y.lamLower α) * hermInner F (diagConstraintMatrix α)) +
        (∑ α : Fin d, (y.lamLower α * (hermInner F (diagConstraintMatrix α) - Fdiag α) +
          y.lamUpper α * (1 - hermInner F (diagConstraintMatrix α)))) =
        -(∑ α : Fin d, (y.lamLower α * Fdiag α - y.lamUpper α)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    have hβ : (∑ β : Fin d with β.val ≠ 0,
          (y.muUpper β - y.muLower β) * hermInner F (superposConstraintMatrix hd β)) +
        (∑ β : Fin d with β.val ≠ 0,
          (y.muLower β * (hermInner F (superposConstraintMatrix hd β) - Fsup β) +
           y.muUpper β * (1 - hermInner F (superposConstraintMatrix hd β)))) =
        -(∑ β : Fin d with β.val ≠ 0, (y.muLower β * Fsup β - y.muUpper β)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ by ring
    have hγ : (∑ γ : Fin d, y.nu γ * hermInner F (normConstraintMatrix γ)) +
        (∑ γ : Fin d, y.nu γ * (1 - hermInner F (normConstraintMatrix γ))) =
        ∑ γ : Fin d, y.nu γ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ by ring
    linarith
  linarith

/-! ### Strict primal feasibility (Slater's condition) and counterexample -/

/-- **Strict Slater feasibility (Theorem 1, repaired witness)**: whenever `F_α < 1` for all `α`
and `F_β⁺ < 1` for all `β ≥ 1`, there exists a strictly positive-definite matrix `F ≻ 0`
satisfying every linear inequality of Eq. (11) strictly. -/
theorem exists_strictlyFeasible_of_lt_one {d : ℕ} (hd : 0 < d) {Fdiag Fsup : Fin d → ℝ}
    (hdiag : ∀ α : Fin d, Fdiag α < 1) (hsup : ∀ β : Fin d, β.val ≠ 0 → Fsup β < 1) :
    ∃ F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, IsSdpStrictlyFeasible hd Fdiag Fsup F := by
  let S : Finset ℝ :=
    insert 0 ((Finset.univ.image Fdiag) ∪
      ((Finset.univ.filter (fun β : Fin d ↦ β.val ≠ 0)).image Fsup))
  have hSne : S.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  let Fmax : ℝ := S.max' hSne
  have hFmax_nonneg : 0 ≤ Fmax := Finset.le_max' S 0 (Finset.mem_insert_self 0 _)
  have hFmax_lt : Fmax < 1 := by
    rw [Finset.max'_lt_iff]
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hx
    rcases hx with rfl | ⟨α, rfl⟩ | ⟨β, hβ, rfl⟩
    · norm_num
    · exact hdiag α
    · exact hsup β hβ
  have hFdiag_le : ∀ α : Fin d, Fdiag α ≤ Fmax := fun α ↦
    Finset.le_max' S (Fdiag α) (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Fdiag (Finset.mem_univ α))))
  have hFsup_le : ∀ β : Fin d, β.val ≠ 0 → Fsup β ≤ Fmax := fun β hβ ↦
    Finset.le_max' S (Fsup β) (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Fsup
        (Finset.mem_filter.mpr ⟨Finset.mem_univ β, hβ⟩))))
  let M₀ : ℝ := (1 + Fmax) / 2
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; linarith
  have hM₀_lt : M₀ < 1 := by dsimp only [M₀]; linarith
  have hFmax_lt_M₀ : Fmax < M₀ := by dsimp only [M₀]; linarith
  let ε : ℝ := if d = 1 then M₀ / 2 else min (M₀ / 2) ((1 - M₀) / (2 * ((d : ℝ) - 1)))
  have hε_pos : 0 < ε := by
    by_cases hd1 : d = 1
    · simp only [ε, hd1, ite_true]; linarith
    · simp only [ε, hd1, ite_false]
      have hd2 : (1 : ℝ) < (d : ℝ) := by
        have : 2 ≤ d := by omega
        exact_mod_cast this
      exact lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have hε_le_M₀ : ε ≤ M₀ := by
    by_cases hd1 : d = 1
    · simp only [ε, hd1, ite_true]; linarith
    · simp only [ε, hd1, ite_false]
      exact le_trans (min_le_left _ _) (by linarith)
  have hnorm_lt : M₀ + ((d : ℝ) - 1) * ε < 1 := by
    by_cases hd1 : d = 1
    · subst hd1; norm_num; exact hM₀_lt
    · have hd2 : (0 : ℝ) < (d : ℝ) - 1 := by
        have : 2 ≤ d := by omega
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
        linarith
      have hε_le : ε ≤ (1 - M₀) / (2 * ((d : ℝ) - 1)) := by
        simp only [ε, hd1, ite_false]
        exact min_le_right _ _
      have hmul : ((d : ℝ) - 1) * ε ≤ (1 - M₀) / 2 := by
        calc ((d : ℝ) - 1) * ε
            ≤ ((d : ℝ) - 1) * ((1 - M₀) / (2 * ((d : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left hε_le hd2.le
          _ = (1 - M₀) / 2 := by field_simp [hd2.ne']
      linarith
  refine ⟨slaterMatrix M₀ ε, ?_⟩
  refine ⟨slaterMatrix_posDef hε_pos hε_le_M₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro α; rw [slaterMatrix_hermInner_diag]; linarith [hFdiag_le α]
  · intro α; rw [slaterMatrix_hermInner_diag]; exact hM₀_lt
  · intro β hβ; rw [slaterMatrix_hermInner_superpos hd M₀ ε hβ]; linarith [hFsup_le β hβ]
  · intro β hβ; rw [slaterMatrix_hermInner_superpos hd M₀ ε hβ]; exact hM₀_lt
  · intro γ; rw [slaterMatrix_hermInner_norm]; exact hnorm_lt

/-- Counterexample showing that the paper's literal Slater matrix (`main.tex:195–202`) with
`M₀ = F_max = 1/10`, `d = 2`, and `ε = 1/2 ∈ (0, (1 - F_max) / (d - 1))` is not positive
semidefinite (hence not positive definite). -/
theorem slaterMatrix_paper_counterexample :
    let Fmax : ℝ := 1 / 10
    let ε : ℝ := 1 / 2
    0 < ε ∧ ε < (1 - Fmax) / ((2 : ℝ) - 1) ∧
      ¬(slaterMatrix (d := 2) Fmax ε).PosSemidef := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun hpsd ↦ ?_⟩
  let v : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
  have hq := hpsd.dotProduct_mulVec_nonneg v
  have hre : (0 : ℝ) ≤ (star v ⬝ᵥ
      (slaterMatrix (d := 2) (1 / 10) (1 / 2) *ᵥ v)).re :=
    (Complex.le_def.mp hq).1
  have hval : star v ⬝ᵥ
      (slaterMatrix (d := 2) (1 / 10) (1 / 2) *ᵥ v) = ((-3 / 5 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      v, slaterMatrix_apply, Pi.star_apply]
    norm_num
  rw [hval, Complex.ofReal_re] at hre
  linarith

/-! ### Strong duality via Hahn–Banach separation -/

/-- Index type for the `5d - 2` linear inequality constraints of Eq. (11). -/
abbrev SdpConstraintIdx (d : ℕ) : Type :=
  Fin d ⊕ Fin d ⊕ { β : Fin d // β.val ≠ 0 } ⊕ { β : Fin d // β.val ≠ 0 } ⊕ Fin d

/-- Constraint matrix `A_k` in standard upper-bound form `Re Tr[F A_k] ≤ b_k`. -/
private noncomputable def sdpConstraintMat {d : ℕ} (hd : 0 < d) :
    SdpConstraintIdx d → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
  | .inl α => -diagConstraintMatrix α
  | .inr (.inl α) => diagConstraintMatrix α
  | .inr (.inr (.inl β)) => -superposConstraintMatrix hd β.1
  | .inr (.inr (.inr (.inl β))) => superposConstraintMatrix hd β.1
  | .inr (.inr (.inr (.inr γ))) => normConstraintMatrix γ

/-- Right-hand side `b_k` in standard upper-bound form `Re Tr[F A_k] ≤ b_k`. -/
private def sdpConstraintRhs {d : ℕ} (Fdiag Fsup : Fin d → ℝ) : SdpConstraintIdx d → ℝ
  | .inl α => -Fdiag α
  | .inr (.inl _) => 1
  | .inr (.inr (.inl β)) => -Fsup β.1
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr _))) => 1

private theorem sdpConstraintMat_isHermitian {d : ℕ} (hd : 0 < d) (k : SdpConstraintIdx d) :
    (sdpConstraintMat hd k).IsHermitian := by
  rcases k with α | α | β | β | γ
  · exact (diagConstraintMatrix_isHermitian α).neg
  · exact diagConstraintMatrix_isHermitian α
  · exact (superposConstraintMatrix_isHermitian hd β.1).neg
  · exact superposConstraintMatrix_isHermitian hd β.1
  · exact normConstraintMatrix_isHermitian γ

private theorem isSdpFeasible_iff_constraints {d : ℕ} (hd : 0 < d) (Fdiag Fsup : Fin d → ℝ)
    (F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    IsSdpFeasible hd Fdiag Fsup F ↔
      F.PosSemidef ∧ ∀ k : SdpConstraintIdx d,
        hermInner F (sdpConstraintMat hd k) ≤ sdpConstraintRhs Fdiag Fsup k := by
  constructor
  · intro h
    refine ⟨h.posSemidef, fun k ↦ ?_⟩
    rcases k with α | α | β | β | γ
    · simp only [sdpConstraintMat, sdpConstraintRhs, hermInner_neg_right, neg_le_neg_iff]
      exact h.diag_lower α
    · exact h.diag_upper α
    · simp only [sdpConstraintMat, sdpConstraintRhs, hermInner_neg_right, neg_le_neg_iff]
      exact h.sup_lower β.1 β.2
    · exact h.sup_upper β.1 β.2
    · exact h.norm_upper γ
  · rintro ⟨hpsd, hk⟩
    refine ⟨hpsd, ?_, ?_, ?_, ?_, ?_⟩
    · intro α
      have := hk (.inl α)
      simp only [sdpConstraintMat, sdpConstraintRhs, hermInner_neg_right, neg_le_neg_iff] at this
      exact this
    · intro α; exact hk (.inr (.inl α))
    · intro β hβ
      have := hk (.inr (.inr (.inl ⟨β, hβ⟩)))
      simp only [sdpConstraintMat, sdpConstraintRhs, hermInner_neg_right, neg_le_neg_iff] at this
      exact this
    · intro β hβ; exact hk (.inr (.inr (.inr (.inl ⟨β, hβ⟩))))
    · intro γ; exact hk (.inr (.inr (.inr (.inr γ))))

private theorem isSdpStrictlyFeasible_constraints {d : ℕ} (hd : 0 < d) (Fdiag Fsup : Fin d → ℝ)
    {F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (h : IsSdpStrictlyFeasible hd Fdiag Fsup F) (k : SdpConstraintIdx d) :
    hermInner F (sdpConstraintMat hd k) < sdpConstraintRhs Fdiag Fsup k := by
  rcases k with α | α | β | β | γ
  · simp only [sdpConstraintMat, sdpConstraintRhs, hermInner_neg_right, neg_lt_neg_iff]
    exact h.diag_lower α
  · exact h.diag_upper α
  · simp only [sdpConstraintMat, sdpConstraintRhs, hermInner_neg_right, neg_lt_neg_iff]
    exact h.sup_lower β.1 β.2
  · exact h.sup_upper β.1 β.2
  · exact h.norm_upper γ

/-- **Strong duality (Slater's condition)** for the Hermitian SDP Eq. (11): whenever `C` is
Hermitian, the primal objective is bounded below, and a strictly feasible point `F₀` exists,
there exists a dual-feasible `y*` attaining `sdpDualObj y* = sdpPrimalOpt = sdpDualOpt`. -/
theorem sdp_strong_duality_of_strictlyFeasible {d : ℕ} (hd : 0 < d) (Fdiag Fsup : Fin d → ℝ)
    {C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hC : C.IsHermitian)
    (hbdd : BddBelow { v : ℝ | ∃ F, IsSdpFeasible hd Fdiag Fsup F ∧ v = hermInner F C })
    {F₀ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hF₀ : IsSdpStrictlyFeasible hd Fdiag Fsup F₀) :
    ∃ y : SdpDualVars d,
      IsSdpDualFeasible hd C y ∧
      sdpDualObj hd Fdiag Fsup y = sdpPrimalOpt hd Fdiag Fsup C ∧
      sdpPrimalOpt hd Fdiag Fsup C = sdpDualOpt hd Fdiag Fsup C := by
  classical
  let I := SdpConstraintIdx d
  let A : I → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := sdpConstraintMat hd
  let b : I → ℝ := sdpConstraintRhs Fdiag Fsup
  let pStar : ℝ := sdpPrimalOpt hd Fdiag Fsup C
  -- Epigraph-like open convex set `S ⊆ ℝ × (I → ℝ)`.
  let S : Set (ℝ × (I → ℝ)) :=
    { p | ∃ F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
        F.PosSemidef ∧ hermInner F C < p.1 ∧ ∀ k : I, hermInner F (A k) - b k < p.2 k }
  have hS_conv : Convex ℝ S := by
    rintro ⟨t₁, u₁⟩ ⟨F₁, hF₁, ht₁, hu₁⟩ ⟨t₂, u₂⟩ ⟨F₂, hF₂, ht₂, hu₂⟩ a₁ a₂ ha₁ ha₂ hsum
    refine ⟨((a₁ : ℂ) • F₁ + (a₂ : ℂ) • F₂), ?_, ?_, ?_⟩
    · have ha₁' : (0 : ℂ) ≤ (a₁ : ℂ) := by exact_mod_cast ha₁
      have ha₂' : (0 : ℂ) ≤ (a₂ : ℂ) := by exact_mod_cast ha₂
      exact (hF₁.smul ha₁').add (hF₂.smul ha₂')
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hermInner_add_left,
        hermInner_smul_real_left]
      by_cases h1 : a₁ = 0
      · have h2 : a₂ = 1 := by linarith
        subst h1; subst h2; simpa using ht₂
      · have ha₁_pos : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm h1)
        have hlt1 : a₁ * hermInner F₁ C < a₁ * t₁ := mul_lt_mul_of_pos_left ht₁ ha₁_pos
        have hle2 : a₂ * hermInner F₂ C ≤ a₂ * t₂ := mul_le_mul_of_nonneg_left ht₂.le ha₂
        linarith
    · intro k
      simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hermInner_add_left, hermInner_smul_real_left]
      have hdecomp : a₁ * hermInner F₁ (A k) + a₂ * hermInner F₂ (A k) - b k =
          a₁ * (hermInner F₁ (A k) - b k) + a₂ * (hermInner F₂ (A k) - b k) := by
        calc a₁ * hermInner F₁ (A k) + a₂ * hermInner F₂ (A k) - b k
            = a₁ * hermInner F₁ (A k) + a₂ * hermInner F₂ (A k) - (a₁ + a₂) * b k := by
                rw [hsum, one_mul]
          _ = a₁ * (hermInner F₁ (A k) - b k) + a₂ * (hermInner F₂ (A k) - b k) := by ring
      rw [hdecomp]
      by_cases h1 : a₁ = 0
      · have h2 : a₂ = 1 := by linarith
        subst h1; subst h2; simpa using hu₂ k
      · have ha₁_pos : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm h1)
        have hlt1 : a₁ * (hermInner F₁ (A k) - b k) < a₁ * u₁ k :=
          mul_lt_mul_of_pos_left (hu₁ k) ha₁_pos
        have hle2 : a₂ * (hermInner F₂ (A k) - b k) ≤ a₂ * u₂ k :=
          mul_le_mul_of_nonneg_left (hu₂ k).le ha₂
        linarith
  have hS_open : IsOpen S := by
    have hS_eq : S = ⋃ (F : { M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ // M.PosSemidef }),
        ({ p : ℝ × (I → ℝ) | hermInner F.1 C < p.1 } ∩
         ⋂ k : I, { p : ℝ × (I → ℝ) | hermInner F.1 (A k) - b k < p.2 k }) := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Subtype.exists, S]
      exact ⟨fun ⟨F, h1, h2, h3⟩ ↦ ⟨F, h1, h2, h3⟩, fun ⟨F, h1, h2, h3⟩ ↦ ⟨F, h1, h2, h3⟩⟩
    rw [hS_eq]
    refine isOpen_iUnion fun F ↦ IsOpen.inter ?_ ?_
    · exact isOpen_lt continuous_const continuous_fst
    · exact isOpen_iInter_of_finite fun k ↦
        isOpen_lt continuous_const ((continuous_apply k).comp continuous_snd)
  have hnotmem : (pStar, (0 : I → ℝ)) ∉ S := by
    rintro ⟨F, hFpsd, hltC, hltA⟩
    have hfeas : IsSdpFeasible hd Fdiag Fsup F := by
      rw [isSdpFeasible_iff_constraints]
      exact ⟨hFpsd, fun k ↦ by
        have hk := hltA k
        dsimp only [A, b] at hk
        rw [Pi.zero_apply] at hk
        linarith⟩
    have hle : pStar ≤ hermInner F C := sdpPrimalOpt_le_of_feasible hbdd hfeas
    dsimp only at hltC
    linarith
  -- Apply geometric Hahn–Banach separation between open convex `S` and `(p*, 0)`.
  obtain ⟨φ, hsep⟩ := geometric_hahn_banach_open_point hS_conv hS_open hnotmem
  let α : ℝ := -φ (1, 0)
  let β : I → ℝ := fun k ↦ -φ (0, Pi.single k 1)
  have hφ_decomp : ∀ (t : ℝ) (u : I → ℝ), -φ (t, u) = α * t + ∑ k : I, β k * u k := by
    intro t u
    have hvec : (t, u) = t • ((1 : ℝ), (0 : I → ℝ)) + ∑ k : I, u k • ((0 : ℝ), Pi.single k 1) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · ext j
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_add, map_smul, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    simp only [α, β, neg_add_rev, neg_mul, Finset.sum_neg_distrib]
    have hcomm : ∑ x : I, u x * φ (0, Pi.single x 1) = ∑ x : I, φ (0, Pi.single x 1) * u x :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hstrict : ∀ (t : ℝ) (u : I → ℝ), (t, u) ∈ S → α * pStar < α * t + ∑ k : I, β k * u k := by
    intro t u htu
    have hlt := hsep (t, u) htu
    have h1 := hφ_decomp t u
    have h2 := hφ_decomp pStar 0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h2
    linarith
  -- Witness a point `(t₀, u₀) ∈ S` from `F = 0`.
  let t₀ : ℝ := 1
  let u₀ : I → ℝ := fun k ↦ -b k + 1
  have hmem0 : (t₀, u₀) ∈ S := by
    refine ⟨0, Matrix.PosSemidef.zero, ?_, fun k ↦ ?_⟩
    · simp [t₀, hermInner_zero_left]
    · simp [u₀, hermInner_zero_left]
  have hα_nonneg : 0 ≤ α := by
    by_contra hneg
    push Not at hneg
    let M : ℝ := (α * pStar - (α * t₀ + ∑ k : I, β k * u₀ k)) / α + 1
    have hM_pos : 0 < M := by
      have hnum : α * pStar - (α * t₀ + ∑ k : I, β k * u₀ k) < 0 := by
        linarith [hstrict t₀ u₀ hmem0]
      have hdiv : 0 < (α * pStar - (α * t₀ + ∑ k : I, β k * u₀ k)) / α :=
        div_pos_of_neg_of_neg hnum hneg
      linarith
    have hmemM : (t₀ + M, u₀) ∈ S := by
      refine ⟨0, Matrix.PosSemidef.zero, ?_, fun k ↦ ?_⟩
      · simp [t₀, hermInner_zero_left]; linarith
      · simp [u₀, hermInner_zero_left]
    have hltM := hstrict (t₀ + M) u₀ hmemM
    have hMval : α * M = α * pStar - (α * t₀ + ∑ k : I, β k * u₀ k) + α := by
      dsimp only [M]
      field_simp [hneg.ne]
    linarith
  have hβ_nonneg : ∀ k : I, 0 ≤ β k := by
    intro k
    by_contra hneg
    push Not at hneg
    let M : ℝ := (α * pStar - (α * t₀ + ∑ j : I, β j * u₀ j)) / β k + 1
    have hM_pos : 0 < M := by
      have hnum : α * pStar - (α * t₀ + ∑ j : I, β j * u₀ j) < 0 := by
        linarith [hstrict t₀ u₀ hmem0]
      have hdiv : 0 < (α * pStar - (α * t₀ + ∑ j : I, β j * u₀ j)) / β k :=
        div_pos_of_neg_of_neg hnum hneg
      linarith
    have hmemM : (t₀, u₀ + Pi.single k M) ∈ S := by
      refine ⟨0, Matrix.PosSemidef.zero, ?_, fun j ↦ ?_⟩
      · simp [t₀, hermInner_zero_left]
      · simp only [hermInner_zero_left, zero_sub, Pi.add_apply, Pi.single_apply, u₀]
        by_cases hj : j = k
        · subst hj; simp; linarith
        · simp [hj]
    have hltM := hstrict t₀ (u₀ + Pi.single k M) hmemM
    have hsum_upd : ∑ j : I, β j * ((u₀ + Pi.single k M : I → ℝ) j) =
        (∑ j : I, β j * u₀ j) + β k * M := by
      simp_rw [Pi.add_apply, mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hsum_upd] at hltM
    have hMval : β k * M = α * pStar - (α * t₀ + ∑ j : I, β j * u₀ j) + β k := by
      dsimp only [M]
      field_simp [hneg.ne]
    linarith
  -- Pass to the boundary of `S`: inequality holds for every `F ⪰ 0`.
  have hlag : ∀ F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, F.PosSemidef →
      α * pStar ≤ α * hermInner F C + ∑ k : I, β k * (hermInner F (A k) - b k) := by
    intro F hFpsd
    by_contra hlt
    push Not at hlt
    let gap : ℝ := α * pStar - (α * hermInner F C + ∑ k : I, β k * (hermInner F (A k) - b k))
    have hgap_pos : 0 < gap := sub_pos.mpr hlt
    let denom : ℝ := α + ∑ k : I, β k + 1
    have hdenom_pos : 0 < denom := by
      have : 0 ≤ ∑ k : I, β k := Finset.sum_nonneg fun k _ ↦ hβ_nonneg k
      linarith
    let δ : ℝ := gap / (2 * denom)
    have hδ_pos : 0 < δ := div_pos hgap_pos (by linarith)
    have hmemδ : (hermInner F C + δ, fun k ↦ hermInner F (A k) - b k + δ) ∈ S :=
      ⟨F, hFpsd, by linarith, fun k ↦ by linarith⟩
    have hltδ := hstrict _ _ hmemδ
    have hsumδ : ∑ k : I, β k * (hermInner F (A k) - b k + δ) =
        (∑ k : I, β k * (hermInner F (A k) - b k)) + (∑ k : I, β k) * δ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    rw [hsumδ] at hltδ
    have hbound : (α + ∑ k : I, β k) * δ ≤ denom * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
    have hdenom_mul : denom * δ = gap / 2 := by
      dsimp only [δ]
      field_simp [hdenom_pos.ne']
    linarith
  -- Slater's condition forces `α > 0`.
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_nonneg ?_
    intro hα0
    have hF0_ineq := hlag F₀ hF₀.posDef.posSemidef
    rw [← hα0, zero_mul, zero_mul, zero_add] at hF0_ineq
    have hβ_zero : ∀ k : I, β k = 0 := by
      intro k
      by_contra hne
      have hβk_pos : 0 < β k := lt_of_le_of_ne (hβ_nonneg k) (Ne.symm hne)
      have hterm_neg : β k * (hermInner F₀ (A k) - b k) < 0 :=
        mul_neg_of_pos_of_neg hβk_pos
          (sub_neg.mpr (isSdpStrictlyFeasible_constraints hd Fdiag Fsup hF₀ k))
      have hrest_nonpos : ∀ j : I, β j * (hermInner F₀ (A j) - b j) ≤ 0 := fun j ↦
        mul_nonpos_of_nonneg_of_nonpos (hβ_nonneg j)
          (sub_nonpos.mpr (le_of_lt (isSdpStrictlyFeasible_constraints hd Fdiag Fsup hF₀ j)))
      have hsum_neg : ∑ j : I, β j * (hermInner F₀ (A j) - b j) < 0 := by
        calc ∑ j : I, β j * (hermInner F₀ (A j) - b j)
            = β k * (hermInner F₀ (A k) - b k) +
                ∑ j ∈ Finset.univ.erase k, β j * (hermInner F₀ (A j) - b j) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          _ ≤ β k * (hermInner F₀ (A k) - b k) + 0 :=
                add_le_add (le_refl _) (Finset.sum_nonpos fun j _ ↦ hrest_nonpos j)
          _ < 0 := by linarith
      linarith
    have hstrict0 := hstrict t₀ u₀ hmem0
    rw [← hα0] at hstrict0
    simp only [zero_mul, hβ_zero, Finset.sum_const_zero, add_zero, lt_self_iff_false] at hstrict0
  -- Normalize multipliers by `α > 0`.
  let yvec : I → ℝ := fun k ↦ β k / α
  have hyvec_nonneg : ∀ k : I, 0 ≤ yvec k := fun k ↦ div_nonneg (hβ_nonneg k) hα_pos.le
  have hlag_norm : ∀ F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, F.PosSemidef →
      pStar ≤ hermInner F (C + ∑ k : I, ((yvec k : ℝ) : ℂ) • A k) - ∑ k : I, yvec k * b k := by
    intro F hFpsd
    have hraw := hlag F hFpsd
    rw [hermInner_add_right, hermInner_sum_right]
    simp_rw [hermInner_smul_real_right]
    have hdiv : pStar ≤ hermInner F C + ∑ k : I, yvec k * (hermInner F (A k) - b k) := by
      have h1 : α * pStar ≤ α * (hermInner F C + ∑ k : I, yvec k * (hermInner F (A k) - b k)) := by
        rw [mul_add, Finset.mul_sum]
        have hterm : ∀ k : I, α * (yvec k * (hermInner F (A k) - b k)) =
            β k * (hermInner F (A k) - b k) := fun k ↦ by
          dsimp only [yvec]
          field_simp [hα_pos.ne']
        simp_rw [hterm]
        exact hraw
      exact le_of_mul_le_mul_left h1 hα_pos
    have hsplit : ∑ k : I, yvec k * (hermInner F (A k) - b k) =
        (∑ k : I, yvec k * hermInner F (A k)) - ∑ k : I, yvec k * b k := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  -- Construct `SdpDualVars` from `yvec`.
  let yDual : SdpDualVars d := {
    lamLower := fun α ↦ yvec (.inl α)
    lamUpper := fun α ↦ yvec (.inr (.inl α))
    muLower := fun β ↦ if hβ : β.val ≠ 0 then yvec (.inr (.inr (.inl ⟨β, hβ⟩))) else 0
    muUpper := fun β ↦ if hβ : β.val ≠ 0 then yvec (.inr (.inr (.inr (.inl ⟨β, hβ⟩)))) else 0
    nu := fun γ ↦ yvec (.inr (.inr (.inr (.inr γ))))
  }
  have hslack_eq : C + ∑ k : I, ((yvec k : ℝ) : ℂ) • A k = sdpDualSlack hd C yDual := by
    have hsum_I : ∑ k : I, ((yvec k : ℝ) : ℂ) • A k =
        (∑ α : Fin d, ((yDual.lamLower α : ℝ) : ℂ) • (-diagConstraintMatrix α)) +
        (∑ α : Fin d, ((yDual.lamUpper α : ℝ) : ℂ) • diagConstraintMatrix α) +
        (∑ β : { β : Fin d // β.val ≠ 0 },
          ((yDual.muLower β.1 : ℝ) : ℂ) • (-superposConstraintMatrix hd β.1)) +
        (∑ β : { β : Fin d // β.val ≠ 0 },
          ((yDual.muUpper β.1 : ℝ) : ℂ) • superposConstraintMatrix hd β.1) +
        (∑ γ : Fin d, ((yDual.nu γ : ℝ) : ℂ) • normConstraintMatrix γ) := by
      simp only [I, SdpConstraintIdx, Fintype.sum_sum_type, A, sdpConstraintMat, yDual, add_assoc]
      congr 1; congr 1; congr 1
      · refine Finset.sum_congr rfl fun β _ ↦ by
          split_ifs with h
          · rfl
          · exact absurd β.2 h
      · congr 1
        refine Finset.sum_congr rfl fun β _ ↦ by
          split_ifs with h
          · rfl
          · exact absurd β.2 h
    have hdiag_comb :
        (∑ α : Fin d, ((yDual.lamLower α : ℝ) : ℂ) • (-diagConstraintMatrix α)) +
        (∑ α : Fin d, ((yDual.lamUpper α : ℝ) : ℂ) • diagConstraintMatrix α) =
        ∑ α : Fin d, ((yDual.lamUpper α - yDual.lamLower α : ℝ) : ℂ) • diagConstraintMatrix α := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [smul_neg, Complex.ofReal_sub, sub_smul]
      abel
    have hsup_comb :
        (∑ β : { β : Fin d // β.val ≠ 0 },
          ((yDual.muLower β.1 : ℝ) : ℂ) • (-superposConstraintMatrix hd β.1)) +
        (∑ β : { β : Fin d // β.val ≠ 0 },
          ((yDual.muUpper β.1 : ℝ) : ℂ) • superposConstraintMatrix hd β.1) =
        ∑ β : Fin d with β.val ≠ 0,
          ((yDual.muUpper β - yDual.muLower β : ℝ) : ℂ) • superposConstraintMatrix hd β := by
      rw [← Finset.sum_add_distrib]
      have h1 :
          ∑ β : { β : Fin d // β.val ≠ 0 },
            (((yDual.muLower β.1 : ℝ) : ℂ) • (-superposConstraintMatrix hd β.1) +
             ((yDual.muUpper β.1 : ℝ) : ℂ) • superposConstraintMatrix hd β.1) =
          ∑ β : { β : Fin d // β.val ≠ 0 },
            ((yDual.muUpper β.1 - yDual.muLower β.1 : ℝ) : ℂ) •
              superposConstraintMatrix hd β.1 := by
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [smul_neg, Complex.ofReal_sub, sub_smul]
        abel
      rw [h1, Finset.sum_subtype (Finset.univ.filter (fun β : Fin d ↦ β.val ≠ 0))]
      intro β
      simp
    rw [hsum_I, sdpDualSlack_eq]
    calc C + ((∑ α : Fin d, ((yDual.lamLower α : ℝ) : ℂ) • (-diagConstraintMatrix α)) +
            (∑ α : Fin d, ((yDual.lamUpper α : ℝ) : ℂ) • diagConstraintMatrix α) +
            (∑ β : { β : Fin d // β.val ≠ 0 },
              ((yDual.muLower β.1 : ℝ) : ℂ) • (-superposConstraintMatrix hd β.1)) +
            (∑ β : { β : Fin d // β.val ≠ 0 },
              ((yDual.muUpper β.1 : ℝ) : ℂ) • superposConstraintMatrix hd β.1) +
            (∑ γ : Fin d, ((yDual.nu γ : ℝ) : ℂ) • normConstraintMatrix γ))
        = C + (((∑ α : Fin d, ((yDual.lamLower α : ℝ) : ℂ) • (-diagConstraintMatrix α)) +
            (∑ α : Fin d, ((yDual.lamUpper α : ℝ) : ℂ) • diagConstraintMatrix α))) +
          ((∑ β : { β : Fin d // β.val ≠ 0 },
              ((yDual.muLower β.1 : ℝ) : ℂ) • (-superposConstraintMatrix hd β.1)) +
            (∑ β : { β : Fin d // β.val ≠ 0 },
              ((yDual.muUpper β.1 : ℝ) : ℂ) • superposConstraintMatrix hd β.1)) +
          (∑ γ : Fin d, ((yDual.nu γ : ℝ) : ℂ) • normConstraintMatrix γ) := by abel
      _ = C + (∑ α : Fin d,
            ((yDual.lamUpper α - yDual.lamLower α : ℝ) : ℂ) • diagConstraintMatrix α) +
          (∑ β : Fin d with β.val ≠ 0,
            ((yDual.muUpper β - yDual.muLower β : ℝ) : ℂ) • superposConstraintMatrix hd β) +
          (∑ γ : Fin d, ((yDual.nu γ : ℝ) : ℂ) • normConstraintMatrix γ) := by
            rw [hdiag_comb, hsup_comb]
  have hobj_eq : -∑ k : I, yvec k * b k = sdpDualObj hd Fdiag Fsup yDual := by
    have hsum_b : ∑ k : I, yvec k * b k =
        (∑ α : Fin d, yDual.lamLower α * (-Fdiag α)) +
        (∑ α : Fin d, yDual.lamUpper α * 1) +
        (∑ β : { β : Fin d // β.val ≠ 0 }, yDual.muLower β.1 * (-Fsup β.1)) +
        (∑ β : { β : Fin d // β.val ≠ 0 }, yDual.muUpper β.1 * 1) +
        (∑ γ : Fin d, yDual.nu γ * 1) := by
      simp only [I, SdpConstraintIdx, Fintype.sum_sum_type, b, sdpConstraintRhs, yDual, add_assoc]
      congr 1; congr 1; congr 1
      · refine Finset.sum_congr rfl fun β _ ↦ by
          split_ifs with h
          · rfl
          · exact absurd β.2 h
      · congr 1
        refine Finset.sum_congr rfl fun β _ ↦ by
          split_ifs with h
          · rfl
          · exact absurd β.2 h
    have hsup_obj :
        -(∑ β : { β : Fin d // β.val ≠ 0 }, yDual.muLower β.1 * (-Fsup β.1)) -
          (∑ β : { β : Fin d // β.val ≠ 0 }, yDual.muUpper β.1 * 1) =
        ∑ β : Fin d with β.val ≠ 0, (yDual.muLower β * Fsup β - yDual.muUpper β) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      have h1 :
          ∑ β : { β : Fin d // β.val ≠ 0 },
            (-(yDual.muLower β.1 * (-Fsup β.1)) - yDual.muUpper β.1 * 1) =
          ∑ β : { β : Fin d // β.val ≠ 0 }, (yDual.muLower β.1 * Fsup β.1 - yDual.muUpper β.1) := by
        refine Finset.sum_congr rfl fun β _ ↦ by ring
      rw [h1, Finset.sum_subtype (Finset.univ.filter (fun β : Fin d ↦ β.val ≠ 0))]
      intro β; simp
    have hdiag_obj :
        -(∑ α : Fin d, yDual.lamLower α * (-Fdiag α)) - (∑ α : Fin d, yDual.lamUpper α * 1) =
          ∑ α : Fin d, (yDual.lamLower α * Fdiag α - yDual.lamUpper α) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    have hnu_obj : ∑ γ : Fin d, yDual.nu γ * 1 = ∑ γ : Fin d, yDual.nu γ := by
      simp only [mul_one]
    rw [hsum_b, sdpDualObj_eq]
    linarith
  -- Prove the dual slack matrix `M = sdpDualSlack hd C yDual` is positive semidefinite.
  have hM_herm : (sdpDualSlack hd C yDual).IsHermitian := by
    rw [← hslack_eq]
    refine hC.add ?_
    ext p q
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkpq := congrFun (congrFun (sdpConstraintMat_isHermitian hd k).eq p) q
    rw [Matrix.conjTranspose_apply] at hkpq
    rw [← Complex.star_def, hkpq]
  have hM_psd : (sdpDualSlack hd C yDual).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun v ↦ ?_⟩
    have him : (star v ⬝ᵥ (sdpDualSlack hd C yDual *ᵥ v)).im = 0 := by
      have hstar : star (star v ⬝ᵥ (sdpDualSlack hd C yDual *ᵥ v)) =
          star v ⬝ᵥ (sdpDualSlack hd C yDual *ᵥ v) := by
        have h1 : (star v ⬝ᵥ (sdpDualSlack hd C yDual *ᵥ v)) =
            ((Matrix.vecMulVec v (star v) * sdpDualSlack hd C yDual).trace) := by
          rw [Matrix.trace]
          simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
            dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h1, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM_herm.eq,
          (Matrix.posSemidef_vecMulVec_self_star v).isHermitian.eq, Matrix.trace_mul_comm]
      have : -((star v ⬝ᵥ (sdpDualSlack hd C yDual *ᵥ v)).im) =
          (star v ⬝ᵥ (sdpDualSlack hd C yDual *ᵥ v)).im := by
        simpa [Complex.star_def] using congrArg Complex.im hstar
      linarith
    have hre : 0 ≤ (star v ⬝ᵥ (sdpDualSlack hd C yDual *ᵥ v)).re := by
      by_contra hneg
      push Not at hneg
      let q : ℝ := (star v ⬝ᵥ (sdpDualSlack hd C yDual *ᵥ v)).re
      let r : ℝ := max 0 ((pStar + ∑ k : I, yvec k * b k - 1) / q) + 1
      have hr_pos : 0 < r := by positivity
      let Fr : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
        (r : ℂ) • Matrix.vecMulVec v (star v)
      have hFr_psd : Fr.PosSemidef :=
        (Matrix.posSemidef_vecMulVec_self_star v).smul (by exact_mod_cast hr_pos.le)
      have hFr_ineq := hlag_norm Fr hFr_psd
      rw [hslack_eq, hermInner_smul_real_left, hermInner_vecMulVec_self_star_right] at hFr_ineq
      have hr_ge : (pStar + ∑ k : I, yvec k * b k - 1) / q < r := by
        have : (pStar + ∑ k : I, yvec k * b k - 1) / q ≤
            max 0 ((pStar + ∑ k : I, yvec k * b k - 1) / q) := le_max_right _ _
        linarith
      have hmul_lt : r * q < pStar + ∑ k : I, yvec k * b k - 1 := by
        have h1 : r * q < ((pStar + ∑ k : I, yvec k * b k - 1) / q) * q :=
          mul_lt_mul_of_neg_right hr_ge hneg
        rwa [div_mul_cancel₀ _ hneg.ne] at h1
      linarith
    rw [Complex.le_def]
    exact ⟨hre, him.symm⟩
  have hyDual_feas : IsSdpDualFeasible hd C yDual := {
    lamLower_nonneg := fun α ↦ hyvec_nonneg (.inl α)
    lamUpper_nonneg := fun α ↦ hyvec_nonneg (.inr (.inl α))
    muLower_nonneg := fun β hβ ↦ by
      dsimp only [yDual]; split_ifs
      exact hyvec_nonneg (.inr (.inr (.inl ⟨β, hβ⟩)))
    muUpper_nonneg := fun β hβ ↦ by
      dsimp only [yDual]; split_ifs
      exact hyvec_nonneg (.inr (.inr (.inr (.inl ⟨β, hβ⟩))))
    nu_nonneg := fun γ ↦ hyvec_nonneg (.inr (.inr (.inr (.inr γ))))
    slack_posSemidef := hM_psd
  }
  -- Evaluate `hlag_norm` at `F = 0` to get `pStar ≤ sdpDualObj yDual`.
  have hge : pStar ≤ sdpDualObj hd Fdiag Fsup yDual := by
    have h0 := hlag_norm 0 Matrix.PosSemidef.zero
    rw [hermInner_zero_left] at h0
    linarith [hobj_eq]
  -- Weak duality gives `sdpDualObj y ≤ pStar` for every dual-feasible `y`.
  have hle_all : ∀ y : SdpDualVars d, IsSdpDualFeasible hd C y →
      sdpDualObj hd Fdiag Fsup y ≤ pStar := by
    intro y hy
    rw [show pStar = sdpPrimalOpt hd Fdiag Fsup C from rfl, sdpPrimalOpt_eq_sInf]
    refine le_csInf ⟨hermInner F₀ C, F₀, hF₀.toIsSdpFeasible, rfl⟩ ?_
    rintro v ⟨F, hF, rfl⟩
    exact sdp_weak_duality hd Fdiag Fsup C hF hy
  have hobj_pStar : sdpDualObj hd Fdiag Fsup yDual = pStar :=
    le_antisymm (hle_all yDual hyDual_feas) hge
  have hdub : BddAbove { v : ℝ | ∃ y, IsSdpDualFeasible hd C y ∧ v = sdpDualObj hd Fdiag Fsup y } :=
    ⟨pStar, by rintro v ⟨y, hy, rfl⟩; exact hle_all y hy⟩
  have hdualOpt_eq : sdpDualOpt hd Fdiag Fsup C = pStar := by
    apply le_antisymm
    · rw [sdpDualOpt_eq_sSup]
      exact csSup_le ⟨sdpDualObj hd Fdiag Fsup yDual, yDual, hyDual_feas, rfl⟩
        (by rintro v ⟨y, hy, rfl⟩; exact hle_all y hy)
    · rw [← hobj_pStar]
      exact le_sdpDualOpt_of_feasible hdub hyDual_feas
  exact ⟨yDual, hyDual_feas, hobj_pStar, hdualOpt_eq.symm⟩

/-! ### Compactness of primal feasible set and attainment -/

/-- **Primal attainment**: Whenever the SDP Eq. (11) is feasible, the primal feasible set is
compact and the infimum `sdpPrimalOpt` is attained by some feasible `F*`. -/
theorem exists_primalOpt_attained {d : ℕ} (hd : 0 < d) (Fdiag Fsup : Fin d → ℝ)
    (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hne : ∃ F, IsSdpFeasible hd Fdiag Fsup F) :
    BddBelow { v : ℝ | ∃ F, IsSdpFeasible hd Fdiag Fsup F ∧ v = hermInner F C } ∧
    ∃ F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      IsSdpFeasible hd Fdiag Fsup F ∧ hermInner F C = sdpPrimalOpt hd Fdiag Fsup C := by
  let K : Set (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
    { F | IsSdpFeasible hd Fdiag Fsup F }
  have hcont_herm : ∀ A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      Continuous (fun F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ ↦ hermInner F A) := by
    intro A
    have heq : (fun F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ ↦ hermInner F A) =
        fun F ↦ ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (F p q * A q p).re := by
      ext F
      rw [hermInner_eq_trace_re, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    rw [heq]
    fun_prop
  have hK_closed : IsClosed K := by
    have hpsd_closed :
        IsClosed { F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ | F.PosSemidef } := by
      have heq : { F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ | F.PosSemidef } =
          (⋂ p, ⋂ q, { F | star (F q p) = F p q }) ∩
          (⋂ v : Fin d × Fin d → ℂ, { F | 0 ≤ (star v ⬝ᵥ (F *ᵥ v)).re } ∩
            { F | (star v ⬝ᵥ (F *ᵥ v)).im = 0 }) := by
        ext F
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          Matrix.posSemidef_iff_dotProduct_mulVec]
        constructor
        · rintro ⟨hH, hv⟩
          refine ⟨fun p q ↦ ?_, fun v ↦ ?_⟩
          · have := congrFun (congrFun hH.eq p) q
            simpa [Matrix.conjTranspose_apply] using this
          · have h0 := Complex.le_def.mp (hv v)
            exact ⟨h0.1, h0.2.symm⟩
        · rintro ⟨hH, hv⟩
          refine ⟨?_, fun v ↦ ?_⟩
          · ext p q; simpa [Matrix.conjTranspose_apply] using hH p q
          · rw [Complex.le_def]; exact ⟨(hv v).1, (hv v).2.symm⟩
      rw [heq]
      refine IsClosed.inter ?_ ?_
      · refine isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ isClosed_eq ?_ ?_
        · exact continuous_star.comp ((continuous_apply p).comp (continuous_apply q))
        · exact (continuous_apply q).comp (continuous_apply p)
      · refine isClosed_iInter fun v ↦ ?_
        have hcont_q : Continuous (fun F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ ↦
            star v ⬝ᵥ (F *ᵥ v)) := by
          have : (fun F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ ↦
              star v ⬝ᵥ (F *ᵥ v)) =
              fun F ↦ ∑ p, star (v p) * ∑ q, F p q * v q := by
            ext F; simp [dotProduct, Matrix.mulVec]
          rw [this]
          fun_prop
        exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont_q)).inter
          (isClosed_eq (Complex.continuous_im.comp hcont_q) continuous_const)
    have hK_eq : K = { F | F.PosSemidef } ∩
        ⋂ k : SdpConstraintIdx d,
          { F | hermInner F (sdpConstraintMat hd k) ≤ sdpConstraintRhs Fdiag Fsup k } := by
      ext F
      simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        isSdpFeasible_iff_constraints]
    rw [hK_eq]
    exact hpsd_closed.inter (isClosed_iInter fun k ↦
      isClosed_le (hcont_herm _) continuous_const)
  have hK_compact : IsCompact K := by
    let box : Set (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
      Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) 1
    have hbox_compact : IsCompact box :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
    refine hbox_compact.of_isClosed_subset hK_closed fun F hF p _ q _ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_entry_le_one_of_isSdpFeasible hF p q
  obtain ⟨Fstar, hFstar_mem, hFstar_min⟩ :=
    hK_compact.exists_isMinOn hne (hcont_herm C).continuousOn
  have hbdd : BddBelow { v : ℝ | ∃ F, IsSdpFeasible hd Fdiag Fsup F ∧ v = hermInner F C } := by
    refine ⟨hermInner Fstar C, ?_⟩
    rintro v ⟨F, hF, rfl⟩
    exact hFstar_min hF
  have hopt_eq : hermInner Fstar C = sdpPrimalOpt hd Fdiag Fsup C := by
    apply le_antisymm
    · rw [sdpPrimalOpt_eq_sInf]
      refine le_csInf ⟨hermInner Fstar C, Fstar, hFstar_mem, rfl⟩ ?_
      rintro v ⟨F, hF, rfl⟩
      exact hFstar_min hF
    · exact sdpPrimalOpt_le_of_feasible hbdd hFstar_mem
  exact ⟨hbdd, Fstar, hFstar_mem, hopt_eq⟩

/-! ### Polynomial SDP dimension and Alizadeh–Haeberly–Overton iteration scaling -/

/-- Matrix order `N(d) = d²` of the PSD variable `F ∈ ℂ^{d² × d²}` in Eq. (11). -/
@[expose] def sdpMatrixDim (d : ℕ) : ℕ := d ^ 2

/-- Total number of scalar linear inequality constraints `m(d) = 5d - 2` in Eq. (11)
(for `d ≥ 1`). -/
@[expose] def sdpConstraintCount (d : ℕ) : ℕ := 5 * d - 2

/-- Alizadeh–Haeberly–Overton (1998) primal-dual interior-point per-iteration arithmetic
operation scaling `m N³ + m² N² + m³` for an SDP of matrix order `N` and `m` constraints. -/
@[expose] def ahoIterationCost (N m : ℕ) : ℕ := m * N ^ 3 + m ^ 2 * N ^ 2 + m ^ 3

/-- Exact cardinality of the constraint index type `SdpConstraintIdx d` equals `5d - 2`
(`d ≥ 1`). -/
theorem card_sdpConstraintIdx {d : ℕ} (hd : 0 < d) :
    Fintype.card (SdpConstraintIdx d) = sdpConstraintCount d := by
  have hsub : Fintype.card { β : Fin d // β.val ≠ 0 } = d - 1 := by
    rw [Fintype.card_subtype]
    have hfilt :
        Finset.univ.filter (fun β : Fin d ↦ β.val ≠ 0) =
          Finset.univ.erase (⟨0, hd⟩ : Fin d) := by
      ext β; simp [Fin.ext_iff]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp only [SdpConstraintIdx, Fintype.card_sum, Fintype.card_fin, hsub, sdpConstraintCount]
  omega

/-- Explicit `O(d⁷)` upper bound on the Alizadeh–Haeberly–Overton per-iteration cost of Eq. (11). -/
theorem sdp_aho_iteration_cost_le {d : ℕ} (hd : 0 < d) :
    ahoIterationCost (sdpMatrixDim d) (sdpConstraintCount d) ≤ 155 * d ^ 7 := by
  have hm : sdpConstraintCount d ≤ 5 * d := by
    dsimp only [sdpConstraintCount]; omega
  have hd1 : 1 ≤ d := hd
  have hpow6 : d ^ 6 ≤ d ^ 7 := Nat.pow_le_pow_right hd1 (by norm_num)
  have hpow3 : d ^ 3 ≤ d ^ 7 := Nat.pow_le_pow_right hd1 (by norm_num)
  dsimp only [ahoIterationCost, sdpMatrixDim]
  have h1 : sdpConstraintCount d * (d ^ 2) ^ 3 ≤ 5 * d ^ 7 := by
    calc sdpConstraintCount d * (d ^ 2) ^ 3
        ≤ (5 * d) * (d ^ 2) ^ 3 := Nat.mul_le_mul_right _ hm
      _ = 5 * d ^ 7 := by ring
  have h2 : sdpConstraintCount d ^ 2 * (d ^ 2) ^ 2 ≤ 25 * d ^ 7 := by
    calc sdpConstraintCount d ^ 2 * (d ^ 2) ^ 2
        ≤ (5 * d) ^ 2 * (d ^ 2) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 2)
      _ = 25 * d ^ 6 := by ring
      _ ≤ 25 * d ^ 7 := Nat.mul_le_mul_left 25 hpow6
  have h3 : sdpConstraintCount d ^ 3 ≤ 125 * d ^ 7 := by
    calc sdpConstraintCount d ^ 3
        ≤ (5 * d) ^ 3 := Nat.pow_le_pow_left hm 3
      _ = 125 * d ^ 3 := by ring
      _ ≤ 125 * d ^ 7 := Nat.mul_le_mul_left 125 hpow3
  omega

/-- Asymptotic `O(d⁷)` scaling of the per-iteration interior-point cost for Eq. (11)
(`main.tex:192`). -/
theorem sdp_aho_iteration_cost_isBigO :
    (fun d : ℕ ↦ (ahoIterationCost (sdpMatrixDim d) (sdpConstraintCount d) : ℝ))
      =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ 7) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨155, Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have h := sdp_aho_iteration_cost_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  exact_mod_cast h

/-! ### Theorem 1 (`thm:lb`) -/

/-- **Theorem 1 (`thm:lb`, Section 3)**: For any subspace dimension `d ≥ 1`, Hermitian objective
matrix `C` (such as `objMatrix c` or `objMatrixLiteral c`), and fidelity lower bounds
`F_α, F_β⁺ < 1`:
1. The SDP Eq. (11) (`eq:sdr`) has matrix order `d²`, `5d - 2` linear inequality constraints,
   Alizadeh–Haeberly–Overton per-iteration cost `≤ 155 d⁷` (`O(d⁷)`), and an unconditional
   deterministic multi-tape Turing-machine polynomial-time solver `solveSdp` returning for any
   `ε > 0` an exact Eq. (11)-feasible rational matrix within `ε` of `sdpPrimalOpt`.
2. There exists a strictly positive-definite Slater point `F₀ ≻ 0` satisfying all constraints
   strictly.
3. Strong duality holds with both primal and dual attainment: there exist primal-feasible `F*`
   and dual-feasible `y*` such that `Re Tr[F* C] = sdpPrimalOpt = sdpDualOpt = sdpDualObj y*`. -/
theorem thm_lb {d : ℕ} (hd : 0 < d) {Fdiag Fsup : Fin d → ℝ}
    (hdiag : ∀ α : Fin d, Fdiag α < 1) (hsup : ∀ β : Fin d, β.val ≠ 0 → Fsup β < 1)
    {C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hC : C.IsHermitian) :
    (Fintype.card (SdpConstraintIdx d) = 5 * d - 2 ∧
      ahoIterationCost (sdpMatrixDim d) (sdpConstraintCount d) ≤ 155 * d ^ 7 ∧
      Turing.MultiTapeTM.ComputableInPolyTime solveSdp encSdpSolveInput
        (Turing.MultiTapeTM.encOption
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encRat)) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ inp : SdpSolveInput, ∃ z : List ℚ,
        inp.dim = d ∧ 0 ≤ inp.mMax ∧ inp.mMax < 1 ∧ 0 < inp.eps ∧
        solveSdp inp = some z ∧
        IsSdpFeasible hd Fdiag Fsup (hermOfRatList d z) ∧
        hermInner (hermOfRatList d z) C ≤ sdpPrimalOpt hd Fdiag Fsup C + ε) ∧
    (∃ F₀, IsSdpStrictlyFeasible hd Fdiag Fsup F₀) ∧
    (∃ Fstar yStar,
      IsSdpFeasible hd Fdiag Fsup Fstar ∧
      IsSdpDualFeasible hd C yStar ∧
      hermInner Fstar C = sdpPrimalOpt hd Fdiag Fsup C ∧
      sdpDualObj hd Fdiag Fsup yStar = sdpPrimalOpt hd Fdiag Fsup C ∧
      sdpPrimalOpt hd Fdiag Fsup C = sdpDualOpt hd Fdiag Fsup C) := by
  obtain ⟨F₀, hF₀⟩ := exists_strictlyFeasible_of_lt_one hd hdiag hsup
  obtain ⟨hbdd, Fstar, hFstar_feas, hFstar_opt⟩ :=
    exists_primalOpt_attained hd Fdiag Fsup C ⟨F₀, hF₀.toIsSdpFeasible⟩
  obtain ⟨yStar, hyStar_feas, hyStar_opt, hgap⟩ :=
    sdp_strong_duality_of_strictlyFeasible hd Fdiag Fsup hC hbdd hF₀
  refine ⟨⟨card_sdpConstraintIdx hd, sdp_aho_iteration_cost_le hd,
      solveSdp_computableInPolyTime,
      fun hε ↦ exists_polyTime_sdp_approx_of_lt_one hd hdiag hsup hC hε⟩,
    ⟨F₀, hF₀⟩,
    ⟨Fstar, yStar, hFstar_feas, hyStar_feas, hFstar_opt, hyStar_opt, hgap⟩⟩

end Papers.arxiv_2509_06360
