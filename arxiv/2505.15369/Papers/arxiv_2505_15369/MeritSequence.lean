module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Tanja Neder, "An adaptive
   proximal safeguarded augmented Lagrangian method for nonsmooth DC problems with convex
   constraints", arXiv:2505.15369 (arXiv:2505.15369v4), https://arxiv.org/abs/2505.15369v4, DOI:
   https://doi.org/10.46298/jnsao-2026-15731. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15369.Algorithm

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Auxiliary Multiplier Sequences and Merit Sequence Near-Monotonicity

Boundedness, nonnegativity, orthogonality, and penalty invariance of the auxiliary multiplier
sequences `{v^k}` and `{u^k}`, together with the merit sequence
`{ℓ_k}`, its near-monotonicity, and boundedness under bounded
primal iterates and proximal parameters for Kanzow and Neder, *An adaptive proximal safeguarded
augmented Lagrangian method for nonsmooth DC problems with convex constraints*
(`arXiv:2505.15369v4`, JNSAO Vol. 6, 2026, DOI: `10.46298/jnsao-2026-15731`), proved under standard
Lean axioms inside `namespace Papers.arxiv_2505_15369`.

## Main declarations

* `Papers.arxiv_2505_15369.PsALMDCIterates.auxiliary_sequences` — boundedness, nonnegativity,
  orthogonality, and penalty invariance of `{v^k}` and `{u^k}`.
* `Papers.arxiv_2505_15369.PsALMDCIterates.ellSeq`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.near_monotonicity`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.isBounded_range_ellSeq`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.bddBelow_range_ellSeq` — the merit sequence `{ℓ_k}`,
  its near-monotonicity, and boundedness under bounded primal
  iterates and proximal parameters.

## Source correspondence

Anchored to `psALMDC_jnsao.tex` (`arXiv:2505.15369v4`):

* Auxiliary multiplier sequences (`\label{lem: auxiliarySequences}`, lines 505–545) —
  `PsALMDCIterates.u_nonneg`, `PsALMDCIterates.norm_v_succ_le`,
  `PsALMDCIterates.isBounded_range_v`, `PsALMDCIterates.v_orthog_eq`,
  `PsALMDCIterates.norm_u_succ_le`, `PsALMDCIterates.isBounded_range_u`,
  `PsALMDCIterates.u_pen_eq`, `PsALMDCIterates.auxiliary_sequences`.
* Merit sequence near-monotonicity (`\label{lem: NearMonotonicity}`,
  `\eqref{eq: SequenceMonotonicity}`, lines 553–612, 682) — `PsALMDCIterates.ellSeq`,
  `PsALMDCIterates.ellSeq_succ_eq_augLag`, `PsALMDCIterates.near_monotonicity`,
  `PsALMDCIterates.isBounded_range_ellSeq`, `PsALMDCIterates.bddBelow_range_ellSeq`,
  `PsALMDCIterates.bddAbove_range_ellSeq`.

## Formalization Notes

None in this module.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2505_15369

namespace PsALMDCIterates

variable {n m p : ℕ} {P : DCProblem n m p} {alg : PsALMDC n m p}
  (iter : PsALMDCIterates P alg)

/-! ### Auxiliary Multiplier Sequences -/

/-- Every auxiliary inequality multiplier `u^k` is componentwise nonnegative. -/
lemma u_nonneg (k : ℕ) (i : Fin m) : 0 ≤ iter.u k i := by
  induction k generalizing i with
  | zero =>
    rw [iter.hu0]
    exact alg.hu0_nonneg i
  | succ k ih =>
    rw [iter.hu_succ k, auxUpdateU_def]
    change 0 ≤ (if 0 < P.ineqVec (iter.x (k + 1)) i then _ else iter.u k i)
    split_ifs with hi
    · refine mul_nonneg ?_ (le_of_lt hi)
      refine div_nonneg (Finset.sum_nonneg fun j hj ↦ ?_) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact mul_nonneg (ih j) (le_of_lt (Finset.mem_filter.mp hj).2)
    · exact ih i

/-- Norm monotonicity `‖v^{k+1}‖ ≤ ‖v^k‖` for the auxiliary equality multipliers. -/
lemma norm_v_succ_le (k : ℕ) : ‖iter.v (k + 1)‖ ≤ ‖iter.v k‖ := by
  rw [iter.hv_succ k, auxUpdateV_def]
  set eqVal := P.eqMap (iter.x (k + 1))
  split_ifs with h0
  · exact le_rfl
  · have hnorm_pos : 0 < ‖eqVal‖ := norm_pos_iff.mpr h0
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖eqVal‖)]
    have hsq : |⟪iter.v k, eqVal⟫_ℝ| / ‖eqVal‖ ^ 2 * ‖eqVal‖ =
        |⟪iter.v k, eqVal⟫_ℝ| / ‖eqVal‖ := by
      have hne : ‖eqVal‖ ≠ 0 := ne_of_gt hnorm_pos
      field_simp [hne]
    rw [hsq, div_le_iff₀ hnorm_pos]
    exact abs_real_inner_le_norm (iter.v k) eqVal

/-- Boundedness of the auxiliary equality-multiplier sequence `{v^k}`. -/
lemma isBounded_range_v : Bornology.IsBounded (Set.range iter.v) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨‖iter.v 0‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (antitone_nat_of_succ_le (f := fun j ↦ ‖iter.v j‖) iter.norm_v_succ_le) (Nat.zero_le k)

/-- Exact orthogonality `⟪v^{k+1} - v^k, A x^{k+1} - b⟫ = 0` for every `k ∈ ℕ`. -/
lemma v_orthog_eq (k : ℕ) :
    ⟪iter.v (k + 1) - iter.v k, P.eqMap (iter.x (k + 1))⟫_ℝ = 0 := by
  rw [iter.hv_succ k]
  exact mem_orthog_auxUpdateV (iter.v k) (P.eqMap (iter.x (k + 1)))

/-- Norm monotonicity `‖u^{k+1}‖ ≤ ‖u^k‖` for the auxiliary inequality multipliers. -/
lemma norm_u_succ_le (k : ℕ) : ‖iter.u (k + 1)‖ ≤ ‖iter.u k‖ := by
  have hsq : ‖iter.u (k + 1)‖ ^ 2 ≤ ‖iter.u k‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, iter.hu_succ k,
      auxUpdateU_def]
    set cVal := P.ineqVec (iter.x (k + 1))
    set I : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < cVal i)
    set S_uc : ℝ := ∑ j ∈ I, iter.u k j * cVal j
    set S_cc : ℝ := ∑ j ∈ I, (cVal j) ^ 2
    set coeff : ℝ := S_uc / S_cc
    have hsplit_lhs :
        ∑ i : Fin m, (if 0 < cVal i then coeff * cVal i else iter.u k i) ^ 2 =
          (∑ i ∈ I, (coeff * cVal i) ^ 2) + ∑ i ∈ Iᶜ, (iter.u k i) ^ 2 := by
      rw [← Finset.sum_add_sum_compl I]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [(Finset.mem_filter.mp hi).2]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hnot : ¬ (0 < cVal i) := fun hpos ↦
          (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
        simp [hnot]
    change ∑ i : Fin m, (if 0 < cVal i then coeff * cVal i else iter.u k i) ^ 2 ≤ _
    rw [hsplit_lhs, ← Finset.sum_add_sum_compl I (fun i ↦ (iter.u k i) ^ 2)]
    refine add_le_add_left ?_ _
    by_cases hI : I = ∅
    · simp [hI]
    · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hI
      have hScc_pos : 0 < S_cc :=
        Finset.sum_pos' (fun j _ ↦ sq_nonneg (cVal j))
          ⟨j0, hj0, sq_pos_of_pos (Finset.mem_filter.mp hj0).2⟩
      have hI_lhs : ∑ i ∈ I, (coeff * cVal i) ^ 2 = S_uc ^ 2 / S_cc := by
        have hne : S_cc ≠ 0 := ne_of_gt hScc_pos
        calc
          ∑ i ∈ I, (coeff * cVal i) ^ 2 = ∑ i ∈ I, coeff ^ 2 * (cVal i) ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = coeff ^ 2 * S_cc := by rw [← Finset.mul_sum]
          _ = S_uc ^ 2 / S_cc := by simp only [coeff]; field_simp [hne]
      rw [hI_lhs, div_le_iff₀ hScc_pos]
      exact Finset.sum_mul_sq_le_sq_mul_sq I (fun j ↦ iter.u k j) (fun j ↦ cVal j)
  nlinarith [norm_nonneg (iter.u (k + 1)), norm_nonneg (iter.u k)]

/-- Boundedness of the auxiliary inequality-multiplier sequence `{u^k}`. -/
lemma isBounded_range_u : Bornology.IsBounded (Set.range iter.u) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨‖iter.u 0‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (antitone_nat_of_succ_le (f := fun j ↦ ‖iter.u j‖) iter.norm_u_succ_le) (Nat.zero_le k)

/-- Exact penalty invariance identity for the auxiliary sequence `{u^k}`:
`‖max {0, u^{k+1} + ρ_{k+1} c(x^{k+1})}‖² - ‖u^{k+1}‖² =
  ‖max {0, u^k + ρ_{k+1} c(x^{k+1})}‖² - ‖u^k‖²`. -/
lemma u_pen_eq (k : ℕ) :
    ‖vecPosPart (iter.u (k + 1) + iter.rho (k + 1) • P.ineqVec (iter.x (k + 1)))‖ ^ 2 -
        ‖iter.u (k + 1)‖ ^ 2 =
      ‖vecPosPart (iter.u k + iter.rho (k + 1) • P.ineqVec (iter.x (k + 1)))‖ ^ 2 -
        ‖iter.u k‖ ^ 2 := by
  set cVal := P.ineqVec (iter.x (k + 1))
  set ρ := iter.rho (k + 1)
  have hρ_pos : 0 < ρ := iter.rho_pos (k + 1)
  set I : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < cVal i)
  set J : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < iter.u k i + ρ * cVal i)
  have hu_eq_off : ∀ i, ¬ (0 < cVal i) → iter.u (k + 1) i = iter.u k i := by
    intro i hi
    rw [iter.hu_succ k, auxUpdateU_def]
    change (if 0 < cVal i then _ else iter.u k i) = iter.u k i
    simp [hi]
  have hpos_iff : ∀ i, 0 < iter.u (k + 1) i + ρ * cVal i ↔ 0 < iter.u k i + ρ * cVal i := by
    intro i
    by_cases hi : 0 < cVal i
    · exact ⟨fun _ ↦ add_pos_of_nonneg_of_pos (iter.u_nonneg k i) (mul_pos hρ_pos hi),
        fun _ ↦ add_pos_of_nonneg_of_pos (iter.u_nonneg (k + 1) i) (mul_pos hρ_pos hi)⟩
    · rw [hu_eq_off i hi]
  have hIJ : I ⊆ J := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      add_pos_of_nonneg_of_pos (iter.u_nonneg k i) (mul_pos hρ_pos (Finset.mem_filter.mp hi).2)⟩
  have hexpand : ∀ (w : EuclideanSpace ℝ (Fin m)),
      (∀ i, 0 < w i + ρ * cVal i ↔ i ∈ J) →
      ‖vecPosPart (w + ρ • cVal)‖ ^ 2 - ‖w‖ ^ 2 =
        2 * ρ * (∑ i ∈ J, w i * cVal i) + ρ ^ 2 * (∑ i ∈ J, (cVal i) ^ 2) -
          ∑ i ∈ Jᶜ, (w i) ^ 2 := by
    intro w hw
    rw [norm_vecPosPart_sq, EuclideanSpace.real_norm_sq_eq]
    have hmax : ∑ i : Fin m, (max 0 ((w + ρ • cVal) i)) ^ 2 =
        ∑ i ∈ J, (w i + ρ * cVal i) ^ 2 := by
      rw [← Finset.sum_add_sum_compl J]
      have hJ_sum : ∑ i ∈ J, (max 0 ((w + ρ • cVal) i)) ^ 2 =
          ∑ i ∈ J, (w i + ρ * cVal i) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            max_eq_right (le_of_lt ((hw i).mpr hi))]
      have hJc_sum : ∑ i ∈ Jᶜ, (max 0 ((w + ρ • cVal) i)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hle : w i + ρ * cVal i ≤ 0 := by
            by_contra hlt; push Not at hlt
            exact (Finset.mem_compl.mp hi) ((hw i).mp hlt)
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, max_eq_left hle, sq, mul_zero]
      rw [hJ_sum, hJc_sum, add_zero]
    rw [hmax, ← Finset.sum_add_sum_compl J (fun i ↦ (w i) ^ 2)]
    have hsq_exp : ∑ i ∈ J, (w i + ρ * cVal i) ^ 2 =
        (∑ i ∈ J, (w i) ^ 2) + 2 * ρ * (∑ i ∈ J, w i * cVal i) +
          ρ ^ 2 * (∑ i ∈ J, (cVal i) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsq_exp]; ring
  rw [hexpand (iter.u (k + 1)) (fun i ↦ by rw [hpos_iff i]; simp [J]),
    hexpand (iter.u k) (fun i ↦ by simp [J])]
  have hinner_I : ∑ i ∈ I, iter.u (k + 1) i * cVal i = ∑ i ∈ I, iter.u k i * cVal i := by
    by_cases hI : I = ∅
    · simp [hI]
    · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hI
      have hScc_pos : 0 < ∑ j ∈ I, (cVal j) ^ 2 :=
        Finset.sum_pos' (fun j _ ↦ sq_nonneg (cVal j))
          ⟨j0, hj0, sq_pos_of_pos (Finset.mem_filter.mp hj0).2⟩
      have hterm : ∑ i ∈ I, iter.u (k + 1) i * cVal i =
          ∑ i ∈ I, ((∑ j ∈ I, iter.u k j * cVal j) / (∑ j ∈ I, (cVal j) ^ 2)) * (cVal i) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [iter.hu_succ k, auxUpdateU_def]
          change (if 0 < cVal i then _ else iter.u k i) * cVal i = _
          simp only [(Finset.mem_filter.mp hi).2, ite_true]; ring
      rw [hterm, ← Finset.mul_sum, div_mul_cancel₀ _ (ne_of_gt hScc_pos)]
  have hinner_J : ∑ i ∈ J, iter.u (k + 1) i * cVal i = ∑ i ∈ J, iter.u k i * cVal i := by
    rw [← Finset.sum_sdiff hIJ, ← Finset.sum_sdiff hIJ, hinner_I]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hnot : ¬ (0 < cVal i) := fun hpos ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
    rw [hu_eq_off i hnot]
  have hnorm_Jc : ∑ i ∈ Jᶜ, (iter.u (k + 1) i) ^ 2 = ∑ i ∈ Jᶜ, (iter.u k i) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hnot : ¬ (0 < cVal i) := fun hpos ↦
        (Finset.mem_compl.mp hi) (hIJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩))
      rw [hu_eq_off i hnot]
  rw [hinner_J, hnorm_Jc]

/-- Boundedness, componentwise nonnegativity, orthogonality, and penalty invariance of the
auxiliary multiplier sequences `{v^k}` and `{u^k}`. -/
theorem auxiliary_sequences :
    Bornology.IsBounded (Set.range iter.v) ∧
      Bornology.IsBounded (Set.range iter.u) ∧
      (∀ k i, 0 ≤ iter.u k i) ∧
      (∀ k, ⟪iter.v (k + 1) - iter.v k, P.eqMap (iter.x (k + 1))⟫_ℝ = 0) ∧
      (∀ k,
        ‖vecPosPart (iter.u (k + 1) + iter.rho (k + 1) • P.ineqVec (iter.x (k + 1)))‖ ^ 2 -
            ‖iter.u (k + 1)‖ ^ 2 =
          ‖vecPosPart (iter.u k + iter.rho (k + 1) • P.ineqVec (iter.x (k + 1)))‖ ^ 2 -
            ‖iter.u k‖ ^ 2) :=
  ⟨iter.isBounded_range_v, iter.isBounded_range_u, iter.u_nonneg, iter.v_orthog_eq, iter.u_pen_eq⟩

/-! ### Merit Sequence Near-Monotonicity and Boundedness -/

/-- Merit sequence `ℓ_k` from `\eqref{eq: SequenceMonotonicity}`. For `k ≥ 1`, `iter.ellSeq k`
matches `ℓ_k` verbatim with `k - 1` indexing `ρ_{k-1}` and `u^{k-1}`. -/
noncomputable def ellSeq (k : ℕ) : ℝ :=
  P.augLag (iter.rho (k - 1)) (iter.x k) (iter.lam k) (iter.mu k) -
    iter.rho (k - 1) * ‖P.eqMap (iter.x k)‖ ^ 2 -
    (1 / (2 * iter.rho (k - 1))) *
      ((‖vecPosPart (iter.lam k + iter.rho (k - 1) • P.ineqVec (iter.x k))‖ ^ 2 -
          ‖iter.lam k‖ ^ 2) -
        (‖vecPosPart (iter.u (k - 1) + iter.rho (k - 1) • P.ineqVec (iter.x k))‖ ^ 2 -
          ‖iter.u (k - 1)‖ ^ 2))

/-- Unfolding lemma for `PsALMDCIterates.ellSeq`. -/
lemma ellSeq_def (k : ℕ) :
    iter.ellSeq k =
      P.augLag (iter.rho (k - 1)) (iter.x k) (iter.lam k) (iter.mu k) -
        iter.rho (k - 1) * ‖P.eqMap (iter.x k)‖ ^ 2 -
        (1 / (2 * iter.rho (k - 1))) *
          ((‖vecPosPart (iter.lam k + iter.rho (k - 1) • P.ineqVec (iter.x k))‖ ^ 2 -
              ‖iter.lam k‖ ^ 2) -
            (‖vecPosPart (iter.u (k - 1) + iter.rho (k - 1) • P.ineqVec (iter.x k))‖ ^ 2 -
              ‖iter.u (k - 1)‖ ^ 2)) :=
  (rfl)

/-- Algebraic simplification `ℓ_{k+1} = L_{ρ_k}(x^{k+1}, u^k, v^k)` for every `k ∈ ℕ`. -/
lemma ellSeq_succ_eq_augLag (k : ℕ) :
    iter.ellSeq (k + 1) = P.augLag (iter.rho k) (iter.x (k + 1)) (iter.u k) (iter.v k) := by
  rw [ellSeq_def, Nat.add_sub_cancel, DCProblem.augLag_def, DCProblem.augLag_def,
    iter.hmu_succ k, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  ring

/-- Near-monotonicity of the merit sequence `{ℓ_k}`:
for every `k ≥ 1`, whenever `ρ_k = ρ_{k-1}`,
`ℓ_{k+1} + (σ_k / 2) ‖x^{k+1} - x^k‖_{Q_k}² ≤ ℓ_k`. -/
theorem near_monotonicity (k : ℕ) (hk : 1 ≤ k) (hrho : iter.rho k = iter.rho (k - 1)) :
    iter.ellSeq (k + 1) +
        (iter.sigma k / 2) * quadForm (alg.Q k) (iter.x (k + 1) - iter.x k) ≤
      iter.ellSeq k := by
  rcases k with _ | j
  · exact absurd hk (by omega)
  rw [Nat.add_sub_cancel] at hrho
  have h1 :
      P.augLag (iter.rho (j + 1)) (iter.x (j + 1)) (iter.u (j + 1)) (iter.v (j + 1)) =
        P.augLag (iter.rho (j + 1)) (iter.x (j + 1)) (iter.u j) (iter.v j) := by
    rw [DCProblem.augLag_def, DCProblem.augLag_def]
    have hv_eq : ⟪iter.v (j + 1), P.eqMap (iter.x (j + 1))⟫_ℝ =
        ⟪iter.v j, P.eqMap (iter.x (j + 1))⟫_ℝ := by
      have hv := iter.v_orthog_eq j
      rw [inner_sub_left] at hv
      linarith
    rw [hv_eq, iter.u_pen_eq j]
  have hmin :
      P.linAugLag (iter.rho (j + 1)) (iter.x (j + 1)) (iter.s (j + 1))
          (iter.x (j + 2)) (iter.u (j + 1)) (iter.v (j + 1)) +
        (iter.sigma (j + 1) / 2) *
          quadForm (alg.Q (j + 1)) (iter.x (j + 2) - iter.x (j + 1)) ≤
      P.linAugLag (iter.rho (j + 1)) (iter.x (j + 1)) (iter.s (j + 1))
          (iter.x (j + 1)) (iter.u (j + 1)) (iter.v (j + 1)) +
        (iter.sigma (j + 1) / 2) *
          quadForm (alg.Q (j + 1)) (iter.x (j + 1) - iter.x (j + 1)) :=
    iter.hx_min (j + 1) (iter.hx_mem j)
  rw [sub_self, quadForm_zero, mul_zero, add_zero, P.linAugLag_self] at hmin
  have hmaj :
      P.augLag (iter.rho (j + 1)) (iter.x (j + 2)) (iter.u (j + 1)) (iter.v (j + 1)) ≤
        P.linAugLag (iter.rho (j + 1)) (iter.x (j + 1)) (iter.s (j + 1))
          (iter.x (j + 2)) (iter.u (j + 1)) (iter.v (j + 1)) :=
    P.augLag_le_linAugLag (iter.hs_mem (j + 1)) (iter.u (j + 1)) (iter.v (j + 1))
  rw [iter.ellSeq_succ_eq_augLag (j + 1), iter.ellSeq_succ_eq_augLag j, ← hrho, ← h1]
  linarith

/-- Boundedness of `{ℓ_{k+1}}_{k ∈ ℕ}` whenever `{x^k}` is bounded and `{σ_k}` is bounded above. -/
lemma isBounded_range_ellSeq_succ (hx : Bornology.IsBounded (Set.range iter.x))
    (hσ : BddAbove (Set.range iter.sigma)) :
    Bornology.IsBounded (Set.range fun k ↦ iter.ellSeq (k + 1)) := by
  obtain ⟨B, hB⟩ := hσ
  have hB_pos : 0 < B := lt_of_lt_of_le (iter.sigma_pos 0) (hB ⟨0, rfl⟩)
  set Kρ : Set ℝ := Set.Icc (iter.rho 0) (B ^ alg.γ)
  set Kx : Set (EuclideanSpace ℝ (Fin n)) := closure (Set.range iter.x)
  set Ku : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 ‖iter.u 0‖
  set Kv : Set (EuclideanSpace ℝ (Fin p)) := Metric.closedBall 0 ‖iter.v 0‖
  set K := Kρ ×ˢ Kx ×ˢ Ku ×ˢ Kv
  have hK_compact : IsCompact K :=
    isCompact_Icc.prod (hx.isCompact_closure.prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  let Φ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) → ℝ :=
    fun q ↦ P.augLag q.1 q.2.1 q.2.2.1 q.2.2.2
  have hΦ_cont : ContinuousOn Φ K := by
    have h2ρ_ne : ∀ q ∈ K, 2 * q.1 ≠ 0 := fun q hq ↦
      mul_ne_zero two_ne_zero (ne_of_gt (lt_of_lt_of_le (iter.rho_pos 0) hq.1.1))
    have h1 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin p) ↦
        P.g q.2.1 - P.h q.2.1 + ⟪q.2.2.2, P.eqMap q.2.1⟫_ℝ +
          (q.1 / 2) * ‖P.eqMap q.2.1‖ ^ 2) := by
      have hg := P.continuous_g
      have hh := P.continuous_h
      have heq := P.continuous_eqMap
      fun_prop
    have h2 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin p) ↦
        ‖vecPosPart (q.2.2.1 + q.1 • P.ineqVec q.2.1)‖ ^ 2 - ‖q.2.2.1‖ ^ 2) := by
      have hc := P.continuous_ineqVec
      have hvp := continuous_vecPosPart (m := m)
      fun_prop
    have hdiv : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin p) ↦ 1 / (2 * q.1)) K :=
      continuousOn_const.div (continuous_const.mul continuous_fst).continuousOn h2ρ_ne
    refine (h1.continuousOn.add (hdiv.mul h2.continuousOn)).congr fun q _ ↦ ?_
    simp [Φ, DCProblem.augLag_def]
  refine (hK_compact.image_of_continuousOn hΦ_cont).isBounded.subset ?_
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [iter.ellSeq_succ_eq_augLag k]
  refine ⟨(iter.rho k, iter.x (k + 1), iter.u k, iter.v k), ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · refine ⟨iter.rho_mono (Nat.zero_le k), ?_⟩
    rw [iter.rho_eq_rpow k]
    exact Real.rpow_le_rpow (le_of_lt (iter.sigma_pos k)) (hB ⟨k, rfl⟩) (le_of_lt alg.hγ.1)
  · exact subset_closure ⟨k + 1, rfl⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (antitone_nat_of_succ_le (f := fun j ↦ ‖iter.u j‖) iter.norm_u_succ_le) (Nat.zero_le k)
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (antitone_nat_of_succ_le (f := fun j ↦ ‖iter.v j‖) iter.norm_v_succ_le) (Nat.zero_le k)

/-- Boundedness of the full merit sequence `{ℓ_k}_{k ∈ ℕ}` whenever `{x^k}` is bounded and `{σ_k}`
is bounded above. -/
lemma isBounded_range_ellSeq (hx : Bornology.IsBounded (Set.range iter.x))
    (hσ : BddAbove (Set.range iter.sigma)) :
    Bornology.IsBounded (Set.range iter.ellSeq) := by
  refine ((iter.isBounded_range_ellSeq_succ hx hσ).insert (iter.ellSeq 0)).subset ?_
  rintro _ ⟨k, rfl⟩
  rcases k with _ | j
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨j, rfl⟩

/-- Lower boundedness of `{ℓ_k}` under bounded `{x^k}` and bounded above `{σ_k}`. -/
lemma bddBelow_range_ellSeq (hx : Bornology.IsBounded (Set.range iter.x))
    (hσ : BddAbove (Set.range iter.sigma)) :
    BddBelow (Set.range iter.ellSeq) :=
  (iter.isBounded_range_ellSeq hx hσ).bddBelow

/-- Upper boundedness of `{ℓ_k}` under bounded `{x^k}` and bounded above `{σ_k}`. -/
lemma bddAbove_range_ellSeq (hx : Bornology.IsBounded (Set.range iter.x))
    (hσ : BddAbove (Set.range iter.sigma)) :
    BddAbove (Set.range iter.ellSeq) :=
  (iter.isBounded_range_ellSeq hx hσ).bddAbove

end PsALMDCIterates

end Papers.arxiv_2505_15369

end
